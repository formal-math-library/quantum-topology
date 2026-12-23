/-
The integral over all flat bundles on a space as an iterated integral over the restrictions to a
subspace.
-/
import Canon.Lemmas.FiniteGauge.GaugeAction
import Canon.Lemmas.FiniteGauge.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.GaugeStabilizerFinite
import Canon.Lemmas.GroupTheory.OrbitFubini

/-!
# Integration over flat bundles along the restriction to a subspace

Let `i : Y → X` be an injective continuous map and `G` a finite group.  The integral over all
flat `G`-bundles on `X`, each with the mass `1 / #Aut`, is the integral over the flat bundles on
`Y` of the integrals over the flat bundles on `X` with a given restriction to `Y`, the latter
taken up to the gauge transformations equal to `1` on the image of `Y`.

## Main definitions

* `FiniteGauge.univMulAction`: the action of all gauge transformations on all path transports.
* `FiniteGauge.gaugeComp`, `FiniteGauge.gaugeIncl`: the restriction of gauge transformations
  along a map, and the inclusion of those equal to `1` on a set.

## Main results

* `FiniteGauge.bundleIntegral_univ_eq_bundleIntegral_bundleIntegral`: Fubini's theorem for the
  restriction to a subspace.
-/

open Set Function MulAction

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The action of all gauge transformations on all path transports. -/
instance univMulAction :
    MulAction (gaugeSubgroup G (∅ : Set X)) (Set.univ : Set (PathTransport X G)) :=
  gaugeMulAction _ _ fun _ _ _ _ => Set.mem_univ _

/-- The action of all gauge transformations is the gauge transform by the inverse. -/
theorem coe_univ_smul (k : gaugeSubgroup G (∅ : Set X))
    (ρ : (Set.univ : Set (PathTransport X G))) :
    ((k • ρ : (Set.univ : Set (PathTransport X G))) : PathTransport X G) =
      ρ.1.gauge (k : X → G)⁻¹ := rfl

section Groups

variable (G) (i : C(Y, X))

/-- The restriction of gauge transformations along a map. -/
def gaugeComp : gaugeSubgroup G (∅ : Set X) →* gaugeSubgroup G (∅ : Set Y) where
  toFun k := ⟨(k : X → G) ∘ i, fun _ hy => absurd hy (Set.notMem_empty _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The gauge transformations that are `1` on a set, among all gauge transformations. -/
def gaugeIncl (B : Set X) : gaugeSubgroup G B →* gaugeSubgroup G (∅ : Set X) where
  toFun k := ⟨(k : X → G), fun _ hx => absurd hx (Set.notMem_empty _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [TopologicalSpace X] in
/-- The inclusion of the gauge transformations that are `1` on a set is injective. -/
theorem gaugeIncl_injective (B : Set X) : Injective (gaugeIncl G B) := fun _ _ h =>
  Subtype.ext (congrArg (fun k : gaugeSubgroup G (∅ : Set X) => (k : X → G)) h)

variable {i}

/-- Every gauge transformation of the source of an injective map is a restriction. -/
theorem gaugeComp_surjective (hi : Injective i) : Surjective (gaugeComp G i) := fun k =>
  ⟨⟨Function.extend i (k : Y → G) 1, fun _ hx => absurd hx (Set.notMem_empty _)⟩,
    Subtype.ext (funext fun y => hi.extend_apply _ _ y)⟩

variable (i)

/-- The gauge transformations with trivial restriction along a map are those that are `1` on
its image. -/
theorem range_gaugeIncl : (gaugeIncl G (Set.range i)).range = (gaugeComp G i).ker := by
  ext k
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨k₁, rfl⟩
    exact Subtype.ext (funext fun y => k₁.2 _ ⟨y, rfl⟩)
  · intro hk
    refine ⟨⟨(k : X → G), ?_⟩, rfl⟩
    rintro _ ⟨y, rfl⟩
    exact congrFun (congrArg Subtype.val hk) y

end Groups

/-- **Integration over flat bundles along the restriction to a subspace.**  Let `i` be an
injective map from `Y` to `X`, where both spaces are compact and locally path-connected and
`X` is semilocally simply connected, and let `G` be a finite group.  The integral of a gauge
invariant function over all flat `G`-bundles on `X` is the integral, over all flat bundles `τ`
on `Y`, of the integral of the function over the flat bundles on `X` with restriction `τ` along
`i`, relative to the gauge transformations that are `1` on the image of `i`. -/
theorem bundleIntegral_univ_eq_bundleIntegral_bundleIntegral [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) [CompactSpace Y]
    [LocallyPathConnectedSpace Y] [Finite G] (i : C(Y, X)) (hi : Injective i)
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ) :
    bundleIntegral ∅ Set.univ F =
      bundleIntegral ∅ Set.univ fun τ : PathTransport Y G =>
        bundleIntegral (Set.range i) {ρ | ρ.comap i = τ} F := by
  have hactX := coe_univ_smul (G := G) (X := X)
  have hactY := coe_univ_smul (G := G) (X := Y)
  have hact₁ := fun b : (Set.univ : Set (PathTransport Y G)) =>
    coe_restriction_smul (G := G) i b.1
  rw [bundleIntegral_eq_finsum_orbit hactX, bundleIntegral_eq_finsum_orbit hactY]
  have hin : ∀ b : (Set.univ : Set (PathTransport Y G)),
      bundleIntegral (Set.range i) {ρ | ρ.comap i = b.1} F = _ :=
    fun b => bundleIntegral_eq_finsum_orbit (hact₁ b) _
  simp only [hin]
  have : Finite (orbitRel.Quotient (gaugeSubgroup G (∅ : Set X))
      (Set.univ : Set (PathTransport X G))) :=
    have := finite_quotient_gaugeSetoid_univ (G := G) hX
    Finite.of_equiv _ (gaugeOrbitEquiv hactX)
  let π : ↥(Set.univ : Set (PathTransport X G)) → ↥(Set.univ : Set (PathTransport Y G)) :=
    fun ρ => ⟨ρ.1.comap i, Set.mem_univ _⟩
  let glue : ∀ b : (Set.univ : Set (PathTransport Y G)),
      {ρ : PathTransport X G | ρ.comap i = b.1} ≃
        {a : (Set.univ : Set (PathTransport X G)) // π a = b} := fun b =>
    { toFun := fun ρ => ⟨⟨ρ.1, Set.mem_univ _⟩, Subtype.ext ρ.2⟩
      invFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact finsum_orbit_fubini ℂ (gaugeIncl G (Set.range i)) (gaugeComp G i)
    (gaugeIncl_injective G _) (gaugeComp_surjective G hi) (range_gaugeIncl G i) π
    (fun _ _ => rfl) glue (fun _ _ _ => rfl)
    (fun a => have := finite_gauge_stabilizer (G := G) (∅ : Set X) a.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hactX a).symm)
    (fun b => have := finite_gauge_stabilizer (G := G) (∅ : Set Y) b.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hactY b).symm)
    (fun ρ => F ρ.1) (fun g a => hF a.1 _)
    (gaugeOrbitRep hactX) (mk_gaugeOrbitRep hactX) (gaugeOrbitRep hactY) (mk_gaugeOrbitRep hactY)
    (fun b => gaugeOrbitRep (hact₁ b)) (fun b => mk_gaugeOrbitRep (hact₁ b))

end FiniteGauge
