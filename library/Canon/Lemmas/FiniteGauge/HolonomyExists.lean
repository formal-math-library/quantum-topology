/-
Homomorphisms of the fundamental group as holonomies, and their finiteness.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.HolonomyTransport

/-!
# Every homomorphism of the fundamental group is a holonomy

On any space, a homomorphism from the fundamental group at a point `x` to a group `G` is the
holonomy at `x` of a path transport (`FiniteGauge.exists_pathTransport_holonomy`, here in terms
of `PathTransport.holonomyHom`).  On a compact space with good local properties the path
transports form finitely many classes under the gauge transformations that are `1` at `x`, so
the fundamental group has finitely many homomorphisms to a finite group.

## Main results

* `PathTransport.exists_holonomyHom_eq_of_point`: every homomorphism is a holonomy.
* `FiniteGauge.finite_monoidHom_fundamentalGroup`: finitely many homomorphisms.
-/

noncomputable section

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- **Every homomorphism is a holonomy**, on any space: a homomorphism from the fundamental
group at `x` to `G` is the holonomy at `x` of a path transport. -/
theorem PathTransport.exists_holonomyHom_eq_of_point (x : X) (γ : FundamentalGroup X x →* G) :
    ∃ τ : PathTransport X G, τ.holonomyHom x = γ := by
  obtain ⟨τ, hτ⟩ := FiniteGauge.exists_pathTransport_holonomy x γ
  exact ⟨τ, ((τ.eq_holonomyHom_iff γ).2 hτ).symm⟩

namespace FiniteGauge

/-- The one-point space is locally path-connected. -/
theorem locallyPathConnectedSpace_unit : LocallyPathConnectedSpace Unit :=
  LocallyPathConnectedSpace.of_bases (p := fun _ (_ : Unit) => True)
    (s := fun _ _ => Set.univ)
    (fun x => ⟨fun _ => ⟨fun ht => ⟨(), trivial, fun y _ =>
      Subsingleton.elim x y ▸ mem_of_mem_nhds ht⟩,
      fun ⟨_, _, h⟩ => Filter.mem_of_superset Filter.univ_mem h⟩⟩)
    fun _ _ _ => isPathConnected_univ

/-- The path transport on the one-point space whose transports are all `1`. -/
def unitTransport (G : Type*) [Group G] : PathTransport Unit G where
  toFun _ := 1
  map_trans _ _ := (one_mul 1).symm
  map_homotopic _ := rfl

/-- The pull-back of a path transport to the one-point space, along the map to a point `x`, is
the path transport with the transports `1`. -/
theorem comap_const_unit (ρ : PathTransport X G) (x : X) :
    ρ.comap (ContinuousMap.const Unit x) = unitTransport G := by
  refine PathTransport.ext' fun {a b} p => ?_
  have h : p.map (ContinuousMap.const Unit x).continuous = Path.refl x := by
    ext t
    rfl
  change ρ.toFun (p.map (ContinuousMap.const Unit x).continuous) = 1
  rw [h]
  exact ρ.map_refl x

/-- **Finitely many homomorphisms.**  The fundamental group of a compact, locally
path-connected and semilocally simply connected space has finitely many homomorphisms to a
finite group. -/
theorem finite_monoidHom_fundamentalGroup [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) [Finite G] (x : X) :
    Finite (FundamentalGroup X x →* G) := by
  have _ := locallyPathConnectedSpace_unit
  have hfin : Finite (Quotient (gaugeSetoid (G := G)
      (Set.range (ContinuousMap.const Unit x)) Set.univ)) :=
    finite_quotient_gaugeSetoid hX (ContinuousMap.const Unit x) (unitTransport G) Set.univ
      fun ρ _ => comap_const_unit ρ x
  let f : Quotient (gaugeSetoid (G := G) (Set.range (ContinuousMap.const Unit x)) Set.univ) →
      (FundamentalGroup X x →* G) :=
    Quotient.lift (fun ρ => ρ.1.holonomyHom x) fun ρ ρ' h => by
      obtain ⟨k, hk, e⟩ := h
      refine MonoidHom.ext fun c => ?_
      change ρ.1.holonomyHom x c = ρ'.1.holonomyHom x c
      rw [e, PathTransport.holonomyHom_gauge, hk x ⟨(), rfl⟩, inv_one, one_mul, mul_one]
  refine Finite.of_surjective f fun γ => ?_
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq_of_point x γ
  exact ⟨Quotient.mk _ ⟨τ, Set.mem_univ τ⟩, hτ⟩

end FiniteGauge
