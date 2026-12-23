/-
The closed values of a theory with boundary vectors coloured by principal bundles.
-/
import Canon.Bordism.Ends
import Canon.FiniteGauge.PartitionFunction
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Manifold3.HeegaardGenus
import Canon.Manifold.Orientation.Sphere
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence

/-!
# Closed values from vectors of bundles

Let every isomorphism class of bundles on a surface have a vector in the space of the surface,
let the covector of the reversed handlebody take on them a constant times the indicator of the
classes that extend, let the vector of the handlebody be a multiple of the sum of the vectors of
these classes weighted by `1 / #Aut`, and let the vectors be natural in the surface.  Then two
handlebodies glued along a map have a multiple of the mass of the classes extending over both.
As the three-sphere has splittings of every genus, the factor is the same in all genera, and one
manifold with the value of the gauge theory fixes it.

## Main results

* `FusionFieldTheory.apply_handlebodyWord`: the value of one word.
* `FusionFieldTheory.value_eq_partitionFunction_of_handlebodyVectors`: the value of every
  connected closed manifold.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3

noncomputable section

namespace FusionFieldTheory

variable (G : Type) [Group G]

/-- The isomorphism classes of principal bundles on a space. -/
abbrev BundleClass (X : Type) [TopologicalSpace X] : Type 1 :=
  Quotient (isIsomorphicSetoid (PrincipalBundleB G X))

variable {G}

/-- The mass `1 / #Aut` of a class of bundles. -/
def classMass {X : Type} [TopologicalSpace X] : BundleClass G X → ℚ :=
  Quotient.lift PrincipalBundleB.mass fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
    congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)

/-- The pull-back of a class of bundles. -/
def classPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X)) :
    BundleClass G X → BundleClass G Y :=
  Quotient.map (fun P => (pullbackFunctor G f).obj P)
    fun _ _ h => h.map (pullbackFunctor G f).mapIso

/-- The pull-back of classes along a composite is the composite of the pull-backs. -/
theorem classPullback_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, X)) (g : C(Z, Y)) (P : BundleClass G X) :
    classPullback g (classPullback f P) = classPullback (f.comp g) P := by
  induction P using Quotient.inductionOn with
  | h P =>
    let φ : P.pullback (f.comp g) ⟶ (P.pullback f).pullback g :=
      { toFun := fun z : {z : Z × P.TotalSpace // f (g z.1) = P.proj z.2} =>
          (⟨(z.1.1, ⟨(g z.1.1, z.1.2), z.2⟩), rfl⟩ :
            {z : Z × (P.pullback f).TotalSpace // g z.1 = (P.pullback f).proj z.2})
        continuous_toFun := Continuous.subtype_mk
          ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
            ((g.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (continuous_snd.comp continuous_subtype_val)) _)) _
        map_smul' := fun _ _ => rfl
        proj_toFun := fun _ => rfl }
    exact Quotient.sound ⟨(asIso φ).symm⟩

/-- The classes on the outgoing end that extend over a bordism. -/
def extendingClasses {L₀ L : ClosedOrientedManifold 2} (W : BordismB L₀ L) :
    Set (BundleClass G L.carrier) :=
  Set.range (classPullback (outEnd W))

variable (G) in
/-- The classes extending over a region and, pulled back along a map of its end, again over it,
with their masses. -/
def gluedMass {L₀ L : ClosedOrientedManifold 2} (W : BordismB L₀ L)
    (f : C(L.carrier, L.carrier)) : ℚ :=
  ∑ᶠ P ∈ extendingClasses (G := G) W ∩ classPullback f ⁻¹' extendingClasses W, classMass P

/-- A connected closed manifold has a non-zero partition function: it has the trivial bundle. -/
theorem partitionFunction_ne_zero [Finite G] (N : ClosedOrientedManifold 3)
    [ConnectedSpace N.carrier] : FiniteGauge.partitionFunction G N.carrier ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := N.carrier)
  have : Finite (FundamentalGroup N.carrier x →* G) :=
    ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin 3)) N.carrier x G
  rw [FiniteGauge.partitionFunction_eq_card_div_card
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) N.carrier) x]
  have : Nonempty (FundamentalGroup N.carrier x →* G) := ⟨1⟩
  exact (div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

variable {k : Type} [Field k]

/-- **The value of a word.** If the covector of the reversed handlebody takes on the vectors of
the classes `d` times the indicator of the extending ones, the vector of the handlebody is `c`
times the weighted sum of their vectors, and a map of spaces pulls the vectors back along a map
of surfaces, then the pairing is `c * d` times the mass of the classes extending over both. -/
theorem apply_handlebodyWord [CharZero k] [Finite G] {V : Type*} [AddCommGroup V] [Module k V]
    {L₀ L : ClosedOrientedManifold 2} (W : BordismB L₀ L) (f : C(L.carrier, L.carrier))
    (T : V →ₗ[k] V) (e : V →ₗ[k] k) (h : V) (β : BundleClass G L.carrier → V)
    (c d : k)
    (hh : h = c • ∑ᶠ P ∈ extendingClasses W, (classMass P : k) • β P)
    (he : ∀ P, e (β P) = Set.indicator (extendingClasses W) (fun _ => d) P)
    (hT : ∀ P, T (β P) = β (classPullback f P)) :
    e (T h) = c * d * (gluedMass G W f : k) := by
  classical
  have := finite_isoClass_of_compactSpace G 2 L.carrier
  have hE := Set.toFinite (extendingClasses (G := G) W)
  have hEE := Set.toFinite
    (extendingClasses (G := G) W ∩ classPullback f ⁻¹' extendingClasses W)
  rw [hh, finsum_mem_eq_finite_toFinset_sum _ hE, map_smul, map_smul, map_sum, map_sum]
  simp only [map_smul, hT, he]
  rw [gluedMass, finsum_mem_eq_finite_toFinset_sum _ hEE, Rat.cast_sum, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  have hfilter : hEE.toFinset =
      hE.toFinset.filter (classPullback f · ∈ extendingClasses W) := by
    ext P
    simp
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Set.indicator_apply]
  split_ifs
  · rw [smul_eq_mul]
    ring
  · rw [smul_zero, mul_zero]

/-- A connected closed oriented manifold has a smooth splitting. The manifold lives in the lowest
universe already, so no small model of it is needed. -/
private theorem exists_smoothSplitting (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier] :
    ∃ (g : ℕ) (H₁ H₂ : Set N.carrier), IsSmoothHeegaardSplitting g H₁ H₂ := by
  let N' : Canon.ClosedOrientedManifold 3 := ⟨N.carrier, N.orientation.toOther⟩
  have : ConnectedSpace N'.carrier := inferInstanceAs (ConnectedSpace N.carrier)
  obtain ⟨F⟩ := Canon.exists_heegaardFlow N'
  obtain ⟨m⟩ := F.nonempty_middleSurface
  exact ⟨_, _, _, Bridge.isSmoothHeegaardSplitting_node (⟨F, m⟩ : Canon.SplittingNode N')⟩

/-- **The value of a connected closed manifold.** For every genus let a surface with a handlebody,
a space, the vector of the handlebody, the covector of the reversed one and vectors as in
`apply_handlebodyWord` be given, so that at every splitting some map of the space, pulling the
vectors back along some map of the surface, computes the value, and the glued mass is the
partition function of the gauge theory.  If one connected manifold has the value of the gauge
theory, all have it.

The factor `c g * d g` is the same in all genera, as the three-sphere has splittings of every
genus, and the given manifold makes it `1`. -/
theorem value_eq_partitionFunction_of_handlebodyVectors [CharZero k] [Finite G]
    (value : ClosedOrientedManifold 3 → k)
    (V : ℕ → Type*) [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)]
    {L₀ : ClosedOrientedManifold 2} (L : ℕ → ClosedOrientedManifold 2)
    (W : ∀ g, BordismB L₀ (L g)) (e : ∀ g, V g →ₗ[k] k) (h : ∀ g, V g)
    (β : ∀ g, BundleClass G (L g).carrier → V g) (c d : ℕ → k)
    (hh : ∀ g, h g = c g • ∑ᶠ P ∈ extendingClasses (W g), (classMass P : k) • β g P)
    (he : ∀ g P, e g (β g P) = Set.indicator (extendingClasses (W g)) (fun _ => d g) P)
    (hword : ∀ (g : ℕ) (M : ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier),
      IsSmoothHeegaardSplitting g H₁ H₂ →
        ∃ (f : C((L g).carrier, (L g).carrier)) (T : V g →ₗ[k] V g),
          (∀ P, T (β g P) = β g (classPullback f P)) ∧ value M = e g (T (h g)) ∧
          gluedMass G (W g) f = FiniteGauge.partitionFunction G M.carrier)
    (hnorm : ∃ M₀ : ClosedOrientedManifold 3, ConnectedSpace M₀.carrier ∧
      value M₀ = (FiniteGauge.partitionFunction G M₀.carrier : k))
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    value M = (FiniteGauge.partitionFunction G M.carrier : k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  let S : ClosedOrientedManifold 3 :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  have key : ∀ (g : ℕ) (N : ClosedOrientedManifold 3) (H₁ H₂ : Set N.carrier),
      IsSmoothHeegaardSplitting g H₁ H₂ →
        value N =
          c g * d g * (FiniteGauge.partitionFunction G N.carrier : k) := by
    intro g N H₁ H₂ h'
    obtain ⟨f, T, hT, hval, hmass⟩ := hword g N H₁ H₂ h'
    rw [hval, ← hmass]
    exact apply_handlebodyWord (W g) f T (e g) (h g) (β g) (c g) (d g) (hh g) (he g) hT
  have hne : ∀ (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier],
      (FiniteGauge.partitionFunction G N.carrier : k) ≠ 0 := fun N =>
    Rat.cast_ne_zero.2 (partitionFunction_ne_zero N)
  have : ConnectedSpace S.carrier := hconn
  have hall : ∀ g, c g * d g * (FiniteGauge.partitionFunction G S.carrier : k) =
      value S := by
    intro g
    obtain ⟨F, hF⟩ := Canon.exists_heegaardFlow_sphere g
    have : ConnectedSpace Canon.orientedSphereThree.carrier := hconn
    obtain ⟨m⟩ := F.nonempty_middleSurface
    let N : Canon.SplittingNode Canon.orientedSphereThree := ⟨F, m⟩
    have hg : N.genus = g := Int.ofNat_inj.1 (N.coe_genus.trans hF)
    exact (key g S _ _ (hg ▸ Bridge.isSmoothHeegaardSplitting_node N)).symm
  obtain ⟨M₀, hM₀, h₀⟩ := hnorm
  obtain ⟨g₀, K₁, K₂, hK⟩ := exists_smoothSplitting M₀
  have h₁ : c g₀ * d g₀ = 1 :=
    mul_right_cancel₀ (hne M₀) (((key g₀ M₀ K₁ K₂ hK).symm.trans h₀).trans (one_mul _).symm)
  obtain ⟨g, H₁, H₂, hH⟩ := exists_smoothSplitting M
  have hg : c g * d g = 1 :=
    (mul_right_cancel₀ (hne S) ((hall g).trans (hall g₀).symm)).trans h₁
  rw [key g M H₁ H₂ hH, hg, one_mul]

end FusionFieldTheory
