/-
The state sum invariant of graded vector spaces on a closed oriented 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Bridge.Proofs.StateSum.NumberedTriangulation
import Canon.Bridge.Proofs.StateSum.Triangulation
import Canon.Lemmas.FusionFieldTheory.StateSum.GradedVect
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The state sum invariant of `Vec_G` is the number of principal bundles

Over a field of characteristic zero the one state sum invariant of a closed oriented smooth
3-manifold for the graded vector spaces of a finite group `G` is the number of principal
`G`-bundles, each weighted by the inverse of its number of automorphisms. Every oriented
triangulation gives this number, and there is one.

## Main results

* `FusionFieldTheory.isManifoldInvariant_vecG_one_iff`
-/

open CategoryTheory PreAbstractSimplicialComplex TensorCat groupCohomology
open scoped Manifold ContDiff

namespace FusionFieldTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [BoundarylessManifold (𝓡∂ 3) M] [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A closed oriented smooth 3-manifold has an oriented triangulation whose complex is a singular
manifold. -/
theorem exists_triangulation_isFundamentalCycle (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (U : TriangulationB M) (oU : U.Orientation 3),
      Manifold.IsFundamentalCycle o oU.singularChain ∧
        U.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  classical
  obtain ⟨n, T, e, hT, hrel⟩ := Canon.exists_isOrientedTriangulation_numbered
    (Manifold.OverEuclidean 3 M) (Manifold.OverEuclidean.orientation 3 o).toOther
  have hlt : ∀ v w, T.rel v w → v < w := fun v w h => ((hrel v w).1 h).1
  let ψ : Manifold.OverEuclidean 3 M ≃ₜ M := (Manifold.ModelChange.homeomorph _ M _).symm
  have hcyc := hT.isFundamentalCycle_singularChain hlt
  refine ⟨(T.toTriangulation e).mapHomeomorph ψ,
    (T.toTriangulationOrientation e hlt).mapHomeomorph ψ, ?_,
    (AbstractSimplicialComplex.isSingularManifold_iff_other
      T.toAbstractSimplicialComplex).2 T.isSingularManifold⟩
  refine (Manifold.OverEuclidean.isFundamentalCycle_iff o _).1 ?_
  rw [TriangulationB.Orientation.singularChain_mapHomeomorph, Finsupp.lmapDomain_apply]
  convert hcyc using 1
  exact (Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id

/-- The state sum invariant of `Vec_G` of a closed oriented 3-manifold is the partition function
of the untwisted gauge theory of `G`, and nothing else.

Route: every oriented triangulation gives the number of flat colourings divided by `|G| ^ v`
(`FusionFieldTheory.eq_of_isSingularManifoldInvariant_vecG_one`), which is the partition
function, and there is an oriented triangulation
(`FusionFieldTheory.exists_triangulation_isFundamentalCycle`). -/
theorem isManifoldInvariant_vecG_one_iff (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type) [Group G] [Finite G] (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) (z : k) :
    StateSum.IsManifoldInvariant k (VecG k (1 : mulCocycles₃ G kˣ)) M o z ↔
      z = ((FiniteGauge.partitionFunction G M : ℚ) : k) := by
  classical
  refine ⟨eq_partitionFunction_of_isManifoldInvariant_vecG_one, ?_⟩
  rintro rfl z'
  have hvalue : ∀ (T : TriangulationB M) (oT : T.Orientation 3) (y : k),
      StateSum.IsSingularManifoldInvariant k (VecG k (1 : mulCocycles₃ G kˣ))
        T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings y →
      y = ((FiniteGauge.partitionFunction G M : ℚ) : k) := fun T oT y h => by
    rw [partitionFunction_eq_card_flatColouring_div T,
      eq_of_isSingularManifoldInvariant_vecG_one oT h]
    push_cast
    rw [inv_pow, div_eq_inv_mul]
  refine ⟨fun ⟨T, oT, _, hT⟩ => hvalue T oT z' hT, ?_⟩
  rintro rfl
  obtain ⟨U, oU, hcyc, hK⟩ := exists_triangulation_isFundamentalCycle o
  let φ : G → {X : VecG k (1 : mulCocycles₃ G kˣ) // IsSimpleObject k X} := fun g =>
    ⟨VecG.single k 1 g, VecG.isSimpleObject_single g⟩
  have hJ : ∀ X : VecG k (1 : mulCocycles₃ G kˣ), IsSimpleObject k X →
      ∃! a : {X : VecG k (1 : mulCocycles₃ G kˣ) // IsSimpleObject k X},
        a ∈ Set.range φ ∧ Nonempty (X ≅ a.1) := fun X hX => by
    obtain ⟨g, hg, huniq⟩ := VecG.existsUnique_iso_single hX
    refine ⟨φ g, ⟨⟨g, rfl⟩, hg⟩, ?_⟩
    rintro a ⟨⟨g', rfl⟩, hg'⟩
    rw [huniq g' hg']
  have hinv : StateSum.IsSingularManifoldInvariant k (VecG k (1 : mulCocycles₃ G kˣ))
      U.complex.toPreAbstractSimplicialComplex oU.positiveOrderings
      (StateSum.invariant k (Set.range φ) U.complex.toPreAbstractSimplicialComplex
        oU.positiveOrderings) :=
    ⟨inferInstance, VecG.isFiniteSemisimpleSpherical, by
      rw [VecG.additiveCategoryDim_eq_card]
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne', hK, oU.isOrientation_positiveOrderings hK,
      Set.range φ, hJ, rfl⟩
  exact ⟨U, oU, hcyc, hvalue U oU _ hinv ▸ hinv⟩

end FusionFieldTheory
