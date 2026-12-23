import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Bridge.Proofs.StateSum.NumberedTriangulation
import Canon.Bridge.Proofs.StateSum.SimplicialInvariant
import Canon.Bridge.Proofs.StateSum.Triangulation
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The state sum invariant of a manifold through the other part of the library

The invariant of Barrett and Westbury of an oriented triangulation of a closed oriented 3-manifold
is the state sum of the other part of the library on an oriented triangulation, and such a triangulation
exists. So when the other part of the library gives one value on all oriented triangulations, that value is
the only invariant.

## Main results

* `StateSum.exists_other_stateSum_of_triangulation`
* `StateSum.exists_triangulation_other_stateSum`
* `StateSum.isManifoldInvariant_iff_eq_of_forall_other_stateSum`
-/

universe w v u i

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Canon.PivotalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.IsAdditiveSpherical k C] [Canon.IsFiniteSemisimpleSpherical k C]
  (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
  {ι : Type i} [Fintype ι] [DecidableEq ι] {S : ι → C} (hS : Canon.IsCompleteSimpleFamily k S)
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [BoundarylessManifold (𝓡∂ 3) M]

namespace StateSum

section

variable [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {z : k}

omit [CategoryTheory.IsAdditiveSpherical k C] in
include hp hS in
/-- The invariant of Barrett and Westbury of an oriented triangulation of a manifold is the state
sum of the other part of the library on one of its oriented triangulations. -/
theorem exists_other_stateSum_of_triangulation (h : ∃ (U : TriangulationB M) (oU : U.Orientation 3),
      Manifold.IsFundamentalCycle o oU.singularChain ∧ IsSingularManifoldInvariant k C
        U.complex.toPreAbstractSimplicialComplex oU.positiveOrderings z) :
    ∃ (n : ℕ) (T : Canon.OrientedSingularManifold (Fin n))
      (e : Canon.geometricRealization T.toAbstractSimplicialComplex ≃ₜ
        Manifold.OverEuclidean 3 M),
      T.IsOrientedTriangulation e (Manifold.OverEuclidean.orientation 3 o).toOther ∧
        Canon.StateSum.stateSum k T S hS = z := by
  obtain ⟨U, oU, hcyc, _, hC, hdim, hK, hP, J, hJ, rfl⟩ := h
  let ψ : M ≃ₜ Manifold.OverEuclidean 3 M := Manifold.ModelChange.homeomorph _ M _
  let U' := U.mapHomeomorph ψ
  let oU' : U'.Orientation 3 := oU.mapHomeomorph ψ
  have hK' : U'.complex.toPreAbstractSimplicialComplex.IsSingularManifold := hK
  have hcyc' : Manifold.IsFundamentalCycle (Manifold.OverEuclidean.orientation 3 o)
      oU'.singularChain := by
    have h' := (Manifold.OverEuclidean.isFundamentalCycle_iff o oU.singularChain).2 hcyc
    rw [TriangulationB.Orientation.singularChain_mapHomeomorph, Finsupp.lmapDomain_apply]
    convert h' using 1
    exact (Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id
  refine ⟨_, oU'.toOtherManifold hK', oU'.otherHomeomorph hK',
    oU'.isOrientedTriangulation_toOtherManifold hK' hcyc', ?_⟩
  exact ((oU'.toOtherManifold hK').invariant_eq_other_stateSum (fun _ _ => Iff.rfl) hp
    (oU'.mem_positiveOrderings_iff_other hK') hC hdim J hJ hK' hP hS).symm

end

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]
  (hC : CategoryTheory.IsFiniteSemisimpleSpherical k C)
  (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) (o : Manifold.Orientation (𝓡∂ 3) M)

include hp hS hC hdim in
/-- A closed oriented manifold has an oriented triangulation whose state sum in the other part of the library
is the invariant of Barrett and Westbury of an oriented triangulation. -/
theorem exists_triangulation_other_stateSum :
    ∃ (n : ℕ) (T : Canon.OrientedSingularManifold (Fin n))
      (e : Canon.geometricRealization T.toAbstractSimplicialComplex ≃ₜ
        Manifold.OverEuclidean 3 M),
      T.IsOrientedTriangulation e (Manifold.OverEuclidean.orientation 3 o).toOther ∧
        ∃ (U : TriangulationB M) (oU : U.Orientation 3),
          Manifold.IsFundamentalCycle o oU.singularChain ∧ IsSingularManifoldInvariant k C
            U.complex.toPreAbstractSimplicialComplex oU.positiveOrderings
            (Canon.StateSum.stateSum k T S hS) := by
  classical
  obtain ⟨n, T, e, hT, hrel⟩ := Canon.exists_isOrientedTriangulation_numbered
    (Manifold.OverEuclidean 3 M) (Manifold.OverEuclidean.orientation 3 o).toOther
  have hlt : ∀ v w, T.rel v w → v < w := fun v w h => ((hrel v w).1 h).1
  let ψ : Manifold.OverEuclidean 3 M ≃ₜ M := (Manifold.ModelChange.homeomorph _ M _).symm
  have hcyc := hT.isFundamentalCycle_singularChain hlt
  let oT := T.toTriangulationOrientation e hlt
  have hK : T.preComplex.IsSingularManifold :=
    (AbstractSimplicialComplex.isSingularManifold_iff_other
      T.toAbstractSimplicialComplex).2 T.isSingularManifold
  have hP : T.preComplex.IsOrientation oT.positiveOrderings :=
    oT.isOrientation_positiveOrderings hK
  refine ⟨n, T, e, hT, (T.toTriangulation e).mapHomeomorph ψ, oT.mapHomeomorph ψ, ?_,
    inferInstance, hC, hdim, hK, hP, ?_⟩
  · refine (Manifold.OverEuclidean.isFundamentalCycle_iff o _).1 ?_
    rw [TriangulationB.Orientation.singularChain_mapHomeomorph, Finsupp.lmapDomain_apply]
    convert hcyc using 1
    exact (Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id
  · have hsp := CategoryTheory.IsSplittingFamily.of_otherComplete hS
    let φ : ι → {X : C // IsSimpleObject k X} := fun i => ⟨S i, hsp.isSimpleObject i⟩
    have hJ : ∀ X : C, IsSimpleObject k X →
        ∃! a : {X : C // IsSimpleObject k X}, a ∈ Set.range φ ∧ Nonempty (X ≅ (a : C)) := by
      intro X hX
      obtain ⟨i, hi, huniq⟩ := hsp.existsUnique_iso hX
      refine ⟨φ i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
      rintro a ⟨⟨j, rfl⟩, hj⟩
      rw [huniq j hj]
    exact ⟨Set.range φ, hJ, (T.invariant_eq_other_stateSum hrel hp
      (T.mem_positiveOrderings_iff e hlt) hC hdim (Set.range φ) hJ hK hP hS).symm⟩

include hp hS hC hdim in
/-- If the state sum of the other part of the library has one value on all oriented triangulations of a closed
oriented manifold, that value is its only state sum invariant. -/
theorem isManifoldInvariant_iff_eq_of_forall_other_stateSum {x : k}
    (hx : ∀ (n : ℕ) (T : Canon.OrientedSingularManifold (Fin n))
      (e : Canon.geometricRealization T.toAbstractSimplicialComplex ≃ₜ
        Manifold.OverEuclidean 3 M),
      T.IsOrientedTriangulation e (Manifold.OverEuclidean.orientation 3 o).toOther →
        Canon.StateSum.stateSum k T S hS = x) (z : k) :
    IsManifoldInvariant k C M o z ↔ z = x := by
  obtain ⟨n, T, e, hT, hex⟩ := exists_triangulation_other_stateSum hp hS hC hdim o
  rw [hx n T e hT] at hex
  have hmem : ∀ z' : k, (∃ (U : TriangulationB M) (oU : U.Orientation 3),
      Manifold.IsFundamentalCycle o oU.singularChain ∧ IsSingularManifoldInvariant k C
        U.complex.toPreAbstractSimplicialComplex oU.positiveOrderings z') → z' = x := fun z' h => by
    obtain ⟨n', T', e', hT', rfl⟩ := exists_other_stateSum_of_triangulation hp hS h
    exact hx n' T' e' hT'
  refine ⟨fun h => hmem z ((h z).2 rfl), ?_⟩
  rintro rfl z'
  exact ⟨hmem z', fun h => h ▸ hex⟩

end StateSum
