import Canon.Bridge.Proofs.StateSum.NumberedTriangulation
import Canon.Bridge.Proofs.StateSum.SimplicialInvariant
import Canon.Bridge.Proofs.StateSum.Triangulation
import Canon.StateSum.ManifoldInvariant

/-!
# The state sum invariant of a manifold with Euclidean charts through the other part of the library

For a closed oriented 3-manifold with charts in Euclidean space the state sum invariants are the
state sums of the other part of the library on its oriented triangulations.  So when these have one value on
all oriented triangulations, that value is the only invariant.

## Main results

* `StateSum.isManifoldInvariant_iff_eq_of_forall_other_stateSum_euclidean`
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
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  (hC : CategoryTheory.IsFiniteSemisimpleSpherical k C)
  (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) (o : Manifold.Orientation (𝓡 3) M)

namespace StateSum

include hp hS hC hdim in
/-- If the state sum of the other part of the library has one value on all oriented triangulations of a closed
oriented manifold with Euclidean charts, that value is its only state sum invariant. -/
theorem isManifoldInvariant_iff_eq_of_forall_other_stateSum_euclidean {x : k}
    (hx : ∀ (n : ℕ) (T : Canon.OrientedSingularManifold (Fin n))
      (e : Canon.geometricRealization T.toAbstractSimplicialComplex ≃ₜ M),
      T.IsOrientedTriangulation e o.toOther → Canon.StateSum.stateSum k T S hS = x) (z : k) :
    IsManifoldInvariant k C M o z ↔ z = x := by
  classical
  have hmem : ∀ z' : k, (∃ (U : TriangulationB M) (oU : U.Orientation 3),
      Manifold.IsFundamentalCycle o oU.singularChain ∧ IsSingularManifoldInvariant k C
        U.complex.toPreAbstractSimplicialComplex oU.positiveOrderings z') → z' = x := by
    rintro _ ⟨U, oU, hcyc, _, -, -, hK, hP, J, hJ, rfl⟩
    refine Eq.trans ?_ (hx _ _ (oU.otherHomeomorph hK)
      (oU.isOrientedTriangulation_toOtherManifold hK hcyc))
    exact (oU.toOtherManifold hK).invariant_eq_other_stateSum (fun _ _ => Iff.rfl) hp
      (oU.mem_positiveOrderings_iff_other hK) hC hdim J hJ hK hP hS
  refine ⟨fun h => hmem z ((h z).2 rfl), ?_⟩
  rintro rfl z'
  refine ⟨hmem z', ?_⟩
  rintro rfl
  obtain ⟨n, T, e, hT, hrel⟩ := Canon.exists_isOrientedTriangulation_numbered M o.toOther
  have hlt : ∀ v w, T.rel v w → v < w := fun v w h => ((hrel v w).1 h).1
  let oT := T.toTriangulationOrientation e hlt
  have hK : T.preComplex.IsSingularManifold :=
    (AbstractSimplicialComplex.isSingularManifold_iff_other
      T.toAbstractSimplicialComplex).2 T.isSingularManifold
  have hP : T.preComplex.IsOrientation oT.positiveOrderings :=
    oT.isOrientation_positiveOrderings hK
  refine ⟨T.toTriangulation e, oT, hT.isFundamentalCycle_singularChain hlt,
    inferInstance, hC, hdim, hK, hP, ?_⟩
  have hsp := CategoryTheory.IsSplittingFamily.of_otherComplete hS
  let φ : ι → {X : C // IsSimpleObject k X} := fun i => ⟨S i, hsp.isSimpleObject i⟩
  have hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ Set.range φ ∧ Nonempty (X ≅ (a : C)) := by
    intro X hX
    obtain ⟨i, hi, huniq⟩ := hsp.existsUnique_iso hX
    refine ⟨φ i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
    rintro a ⟨⟨j, rfl⟩, hj⟩
    rw [huniq j hj]
  refine ⟨Set.range φ, hJ, (hx n T e hT).symm.trans
    (T.invariant_eq_other_stateSum hrel hp (T.mem_positiveOrderings_iff e hlt) hC hdim
      (Set.range φ) hJ hK hP hS).symm⟩

end StateSum
