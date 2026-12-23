import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingPair
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Existence
import Canon.Bridge.Proofs.CraneYetter.Existence
import Canon.Bridge.Proofs.CraneYetter.TriangulationIndependence
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.CraneYetter.Statements

/-!
# Proved clauses of the conjecture on the oriented theory of a pre-modular category

The conjecture of Brochier, Jordan and Snyder is open. These are the clauses of its statement
that do not mention field theories: the sub-4-category `BrFus`, the classifying pair of `SO(4)`,
the ind-completion of a pre-modular category, and the existence and uniqueness of the state sum
of a closed oriented smooth 4-manifold, the number the conjectured theory has to assign to it.
The field theory itself is not constructed here.

## Main results

* `ConjectureProofs.CraneYetter.exists_isBrFus`
* `ConjectureProofs.CraneYetter.exists_isClassifyingReduction_rotationGroup`
* `ConjectureProofs.CraneYetter.exists_indCompletion_of_isPremodular`
* `ConjectureProofs.CraneYetter.exists_stateSum_forall_iff`
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace ConjectureProofs.CraneYetter

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
/-- The first clause: the sub-4-category `BrFus` exists. -/
theorem exists_isBrFus : ∃ S : PrTensor.SubBrTens k, S.IsBrFus :=
  BraidedDualizability.Closure.exists_isBrFus k

/-- The second clause: the inclusion of `SO(4)` in `O(4)` has a classifying pair. -/
theorem exists_isClassifyingReduction_rotationGroup :
    ∃ (Y P : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (_ : Topology.CWComplex (Set.univ : Set Y)) (_ : TopologicalSpace P)
        (_ : MulAction (Matrix.rotationGroup 4) P)
        (_ : ContinuousSMul (Matrix.rotationGroup 4) P)
        (E : Y → Type) (_ : ∀ y, NormedAddCommGroup (E y))
        (_ : ∀ y, InnerProductSpace ℝ (E y))
        (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E))
        (_ : FiberBundle (EuclideanSpace ℝ (Fin 4)) E)
        (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E)
        (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E)
        (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace),
        Bundle.IsClassifyingReduction
          (Matrix.rotationGroup.inclusion 4 :
            Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ := by
  obtain ⟨Y, P, _, _, _, _, _, E, _, _, _, _, _, _, pr, φ, hφ⟩ :=
    CobordismGeneral.StructureGroup.exists_isClassifyingReduction
      (Matrix.rotationGroup.inclusion 4)
  exact ⟨Y, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hφ.1.continuousSMul, E, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    pr, φ, hφ⟩

omit [CharZero k] in
/-- The third clause: a pre-modular category has an ind-completion in the presentable setting. -/
theorem exists_indCompletion_of_isPremodular (C : Type 1) [Category.{0} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : TensorCat.IsPremodular k θ) :
    ∃ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
      (_ : I.Linear k), PrTensor.IsIndCompletion I :=
  have : TensorCat.IsFusion k C := hθ.1
  BraidedDualizability.Invertible.exists_indCompletion k C

/-- A closed oriented smooth 4-manifold, charted on the half space as in the conjecture, has a
triangulation of class `C¹`, and all state sums of such triangulations are one number. -/
theorem exists_stateSum_forall_iff {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : TensorCat.IsPremodular k θ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 4) M]
    (o : Manifold.Orientation (𝓡∂ 4) M) :
    (∃ T : TriangulationB M, T.IsOfClass (𝓡∂ 4) 1) ∧
      ∃ z : k, ∀ T : TriangulationB M, T.IsOfClass (𝓡∂ 4) 1 →
        ∀ z' : k, CraneYetter.IsStateSum k θ M o T z' ↔ z' = z := by
  classical
  refine ⟨TriangulationB.exists_isOfClass_one, ?_⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : TensorCat.IsFusion k C := hθ.1
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨R, rfl⟩ := _root_.CraneYetter.Bridge.exists_rigidCategory
    (TensorCat.IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := TensorCat.toOtherRibbonCategory θ hθ.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : Nonempty (Canon.SimpleClass C) := ⟨Canon.unitClass k C⟩
  obtain ⟨T₀, hT₀⟩ := (TriangulationB.exists_isOfClass_one :
    ∃ T : TriangulationB M, T.IsOfClass (𝓡∂ 4) 1)
  have hM₀ := hT₀.isCombinatorialFourManifold hdim
  obtain ⟨o₀, ho₀⟩ := hT₀.exists_orientation_isFundamental o hdim
  refine ⟨Canon.craneYetterInvariant k C
    (_root_.CraneYetter.Bridge.combinatorialFourManifold T₀ hM₀ o₀), fun T hT z' => ?_⟩
  have hM := hT.isCombinatorialFourManifold hdim
  have key : ∀ oT : T.Orientation 4, oT.IsFundamental o →
      Canon.craneYetterInvariant k C
          (_root_.CraneYetter.Bridge.combinatorialFourManifold T hM oT) =
        Canon.craneYetterInvariant k C
          (_root_.CraneYetter.Bridge.combinatorialFourManifold T₀ hM₀ o₀) := fun oT hoT =>
    _root_.CraneYetter.Bridge.craneYetterSum_eq_of_isFundamental
      (Canon.isCompleteSimpleFamily_rep k) (NeZero.ne (Canon.sphericalDim k C)) hT hT₀ hM hM₀
      hoT ho₀ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨oT, hoT, rfl⟩ := _root_.CraneYetter.Bridge.exists_eq_craneYetterInvariant hθ.2 hM h
    exact key oT (oT.isFundamentalCycle_singularChain_iff.1 hoT)
  · obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hdim
    rw [h, ← key oT hoT]
    exact _root_.CraneYetter.Bridge.isStateSum_craneYetterInvariant hM hθ oT
      (oT.isFundamentalCycle_singularChain_iff.2 hoT)

end ConjectureProofs.CraneYetter
