import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingPair
import Canon.Bordism.Higher.StructureGroup.Proofs.FramedImplies
import Canon.Bordism.Higher.StructureGroup.Statements

/-!
# The cobordism hypothesis for bordisms with a structure group: proof

The theorem for framed bordisms gives, with a classifying pair, the theorem for structure groups.
That for `(X, ζ)`-manifolds is in `Canon.Bordism.Higher.StructureGroup.Proofs.XManifolds`.

## Main results

* `HigherBord.exists_isWeakEquivalence_symmMonoidalFun_homotopyFixedPoints_proved`: the theorem
  for structure groups.
-/

open CategoryTheory Simplicial HigherCat CobordismGeneral.StructureGroup

namespace HigherBord

-- The instances that the statements elaborate to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

/-- **The cobordism hypothesis for bordisms with a structure group.**

Route: Lurie's Theorem 2.4.26 is his 2.4.18 at a classifying pair of `χ` (Notation 2.4.21), where he
calls evident that equivariant maps out of the frames are the homotopy fixed points of `G`.  A
classifying space of `G` with the bundle determined by `χ` is
`CobordismGeneral.StructureGroup.exists_isClassifyingReduction`: a CW complex over the base of
Milnor's bundle with the associated bundle.  Theorem 2.4.18 and the evident equivalence are joined
in `CobordismGeneral.StructureGroup.isWeakEquivalence_toHomotopyFixedPoints_comp_of_framed`, from
the framed Theorem 2.4.6, `HigherBord.cobordism_hypothesis_framed_proved`.  Departures: any
classifying pair is allowed, and homotopy fixed points are taken of the singular simplicial
group. -/
theorem exists_isWeakEquivalence_symmMonoidalFun_homotopyFixedPoints_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      (∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P)
          (_ : ContinuousSMul G P) (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
          (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
          (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
          Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) ∧
      ∀ {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
        (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
        (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
        (h : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ),
        letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
        IsEssentiallyConstant
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
            (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) ∧
          ∀ u, IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := C) χ E h ≫
            CobordismLurie.pullbackToUniversalSpace u _) := by
  refine ⟨((cobordism_hypothesis_framed_proved n C hC).2 hd).2, ?_, fun E => by
    intro _ _ _ _ _ _ pr φ h
    exact isWeakEquivalence_toHomotopyFixedPoints_comp_of_framed
      (fun D hD hd => (cobordism_hypothesis_framed_proved n D hD).2 hd) C hC hd χ E pr φ h⟩
  obtain ⟨X, P, _, _, _, _, _, E, _, _, _, _, _, _, pr, φ, h⟩ := exists_isClassifyingReduction χ
  exact ⟨X, P, _, ‹_›, ‹_›, _, _, h.1.continuousSMul, E, _, _, _, _, ‹_›, ‹_›, pr, φ, h⟩

end HigherBord
