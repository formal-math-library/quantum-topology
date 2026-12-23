import Canon.Bordism.Higher.FixedPointTheory
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismLurie.FixedPointsPullback
import Canon.CobordismLurie.StructureGroup.Proofs.Composite

/-!
# The framed cobordism hypothesis gives the form with a structure group

Assume the framed cobordism hypothesis in dimension `n` for targets with duals.  Then the field
theories on bordisms with the structure of a classifying pair of `χ : G → O(n)` are the homotopy
fixed points of `G` on the framed field theories, by their values at the points with a frame.

## Main results

* `CobordismGeneral.StructureGroup.isWeakEquivalence_toHomotopyFixedPoints_comp_of_framed`
-/

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismGeneral.StructureGroup

-- The instance that the statements elaborate to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- With the framed cobordism hypothesis, the field theories on bordisms with the structure of a
classifying pair of `χ : G → O(n)` form an `∞`-groupoid, and the values at the points with a frame
are an equivalence from it to the homotopy fixed points of `G` on the space of framed theories. -/
theorem isWeakEquivalence_toHomotopyFixedPoints_comp_of_framed {n : ℕ}
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (h : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) ∧
      ∀ u, IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := C) χ E h ≫
        CobordismLurie.pullbackToUniversalSpace u _) := by
  have hs := CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n hframed C hC hd E
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := id h
  exact ⟨hs.1, nonempty_homotopyFixedPoints_extSing hne hP, fun u => hs.2.comp
    (CobordismLurie.isWeakEquivalence_restrictAlong_precomp χ ⟨φ, hcont⟩ heq _ hpr hproj hne hP u)⟩

end CobordismGeneral.StructureGroup
