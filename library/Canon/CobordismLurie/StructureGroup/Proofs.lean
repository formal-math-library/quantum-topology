import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismLurie.StructureGroup.Proofs.Composite
import Canon.CobordismLurie.StructureGroup.Statements

/-!
# The cobordism hypothesis for a structure group, with its map: proof

Restriction along the frames is an equivalence by the theorem for manifolds over a space with a
bundle; the reduction and the equivariant map from the universal space do the rest.

## Main results

* `CobordismLurie.structureGroup_cobordism_hypothesis_proved`: the theorem.
-/

open CategoryTheory Simplicial HigherCat HigherBord
open CobordismGeneral CobordismGeneral.StructureGroup

namespace CobordismLurie

-- The instances that the statements elaborate to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

/-- **The cobordism hypothesis for a structure group, with its map.**

Route: Lurie's 2.4.26 is his 2.4.18 at the bundle of the group.  The latter is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved` with the framed theorem
`HigherBord.cobordism_hypothesis_framed_proved`; the passage from equivariant maps out of the
frames to homotopy fixed points is `CobordismLurie.isWeakEquivalence_restrictAlong_precomp`.
Departure: he names no map from the simplicial model of `EG`; such maps exist by
`CobordismGeneral.StructureGroup.nonempty_homotopyFixedPoints_extSing` and give homotopic
composites by `CobordismLurie.nonempty_homotopy_precomp`. -/
theorem structureGroup_cobordism_hypothesis_proved (n : ℕ) (hn : 1 ≤ n)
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
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) ∧
      (∀ u, IsWeakEquivalence (fixedPointsComparison (C := C) χ E hφ u)) ∧
      ∀ u u', Nonempty (SSet.Homotopy (fixedPointsComparison (C := C) χ E hφ u)
        (fixedPointsComparison (C := C) χ E hφ u')) := by
  let := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  have hs := CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n
    (fun D hD hd => (cobordism_hypothesis_framed_proved n D hD).2 hd) C hC hd E
  have hfac : PBordStrGamma.toHomotopyFixedPoints (A := C) χ E hφ =
      PBordStrGamma.evalFrames n E C ≫ restrictAlong (extSing.map ⟨φ, hφ.2.2.1⟩)
        (isSemilinear_extSing_map χ ⟨φ, hφ.2.2.1⟩ hφ.2.2.2.2)
        (isSemilinear_id_compHom χ _) := rfl
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := id hφ
  refine ⟨hs.1, nonempty_homotopyFixedPoints_extSing hne hP, fun u => ?_, fun u u' => ?_⟩
  · rw [fixedPointsComparison, hfac, Category.assoc]
    exact hs.2.comp
      (isWeakEquivalence_restrictAlong_precomp χ ⟨φ, hcont⟩ heq _ hpr hproj hne hP u)
  · obtain ⟨H⟩ :=
      nonempty_homotopy_precomp hne hP (symmMonoidalFun (PBordFrGamma n n) C).core u u'
    exact ⟨homotopyPrecomp (PBordStrGamma.toHomotopyFixedPoints χ E hφ) H⟩

end CobordismLurie
