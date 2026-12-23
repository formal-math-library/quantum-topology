/-
Uniqueness of the field theory of a homotopy fixed point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint

/-!
# Uniqueness of the field theory of a homotopy fixed point

In a symmetric monoidal complete target, two field theories on bordisms with a structure group
that are theories of one homotopy fixed point lie in one component. So a theory on coloured
surfaces is determined by its fixed point.

## Main results

* `FusionFieldTheory.π₀_mk_eq_of_isTheoryOfFixedPoint`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
  CobordismGeneral.StructureGroup

noncomputable section

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  {Q : Type} [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **Uniqueness of the theory of a fixed point.** Two field theories of the same homotopy fixed
point lie in one component. -/
theorem π₀_mk_eq_of_isTheoryOfFixedPoint (hA : IsSymmetricMonoidalComplete A)
    (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌)
    {Z Z' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h)
    (hZ' : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z' h) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core)
      Z = SSet.π₀.mk Z' := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u, e⟩ := hZ
  obtain ⟨u', e'⟩ := hZ'
  have hw := (isWeakEquivalence_toHomotopyFixedPoints (A := A) E χ hA hφ).comp
    (homotopyFixedPoints.isWeakEquivalence_precomp
      (Y := (symmMonoidalFun (PBordFrGamma n n) A).core)
      (CobordismLow.smulApp_extSing_injective hφ.1)
      (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u)
  obtain ⟨a⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u u'
  refine hw.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans ((e.trans e'.symm).trans ?_))
  exact (homotopyFixedPoints.π₀_mk_precomp_app_eq (SSet.π₀.sound a) _).symm.trans
    (SSet.mapπ₀_mk _ _).symm

end FusionFieldTheory
