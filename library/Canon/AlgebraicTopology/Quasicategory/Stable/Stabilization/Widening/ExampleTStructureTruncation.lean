import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.RingTheory.Noetherian.Basic

universe w v u

namespace TStructureTruncationWidening

open CategoryTheory Limits

section

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The cochain complex `X[0]` lies in `N_dg(Ch(A))_{≥0}` and in `N_dg(Ch(A))_{≤0}`. -/
theorem cochain_single_mem (X : A) :
    CochainComplex.homologicalGE 0 ((CochainComplex.singleFunctor A 0).obj X) ∧
      CochainComplex.homologicalLE 0 ((CochainComplex.singleFunctor A 0).obj X) := by
  refine ⟨?_, ?_⟩
  · show ((CochainComplex.singleFunctor A 0).obj X).IsLE (-0)
    rw [neg_zero]
    infer_instance
  · show ((CochainComplex.singleFunctor A 0).obj X).IsGE (-0)
    rw [neg_zero]
    infer_instance

variable [HasDerivedCategory.{w} A]

/-- The object `X[0]` of `D(A)` lies in `D(A)_{≥0}` and in `D(A)_{≤0}`. -/
theorem derived_single_mem (X : A) :
    DerivedCategory.homologicalGE 0 ((DerivedCategory.singleFunctor A 0).obj X) ∧
      DerivedCategory.homologicalLE 0 ((DerivedCategory.singleFunctor A 0).obj X) := by
  refine ⟨?_, ?_⟩
  · show DerivedCategory.TStructure.t.le (-0) ((DerivedCategory.singleFunctor A 0).obj X)
    rw [neg_zero]
    exact DerivedCategory.TStructure.t.le_of_isLE _ 0
  · show DerivedCategory.TStructure.t.ge (-0) ((DerivedCategory.singleFunctor A 0).obj X)
    rw [neg_zero]
    exact DerivedCategory.TStructure.t.ge_of_isGE _ 0

end

/-- The space `ℚ`, as an object of `FGModuleCat ℚ`. -/
abbrev line : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ

/-- In `FGModuleCat ℚ` there is no coproduct of countably many copies of `ℚ`: the vectors `1` of
the copies would be linearly independent in a finite-dimensional space. -/
theorem not_hasCoproduct_line :
    ¬ HasCoproduct (fun _ : ULift.{w} ℕ => line) := by
  intro hc
  let F : ULift.{w} ℕ → FGModuleCat.{0} ℚ := fun _ => line
  let φ : ULift.{w} ℕ → ((∐ F) ⟶ line) := fun i =>
    Sigma.desc fun j => if j = i then 𝟙 line else 0
  let v : ULift.{w} ℕ → (∐ F : FGModuleCat.{0} ℚ) := fun j => (Sigma.ι F j).hom.hom (1 : ℚ)
  have hφ : ∀ i j, (φ i).hom.hom (v j) = if j = i then 1 else 0 := by
    intro i j
    have e : Sigma.ι F j ≫ φ i = if j = i then 𝟙 line else 0 := Sigma.ι_desc _ _
    have e' := congrArg (fun g : line ⟶ line => g.hom.hom (1 : ℚ)) e
    simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at e'
    refine e'.trans ?_
    split_ifs <;> rfl
  have hli : LinearIndependent ℚ v := by
    refine linearIndependent_iff'.2 fun s g hg i hi => ?_
    have e := congrArg (φ i).hom.hom hg
    simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', map_zero] at e
    simpa [hi] using e
  have : Finite (ULift.{w} ℕ) := hli.finite_of_isNoetherian
  exact not_finite (ULift.{w} ℕ)

/-- `FGModuleCat ℚ` is not Grothendieck abelian, in any universe `w`: a Grothendieck abelian
category has all coproducts indexed by `Type w`. -/
theorem not_isGrothendieckAbelian_fgModuleCat :
    ¬ IsGrothendieckAbelian.{w} (FGModuleCat.{0} ℚ) := fun _ =>
  not_hasCoproduct_line.{w} inferInstance

section

attribute [local instance] HasDerivedCategory.standard

/-- The witness of the width: `FGModuleCat ℚ` is abelian with a derived category and is not
Grothendieck abelian (Lurie's standing assumption fails for it), and yet the truncation
subcategories are evaluated over it: `ℚ[0]` lies in `D(A)_{≥0}` and in `D(A)_{≤0}`.
See more: Lurie, Higher Algebra, Definition 1.3.5.16.
Catalogue: qt-def-t-structure-truncation-subcategories-d-a-n-d-a-n. -/
theorem widening_tStructureTruncation :
    ¬ IsGrothendieckAbelian.{w} (FGModuleCat.{0} ℚ) ∧
      DerivedCategory.homologicalGE 0 ((DerivedCategory.singleFunctor _ 0).obj line) ∧
      DerivedCategory.homologicalLE 0 ((DerivedCategory.singleFunctor _ 0).obj line) :=
  ⟨not_isGrothendieckAbelian_fgModuleCat, derived_single_mem line⟩

/-- The same width for the cochain-level subcategories: over `FGModuleCat ℚ`, not Grothendieck
abelian, the complex `ℚ[0]` lies in `N_dg(Ch(A))_{≥0}` and in `N_dg(Ch(A))_{≤0}`. -/
theorem widening_cochainTruncation :
    ¬ IsGrothendieckAbelian.{w} (FGModuleCat.{0} ℚ) ∧
      CochainComplex.homologicalGE 0 ((CochainComplex.singleFunctor _ 0).obj line) ∧
      CochainComplex.homologicalLE 0 ((CochainComplex.singleFunctor _ 0).obj line) :=
  ⟨not_isGrothendieckAbelian_fgModuleCat, cochain_single_mem line⟩

/-- The printed case: `ModuleCat ℚ` is Grothendieck abelian, and `ℚ[0]` lies in `D(A)_{≥0}`
and in `D(A)_{≤0}`. -/
theorem printed_tStructureTruncation :
    IsGrothendieckAbelian.{0} (ModuleCat.{0} ℚ) ∧
      DerivedCategory.homologicalGE 0
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) ∧
      DerivedCategory.homologicalLE 0
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) :=
  ⟨inferInstance, derived_single_mem _⟩

end

end TStructureTruncationWidening
