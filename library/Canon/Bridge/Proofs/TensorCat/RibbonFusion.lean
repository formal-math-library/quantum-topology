import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.TensorCat.PositiveSpherical

/-!
# Modular categories in the two parts of the library

A modular category in the sense of `TensorCat.IsModular` is, with the ribbon category of its
twist, one in the sense of `Canon.IsModularCategory`, and conversely.  The twist of a ribbon
category gives that ribbon category back, and a positive spherical structure over `ℂ` has positive
dimensions.

## Main results

* `TensorCat.IsModular.toOtherModular`, `TensorCat.isModular_of_otherModular`.
* `TensorCat.toOtherRibbonCategory_otherTwist`.
* `TensorCat.IsPositiveSpherical.hasPositiveDimensions`.
-/

universe w v u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

section Back

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon category of the twist of a ribbon category is that ribbon category. -/
theorem toOtherRibbonCategory_otherTwist [R : Canon.RibbonCategory C] :
    toOtherRibbonCategory (otherTwist C) (isRibbon_otherTwist C) = R := by
  cases R with
  | mk t a b c =>
    unfold toOtherRibbonCategory otherTwist
    congr 1

end Back

/-- A square matrix over a field is non-degenerate exactly when it is invertible. -/
theorem nondegenerate_iff_isUnit (k : Type w) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k) : M.Nondegenerate ↔ IsUnit M := by
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The S-matrix of the ribbon category of a twist is the S-matrix of the twist. -/
theorem otherSMatrix_eq [Canon.HasScalarEnd_o k (𝟙_ C)] (h : IsRibbon θ) :
    letI := toOtherRibbonCategory θ h
    (Canon.sMatrix k C : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ := by
  let _ := toOtherRibbonCategory θ h
  funext s t
  exact otherHopfLinkScalar_eq k h _ _

/-- A modular category of this library is, with the ribbon category of its twist, a modular
category of the other part of the library. -/
theorem IsModular.toOtherModular (h : IsModular k θ) :
    letI := toOtherRibbonCategory θ h.1.2
    Canon.IsModularCategory k C := by
  let _ := toOtherRibbonCategory θ h.1.2
  obtain ⟨⟨hF, hθ⟩, hfin, hS⟩ := h
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  refine { isUnit_sMatrix := fun {hfin'} => ?_ }
  refine (nondegenerate_iff_isUnit k _).1 ?_
  rw [← otherSMatrix_eq k hθ] at hS
  exact hS

/-- A modular category of the other part of the library is modular, with its twist, in the sense of this
library. -/
theorem isModular_of_otherModular [Canon.RibbonCategory C] [Canon.IsModularCategory k C] :
    IsModular k (otherTwist C) := by
  have hF : IsFusion k C := IsFusion.of_otherFusionCategory k C
  have hfin : Finite (SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  refine ⟨⟨hF, isRibbon_otherTwist C⟩, hfin, ?_⟩
  have : Finite (Canon.SimpleClass C) := hfin
  have h := (nondegenerate_iff_isUnit k _).2
    (Canon.IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  have e := otherSMatrix_eq k (isRibbon_otherTwist C)
  rw [toOtherRibbonCategory_otherTwist] at e
  rw [← e]
  exact h

end Modular

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- For a positive spherical structure over `ℂ` all simple objects have positive dimensions. -/
theorem IsPositiveSpherical.hasPositiveDimensions
    (h : IsPositiveSpherical maxCyclotomicReal.toReal C) :
    letI := PivotalCategoryB.toOther C
    Canon.HasPositiveDimensions C := by
  obtain ⟨hF, hS, hpos⟩ := h
  intro X hX
  obtain ⟨z, hz, hp⟩ := hpos (SimpleClass.mk X)
  refine ⟨(z : ℂ).re, hp, ?_⟩
  have hzr : (((z : ℂ).re : ℝ) : ℂ) = (z : ℂ) :=
    Complex.ext (by simp) (by simp [RealCyclotomic.im_eq_zero z.2])
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [hzr, hz, PivotalCategoryB.scalarDim_eq_of_iso ℂ e, PivotalCategoryB.scalarDim]
  rw [endScalar_smul_id_eq hF.unit_end (PivotalCategoryB.dim X), PivotalCategoryB.dim,
    IsSpherical.leftTrace_eq_rightTrace]
  show Canon.leftQuantumTrace (pivotalIso X).hom = _
  rw [Canon.leftQuantumTrace, PivotalCategoryB.rightTrace, Category.id_comp]

end Positive

end TensorCat
