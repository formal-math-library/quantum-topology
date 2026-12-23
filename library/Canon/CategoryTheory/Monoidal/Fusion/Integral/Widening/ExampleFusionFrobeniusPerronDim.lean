import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

universe w v u

namespace CategoryTheory.FusionIntegralRecoversSource

open MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

theorem finite_simpleClass [IsFusionCategory k C] : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS⟩ := IsMultifusionCategory.exists_simple_representatives (k := k) (C := C)
  choose f hf using fun x : SimpleClass C => hS x.1.out x.2
  refine Finite.of_injective f fun x y hxy => Subtype.ext ?_
  obtain ⟨ex⟩ := hf x
  obtain ⟨ey⟩ := hf y
  rw [hxy] at ex
  rw [← _root_.Quotient.out_eq x.1, ← _root_.Quotient.out_eq y.1]
  exact _root_.Quotient.sound (s := isIsomorphicSetoid C) ⟨ex ≪≫ ey.symm⟩

theorem frobeniusPerronDimCat_eq_sum [IsFusionCategory k C] [Fintype (SimpleClass C)] :
    frobeniusPerronDimCat k C = ∑ X : SimpleClass C, frobeniusPerronDim k X.1.out ^ 2 :=
  finsum_eq_sum_of_fintype _

variable {k C}

theorem finite_eigenvalues [IsFusionCategory k C] (X : C) :
    {r : ℝ | ∃ v : SimpleClass C → ℝ, v ≠ 0 ∧
      ∀ Z, ∑ᶠ Y, (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ) * v Y = r * v Z}.Finite := by
  have := finite_simpleClass k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  set A : Matrix (SimpleClass C) (SimpleClass C) ℝ :=
    fun Z Y => (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ)
  refine (Module.End.finite_hasEigenvalue (Matrix.mulVecLin A)).subset ?_
  rintro r ⟨v, hv0, hv⟩
  have hmul : Matrix.mulVecLin A v = r • v := by
    rw [Matrix.mulVecLin_apply]
    funext Z
    rw [Pi.smul_apply, smul_eq_mul, ← hv Z, finsum_eq_sum_of_fintype]
    rfl
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hmul, hv0⟩)

theorem frobeniusPerronDim_isGreatest_of_eigenvalue [IsFusionCategory k C] (X : C)
    (h : ∃ r : ℝ, 0 ≤ r ∧ ∃ v : SimpleClass C → ℝ, v ≠ 0 ∧
      ∀ Z, ∑ᶠ Y, (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ) * v Y = r * v Z) :
    IsGreatest {r : ℝ | ∃ v : SimpleClass C → ℝ, v ≠ 0 ∧
      ∀ Z, ∑ᶠ Y, (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ) * v Y = r * v Z}
      (frobeniusPerronDim k X) := by
  have hE := finite_eigenvalues (k := k) X
  have hS := hE.subset (fun r (hr : 0 ≤ r ∧ _) => hr.2)
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ v : SimpleClass C → ℝ, v ≠ 0 ∧
      ∀ Z, ∑ᶠ Y, (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ) * v Y = r * v Z}.Nonempty :=
    h
  have hmem := hne.csSup_mem hS
  refine ⟨hmem.2, fun r hr => ?_⟩
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact hr0.le.trans hmem.1
  · exact le_csSup hS.bddAbove ⟨hr0, hr⟩

theorem frobeniusPerronDim_pos_of_eigenvalue [IsFusionCategory k C] (X : C)
    (h : ∃ r : ℝ, 0 < r ∧ ∃ v : SimpleClass C → ℝ, v ≠ 0 ∧
      ∀ Z, ∑ᶠ Y, (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ) * v Y = r * v Z) :
    0 < frobeniusPerronDim k X := by
  obtain ⟨r, hr, hv⟩ := h
  exact hr.trans_le
    ((frobeniusPerronDim_isGreatest_of_eigenvalue (k := k) X ⟨r, hr.le, hv⟩).2 hv)

end CategoryTheory.FusionIntegralRecoversSource

end
