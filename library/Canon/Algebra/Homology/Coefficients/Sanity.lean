import Canon.Algebra.Homology.Coefficients
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Defs

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace ChainComplex

/-- The `ℤ`-graded chain complex of abelian groups with `ℤ` in every degree, the
differential `C_1 → C_0` multiplication by `2`, and every other differential zero. -/
noncomputable def coefficientsTwoMul : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) else 0
  shape i j h := by
    simp only [ComplexShape.down_Rel] at h
    rw [if_neg (by omega)]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    by_cases h : i = 1 ∧ j = 0
    · rw [if_neg (show ¬(j = 1 ∧ k = 0) by omega), Limits.comp_zero]
    · rw [if_neg h, Limits.zero_comp]

/-- The differential `C_2 → C_1` of the test complex is zero. -/
theorem coefficientsTwoMul_d_two_one : coefficientsTwoMul.d 2 1 = 0 := by
  simp [coefficientsTwoMul]
  rfl

/-- With coefficients in `ℤ/2` the differential `∂ ⊗ id : C_1 ⊗ ℤ/2 → C_0 ⊗ ℤ/2` vanishes
(multiplication by `2` dies mod `2`), so every `1`-chain of `C ⊗ ℤ/2` is a cycle. -/
theorem withCoefficients_zmod_two_d_one (j : ℤ) :
    (coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).d 1 j = 0 := by
  by_cases hj : j = 0
  · subst hj
    change coefficientsTwoMul.d 1 0 ▷ ModuleCat.of ℤ (ZMod 2) = 0
    refine ModuleCat.MonoidalCategory.tensor_ext ?_
    change ∀ (m : ℤ) (n : ZMod 2), ((2 : ℤ) • m) ⊗ₜ[ℤ] n = (0 : ℤ ⊗[ℤ] ZMod 2)
    intro m n
    have hn : (2 : ℤ) • n = 0 := by revert n; decide
    exact (TensorProduct.smul_tmul (2 : ℤ) m n).trans
      ((congrArg (TensorProduct.tmul ℤ m) hn).trans (TensorProduct.tmul_zero (ZMod 2) m))
  · exact HomologicalComplex.shape _ 1 j (by simp only [ComplexShape.down_Rel]; omega)

/-- `Z_1(C ⊗ ℤ/2) = C_1 ⊗ ℤ/2`: every `1`-chain with `ℤ/2` coefficients is a cycle, whereas
`Z_1(C) = 0`. -/
theorem withCoefficients_zmod_two_cycleSubmodule_one :
    (coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).cycleSubmodule 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [HomologicalComplex.cycleSubmodule, LinearMap.mem_ker, withCoefficients_zmod_two_d_one]
  rfl

/-- With coefficients in `ℤ` the complex `C ⊗ ℤ` is `C` again: under `ℤ ⊗ ℤ ≅ ℤ` the
differential `∂ ⊗ id` sends `1 ⊗ 1 ∈ C_1 ⊗ ℤ` to `2`. -/
theorem withCoefficients_int_d_one_zero :
    TensorProduct.lid ℤ ℤ (((coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ ℤ)).d 1 0).hom
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = 2 := by
  change TensorProduct.lid ℤ ℤ (((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) = 2
  rw [TensorProduct.lid_tmul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- `H_1(C; ℤ/2) ≠ 0`: the class of `1 ⊗ 1` survives (the `Tor(H_0(C), ℤ/2)` term), although
`H_1(C) = 0` and hence `H_1(C) ⊗ ℤ/2 = 0`. -/
theorem not_isZero_homologyWithCoefficients_zmod_two_one :
    ¬ IsZero (coefficientsTwoMul.homologyWithCoefficients (ModuleCat.of ℤ (ZMod 2)) 1) := by
  intro h
  rw [HomologicalComplex.homologyWithCoefficients,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  have h21 : (coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).d 2 1 = 0 := by
    change coefficientsTwoMul.d 2 1 ▷ ModuleCat.of ℤ (ZMod 2) = 0
    rw [coefficientsTwoMul_d_two_one, MonoidalPreadditive.zero_whiskerRight]
  have hz1 : ∀ z : (coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).X 1,
      ((coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).d 1 0).hom z = 0 :=
    fun z => by rw [withCoefficients_zmod_two_d_one]; rfl
  have hz2 : ∀ w : (coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).X 2,
      ((coefficientsTwoMul.withCoefficients (ModuleCat.of ℤ (ZMod 2))).d 2 1).hom w = 0 :=
    fun w => by rw [h21]; rfl
  obtain ⟨y, hy⟩ := h ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) (hz1 _)
  have h0 : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) : ℤ ⊗[ℤ] ZMod 2) = 0 := hy.symm.trans (hz2 y)
  have h1 := congrArg (TensorProduct.lid ℤ (ZMod 2)) h0
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at h1
  exact absurd h1 (by decide)

/-- Degenerate case: with coefficients in the zero module, `H_i(C; 0) = 0` for every complex. -/
theorem isZero_homologyWithCoefficients_of_subsingleton {R : Type u} [CommRing R] {ι : Type*}
    {c : ComplexShape ι} (X : HomologicalComplex (ModuleCat.{u} R) c) (M : ModuleCat.{u} R)
    [Subsingleton M] (i : ι) : IsZero (X.homologyWithCoefficients M i) := by
  have h : ∀ z : X.X i ⊗[R] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have : Subsingleton ((X.withCoefficients M).X i) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact (HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)).isZero_homology

/-- Degree `0`: `H^0(C; ℤ) = 0`. `δ : Hom(C_0, ℤ) → Hom(C_1, ℤ)`, `f ↦ f ∘ 2`, is
injective. -/
theorem isZero_cohomologyWithCoefficients_int_zero :
    IsZero (coefficientsTwoMul.cohomologyWithCoefficients (ModuleCat.of ℤ ℤ) 0) := by
  rw [ChainComplex.cohomologyWithCoefficients, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rintro (g : ℤ →ₗ[ℤ] ℤ) hg
  have h2 := congrArg (fun φ : ℤ →ₗ[ℤ] ℤ => φ 1) hg
  change ((0 : ℤ).negOnePow : ℤ) • g ((2 : ℤ) • (1 : ℤ)) = 0 at h2
  rw [Int.negOnePow_zero, Units.val_one, one_smul, map_smul, smul_eq_mul] at h2
  refine ⟨0, ?_⟩
  rw [map_zero]
  show (0 : ℤ →ₗ[ℤ] ℤ) = g
  exact LinearMap.ext_ring (by change (0 : ℤ) = g 1; omega)

/-- Every differential of `Hom(C, ℤ)` leaving degree `1` is zero. -/
theorem homCochainComplex_coefficientsTwoMul_d_one (j : ℤ) :
    (coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).d 1 j = 0 := by
  by_cases hj : j = 2
  · subst hj
    rw [show (coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).d 1 2 =
      ModuleCat.ofHom (((1 : ℤ).negOnePow : ℤ) •
        LinearMap.lcomp ℤ (ModuleCat.of ℤ ℤ) (coefficientsTwoMul.d 2 1).hom) from rfl,
      coefficientsTwoMul_d_two_one]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
      simp only [ModuleCat.hom_zero, ConcreteCategory.hom_ofHom, LinearMap.smul_apply,
        LinearMap.lcomp_apply, LinearMap.zero_apply, map_zero, smul_zero]
      rfl)
  · exact HomologicalComplex.shape _ 1 j (by simp only [ComplexShape.up_Rel]; omega)

/-- In degree `1`: `H^1(C; ℤ) ≠ 0`. The cocycle `id ∈ Hom(C_1, ℤ)` is not `f ∘ 2` for
any `f`, so the torsion of `H_0(C) = ℤ/2` reappears in `H^1`, one degree up. -/
theorem not_isZero_cohomologyWithCoefficients_int_one :
    ¬ IsZero (coefficientsTwoMul.cohomologyWithCoefficients (ModuleCat.of ℤ ℤ) 1) := by
  intro h
  rw [ChainComplex.cohomologyWithCoefficients, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  have hz : ∀ z : (coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).X 1,
      ((coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).d 1 2).hom z = 0 :=
    fun z => by rw [homCochainComplex_coefficientsTwoMul_d_one]; rfl
  obtain ⟨(f : ℤ →ₗ[ℤ] ℤ), hf⟩ := h (show ℤ →ₗ[ℤ] ℤ from LinearMap.id) (hz _)
  have h1 := congrArg (fun φ : ℤ →ₗ[ℤ] ℤ => φ 1) hf
  change ((0 : ℤ).negOnePow : ℤ) • f ((2 : ℤ) • (1 : ℤ)) = 1 at h1
  rw [Int.negOnePow_zero, Units.val_one, one_smul, map_smul, smul_eq_mul] at h1
  omega

/-- The cochain `id ∈ Hom(C_1, ℤ)`. -/
noncomputable def idCochainOne : coefficientsTwoMul.X 1 →ₗ[ℤ] ModuleCat.of ℤ ℤ := LinearMap.id

/-- The cochain `id ∈ Hom(C_1, ℤ)` is a `1`-cocycle. -/
theorem idCochainOne_mem_cocycleSubmodule_one :
    idCochainOne ∈ coefficientsTwoMul.cocycleSubmodule (ModuleCat.of ℤ ℤ) 1 := by
  have hz : ∀ z : (coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).X 1,
      ((coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).d 1
        ((ComplexShape.up ℤ).next 1)).hom z = 0 :=
    fun z => by rw [homCochainComplex_coefficientsTwoMul_d_one]; rfl
  exact hz idCochainOne

/-- The cochain `id ∈ Hom(C_1, ℤ)` is not a `1`-coboundary: it is not `f ∘ 2` for any
`f ∈ Hom(C_0, ℤ)`. -/
theorem idCochainOne_not_mem_coboundarySubmodule_one :
    idCochainOne ∉ coefficientsTwoMul.coboundarySubmodule (ModuleCat.of ℤ ℤ) 1 := by
  rw [ChainComplex.coboundarySubmodule, HomologicalComplex.boundarySubmodule, CochainComplex.prev,
    sub_self]
  rintro ⟨(f : ℤ →ₗ[ℤ] ℤ), hf⟩
  have h1 := congrArg (fun φ : ℤ →ₗ[ℤ] ℤ => φ 1) hf
  change ((0 : ℤ).negOnePow : ℤ) • f ((2 : ℤ) • (1 : ℤ)) = 1 at h1
  rw [Int.negOnePow_zero, Units.val_one, one_smul, map_smul, smul_eq_mul] at h1
  omega

/-- There are no nonzero `0`-cocycles: `f ∘ 2 = 0` forces `f = 0` on `C_0 = ℤ`. -/
theorem cocycleSubmodule_zero_eq_bot :
    coefficientsTwoMul.cocycleSubmodule (ModuleCat.of ℤ ℤ) 0 = ⊥ := by
  rw [ChainComplex.cocycleSubmodule, HomologicalComplex.cycleSubmodule, CochainComplex.next,
    zero_add]
  refine eq_bot_iff.mpr ?_
  rintro (g : ℤ →ₗ[ℤ] ℤ) hg
  have h2 := congrArg (fun φ : ℤ →ₗ[ℤ] ℤ => φ 1)
    (show ((coefficientsTwoMul.homCochainComplex (ModuleCat.of ℤ ℤ)).d 0 1).hom g = 0 from hg)
  change ((0 : ℤ).negOnePow : ℤ) • g ((2 : ℤ) • (1 : ℤ)) = 0 at h2
  rw [Int.negOnePow_zero, Units.val_one, one_smul, map_smul, smul_eq_mul] at h2
  show g = 0
  exact LinearMap.ext_ring (by change g 1 = (0 : ℤ); omega)

end ChainComplex
