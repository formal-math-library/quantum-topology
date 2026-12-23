import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.DualNumber

open MvPolynomial TensorProduct CategoryTheory CategoryTheory.Limits

namespace SteenrodAlgebra.DavisMahowald.Sanity

/-- `R^0 = 𝔽₂`, spanned by `1` (catches an off-by-one cohomological grading).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem piece_zero : piece 0 = Submodule.span (ZMod 2) {1} := by
  show homogeneousSubmodule (Fin 3) (ZMod 2) 0 = _
  rw [homogeneousSubmodule_zero, Submodule.one_eq_span]

/-- Characterisation: `x₄x₇` has cohomological degree `2` (catches `R^σ` graded by the internal
degree `t`, where `x₄x₇` sits in degree `11`).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem x4_mul_x7_mem_piece_two : (X 0 * X 2 : RStar) ∈ piece 2 :=
  (isHomogeneous_X _ 0).mul (isHomogeneous_X _ 2)

/-- Characterisation: `x₄x₇` has bidegree `(σ, t) = (2, 11)` (catches wrong internal degrees of
the generators, e.g. `|x₆|, |x₇|` swapped).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem x4_mul_x7_mem_bidegreePiece : (X 0 * X 2 : RStar) ∈ bidegreePiece 2 11 :=
  Submodule.mem_inf.2 ⟨(isHomogeneous_X _ 0).mul (isHomogeneous_X _ 2),
    (isWeightedHomogeneous_X (R := ZMod 2) internalDegree 0).mul
      (isWeightedHomogeneous_X (R := ZMod 2) internalDegree 2)⟩

/-- `ξ̄₀ = 1`. -/
theorem xiBar_zero : DualTwo.xiBar 0 = 1 := by rw [DualTwo.xiBar]

/-- `ξ̄₁ = -ξ₁`. -/
theorem xiBar_one : DualTwo.xiBar 1 = -DualTwo.xi 1 := by
  rw [DualTwo.xiBar]
  simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, zero_add,
    Fin.val_eq_zero, tsub_zero, pow_zero, pow_one, xiBar_zero, mul_one, Finset.sum_const,
    Finset.card_singleton, one_smul]

/-- Characterisation: the generators `ξ₁⁴, ξ̄₂², ξ̄₃` of `(A(2)//A(1))_*` square to zero in
`A(2)_*` (catches a generator of `A(1)_*` such as `ξ₁²` in their place).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem aTwoKoszulGenerator_sq (i : Fin 3) : aTwoKoszulGenerator i ^ 2 = 0 := by
  fin_cases i
  · show Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 4) ^ 2 = 0
    rw [← map_pow, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨1, by
      show DualTwo.xiBar 1 ^ 8 = DualTwo.xi 1 ^ 8
      rw [xiBar_one, Even.neg_pow (by decide)]⟩
  · show Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 2 ^ 2) ^ 2 = 0
    rw [← map_pow, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨2, by
      simp only [PNat.val_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul]⟩
  · show Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 3) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨3, by
      simp only [PNat.val_ofNat, Nat.reduceAdd, Nat.reduceSub, pow_one]⟩

/-- `δ(ξ̄₃) = x₇` (catches the generators of `R_*` paired with the wrong exterior
generators).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem aTwoKoszulDifferential_x7 :
    aTwoKoszulDifferential (ExteriorAlgebra.ι RStar (Pi.single 2 1 : Fin 3 → RStar)) =
      algebraMap RStar ATwoKoszulAlgebra (X 2) := by
  rw [aTwoKoszulDifferential, CliffordAlgebra.contractLeft_ι]
  congr 1
  simp only [koszulForm, Fin.sum_univ_three, Fin.isValue, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_proj, Function.eval, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
    smul_eq_mul, mul_zero, add_zero, Pi.single_eq_same, mul_one, zero_add]

/-- Characterisation: `δ² = 0` (catches a differential that is not a contraction).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem aTwoKoszulDifferential_comp_self (x : ATwoKoszulAlgebra) :
    aTwoKoszulDifferential (aTwoKoszulDifferential x) = 0 := by
  simp only [aTwoKoszulDifferential, CliffordAlgebra.contractLeft_contractLeft]

/-- `e₂ ↦ ξ̄₃ ⊗ 1` under `E(ξ₁⁴, ξ̄₂², ξ̄₃) ⊗ R_* → A(2)_* ⊗ R_*`, so with
`aTwoKoszulDifferential_x7`, `δ(ξ̄₃) = x₇` (catches exterior generators attached to the wrong
elements of `A(2)_*`, e.g. `ξ̄₂²` and `ξ̄₃` swapped).
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
theorem aTwoKoszulInclusion_x7 :
    aTwoKoszulInclusion (ExteriorAlgebra.ι RStar (Pi.single 2 1 : Fin 3 → RStar)) =
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 3) ⊗ₜ[ZMod 2] (1 : RStar) := by
  rw [aTwoKoszulInclusion, ExteriorAlgebra.lift_ι_apply]
  show ∑ i, aTwoKoszulGenerator i ⊗ₜ[ZMod 2] (Pi.single 2 1 : Fin 3 → RStar) i = _
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
    Pi.single_eq_same, TensorProduct.tmul_zero, zero_add]
  rfl

/-- `x₄` is primitive, `(π ⊗ 1)ν(x₄) = 1 ⊗ x₄` (catches a non-primitive `x₄`).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem coactOne_x4 : coactOne (X 0) = 1 ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_zero,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]

/-- `(π ⊗ 1)ν(x₆) = 1 ⊗ x₆ + ξ₁² ⊗ x₄` in `A(1)_* ⊗ R_*` (catches `ξ₁` for `ξ₁²`,
a `Sq¹` line where the source has a `Sq²` line).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem coactOne_x6 : coactOne (X 1) =
    1 ⊗ₜ X 1 + Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1 ^ 2) ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    map_add, Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq, add_right_inj]
  rfl

/-- `(π ⊗ 1)ν(x₇) = 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄` in `A(1)_* ⊗ R_*` (catches a dropped
`ξ̄₂ ⊗ x₄` term).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem coactOne_x7 : coactOne (X 2) =
    1 ⊗ₜ X 2 + Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ⊗ₜ X 1 +
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val, map_add,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]
  rfl

section Ext

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)]

/-- Degenerate: `E₁^{σ,s} = 0` for `s < σ` (catches `Ext^{s-σ}` with truncated subtraction,
which is `Ext^0 ≠ 0` there).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem e1_isZero_of_lt (D : ∀ σ, AOneComodule (piece σ) LinearMap.id coactOne.toLinearMap)
    {σ s : ℕ} (h : s < σ) : IsZero (e1 D σ s) := by
  rw [e1, if_neg (by omega)]
  exact ModuleCat.isZero_of_subsingleton _

/-- Characterisation: the row `σ = 0` is `Ext^s_{A(1)_*}(𝔽₂, R^0)` (catches a shifted
`Ext`-degree).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem e1_zero (D : ∀ σ, AOneComodule (piece σ) LinearMap.id coactOne.toLinearMap) (s : ℕ) :
    e1 D 0 s = (LeftComodule.trivial (ZMod 2) (D 0).unit).Ext (D 0).resolution s := by
  rw [e1, if_pos (Nat.zero_le s), Nat.sub_zero]

/-- Characterisation: `E₁^{σ,σ+n} = Ext^n_{A(1)_*}(𝔽₂, R^σ)` (catches `Ext^s` in place of the
shifted `Ext^{s-σ}`).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem e1_add (D : ∀ σ, AOneComodule (piece σ) LinearMap.id coactOne.toLinearMap) (σ n : ℕ) :
    e1 D σ (σ + n) = (LeftComodule.trivial (ZMod 2) (D σ).unit).Ext (D σ).resolution n := by
  rw [e1, if_pos (Nat.le_add_right σ n), Nat.add_sub_cancel_left]

/-- Degenerate: `Ē₁^{σ,s} = 0` for `s < σ` (catches truncated subtraction).
Catalogue: ht-def-the-trigraded-algebra-e1bar-and-the-extension-f2-x7-4-e1-e1b. -/
theorem e1Bar_isZero_of_lt (D : ∀ σ, AOneComodule (barPiece σ)
      (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap)
    {σ s : ℕ} (h : s < σ) : IsZero (e1Bar D σ s) := by
  rw [e1Bar, if_neg (by omega)]
  exact ModuleCat.isZero_of_subsingleton _

/-- Characterisation: the row `σ = 0` of `Ē₁` is `Ext^s_{A(1)_*}(𝔽₂, R̄^0)` (catches a shifted
`Ext`-degree).
Catalogue: ht-def-the-trigraded-algebra-e1bar-and-the-extension-f2-x7-4-e1-e1b. -/
theorem e1Bar_zero (D : ∀ σ, AOneComodule (barPiece σ)
      (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap) (s : ℕ) :
    e1Bar D 0 s = (LeftComodule.trivial (ZMod 2) (D 0).unit).Ext (D 0).resolution s := by
  rw [e1Bar, if_pos (Nat.zero_le s), Nat.sub_zero]

/-- Characterisation: `Ē₁^{σ,σ+n} = Ext^n_{A(1)_*}(𝔽₂, R̄^σ)` (catches `Ext^s` in place of the
shifted `Ext^{s-σ}`).
Catalogue: ht-def-the-trigraded-algebra-e1bar-and-the-extension-f2-x7-4-e1-e1b. -/
theorem e1Bar_add (D : ∀ σ, AOneComodule (barPiece σ)
      (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap) (σ n : ℕ) :
    e1Bar D σ (σ + n) = (LeftComodule.trivial (ZMod 2) (D σ).unit).Ext (D σ).resolution n := by
  rw [e1Bar, if_pos (Nat.le_add_right σ n), Nat.add_sub_cancel_left]

end Ext

/-- `R̄^0 = 𝔽₂{1}` (catches an off-by-one grading of `R̄^σ`).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
theorem barPiece_zero : barPiece 0 = Submodule.span (ZMod 2) {1} := by
  rw [barPiece, piece_zero, Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply,
    map_one]

/-- Characterisation: `x₄ ∈ R̄^1` (catches `R̄^σ` graded by internal degree).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
theorem x4_mem_barPiece_one : Ideal.Quotient.mk barIdeal (X 0 : RStar) ∈ barPiece 1 :=
  Submodule.mem_map.2 ⟨X 0, isHomogeneous_X _ 0, rfl⟩

/-- Characterisation: `x₇⁴ = 0` in `R̄_*` (catches a quotient by a higher power of `x₇`).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
theorem x7_pow_four_eq_zero : Ideal.Quotient.mk barIdeal (X 2 ^ 4 : RStar) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Non-instance: `x₇³ ≠ 0` in `R̄_*` (so `R̄^σ` keeps `k ≤ 3`).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
theorem x7_cube_ne_zero : Ideal.Quotient.mk barIdeal (X 2 ^ 3 : RStar) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, barIdeal, Ideal.mem_span_singleton, X_pow_eq_monomial,
    X_pow_eq_monomial, monomial_dvd_monomial]
  simp only [one_ne_zero, Fin.isValue, Finsupp.single_le_iff, Finsupp.single_eq_same,
    Nat.reduceLeDiff, or_self, dvd_refl, and_true, not_false_eq_true]

/-- `S` on the class of `p` is `truncate p`. -/
theorem sectionMap_mk (p : RStar) : sectionMap (Ideal.Quotient.mk barIdeal p) = truncate p := rfl

/-- Characterisation: `truncate` keeps `x₄ⁱx₆ʲx₇ᵏ` for `k ≤ 3` and kills it otherwise (catches a
wrong cut-off on the `x₇`-exponent).
Catalogue: ht-def-the-section-s-r-bar-r-to-r-r-bar. -/
theorem truncate_monomial (m : Fin 3 →₀ ℕ) (c : ZMod 2) :
    truncate (monomial m c) = if m 2 < 4 then monomial m c else 0 := by
  have h : monomial m c = c • basisMonomials (Fin 3) (ZMod 2) m := by
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, truncate, Module.Basis.constr_basis]
  split_ifs
  · simp only [coe_basisMonomials]
  · simp only [smul_zero]

/-- `S(x₄x₇³) = x₄x₇³` (catches `S` keeping only `k ≤ 2`).
Catalogue: ht-def-the-section-s-r-bar-r-to-r-r-bar. -/
theorem sectionMap_x4_x7_cube :
    sectionMap (Ideal.Quotient.mk barIdeal (X 0 * X 2 ^ 3)) = X 0 * X 2 ^ 3 := by
  rw [sectionMap_mk, ← pow_one (X 0 : RStar), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
    truncate_monomial]
  simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
    Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_add, Nat.lt_add_one, ↓reduceIte, mul_one]

/-- Characterisation: `S` is a section of `R_* → R̄_*` (catches `S` losing monomials).
Catalogue: ht-def-the-section-s-r-bar-r-to-r-r-bar. -/
theorem mk_sectionMap (y : RBar) : Ideal.Quotient.mk barIdeal (sectionMap y) = y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [sectionMap_mk]
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [truncate_monomial]
    split_ifs with h
    · rfl
    · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, barIdeal, Ideal.mem_span_singleton,
        X_pow_eq_monomial]
      exact monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (not_lt.1 h)), one_dvd _⟩
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The coaction on `R̄_*` at `x₇` is `1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄` (catches a coaction on
`R̄_*` not induced by `(π ⊗ 1)ν`, e.g. the trivial one).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
theorem coactBar_x7 : coactBar (Ideal.Quotient.mk barIdeal (X 2)) =
    1 ⊗ₜ Ideal.Quotient.mk barIdeal (X 2) +
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ⊗ₜ
        Ideal.Quotient.mk barIdeal (X 1) +
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ⊗ₜ
        Ideal.Quotient.mk barIdeal (X 0) := by
  have hs : sectionMap (Ideal.Quotient.mk barIdeal (X 2)) = X 2 := by
    rw [sectionMap_mk, X, truncate_monomial, if_pos (by
      simp only [Finsupp.single_eq_same]; omega)]
  rw [coactBar, LinearMap.comp_apply, LinearMap.comp_apply, hs, AlgHom.toLinearMap_apply,
    coactOne_x7]
  simp only [map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- `ξ₁⁴ = 0` in `A(1)_*`. -/
theorem xi_one_pow_four : Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ^ 4 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨1, ?_⟩
  show DualTwo.xiBar 1 ^ 4 = DualTwo.xi 1 ^ 4
  rw [xiBar_one, Even.neg_pow (by decide)]

/-- `ξ̄₂⁴ = 0` in `A(1)_*`. -/
theorem xiBar_two_pow_four :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ^ 4 = 0 := by
  have hg : DualTwo.xiBar 2 ^ 2 ∈ DualTwo.finiteDualIdeal 1 := Ideal.subset_span ⟨2, by
    simp only [PNat.val_ofNat, Nat.reduceAdd, Nat.reduceSub, pow_one]⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, show 4 = 2 * 2 from rfl, pow_mul]
  exact Ideal.pow_mem_of_mem _ hg 2 two_pos

/-- Squaring is additive in a commutative `𝔽₂`-algebra. -/
theorem add_sq_of_algebra {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (a b : B) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h : (2 : B) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) B) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
      map_zero]
  rw [add_sq, h, zero_mul, zero_mul, add_zero]

/-- Squaring is additive in `A(1)_* ⊗ R_*`. -/
theorem add_sq_tensor (a b : DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 :=
  add_sq_of_algebra (B := DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar) a b

/-- `(π ⊗ 1)ν(x₇⁴) = 1 ⊗ x₇⁴`. -/
theorem coactOne_x7_pow_four : coactOne (X 2 ^ 4) = 1 ⊗ₜ (X 2 ^ 4 : RStar) := by
  rw [show coactOne (X 2 ^ 4) = coactOne (X 2) ^ 4 from coactOne.toRingHom.map_pow _ _,
    coactOne_x7, show 4 = 2 * 2 from rfl, pow_mul, add_sq_tensor, add_sq_tensor,
    add_sq_tensor, add_sq_tensor]
  simp only [← pow_mul, Algebra.TensorProduct.tmul_pow, one_pow, Nat.reduceMul, xi_one_pow_four,
    xiBar_two_pow_four, TensorProduct.zero_tmul, add_zero]

/-- `x₇⁴` is primitive modulo `x₇⁴`: `(1 ⊗ q)(π ⊗ 1)ν` kills `(x₇⁴)`. -/
theorem lTensor_mk_coactOne_of_mem {r : RStar} (hr : r ∈ barIdeal) :
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.lTensor (DualTwo.FiniteDual 1)
      (coactOne r) = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  rw [show coactOne (s * X 2 ^ 4) = coactOne s * coactOne (X 2 ^ 4) from
    coactOne.toRingHom.map_mul _ _, coactOne_x7_pow_four]
  induction coactOne s using TensorProduct.induction_on with
  | zero => rw [zero_mul (M₀ := DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar), map_zero]
  | tmul a p =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk, x7_pow_four_eq_zero, mul_zero,
      TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar), map_add, hx, hy,
      add_zero]

/-- `q` restricted to `R^1 → R̄^1`. -/
noncomputable def pieceOneToBar : piece 1 →ₗ[ZMod 2] barPiece 1 :=
  ((Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.domRestrict (piece 1)).codRestrict
    (barPiece 1) fun x => Submodule.mem_map_of_mem x.2

/-- `q : R^1 → R̄^1` is bijective (`(x₇⁴)` has no element of degree `1` but `0`). -/
theorem pieceOneToBar_bijective : Function.Bijective pieceOneToBar := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' : (x : RStar) - y ∈ barIdeal := Ideal.Quotient.eq.1 (congrArg Subtype.val h)
    by_contra hne
    have h0 : (x : RStar) - y ≠ 0 := sub_ne_zero.2 fun e => hne (Subtype.ext e)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h'
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hs
      exact h0 hs.symm
    have hd := totalDegree_mul_of_isDomain hs0 (pow_ne_zero 4 (X_ne_zero (R := ZMod 2) 2))
    have hh : ((x : RStar) - y).IsHomogeneous 1 := Submodule.sub_mem _ x.2 y.2
    rw [hs, hh.totalDegree h0, totalDegree_X_pow] at hd
    omega
  · obtain ⟨_, x, hx, rfl⟩ := y
    exact ⟨⟨x, hx⟩, rfl⟩

/-- `R^1 ≃ R̄^1` along `q`. -/
noncomputable def pieceOneEquivBar : piece 1 ≃ₗ[ZMod 2] barPiece 1 :=
  LinearEquiv.ofBijective pieceOneToBar pieceOneToBar_bijective

section Transport

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)] {N N' : Type} [AddCommGroup N]
  [Module (ZMod 2) N] [AddCommGroup N'] [Module (ZMod 2) N']

/-- `(Δ ⊗ 1)` commutes with `1 ⊗ f`. -/
theorem assoc_comul_lTensor (f : N →ₗ[ZMod 2] N') :
    (TensorProduct.assoc (ZMod 2) (DualTwo.FiniteDual 1) (DualTwo.FiniteDual 1) N').toLinearMap ∘ₗ
        (Coalgebra.comul (R := ZMod 2) (A := DualTwo.FiniteDual 1)).rTensor N' ∘ₗ f.lTensor _ =
      (f.lTensor _).lTensor _ ∘ₗ
        (TensorProduct.assoc (ZMod 2) (DualTwo.FiniteDual 1) (DualTwo.FiniteDual 1)
          N).toLinearMap ∘ₗ
        (Coalgebra.comul (R := ZMod 2) (A := DualTwo.FiniteDual 1)).rTensor N := by
  refine TensorProduct.ext' fun c n => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe]
  induction Coalgebra.comul (R := ZMod 2) c using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | tmul a b => simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- `(ε ⊗ 1)` commutes with `1 ⊗ f`. -/
theorem lid_counit_lTensor (f : N →ₗ[ZMod 2] N') :
    (TensorProduct.lid (ZMod 2) N').toLinearMap ∘ₗ
        (Coalgebra.counit (R := ZMod 2) (A := DualTwo.FiniteDual 1)).rTensor N' ∘ₗ f.lTensor _ =
      f ∘ₗ (TensorProduct.lid (ZMod 2) N).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ZMod 2) (A := DualTwo.FiniteDual 1)).rTensor N := by
  refine TensorProduct.ext' fun c n => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]

/-- A left `A(1)_*`-comodule structure transported along a linear equivalence. -/
noncomputable def comodOfEquiv (Q : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) N)
    (e : N ≃ₗ[ZMod 2] N') :
    LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) N' where
  coact := e.toLinearMap.lTensor _ ∘ₗ Q.coact ∘ₗ e.symm.toLinearMap
  coassoc := by
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun (assoc_comul_lTensor e.toLinearMap) (Q.coact (e.symm x))
    have h2 := LinearMap.congr_fun Q.coassoc (e.symm x)
    have h3 : (e.toLinearMap.lTensor _ ∘ₗ Q.coact ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap =
        e.toLinearMap.lTensor (DualTwo.FiniteDual 1) ∘ₗ Q.coact :=
      LinearMap.ext fun n => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [h1, h2, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, h3]
  counit_coact := by
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun (lid_counit_lTensor e.toLinearMap) (Q.coact (e.symm x))
    have h2 := LinearMap.congr_fun Q.counit_coact (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h1 h2 ⊢
    rw [h1, h2, LinearEquiv.apply_symm_apply]

/-- An injective resolution transported along a linear equivalence. -/
noncomputable def resolutionOfEquiv (Q : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) N)
    (e : N ≃ₗ[ZMod 2] N')
    (I : Q.InjectiveResolution) : (comodOfEquiv Q e).InjectiveResolution :=
  { I with
    ι := I.ι ∘ₗ e.symm.toLinearMap
    ι_mem_hom := by
      have h : (I.comod 0).coact ∘ₗ I.ι = I.ι.lTensor _ ∘ₗ Q.coact := I.ι_mem_hom
      show (I.comod 0).coact ∘ₗ I.ι ∘ₗ e.symm.toLinearMap =
        (I.ι ∘ₗ e.symm.toLinearMap).lTensor _ ∘ₗ e.toLinearMap.lTensor _ ∘ₗ Q.coact ∘ₗ
          e.symm.toLinearMap
      have key (z : DualTwo.FiniteDual 1 ⊗[ZMod 2] N) :
          e.symm.toLinearMap.lTensor _ (e.toLinearMap.lTensor _ z) = z := by
        rw [← LinearMap.lTensor_comp_apply, LinearEquiv.symm_comp, LinearMap.lTensor_id,
          LinearMap.id_apply]
      rw [← LinearMap.comp_assoc, h, LinearMap.lTensor_comp]
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply]
      rw [key]
    ι_injective := I.ι_injective.comp e.symm.injective
    exact_zero := by
      rw [I.exact_zero, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm)] }

/-- The `A(1)_*`-comodule `R̄^1` with coaction induced from `(π ⊗ 1)ν` along `q`, built
from any `A(1)_*`-comodule datum on `R^1`; its `coact_eq` is the primitivity of `x₇⁴`
modulo `x₇⁴` (`lTensor_mk_coactOne_of_mem`). -/
noncomputable def barPieceOneComodule
    (D : AOneComodule (piece 1) LinearMap.id coactOne.toLinearMap) :
    AOneComodule (barPiece 1) (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap
      coactOne.toLinearMap where
  comul_mk := D.comul_mk
  counit_mk := D.counit_mk
  comod := comodOfEquiv D.comod pieceOneEquivBar
  coact_eq x hx := by
    set y := pieceOneEquivBar.symm ⟨_, hx⟩
    have hqy : Ideal.Quotient.mk barIdeal (y : RStar) = Ideal.Quotient.mk barIdeal x :=
      congrArg Subtype.val (pieceOneEquivBar.apply_symm_apply ⟨_, hx⟩)
    have hD : (piece 1).subtype.lTensor _ (D.comod.coact y) = coactOne y := by
      simpa only [LinearMap.lTensor_id, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        Subtype.coe_eta] using D.coact_eq (y : RStar) y.2
    have hsub : (barPiece 1).subtype ∘ₗ pieceOneEquivBar.toLinearMap =
        (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap ∘ₗ (piece 1).subtype := rfl
    have hz := lTensor_mk_coactOne_of_mem (Ideal.Quotient.eq.1 hqy.symm)
    rw [← AlgHom.toLinearMap_apply, map_sub, map_sub, sub_eq_zero, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply] at hz
    show (barPiece 1).subtype.lTensor _ (pieceOneEquivBar.toLinearMap.lTensor _
      (D.comod.coact y)) = _
    rw [← LinearMap.lTensor_comp_apply, hsub, LinearMap.lTensor_comp_apply, hD,
      AlgHom.toLinearMap_apply, hz]
  resolution := resolutionOfEquiv D.comod pieceOneEquivBar D.resolution

end Transport

/-- `1 ∈ R^0`. -/
noncomputable def oneZero : piece 0 := ⟨1, isHomogeneous_one _ _⟩

/-- `x₄, x₆, x₇ ∈ R^1`. -/
noncomputable def xs (i : Fin 3) : piece 1 := ⟨X i, isHomogeneous_X _ i⟩

/-- Characterisation: the projection onto `R^1` fixes `x₄, x₆, x₇` (catches a projection
that is not the identity on `R^σ`).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
theorem pieceProj_X (i : Fin 3) : pieceProj 1 (X i) = xs i :=
  Subtype.ext (homogeneousComponent_eq_self (isHomogeneous_X _ i))

/-- Characterisation: the projection onto `R^0` fixes `1` (catches a projection that is not the
identity on `R^σ`).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
theorem pieceProj_one : pieceProj 0 1 = oneZero :=
  Subtype.ext (homogeneousComponent_eq_self (isHomogeneous_one _ _))

/-- `N^0 = 𝔽₂`, on which `θ` acts by `θ(1)` (the augmentation; catches an action not
through `θ(1)` on the unit).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
theorem dualSMul_zero (θ : Module.Dual (ZMod 2) (DualTwo.FiniteDual 1)) (f : DualPiece 0) :
    dualSMul 0 θ f oneZero = θ 1 * f oneZero := by
  show TensorProduct.lid (ZMod 2) (ZMod 2) (TensorProduct.map θ (f ∘ₗ pieceProj 0)
    (coactOne 1)) = _
  rw [← map_one (algebraMap (ZMod 2) RStar), AlgHom.commutes,
    Algebra.TensorProduct.algebraMap_apply, RingHom.map_one (algebraMap (ZMod 2) _),
    TensorProduct.map_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, LinearMap.comp_apply, pieceProj_one]

/-- On `N^1`, `(θf)(x₇) = θ(1) f(x₇) + θ(ξ₁) f(x₆) + θ(ξ̄₂) f(x₄)`: `Sq¹` joins
`x₇`, `x₆` (catches the trivial action).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
theorem dualSMul_one_x7 (θ : Module.Dual (ZMod 2) (DualTwo.FiniteDual 1)) (f : DualPiece 1) :
    dualSMul 1 θ f (xs 2) = θ 1 * f (xs 2) +
      θ (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1)) * f (xs 1) +
      θ (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2)) * f (xs 0) := by
  show TensorProduct.lid (ZMod 2) (ZMod 2) (TensorProduct.map θ (f ∘ₗ pieceProj 1)
    (coactOne (X 2))) = _
  rw [coactOne_x7]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.comp_apply, pieceProj_X,
    TensorProduct.lid_tmul, smul_eq_mul]

namespace PrepWitness

noncomputable section

theorem two_eq_zero {B : Type*} [Ring B] [Algebra (ZMod 2) B] : (2 : B) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) B) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem neg_eq_self {B : Type*} [Ring B] [Algebra (ZMod 2) B] (a : B) : -a = a :=
  neg_eq_iff_add_eq_zero.2 (by rw [← two_mul, two_eq_zero, zero_mul])

theorem add_sq_two {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (a b : B) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, two_eq_zero, zero_mul, zero_mul, add_zero]

/-- Modulo `ξ₁⁴, ξ₂²` and the lower generators, `ξ̄ₖ` is `-ξₖ`. -/
theorem xiBar_eq_neg_of {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (k : ℕ) (hk : 3 ≤ k)
    (ih : ∀ m, 3 ≤ m → m < k → f (DualTwo.xi m) = 0 ∧ f (DualTwo.xiBar m) = 0) :
    f (DualTwo.xiBar k) = -f (DualTwo.xi k) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [DualTwo.xiBar, map_neg, map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [Sanity.xiBar_zero]
  intro j _
  rw [map_mul, map_pow]
  obtain ⟨j, hj⟩ := j
  simp only [Fin.val_succ]
  by_cases h3 : 3 ≤ j + 1
  · rw [(ih (j + 1) h3 (by omega)).2, mul_zero]
  · have hK : K + 1 - (j + 1) = K - j := by omega
    rw [hK]
    have hj2 : j < 2 := by omega
    interval_cases j
    · by_cases hK2 : K = 2
      · subst hK2; simp [h2]
      · rw [(ih (K - 0) (by omega) (by omega)).1]; simp
    · by_cases hK2 : K = 2
      · subst hK2; simp [h1]
      · by_cases hK3 : K = 3
        · subst hK3
          rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, show 3 - 1 = 2 from rfl, h2]; simp
        · rw [(ih (K - 1) (by omega) (by omega)).1]; simp

theorem map_xiBar_two {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (f : DualTwo →ₐ[ZMod 2] B) :
    f (DualTwo.xiBar 2) = f (DualTwo.xi 2) + f (DualTwo.xi 1) ^ 3 := by
  rw [DualTwo.xiBar]
  simp [Fin.sum_univ_two, Sanity.xiBar_zero, Sanity.xiBar_one, neg_eq_self]
  ring

theorem map_xiBar_eq_zero {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xi n) = 0) (n : ℕ) (hn : 3 ≤ n) :
    f (DualTwo.xiBar n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [xiBar_eq_neg_of f h1 h2 n hn fun m hm hmn => ⟨h3 m hm, ih m hmn hm⟩, h3 n hn, neg_zero]

theorem map_xi_eq_zero {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xiBar n) = 0) (n : ℕ) (hn : 3 ≤ n) :
    f (DualTwo.xi n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := xiBar_eq_neg_of f h1 h2 n hn fun m hm hmn => ⟨ih m hmn hm, h3 m hm⟩
    rw [h3 n hn, eq_comm, neg_eq_zero] at h
    exact h

/-- An algebra map out of `A_*` kills the ideal of `A(1)_*` once it kills `ξ₁⁴`, `ξ₂²` and
`ξₙ` for `n ≥ 3`. -/
theorem map_eq_zero_of_mem {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xi n) = 0) {a : DualTwo}
    (ha : a ∈ DualTwo.finiteDualIdeal 1) : f a = 0 := by
  have hle : DualTwo.finiteDualIdeal 1 ≤ RingHom.ker (f : DualTwo →+* B) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, PNat.mk_coe, map_pow]
    by_cases h3i : 3 ≤ i
    · rw [map_xiBar_eq_zero f h1 h2 h3 i h3i]
      simp
    · interval_cases i
      · rw [Sanity.xiBar_one, map_neg, Even.neg_pow (by decide)]
        exact h1
      · rw [map_xiBar_two, show 2 ^ (1 + 2 - 2) = 2 from rfl, add_sq_two, h2, ← pow_mul,
          show 3 * 2 = 4 + 2 from rfl, pow_add, h1]
        simp
  exact hle ha

/-- The quotient map `A_* → A(1)_*`. -/
abbrev q : DualTwo →ₐ[ZMod 2] DualTwo.FiniteDual 1 :=
  Ideal.Quotient.mkₐ (ZMod 2) (DualTwo.finiteDualIdeal 1)

theorem q_xiBar_gen (i : ℕ+) : q (DualTwo.xiBar i ^ 2 ^ (1 + 2 - (i : ℕ))) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)

theorem q_xi_one : q (DualTwo.xi 1) ^ 4 = 0 := by
  have h := q_xiBar_gen 1
  rwa [PNat.one_coe, Sanity.xiBar_one, map_pow, map_neg, show 2 ^ (1 + 2 - 1) = 4 from rfl,
    neg_eq_self] at h

theorem q_xi_two : q (DualTwo.xi 2) ^ 2 = 0 := by
  have h := q_xiBar_gen 2
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, map_pow, map_xiBar_two, show 2 ^ (1 + 2 - 2) = 2 from rfl,
    add_sq_two, ← pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, q_xi_one] at h
  simpa using h

theorem q_xi_of_three_le (n : ℕ) (hn : 3 ≤ n) : q (DualTwo.xi n) = 0 :=
  map_xi_eq_zero q q_xi_one q_xi_two (fun m hm => by
    have h := q_xiBar_gen ⟨m, by omega⟩
    rwa [PNat.mk_coe, show 1 + 2 - m = 0 by omega, pow_zero, pow_one] at h) n hn

theorem comul_X (k : ℕ) : DualTwo.comul (X k) =
    ∑ j ∈ Finset.range (k + 2), (DualTwo.xi (k + 1 - j) ^ 2 ^ j) ⊗ₜ DualTwo.xi j := by
  rw [DualTwo.comul, aeval_X]

/-- `A(1)_* ⊗ A(1)_*`. -/
abbrev A11 : Type := DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1

/-- `(q ⊗ q) ∘ ψ : A_* → A(1)_* ⊗ A(1)_*`. -/
abbrev comulQ : DualTwo →ₐ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1 :=
  (Algebra.TensorProduct.map q q).comp DualTwo.comul

/-- The generator `ξ₁` of `A(1)_*`. -/
abbrev u : DualTwo.FiniteDual 1 := q (X 0)

/-- The generator `ξ₂` of `A(1)_*`. -/
abbrev v : DualTwo.FiniteDual 1 := q (X 1)

theorem u_pow_four : u ^ 4 = 0 := q_xi_one

theorem v_sq : v ^ 2 = 0 := q_xi_two

theorem q_X_of_two_le (n : ℕ) (hn : 2 ≤ n) : q (X n) = 0 := q_xi_of_three_le (n + 1) (by omega)

theorem comulQ_X_zero : comulQ (X 0) = u ⊗ₜ 1 + 1 ⊗ₜ u := by
  simp [comulQ, comul_X, Finset.sum_range_succ, DualTwo.xi, milnorXi]
  rfl

theorem comulQ_X_one : comulQ (X 1) = v ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + 1 ⊗ₜ v := by
  simp [comulQ, comul_X, Finset.sum_range_succ, DualTwo.xi, milnorXi]
  rfl

theorem comulQ_X_of_two_le (n : ℕ) (hn : 2 ≤ n) : comulQ (X n) = 0 := by
  rw [AlgHom.comp_apply, comul_X, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Algebra.TensorProduct.map_tmul, map_pow]
  by_cases hj : 3 ≤ j
  · rw [q_xi_of_three_le j hj, tmul_zero]
  · have hj3 : j < 3 := by omega
    interval_cases j
    · rw [q_xi_of_three_le (n + 1 - 0) (by omega)]; simp
    · by_cases hn2 : n = 2
      · subst hn2; rw [show 2 + 1 - 1 = 2 from rfl, pow_one, q_xi_two, zero_tmul]
      · rw [q_xi_of_three_le (n + 1 - 1) (by omega)]; simp
    · by_cases hn2 : n = 2
      · subst hn2
        rw [show 2 + 1 - 2 = 1 from rfl, show 2 ^ 2 = 4 from rfl, q_xi_one, zero_tmul]
      · by_cases hn3 : n = 3
        · subst hn3
          rw [show 3 + 1 - 2 = 2 from rfl, show 2 ^ 2 = 2 * 2 from rfl, pow_mul, q_xi_two]
          simp
        · rw [q_xi_of_three_le (n + 1 - 2) (by omega)]; simp

theorem comulQ_xi_one_pow : comulQ (DualTwo.xi 1) ^ 4 = 0 := by
  rw [show DualTwo.xi 1 = X 0 from rfl, comulQ_X_zero, show 4 = 2 * 2 from rfl, pow_mul,
    add_sq_two (B := A11), add_sq_two (B := A11), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, ← pow_mul, u_pow_four]
  simp

theorem comulQ_xi_two_pow : comulQ (DualTwo.xi 2) ^ 2 = 0 := by
  rw [show DualTwo.xi 2 = X 1 from rfl, comulQ_X_one, add_sq_two (B := A11),
    add_sq_two (B := A11), Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, ← pow_mul, v_sq, u_pow_four]
  simp

/-- The coproduct of `A(1)_*`, induced by that of `A_*`. -/
def comulOne : DualTwo.FiniteDual 1 →ₐ[ZMod 2]
    DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1 :=
  Ideal.Quotient.liftₐ (DualTwo.finiteDualIdeal 1) comulQ fun _ ha =>
    map_eq_zero_of_mem (B := A11) comulQ comulQ_xi_one_pow
    comulQ_xi_two_pow (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact comulQ_X_of_two_le m (by omega)) ha

/-- The counit of `A(1)_*`, induced by that of `A_*`. -/
def counitOne : DualTwo.FiniteDual 1 →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ (DualTwo.finiteDualIdeal 1) DualTwo.counit fun _ ha =>
    map_eq_zero_of_mem (B := ZMod 2) DualTwo.counit
    (by simp [DualTwo.counit, DualTwo.xi, milnorXi])
    (by simp [DualTwo.counit, DualTwo.xi, milnorXi])
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [DualTwo.counit, DualTwo.xi, milnorXi]) ha

theorem comulOne_mk (a : DualTwo) : comulOne (q a) = comulQ a := rfl

theorem counitOne_mk (a : DualTwo) : counitOne (q a) = DualTwo.counit a := rfl

theorem comulOne_u : comulOne u = u ⊗ₜ 1 + 1 ⊗ₜ u := comulQ_X_zero

theorem comulOne_v : comulOne v = v ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + 1 ⊗ₜ v := comulQ_X_one

theorem comulOne_u_sq : comulOne (u ^ 2) = (u ^ 2) ⊗ₜ 1 + 1 ⊗ₜ (u ^ 2) := by
  rw [show comulOne (u ^ 2) = comulOne u ^ 2 from comulOne.toRingHom.map_pow u 2, comulOne_u,
    add_sq_two (B := A11), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]

theorem counitOne_u : counitOne u = 0 := by
  show counitOne (q (X 0)) = 0
  rw [counitOne_mk]; simp [DualTwo.counit]

theorem counitOne_v : counitOne v = 0 := by
  show counitOne (q (X 1)) = 0
  rw [counitOne_mk]; simp [DualTwo.counit]

theorem q_X_succ_succ (n : ℕ) : q (X (n + 2)) = 0 := q_X_of_two_le (n + 2) (by omega)

/-- `A(1)_*` as a bialgebra, with coproduct and counit induced from `A_*`. -/
abbrev bialgebraOne : Bialgebra (ZMod 2) (DualTwo.FiniteDual 1) :=
  Bialgebra.ofAlgHom comulOne counitOne
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [Algebra.TensorProduct.one_def, comulOne_u, tmul_add, add_tmul]
        abel
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [Algebra.TensorProduct.one_def, comulOne_u, comulOne_v, comulOne_u_sq, tmul_add,
          add_tmul]
        abel
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [counitOne_u]
        rfl
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [counitOne_u, counitOne_v]
        rfl
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [counitOne_u]
        rfl
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [counitOne_u, counitOne_v]
        rfl
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)

/-- The coalgebra `A(1)_*`, coproduct and counit induced from `A_*`. -/
abbrev coalgebraOne : Coalgebra (ZMod 2) (DualTwo.FiniteDual 1) := bialgebraOne.toCoalgebra

attribute [local instance] coalgebraOne

theorem coalgebraOne_comul_mk (x : DualTwo) :
    Coalgebra.comul (R := ZMod 2) (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) =
      TensorProduct.map (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap
        (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap (DualTwo.comul x) := rfl

theorem coalgebraOne_counit_mk (x : DualTwo) :
    Coalgebra.counit (R := ZMod 2) (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) =
      DualTwo.counit x := rfl

/-- The class of `ξ̄₂` in `A(1)_*`. -/
abbrev w : DualTwo.FiniteDual 1 := q (DualTwo.xiBar 2)

theorem w_eq : w = v + u ^ 3 := map_xiBar_two q

theorem add_self_two (a : A11) : a + a = 0 :=
  calc a + a = (2 : A11) * a := (two_mul a).symm
    _ = 0 := by rw [two_eq_zero (B := A11), zero_mul]

theorem comulOne_one : comulOne 1 = 1 := comulOne.toRingHom.map_one

theorem comulOne_w : comulOne w = w ⊗ₜ 1 + u ⊗ₜ (u ^ 2) + 1 ⊗ₜ w := by
  have h3 : comulOne (u ^ 3) = comulOne (u ^ 2) * comulOne u := by
    rw [pow_succ]; exact comulOne.toRingHom.map_mul _ _
  rw [w_eq, show comulOne (v + u ^ 3) = comulOne v + comulOne (u ^ 3) from
    comulOne.toRingHom.map_add _ _]
  rw [comulOne_v, h3, comulOne_u_sq, comulOne_u]
  have hm : ((u ^ 2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (u ^ 2) : A11) * (u ⊗ₜ 1 + 1 ⊗ₜ u) =
      (u ^ 3) ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + u ⊗ₜ (u ^ 2) + 1 ⊗ₜ (u ^ 3) := by
    rw [Distrib.right_distrib (R := A11), Distrib.left_distrib (R := A11),
      Distrib.left_distrib (R := A11)]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ]
    abel
  rw [hm]
  have := add_self_two ((u ^ 2) ⊗ₜ u)
  calc _ = v ⊗ₜ[ZMod 2] 1 + ((u ^ 2) ⊗ₜ u + (u ^ 2) ⊗ₜ u) + 1 ⊗ₜ[ZMod 2] v +
        (u ^ 3) ⊗ₜ[ZMod 2] 1 + u ⊗ₜ[ZMod 2] (u ^ 2) + 1 ⊗ₜ[ZMod 2] (u ^ 3) := by abel
    _ = _ := by rw [this]; simp only [add_tmul, tmul_add]; abel

theorem counitOne_w : counitOne w = 0 := by
  rw [w_eq]
  simp [map_add, map_pow, counitOne_u, counitOne_v]

/-- `A(1)_*` is flat over `𝔽₂` (a vector space). -/
abbrev flatOne : Module.Flat (ZMod 2) (DualTwo.FiniteDual 1) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Module.Free (ZMod 2) (DualTwo.FiniteDual 1) :=
    Module.Free.of_divisionRing (ZMod 2) (DualTwo.FiniteDual 1)
  Module.Flat.of_free

attribute [local instance] flatOne

theorem eq_single_of_weight (d : Fin 3 →₀ ℕ) (h : Finsupp.weight 1 d = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  have hs : d 0 + d 1 + d 2 = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  by_cases h0 : d 0 = 1
  · refine ⟨0, Finsupp.ext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · by_cases h1 : d 1 = 1
    · refine ⟨1, Finsupp.ext fun j => ?_⟩
      fin_cases j <;> simp <;> omega
    · refine ⟨2, Finsupp.ext fun j => ?_⟩
      fin_cases j <;> simp <;> omega

section Cobar

variable {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C] [Coalgebra R C]

variable (R C) in
/-- `C^{⊗s} ⊗ N`, built as `C ⊗ (C ⊗ (⋯ ⊗ N))`. -/
@[reducible] def cobarTens (N : Type) [AddCommGroup N] [Module R N] (s : ℕ) : ModuleCat.{0} R :=
  Nat.rec (ModuleCat.of R N) (fun _ X => ModuleCat.of R (C ⊗[R] X)) s

variable (C) in
/-- The extended coaction `assoc ∘ (Δ ⊗ 1) : C ⊗ X → C ⊗ (C ⊗ X)`. -/
def extCoact (X : Type) [AddCommGroup X] [Module R X] :
    C ⊗[R] X →ₗ[R] C ⊗[R] (C ⊗[R] X) :=
  (TensorProduct.assoc R C C X).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := C)).rTensor X

variable (C) in
/-- The contraction `ε ⊗ 1 : C ⊗ X → X`. -/
def contr (X : Type) [AddCommGroup X] [Module R X] : C ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := C)).rTensor X

theorem extCoact_natural {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) :
    extCoact C Y ∘ₗ f.lTensor C = (f.lTensor C).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp only [extCoact, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe]
  induction Coalgebra.comul (R := R) c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp_all [add_tmul]
  | tmul a b => simp

theorem extCoact_coassoc (X : Type) [AddCommGroup X] [Module R X] :
    extCoact C (C ⊗[R] X) ∘ₗ extCoact C X = (extCoact C X).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  let Ψ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] X)) :=
    (((TensorProduct.mk R C X).flip x).lTensor C).lTensor C
  have hL (t : C ⊗[R] C) : extCoact C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (TensorProduct.assoc R C C C (Coalgebra.comul.rTensor C t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.rTensor_tmul, Ψ]
      induction Coalgebra.comul (R := R) a using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b => simp
  have hR (t : C ⊗[R] C) : (extCoact C X).lTensor C (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (Coalgebra.comul.lTensor C t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.rTensor_tmul, Ψ]
      congr 1
      induction Coalgebra.comul (R := R) b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b => simp
  have h := congrArg Ψ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [LinearMap.comp_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (Coalgebra.comul c ⊗ₜ x) from rfl,
    hL, hR, h]

theorem contr_extCoact (X : Type) [AddCommGroup X] [Module R X] :
    contr C (C ⊗[R] X) ∘ₗ extCoact C X = LinearMap.id := by
  refine TensorProduct.ext' fun c x => ?_
  have key (t : C ⊗[R] C) : contr C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      TensorProduct.lid R C (Coalgebra.counit.rTensor C t) ⊗ₜ x := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b => simp [contr, smul_tmul']
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (Coalgebra.comul c ⊗ₜ x) from rfl,
    key, Coalgebra.rTensor_counit_comul]
  simp

theorem contr_natural {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) : contr C Y ∘ₗ f.lTensor C = f ∘ₗ contr C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp [contr]

/-- The extended comodule `C ⊗ X`, coaction `assoc ∘ (Δ ⊗ 1)`. -/
def extComodule (X : Type) [AddCommGroup X] [Module R X] : LeftComodule R C (C ⊗[R] X) where
  coact := extCoact C X
  coassoc := extCoact_coassoc X
  counit_coact := contr_extCoact X

theorem extComodule_isInjective (X : Type) [AddCommGroup X] [Module R X] :
    (extComodule (R := R) (C := C) X).IsInjective := by
  refine ⟨X, inferInstance, inferInstance, LinearMap.id, LinearMap.id, rfl, ?_, ?_⟩
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl

variable {N : Type} [AddCommGroup N] [Module R N] (Q : LeftComodule R C N)

/-- The cobar differentials `D₀ = ν`, `D_{s+1} = assoc ∘ (Δ ⊗ 1) - 1 ⊗ D_s`. -/
def cobarD : (s : ℕ) → cobarTens R C N s →ₗ[R] cobarTens R C N (s + 1)
  | 0 => Q.coact
  | s + 1 => extCoact C (cobarTens R C N s) - (cobarD s).lTensor C

theorem cobarD_succ (s : ℕ) :
    cobarD Q (s + 1) = extCoact C (cobarTens R C N s) - (cobarD Q s).lTensor C := rfl

theorem cobarD_one_comp_zero :
    (extCoact C N - Q.coact.lTensor C) ∘ₗ Q.coact = 0 := by
  rw [LinearMap.sub_comp, sub_eq_zero]
  exact Q.coassoc

theorem cobarD_comp (s : ℕ) : cobarD Q (s + 1) ∘ₗ cobarD Q s = 0 := by
  induction s with
  | zero => exact cobarD_one_comp_zero Q
  | succ s ih =>
    rw [cobarD_succ Q (s + 1)]
    have h1 : (cobarD Q (s + 1)).lTensor C ∘ₗ (cobarD Q s).lTensor C = 0 := by
      rw [← LinearMap.lTensor_comp, ih, LinearMap.lTensor_zero]
    have h2 : (cobarD Q (s + 1)).lTensor C =
        (extCoact C (cobarTens R C N s)).lTensor C - ((cobarD Q s).lTensor C).lTensor C := by
      rw [cobarD_succ, LinearMap.lTensor_sub]
    rw [LinearMap.sub_comp, cobarD_succ Q s, LinearMap.comp_sub, LinearMap.comp_sub,
      ← cobarD_succ, h1, extCoact_natural (cobarD Q s), extCoact_coassoc, h2, LinearMap.sub_comp]
    abel

theorem cobarD_homotopy (s : ℕ) :
    cobarD Q s ∘ₗ contr C (cobarTens R C N s) +
      contr C (cobarTens R C N (s + 1)) ∘ₗ cobarD Q (s + 1) = LinearMap.id := by
  rw [cobarD_succ, LinearMap.comp_sub, contr_natural, contr_extCoact]
  abel

theorem ker_cobarD (s : ℕ) :
    LinearMap.ker (cobarD Q (s + 1)) = LinearMap.range (cobarD Q s) := by
  apply le_antisymm
  · intro x hx
    refine ⟨contr C _ x, ?_⟩
    have h := LinearMap.congr_fun (cobarD_homotopy Q s) x
    rw [LinearMap.mem_ker] at hx
    simpa [hx] using h
  · rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun (cobarD_comp Q s) y

theorem cobarD_mem_hom (s : ℕ) : extCoact C (cobarTens R C N (s + 1)) ∘ₗ cobarD Q (s + 1) =
    (cobarD Q (s + 1)).lTensor C ∘ₗ extCoact C (cobarTens R C N s) := by
  rw [cobarD_succ, LinearMap.comp_sub, extCoact_coassoc, LinearMap.lTensor_sub,
    LinearMap.sub_comp, extCoact_natural]

theorem contr_coact : contr C N ∘ₗ Q.coact = LinearMap.id := Q.counit_coact

/-- The cobar complex `C ⊗ N → C ⊗ C ⊗ N → ⋯`. -/
def cobarComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun s => cobarTens R C N (s + 1))
    (fun s => ModuleCat.ofHom (cobarD Q (s + 1)))
    (fun s => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      exact cobarD_comp Q (s + 1)))

theorem cobarComplex_d (s : ℕ) : ((cobarComplex Q).d s (s + 1)).hom = cobarD Q (s + 1) :=
  congrArg ModuleCat.Hom.hom (CochainComplex.of_d (fun s => cobarTens R C N (s + 1))
    (fun s => ModuleCat.ofHom (cobarD Q (s + 1))) s)

/-- The cobar injective resolution `N → C ⊗ N → C ⊗ C ⊗ N → ⋯` of a left comodule. -/
def cobarResolution : Q.InjectiveResolution where
  X := cobarComplex Q
  comod s := extComodule (cobarTens R C N s)
  ι := Q.coact
  ι_mem_hom := Q.coassoc
  d_mem_hom s := by
    rw [cobarComplex_d]
    exact cobarD_mem_hom Q s
  injective s := extComodule_isInjective _
  ι_injective := by
    intro x y h
    have hx := LinearMap.congr_fun (contr_coact Q) x
    have hy := LinearMap.congr_fun (contr_coact Q) y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]
    exact congrArg (contr C N) h
  exact_zero := by
    rw [cobarComplex_d]
    exact ker_cobarD Q 0
  exact s := by
    rw [cobarComplex_d, cobarComplex_d]
    exact ker_cobarD Q (s + 1)

end Cobar

section Restrict

variable {C M : Type} [AddCommGroup C] [Module (ZMod 2) C] [Coalgebra (ZMod 2) C]
  [Module.Flat (ZMod 2) C] [AddCommGroup M] [Module (ZMod 2) M] (P : LeftComodule (ZMod 2) C M)
  (V : Submodule (ZMod 2) M)
  (hV : ∀ x ∈ V, P.coact x ∈ LinearMap.range (V.subtype.lTensor C))

omit [Coalgebra (ZMod 2) C] in
theorem lTensor_subtype_injective : Function.Injective (V.subtype.lTensor C) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype

/-- The coaction of `P` restricted to a submodule `V` it carries into `C ⊗ V`. -/
def restrictCoact : V →ₗ[ZMod 2] C ⊗[ZMod 2] V :=
  (LinearEquiv.ofInjective _ (lTensor_subtype_injective V)).symm.toLinearMap ∘ₗ
    (P.coact ∘ₗ V.subtype).codRestrict _ (fun x => hV x x.2)

theorem lTensor_restrictCoact (x : V) :
    V.subtype.lTensor C (restrictCoact P V hV x) = P.coact x := by
  have h := LinearEquiv.ofInjective_apply (f := V.subtype.lTensor C)
    (h := lTensor_subtype_injective V)
    ((LinearEquiv.ofInjective _ (lTensor_subtype_injective V)).symm
      ⟨P.coact x, hV x x.2⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The subcomodule `V` of `P`. -/
def restrictComodule : LeftComodule (ZMod 2) C V where
  coact := restrictCoact P V hV
  coassoc := by
    have hinj : Function.Injective ((V.subtype.lTensor C).lTensor C) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (lTensor_subtype_injective V)
    have hk : V.subtype.lTensor C ∘ₗ restrictCoact P V hV = P.coact ∘ₗ V.subtype :=
      LinearMap.ext (lTensor_restrictCoact P V hV)
    refine LinearMap.ext fun x => hinj ?_
    calc (V.subtype.lTensor C).lTensor C (extCoact C V (restrictCoact P V hV x))
        = extCoact C M (V.subtype.lTensor C (restrictCoact P V hV x)) :=
          (LinearMap.congr_fun (extCoact_natural V.subtype) _).symm
      _ = extCoact C M (P.coact x) := by rw [lTensor_restrictCoact]
      _ = P.coact.lTensor C (P.coact x) := LinearMap.congr_fun P.coassoc x
      _ = P.coact.lTensor C (V.subtype.lTensor C (restrictCoact P V hV x)) := by
          rw [lTensor_restrictCoact]
      _ = (V.subtype.lTensor C).lTensor C
          ((restrictCoact P V hV).lTensor C (restrictCoact P V hV x)) := by
          rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hk]
  counit_coact := by
    refine LinearMap.ext fun x => V.injective_subtype ?_
    calc V.subtype (contr C V (restrictCoact P V hV x))
        = contr C M (V.subtype.lTensor C (restrictCoact P V hV x)) :=
          (LinearMap.congr_fun (contr_natural V.subtype) _).symm
      _ = contr C M (P.coact x) := by rw [lTensor_restrictCoact]
      _ = V.subtype x := LinearMap.congr_fun P.counit_coact x

end Restrict

theorem coactOne_X0 : coactOne (X 0) = 1 ⊗ₜ X 0 := Sanity.coactOne_x4

theorem coactOne_X1 : coactOne (X 1) = 1 ⊗ₜ X 1 + (u ^ 2) ⊗ₜ X 0 := by
  rw [Sanity.coactOne_x6, map_pow]; rfl

theorem coactOne_X2 : coactOne (X 2) = 1 ⊗ₜ X 2 + u ⊗ₜ X 1 + w ⊗ₜ X 0 := by
  rw [Sanity.coactOne_x7]; rfl

theorem coactOne_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) (DualTwo.FiniteDual 1)
      (DualTwo.FiniteDual 1) RStar).toAlgHom.comp
      ((Algebra.TensorProduct.map comulOne (AlgHom.id (ZMod 2) RStar)).comp coactOne) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1)) coactOne).comp
      coactOne := by
  refine MvPolynomial.algHom_ext fun i => ?_
  match i with
  | 0 => simp [coactOne_X0, comulOne_one, Algebra.TensorProduct.one_def]
  | 1 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X1]
    simp [coactOne_X0, coactOne_X1, comulOne_one, Algebra.TensorProduct.one_def, comulOne_u_sq,
      tmul_add, add_tmul]
    abel
  | 2 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X2]
    simp [coactOne_X0, coactOne_X1, coactOne_X2, comulOne_one, Algebra.TensorProduct.one_def,
      comulOne_u, comulOne_w, tmul_add, add_tmul]
    abel

theorem coactOne_counit :
    (Algebra.TensorProduct.lid (ZMod 2) RStar).toAlgHom.comp
      ((Algebra.TensorProduct.map counitOne (AlgHom.id (ZMod 2) RStar)).comp coactOne) =
    AlgHom.id (ZMod 2) RStar := by
  refine MvPolynomial.algHom_ext fun i => ?_
  match i with
  | 0 => simp [coactOne_X0]
  | 1 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X1]
    simp [counitOne_u]
  | 2 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X2]
    simp [counitOne_u, counitOne_w]

/-- `R_*` as a left `A(1)_*`-comodule, coaction `(π ⊗ 1) ∘ ν`. -/
def rStarComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) RStar where
  coact := coactOne.toLinearMap
  coassoc := congr(($coactOne_coassoc).toLinearMap)
  counit_coact := congr(($coactOne_counit).toLinearMap)

theorem coactOne_X_mem (i : Fin 3) :
    coactOne (X i) ∈ LinearMap.range ((piece 1).subtype.lTensor (DualTwo.FiniteDual 1)) := by
  match i with
  | 0 => exact ⟨1 ⊗ₜ Sanity.xs 0, by rw [coactOne_X0]; rfl⟩
  | 1 => exact ⟨1 ⊗ₜ Sanity.xs 1 + (u ^ 2) ⊗ₜ Sanity.xs 0, by rw [coactOne_X1]; simp; rfl⟩
  | 2 =>
    exact ⟨1 ⊗ₜ Sanity.xs 2 + u ⊗ₜ Sanity.xs 1 + w ⊗ₜ Sanity.xs 0, by
      rw [coactOne_X2]; simp; rfl⟩

theorem coactOne_mem_piece_one (x : RStar) (hx : x ∈ piece 1) :
    rStarComodule.coact x ∈
      LinearMap.range ((piece 1).subtype.lTensor (DualTwo.FiniteDual 1)) := by
  have hx' : IsHomogeneous x 1 := hx
  show coactOne x ∈ _
  rw [x.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨i, rfl⟩ := eq_single_of_weight d (hx' (mem_support_iff.1 hd))
  rw [show monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) x) =
      algebraMap (ZMod 2) RStar (coeff (Finsupp.single i 1) x) * X i by
    rw [algebraMap_eq, X, C_mul_monomial, mul_one], map_mul, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ _ (coactOne_X_mem i)

/-- `R^1 = 𝔽₂{x₄, x₆, x₇}` as a left `A(1)_*`-comodule: `ν(x₄) = 1 ⊗ x₄`,
`ν(x₆) = 1 ⊗ x₆ + ξ₁² ⊗ x₄`, `ν(x₇) = 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄`. -/
def pieceOneComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (piece 1) :=
  restrictComodule rStarComodule (piece 1) coactOne_mem_piece_one

/-- The `A(1)_*`-comodule `R^1 = 𝔽₂{x₄, x₆, x₇} ⊂ R_*` of Bruner–Rognes, equation (3.1), over
the coalgebra `A(1)_*` with coproduct and counit induced from `A_*`, with the coaction
`(π ⊗ 1) ∘ ν` (`x₆ ↦ 1 ⊗ x₆ + ξ₁² ⊗ x₄`, `x₇ ↦ 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄`: not the trivial
comodule) and its cobar injective resolution `R^1 → A(1)_* ⊗ R^1 → ⋯`; it computes the `σ = 1`
row `E₁^{1,s} = Ext^{s-1}_{A(1)_*}(𝔽₂, R^1)`.
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
def aOneComodulePieceOne_prepWitness :
    AOneComodule (piece 1) LinearMap.id coactOne.toLinearMap where
  comul_mk := coalgebraOne_comul_mk
  counit_mk := coalgebraOne_counit_mk
  comod := pieceOneComodule
  coact_eq x hx := by
    rw [LinearMap.lTensor_id]
    exact lTensor_restrictCoact rStarComodule (piece 1) coactOne_mem_piece_one ⟨x, hx⟩
  resolution := cobarResolution pieceOneComodule

end

end PrepWitness

section Inhabitant

attribute [local instance] PrepWitness.coalgebraOne

/-- Witness: the `A(1)_*`-comodule `R^1 = 𝔽₂{x₄, x₆, x₇}` with coaction `(π ⊗ 1) ∘ ν` over the
coalgebra `A(1)_*` induced from `A_*`, with its cobar resolution
(`PrepWitness.aOneComodulePieceOne_prepWitness`); `x₆, x₇` are not primitive, so it is not the
trivial comodule.
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
noncomputable def pieceOne_prepWitness :
    AOneComodule (piece 1) LinearMap.id coactOne.toLinearMap :=
  PrepWitness.aOneComodulePieceOne_prepWitness

/-- `A_* → 𝔽₂[ε]/(ε²)`, `ξ₁ ↦ ε`, `ξₙ ↦ 0` for `n ≥ 2`. -/
noncomputable def xiOneDetect : DualTwo →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  aeval fun n => if n = 0 then DualNumber.eps else 0

/-- `A(1)_* → 𝔽₂[ε]/(ε²)`, `ξ₁ ↦ ε`, `ξ₂ ↦ 0`, detecting `ξ₁ ≠ 0` in `A(1)_*`. -/
noncomputable def xiOneDetectOne : DualTwo.FiniteDual 1 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  Ideal.Quotient.liftₐ (DualTwo.finiteDualIdeal 1) xiOneDetect fun _ ha =>
    PrepWitness.map_eq_zero_of_mem xiOneDetect
      (by
        show xiOneDetect (X 0) ^ 4 = 0
        rw [show 4 = 2 + 2 from rfl, pow_add, sq]
        simp [xiOneDetect, DualNumber.eps_mul_eps])
      (by
        show xiOneDetect (X 1) ^ 2 = 0
        simp [xiOneDetect])
      (fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        show xiOneDetect (X m) = 0
        simp [xiOneDetect, show m ≠ 0 by omega]) ha

/-- Characterisation: there is an `A(1)_*`-comodule datum on `R^1` with a non-primitive element,
namely `x₇ ↦ 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄` (catches `AOneComodule` forcing the trivial coaction on
`R^σ`, which agrees with the source only on the trivial comodule `R^0`).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
theorem exists_aOneComodule_coact_x7_ne :
    ∃ D : AOneComodule (piece 1) LinearMap.id coactOne.toLinearMap, ∃ y : piece 1,
      (piece 1).subtype.lTensor (DualTwo.FiniteDual 1) (D.comod.coact y) ≠
        (1 : DualTwo.FiniteDual 1) ⊗ₜ[ZMod 2] (y : RStar) := by
  refine ⟨pieceOne_prepWitness, ⟨X 2, isHomogeneous_X _ 2⟩, fun h => ?_⟩
  have h2 : (piece 1).subtype.lTensor (DualTwo.FiniteDual 1)
      (pieceOne_prepWitness.comod.coact ⟨X 2, isHomogeneous_X _ 2⟩) = coactOne (X 2) := by
    simpa only [LinearMap.lTensor_id, LinearMap.id_apply, AlgHom.toLinearMap_apply] using
      pieceOne_prepWitness.coact_eq (X 2) (isHomogeneous_X _ 2)
  rw [h2, coactOne_x7] at h
  have h3 := congrArg (Algebra.TensorProduct.lift xiOneDetectOne
    (aeval fun i : Fin 3 => if i = 1 then (1 : DualNumber (ZMod 2)) else 0)
    fun _ _ => Commute.all _ _) h
  have hx1 : DualTwo.xi 1 = X 0 := rfl
  have hε : xiOneDetectOne (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (X 0)) =
      DualNumber.eps := by
    show xiOneDetect (X 0) = _
    simp [xiOneDetect]
  simp only [map_add, Algebra.TensorProduct.lift_tmul, map_one, aeval_X, hx1, hε, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, Submodule.coe_mk] at h3
  exact absurd (congrArg TrivSqZeroExt.snd h3) (by simp)

end Inhabitant

end SteenrodAlgebra.DavisMahowald.Sanity
