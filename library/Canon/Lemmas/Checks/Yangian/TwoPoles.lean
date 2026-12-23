/-
Modules of dimension four over the Yangian of sl(2), with poles at two numbers.
-/
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Modules of dimension four over the Yangian of `sl(2)`

For two different numbers `a`, `b` and `c = ħ / (b - a)` the product of the evaluation modules at
`a` and at `b` is a module over the Yangian of `sl(2)` with parameter `ħ`.  With `H = diag(1, -1)`
and `E`, `F` the matrix units, `ξ_r` is `a^r H ⊗ 1 + b^r 1 ⊗ H + c (b^r - a^r) H ⊗ H`, `x^+_r` is
`a^r E ⊗ 1 + b^r (1 + c H) ⊗ E` and `x^-_r` is `b^r 1 ⊗ F + a^r F ⊗ (1 - c H)`.

## Main definitions

* `Checks.YangianTwoPoles.Pair`: the module.

## Main results

* `Checks.YangianTwoPoles.isSimpleModule_pair`: it is simple when `a` and `b` do not differ by `ħ`.
* `Checks.YangianTwoPoles.hasDrinfeldPolynomials_pair`: its Drinfeld polynomial is
  `(u - a) (u - b)`.
* `Checks.YangianTwoPoles.poles_pair_subset`: the poles of its currents lie at `a` and `b`.
-/

noncomputable section

open scoped Kronecker

namespace Checks.YangianTwoPoles

open QuantumGroup QuantumGroup.Yangian

/-- The matrix of `x^+_r`, in `t = a^r` and `u = b^r`. -/
def raising (c t u : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • (!![0, 1; 0, 0] ⊗ₖ 1) + u • (!![1 + c, 0; 0, 1 - c] ⊗ₖ !![0, 1; 0, 0])

/-- The matrix of `x^-_r`, in `t = a^r` and `u = b^r`. -/
def lowering (c t u : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  u • (1 ⊗ₖ !![0, 0; 1, 0]) + t • (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c])

/-- The matrix of `ξ_r`, in `t = a^r` and `u = b^r`. -/
def cartan (c t u : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • (!![1, 0; 0, -1] ⊗ₖ 1) + u • (1 ⊗ₖ !![1, 0; 0, -1]) +
    (c * (u - t)) • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1])

variable (c : ℂ)

/-- The Cartan matrices commute. -/
theorem cartan_comm (t u t' u' : ℂ) : ⁅cartan c t u, cartan c t' u'⁆ = 0 := by
  simp only [Ring.lie_def, cartan, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  module

/-- The commutator of raising and lowering. -/
theorem raising_lowering (t u t' u' : ℂ) :
    ⁅raising c t u, lowering c t' u'⁆ = cartan c (t * t') (u * u') := by
  simp only [Ring.lie_def, raising, lowering, cartan, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp <;> ring

/-- The weight and exchange relations of a raising current. -/
theorem cartan_raising (a b t u t' u' : ℂ) :
    ⁅cartan c 1 1, raising c t' u'⁆ = (2 : ℂ) • raising c t' u' ∧
      ⁅cartan c (a * t) (b * u), raising c t' u'⁆ - ⁅cartan c t u, raising c (a * t') (b * u')⁆ =
        (c * (b - a)) • (cartan c t u * raising c t' u' + raising c t' u' * cartan c t u) := by
  constructor <;>
  · simp only [Ring.lie_def, raising, cartan, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp <;> ring

/-- The weight and exchange relations of a lowering current. -/
theorem cartan_lowering (a b t u t' u' : ℂ) :
    ⁅cartan c 1 1, lowering c t' u'⁆ = (-2 : ℂ) • lowering c t' u' ∧
      ⁅cartan c (a * t) (b * u), lowering c t' u'⁆ - ⁅cartan c t u, lowering c (a * t') (b * u')⁆ =
        (-(c * (b - a))) •
          (cartan c t u * lowering c t' u' + lowering c t' u' * cartan c t u) := by
  constructor <;>
  · simp only [Ring.lie_def, lowering, cartan, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp <;> ring

/-- The exchange relation between two raising or two lowering currents. -/
theorem exchange (a b t u t' u' : ℂ) :
    ⁅raising c (a * t) (b * u), raising c t' u'⁆ - ⁅raising c t u, raising c (a * t') (b * u')⁆ =
        (c * (b - a)) • (raising c t u * raising c t' u' + raising c t' u' * raising c t u) ∧
      ⁅lowering c (a * t) (b * u), lowering c t' u'⁆ -
          ⁅lowering c t u, lowering c (a * t') (b * u')⁆ =
        (-(c * (b - a))) •
          (lowering c t u * lowering c t' u' + lowering c t' u' * lowering c t u) := by
  constructor <;>
  · simp only [Ring.lie_def, raising, lowering, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp
    all_goals ring

/-- The values on the generators. -/
def val (a b : ℂ) : Gen (Fin 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | .x true _ r => raising c (a ^ r) (b ^ r)
  | .x false _ r => lowering c (a ^ r) (b ^ r)
  | .xi _ r => cartan c (a ^ r) (b ^ r)

/-- These values respect the relations of the Yangian of `𝔰𝔩₂` at `c (b - a)`. -/
theorem val_rel (a b : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄
    (hpq : Rel CartanDatum.slTwo (c * (b - a)) p q) :
    FreeAlgebra.lift ℂ (val c a b) p = FreeAlgebra.lift ℂ (val c a b) q := by
  have hp : ∀ i j : Fin 1, CartanDatum.slTwo.pairing i j = 2 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s => simpa [free, Ring.lie_def, val] using cartan_comm c (a ^ r) (b ^ r) _ _
  | xPlus_xMinus i r s =>
    simpa [free, Ring.lie_def, val, pow_add] using
      raising_lowering c (a ^ r) (b ^ r) (a ^ s) (b ^ s)
  | xi_zero_x e i j s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn] using (cartan_lowering c a b 1 1 (a ^ s) (b ^ s)).1
    · simpa [free, Ring.lie_def, val, hp, sgn] using (cartan_raising c a b 1 1 (a ^ s) (b ^ s)).1
  | xi_x e i j r s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add,
        show -(c * (b - a) * 2) / 2 = -(c * (b - a)) by ring] using
        (cartan_lowering c a b (a ^ r) (b ^ r) (a ^ s) (b ^ s)).2
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add] using
        (cartan_raising c a b (a ^ r) (b ^ r) (a ^ s) (b ^ s)).2
  | x_x e i j r s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add,
        show -(c * (b - a) * 2) / 2 = -(c * (b - a)) by ring] using
        (exchange c a b (a ^ r) (b ^ r) (a ^ s) (b ^ s)).2
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add] using
        (exchange c a b (a ^ r) (b ^ r) (a ^ s) (b ^ s)).1

variable {c} {ħ a b : ℂ}

/-- The action of the Yangian on functions of two indices. -/
def rep (h : c * (b - a) = ħ) :
    Yangian CartanDatum.slTwo ħ →ₐ[ℂ] Module.End ℂ (Fin 2 × Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (val c a b), by subst h; exact val_rel c a b⟩)

/-- The currents `x^±_r`. -/
theorem rep_x (h : c * (b - a) = ħ) (s : Bool) (r : ℕ) :
    rep h (x CartanDatum.slTwo ħ s 0 r) =
      Matrix.toLin' (if s then raising c (a ^ r) (b ^ r) else lowering c (a ^ r) (b ^ r)) := by
  cases s <;>
  · simp only [rep, x, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, val]
    rfl

/-- The Cartan currents `ξ_r`. -/
theorem rep_xi (h : c * (b - a) = ħ) (r : ℕ) :
    rep h (xi CartanDatum.slTwo ħ 0 r) = Matrix.toLin' (cartan c (a ^ r) (b ^ r)) := by
  simp only [rep, xi, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, val]
  rfl

/-- The module of dimension four: the functions of two indices with this action. -/
abbrev Pair (h : c * (b - a) = ħ) : Type :=
  RepModule (rep h)

/-- A submodule is stable under the four summands of the currents. -/
theorem mulVec_mem (h : c * (b - a) = ħ) (hab : a ≠ b)
    (N : Submodule (Yangian CartanDatum.slTwo ħ) (Pair h)) {w : Fin 2 × Fin 2 → ℂ}
    (hw : RepModule.of (rep h) w ∈ N) :
    RepModule.of (rep h) (Matrix.mulVec (!![0, 1; 0, 0] ⊗ₖ 1) w) ∈ N ∧
      RepModule.of (rep h) (Matrix.mulVec (!![1 + c, 0; 0, 1 - c] ⊗ₖ !![0, 1; 0, 0]) w) ∈ N ∧
      RepModule.of (rep h) (Matrix.mulVec (1 ⊗ₖ !![0, 0; 1, 0]) w) ∈ N ∧
      RepModule.of (rep h) (Matrix.mulVec (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c]) w) ∈ N := by
  have hab' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hsc : ∀ (z : ℂ) (v : Pair h), v ∈ N → z • v ∈ N := fun z v hv => by
    rw [← algebraMap_smul (Yangian CartanDatum.slTwo ħ) z v]
    exact N.smul_mem _ hv
  have key : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      RepModule.of (rep h) (Matrix.mulVec (A + B) w) ∈ N →
      RepModule.of (rep h) (Matrix.mulVec (a • A + b • B) w) ∈ N →
      RepModule.of (rep h) (Matrix.mulVec A w) ∈ N ∧
        RepModule.of (rep h) (Matrix.mulVec B w) ∈ N := by
    intro A B h0 h1
    have hB : (b - a)⁻¹ • (RepModule.of (rep h) (Matrix.mulVec (a • A + b • B) w) -
        a • RepModule.of (rep h) (Matrix.mulVec (A + B) w)) =
          RepModule.of (rep h) (Matrix.mulVec B w) := by
      rw [← map_smul, ← map_sub, ← map_smul]
      congr 1
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        smul_add, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hab', one_smul]
    have hB' : RepModule.of (rep h) (Matrix.mulVec B w) ∈ N := by
      rw [← hB]
      exact hsc _ _ (sub_mem h1 (hsc _ _ h0))
    refine ⟨?_, hB'⟩
    have := sub_mem h0 hB'
    rwa [← map_sub, Matrix.add_mulVec, add_sub_cancel_right] at this
  have hx : ∀ (s : Bool) (r : ℕ), RepModule.of (rep h) (Matrix.mulVec
      (if s then raising c (a ^ r) (b ^ r) else lowering c (a ^ r) (b ^ r)) w) ∈ N := by
    intro s r
    have := N.smul_mem (x CartanDatum.slTwo ħ s 0 r) hw
    rwa [RepModule.smul_of, rep_x, Matrix.toLin'_apply] at this
  have h1 := key _ _ (by simpa [raising] using hx true 0) (by simpa [raising] using hx true 1)
  have h2 := key (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c]) (1 ⊗ₖ !![0, 0; 1, 0])
    (by simpa [lowering, add_comm] using hx false 0)
    (by simpa [lowering, add_comm] using hx false 1)
  exact ⟨h1.1, h1.2, h2.2, h2.1⟩

/-- **The module is simple** when `c` is neither `1` nor `-1`, that is, when the two poles do not
differ by `ħ`. -/
theorem isSimpleModule_pair (h : c * (b - a) = ħ) (hab : a ≠ b) (h1 : 1 + c ≠ 0)
    (h2 : 1 - c ≠ 0) : IsSimpleModule (Yangian CartanDatum.slTwo ħ) (Pair h) := by
  have hnt : Nontrivial (Pair h) := inferInstanceAs (Nontrivial (Fin 2 × Fin 2 → ℂ))
  have hsc : ∀ (N : Submodule (Yangian CartanDatum.slTwo ħ) (Pair h)) (z : ℂ) (v : Pair h),
      v ∈ N → z • v ∈ N := fun N z v hv => by
    rw [← algebraMap_smul (Yangian CartanDatum.slTwo ħ) z v]
    exact N.smul_mem _ hv
  refine (isSimpleModule_iff _ _).2 ⟨fun N => or_iff_not_imp_left.2 fun hN => ?_⟩
  obtain ⟨v, hv, hv0⟩ := N.ne_bot_iff.1 hN
  -- the highest vector lies in `N`
  have htop : RepModule.of (rep h) (Pi.single (0, 0) 1) ∈ N := by
    have hmul : ∀ (z : ℂ) (w : Fin 2 × Fin 2 → ℂ), z ≠ 0 → w = z • Pi.single (0, 0) 1 →
        RepModule.of (rep h) w ∈ N → RepModule.of (rep h) (Pi.single (0, 0) 1) ∈ N := by
      intro z w hz hw hwN
      have := hsc N z⁻¹ _ hwN
      rwa [← map_smul, hw, smul_smul, inv_mul_cancel₀ hz, one_smul] at this
    change RepModule.of (rep h) (v : Fin 2 × Fin 2 → ℂ) ∈ N at hv
    generalize hw : (v : Fin 2 × Fin 2 → ℂ) = w at hv
    have hA := mulVec_mem h hab N hv
    by_cases h11 : w (1, 1) = 0
    · by_cases h10 : w (1, 0) = 0
      · by_cases h01 : w (0, 1) = 0
        · refine hmul (w (0, 0)) w (fun h00 => hv0 ?_) ?_ hv
          · refine hw.trans (funext fun ⟨i, j⟩ => ?_)
            fin_cases i <;> fin_cases j <;> simpa
          · ext ⟨i, j⟩
            fin_cases i <;> fin_cases j <;> simp [h11, h10, h01]
        · refine hmul ((1 + c) * w (0, 1)) _ (mul_ne_zero h1 h01) ?_ hA.2.1
          ext ⟨i, j⟩
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, h11]
      · refine hmul (w (1, 0)) _ h10 ?_ hA.1
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, h11]
    · refine hmul ((1 - c) * w (1, 1)) _ (mul_ne_zero h2 h11) ?_ (mulVec_mem h hab N hA.2.1).1
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  -- the lowering operators give the other basis vectors
  have hA := mulVec_mem h hab N htop
  have hB := mulVec_mem h hab N hA.2.2.1
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hv : v = v (0, 0) • RepModule.of (rep h) (Pi.single (0, 0) 1) +
      v (0, 1) • RepModule.of (rep h) (Matrix.mulVec
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![0, 0; 1, 0]) (Pi.single (0, 0) 1)) +
      (v (1, 0) / (1 - c)) • RepModule.of (rep h) (Matrix.mulVec
        (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c]) (Pi.single (0, 0) 1)) +
      (v (1, 1) / (1 + c)) • RepModule.of (rep h) (Matrix.mulVec
        (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c])
          (Matrix.mulVec ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![0, 0; 1, 0])
            (Pi.single (0, 0) 1))) := by
    have hof : ∀ (w : Fin 2 × Fin 2 → ℂ) (k : Fin 2 × Fin 2), RepModule.of (rep h) w k = w k :=
      fun _ _ => rfl
    simp only [← map_smul, ← map_add]
    refine funext fun ⟨i, j⟩ => ?_
    rw [hof]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, h1, h2]
  rw [hv]
  exact add_mem (add_mem (add_mem (hsc _ _ _ htop) (hsc _ _ _ hA.2.2.1))
    (hsc _ _ _ hA.2.2.2)) (hsc _ _ _ hB.2.2.2)

/-- The reversed linear polynomial `X - a` as a power series. -/
theorem coe_reverse_X_sub_C (a : ℂ) :
    (((Polynomial.X - Polynomial.C a).reverse : Polynomial ℂ) : PowerSeries ℂ) =
      1 - PowerSeries.C a * PowerSeries.X := by
  have h1 : (1 : Polynomial ℂ).reverse = 1 := by simpa using Polynomial.reverse_C (1 : ℂ)
  have hX : (Polynomial.X : Polynomial ℂ).reverse = 1 := by
    simpa [h1] using Polynomial.reverse_mul_X (1 : Polynomial ℂ)
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reverse_add_C, hX, Polynomial.natDegree_X,
    pow_one]
  simp [sub_eq_add_neg]

/-- The geometric series. -/
theorem mk_pow_mul (a : ℂ) :
    (PowerSeries.mk fun n => a ^ n) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, pow_succ]

/-- **The Drinfeld polynomial** of the highest vector is `(u - a) (u - b)`. -/
theorem isDrinfeldPolynomial_pair (h : c * (b - a) = ħ) :
    IsDrinfeldPolynomial ħ 1 (fun r => a ^ r + b ^ r + c * (b ^ r - a ^ r))
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) := by
  refine ⟨(Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b), ?_⟩
  have hcomp : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).comp
      (Polynomial.X + Polynomial.C (1 * ħ)) =
        (Polynomial.X - Polynomial.C (a - ħ)) * (Polynomial.X - Polynomial.C (b - ħ)) := by
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      one_mul, map_sub]
    ring
  have hS : (PowerSeries.mk fun n => if n = 0 then (1 : ℂ) else
      ħ * (a ^ (n - 1) + b ^ (n - 1) + c * (b ^ (n - 1) - a ^ (n - 1)))) =
      1 + PowerSeries.X * (PowerSeries.C (ħ * (1 - c)) * (PowerSeries.mk fun n => a ^ n) +
        PowerSeries.C (ħ * (1 + c)) * (PowerSeries.mk fun n => b ^ n)) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_mk, if_neg n.succ_ne_zero, map_add, PowerSeries.coeff_one,
        if_neg n.succ_ne_zero, zero_add, PowerSeries.coeff_succ_X_mul, map_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, Nat.add_sub_cancel]
      ring
  rw [hcomp, hS, Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
    Polynomial.coe_mul, Polynomial.coe_mul, coe_reverse_X_sub_C, coe_reverse_X_sub_C,
    coe_reverse_X_sub_C, coe_reverse_X_sub_C]
  have ha := mk_pow_mul a
  have hb := mk_pow_mul b
  have hC : (PowerSeries.C ħ : PowerSeries ℂ) = PowerSeries.C c *
      (PowerSeries.C b - PowerSeries.C a) := by
    rw [← map_sub, ← map_mul, h]
  simp only [map_mul, map_sub, map_add, map_one]
  linear_combination
    PowerSeries.X * PowerSeries.C ħ * (1 - PowerSeries.C c) *
        (1 - PowerSeries.C b * PowerSeries.X) * ha +
      PowerSeries.X * PowerSeries.C ħ * (1 + PowerSeries.C c) *
        (1 - PowerSeries.C a * PowerSeries.X) * hb -
      PowerSeries.X ^ 2 * PowerSeries.C ħ * hC

/-- The module has a highest vector with the Drinfeld polynomial `(u - a) (u - b)`. -/
theorem hasDrinfeldPolynomials_pair (h : c * (b - a) = ħ) (hab : a ≠ b) (hħ : ħ ≠ 0)
    (h1 : 1 + c ≠ 0) (h2 : 1 - c ≠ 0) :
    HasDrinfeldPolynomials CartanDatum.slTwo ħ (Pair h)
      fun _ => (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  have hs := isSimpleModule_pair h hab h1 h2
  have h0 : RepModule.of (rep h) (Pi.single (0, 0) 1) ≠ 0 := fun e => by
    simpa using congrFun (show (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) = 0 from e) (0, 0)
  refine ⟨hħ, fun _ r => a ^ r + b ^ r + c * (b ^ r - a ^ r), _,
    ⟨h0, fun i r => ?_, fun i r => ?_, IsSimpleModule.span_singleton_eq_top _ h0⟩, fun i => ?_⟩
  · rw [Subsingleton.elim i 0, RepModule.smul_of, rep_x, if_pos rfl, Matrix.toLin'_apply,
      ← map_zero (RepModule.of (rep h))]
    congr 1
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [raising, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  · rw [Subsingleton.elim i 0, RepModule.smul_of, rep_xi, Matrix.toLin'_apply, ← map_smul]
    congr 1
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [cartan, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  · have hd : CartanDatum.slTwo.d i = 1 := rfl
    rw [hd, Nat.cast_one]
    exact isDrinfeldPolynomial_pair h

/-- A sum of two geometric series has its poles at the two ratios. -/
theorem poles_pow_add_subset {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : ℂ) (v w : V) :
    RationalSeries.poles (fun r : ℕ => a ^ r • v + b ^ r • w) ⊆ {a, b} := by
  intro z hz
  have hs : ∀ g : Polynomial ℂ, LinearRecurrence.starProd g
      (fun r : ℕ => a ^ r • v + b ^ r • w) = g.eval a • v + g.eval b • w := fun g => by
    rw [LinearRecurrence.starProd, Polynomial.eval_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum, Polynomial.sum, Polynomial.sum, Finset.sum_smul, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    simp only [smul_add, smul_smul]
  have h := hz ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) fun i => by
    rw [hs]
    simp
  simpa [sub_eq_zero] using h

/-- **The poles of all currents** lie at `a` and `b`. -/
theorem poles_pair_subset (h : c * (b - a) = ħ) (i : Fin 1) :
    xiPoles CartanDatum.slTwo ħ (Pair h) i ⊆ {a, b} ∧
      ∀ s, xPoles CartanDatum.slTwo ħ (Pair h) s i ⊆ {a, b} := by
  have key : ∀ (T : ℕ → Module.End ℂ (Pair h)) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∀ r, T r = Matrix.toLin' (a ^ r • A + b ^ r • B)) →
      RationalSeries.poles (fun r => ħ • T r) ⊆ {a, b} := by
    intro T A B hT
    have hr : ∀ r : ℕ, ħ • Matrix.toLin' (a ^ r • A + b ^ r • B) =
        a ^ r • ħ • Matrix.toLin' A + b ^ r • ħ • Matrix.toLin' B := fun r => by
      rw [map_add, map_smul, map_smul, smul_add, smul_comm ħ, smul_comm ħ]
    rw [show (fun r => ħ • T r) = _ from funext fun r => (congrArg (ħ • ·) (hT r)).trans (hr r)]
    exact poles_pow_add_subset a b _ _
  rw [Subsingleton.elim i 0]
  refine ⟨key _ (!![1, 0; 0, -1] ⊗ₖ 1 - c • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1]))
    (1 ⊗ₖ !![1, 0; 0, -1] + c • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1])) fun r => ?_, fun s => ?_⟩
  · refine (rep_xi h r).trans (congrArg _ ?_)
    rw [cartan]
    module
  · cases s
    · exact key _ (!![0, 0; 1, 0] ⊗ₖ !![1 - c, 0; 0, 1 + c]) (1 ⊗ₖ !![0, 0; 1, 0])
        fun r => (rep_x h false r).trans (congrArg _ (add_comm _ _))
    · exact key _ _ _ fun r => rep_x h true r

end Checks.YangianTwoPoles
