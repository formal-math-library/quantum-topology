/-
Modules over the Laurent polynomials on which `1 - T` is invertible: the inverse variable.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The variable `w = (1 - T)⁻¹` on a module of knot type

Let `A` be a finite module over `ℤ[T;T⁻¹]` on which `1 - T` is bijective.  Then some symmetric
`Δ = f(T) f(T⁻¹)` with `Δ(1) = 1` annihilates `A`, and the inverse `w` of `1 - T` modulo `Δ`
satisfies a monic symmetric equation `P(w) = 0` with integer coefficients on `A`, where
`P(1 - X) = P(X)`.  A finitely generated subgroup of `A` stable under `w` and with
`A` as union of its translates by powers of `(w (1 - w))⁻¹` determines `A`: linear maps out of
`A` are the additive maps out of the subgroup that commute with `1 - T` and `w`.
-/

open LaurentPolynomial

namespace Alexander.Blanchfield

/-- The polynomial `∑ fₖ (X - 1) ^ k X ^ (m - k)` of a polynomial `f` of degree `m`: at the
inverse `w` of `1 - τ` it is `w ^ m f(τ)`. -/
noncomputable def shiftPoly (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff k) * (Polynomial.X - 1) ^ k * Polynomial.X ^ (f.natDegree - k)

/-- The product of `shiftPoly f` and its reflection in `X ↦ 1 - X`, with the sign that makes it
monic. -/
noncomputable def symmPoly (f : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.C ((-1) ^ f.natDegree) *
    (shiftPoly f * (shiftPoly f).comp (1 - Polynomial.X))

/-- At an inverse `w` of `1 - τ` the polynomial `shiftPoly f` is `w ^ m f(τ)`. -/
theorem aeval_shiftPoly {S : Type*} [CommRing S] [Algebra ℤ S] (f : Polynomial ℤ) {τ w : S}
    (h : (1 - τ) * w = 1) :
    Polynomial.aeval w (shiftPoly f) = w ^ f.natDegree * Polynomial.aeval τ f := by
  have hw : w - 1 = τ * w := by linear_combination h
  rw [shiftPoly, map_sum, Polynomial.aeval_eq_sum_range (x := τ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_one, hw,
    Algebra.smul_def]
  rw [hj, Nat.add_sub_cancel_left, pow_add, mul_pow]
  ring

/-- At an inverse `w` of `1 - τ` the polynomial `symmPoly f` is, up to a power of
`-(w (1 - w))`, the product of `f(τ)` and `f(τ⁻¹)`. -/
theorem aeval_symmPoly {S : Type*} [CommRing S] [Algebra ℤ S] (f : Polynomial ℤ) {τ τ' w : S}
    (hτ : τ * τ' = 1) (h : (1 - τ) * w = 1) :
    Polynomial.aeval w (symmPoly f) = (-(w * (1 - w))) ^ f.natDegree *
      (Polynomial.aeval τ f * Polynomial.aeval τ' f) := by
  have h' : (1 - τ') * (1 - w) = 1 := by
    linear_combination τ' * h + w * hτ
  rw [symmPoly]
  simp only [map_mul, map_pow, map_neg, map_one, Polynomial.aeval_comp,
    map_sub, Polynomial.aeval_X, aeval_shiftPoly f h, aeval_shiftPoly f h']
  rw [neg_pow (w * (1 - w)), mul_pow]
  ring

/-- `shiftPoly f` is monic when `f(1) = 1`, and its degree is that of `f`. -/
theorem shiftPoly_monic {f : Polynomial ℤ} (h : f.eval 1 = 1) :
    (shiftPoly f).Monic ∧ (shiftPoly f).natDegree = f.natDegree := by
  have hle : (shiftPoly f).natDegree ≤ f.natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    calc _ ≤ (Polynomial.C (f.coeff k) * (Polynomial.X - 1) ^ k : Polynomial ℤ).natDegree +
          (Polynomial.X ^ (f.natDegree - k) : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ k + (f.natDegree - k) := by
        refine add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans ?_) ?_
        · refine Polynomial.natDegree_pow_le.trans ?_
          rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
        · exact le_of_eq (Polynomial.natDegree_X_pow _)
      _ = f.natDegree := Nat.add_sub_cancel' hk'
  have hc : (shiftPoly f).coeff f.natDegree = 1 := by
    rw [shiftPoly, Polynomial.finsetSum_coeff]
    refine Eq.trans (Finset.sum_congr rfl (g := fun k => f.coeff k) fun k hk => ?_)
      (by rw [← h, Polynomial.eval_eq_sum_range]; simp only [one_pow, mul_one])
    have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : ((Polynomial.X - 1 : Polynomial ℤ) ^ k).coeff k = 1 := by
      have hm := (Polynomial.monic_X_sub_C (1 : ℤ)).pow k
      rw [Polynomial.C_1] at hm
      conv_lhs => arg 2; rw [show k = ((Polynomial.X - 1 : Polynomial ℤ) ^ k).natDegree by
        rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]]
      exact hm.coeff_natDegree
    have h2 := Polynomial.coeff_mul_X_pow
      (Polynomial.C (f.coeff k) * (Polynomial.X - 1) ^ k) (f.natDegree - k) k
    rw [Nat.add_sub_cancel' hk'] at h2
    rw [h2, Polynomial.coeff_C_mul, h1, mul_one]
  have hm : (shiftPoly f).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hc
  exact ⟨hm, le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))⟩

/-- `symmPoly f` is monic of even degree and invariant under `X ↦ 1 - X`. -/
theorem symmPoly_monic {f : Polynomial ℤ} (h : f.eval 1 = 1) :
    (symmPoly f).Monic ∧ (symmPoly f).natDegree = 2 * f.natDegree ∧
      (symmPoly f).comp (1 - Polynomial.X) = symmPoly f := by
  obtain ⟨hm, hd⟩ := shiftPoly_monic h
  have hX : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    rw [← Polynomial.natDegree_neg, neg_sub, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hlc : (1 - Polynomial.X : Polynomial ℤ).leadingCoeff = -1 := by
    rw [← neg_sub, Polynomial.leadingCoeff_neg, ← Polynomial.C_1,
      Polynomial.leadingCoeff_X_sub_C]
  have hcd : ((shiftPoly f).comp (1 - Polynomial.X)).natDegree = f.natDegree := by
    rw [Polynomial.natDegree_comp, hX, hd, mul_one]
  have hcl : ((shiftPoly f).comp (1 - Polynomial.X)).leadingCoeff = (-1) ^ f.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by rw [hX]; exact one_ne_zero), hm.leadingCoeff, one_mul,
      hlc, hd]
  have hmc : (symmPoly f).Monic := by
    rw [symmPoly, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hm.leadingCoeff, hcl, one_mul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow]
  refine ⟨hmc, ?_, ?_⟩
  · have hc0 : (shiftPoly f).comp (1 - Polynomial.X) ≠ 0 := fun hz => by
      rw [hz, Polynomial.leadingCoeff_zero] at hcl
      exact pow_ne_zero _ (by norm_num) hcl.symm
    rw [symmPoly, Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num)),
      Polynomial.natDegree_mul hm.ne_zero hc0, hd, hcd, two_mul]
  · rw [symmPoly, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
      sub_sub_cancel, Polynomial.comp_X, mul_comm (shiftPoly f)]

/-- The constant term of `symmPoly f` is not zero when `f(0) ≠ 0`. -/
theorem symmPoly_coeff_zero {f : Polynomial ℤ} (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    (symmPoly f).coeff 0 ≠ 0 := by
  have hf : f ≠ 0 := fun hz => by simp [hz] at h
  have e0 : (shiftPoly f).eval 0 = (-1) ^ f.natDegree * f.leadingCoeff := by
    rw [shiftPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single f.natDegree]
    · simp [← Polynomial.coeff_natDegree, mul_comm]
    · intro k hk hne
      have : f.natDegree - k ≠ 0 := by
        have := Finset.mem_range.1 hk
        omega
      simp [this]
    · intro hn
      exact absurd (Finset.self_mem_range_succ _) hn
  have e1 : (shiftPoly f).eval 1 = f.coeff 0 := by
    rw [shiftPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hne
      simp [hne]
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) hn
  rw [Polynomial.coeff_zero_eq_eval_zero, symmPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_zero, e0, e1]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.2 hf)) h0)

/-- A polynomial at `T` is its Laurent polynomial. -/
theorem aeval_T_one (f : Polynomial ℤ) :
    Polynomial.aeval (T 1 : ℤ[T;T⁻¹]) f = Polynomial.toLaurent f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.toLaurent_C_mul_X_pow, T_pow, mul_one]
    congr 1

/-- A polynomial at `T⁻¹` is the inverted Laurent polynomial. -/
theorem aeval_T_neg_one (f : Polynomial ℤ) :
    Polynomial.aeval (T (-1) : ℤ[T;T⁻¹]) f = invert (Polynomial.toLaurent f) := by
  rw [← aeval_T_one, ← Polynomial.aeval_algHom_apply, invert_T]

/-- The symmetric polynomial `f(T) f(T⁻¹)`. -/
noncomputable def symmLaurent (f : Polynomial ℤ) : ℤ[T;T⁻¹] :=
  Polynomial.toLaurent f * invert (Polynomial.toLaurent f)

/-- `f(T) f(T⁻¹)` is fixed by `T ↦ T⁻¹`. -/
theorem invert_symmLaurent (f : Polynomial ℤ) : invert (symmLaurent f) = symmLaurent f := by
  rw [symmLaurent, map_mul, involutive_invert, mul_comm]

/-- When `f(1) = 1`, some `w` inverts `1 - T` modulo `f(T) f(T⁻¹)`. -/
theorem exists_shiftInverse {f : Polynomial ℤ} (h : f.eval 1 = 1) :
    ∃ w : ℤ[T;T⁻¹], (1 - T 1) * w = 1 - symmLaurent f := by
  obtain ⟨g, hg⟩ : Polynomial.X - Polynomial.C 1 ∣ f - 1 :=
    Polynomial.dvd_iff_isRoot.2 (by simp [h])
  have h1 : Polynomial.toLaurent f - 1 = (T 1 - 1) * Polynomial.toLaurent g := by
    simpa using congrArg Polynomial.toLaurent hg
  have h2 : invert (Polynomial.toLaurent f) - 1 =
      (T (-1) - 1) * invert (Polynomial.toLaurent g) := by
    simpa using congrArg invert h1
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  refine ⟨Polynomial.toLaurent g * invert (Polynomial.toLaurent f) -
    T (-1) * invert (Polynomial.toLaurent g), ?_⟩
  rw [symmLaurent]
  linear_combination invert (Polynomial.toLaurent f) * h1 + h2 +
    invert (Polynomial.toLaurent g) * hT

/-- If `w` inverts `1 - T` modulo `Δ = f(T) f(T⁻¹)`, then `Δ` divides `symmPoly f` at `w`. -/
theorem symmLaurent_dvd_aeval {f : Polynomial ℤ} {w : ℤ[T;T⁻¹]}
    (hw : (1 - T 1) * w = 1 - symmLaurent f) :
    symmLaurent f ∣ Polynomial.aeval w (symmPoly f) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  let q : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] ⧸ Ideal.span {symmLaurent f} := Ideal.Quotient.mkₐ ℤ _
  show q _ = 0
  have hΔ : q (symmLaurent f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hτ : q (T 1) * q (T (-1)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hq : (1 - q (T 1)) * q w = 1 := by
    rw [← map_one q, ← map_sub, ← map_mul, hw, map_sub, hΔ, sub_zero]
  have key := aeval_symmPoly f hτ hq
  rw [Polynomial.aeval_algHom_apply q w, Polynomial.aeval_algHom_apply q (T 1),
    Polynomial.aeval_algHom_apply q (T (-1)), aeval_T_one, aeval_T_neg_one] at key
  rw [key, ← map_mul, ← symmLaurent, hΔ, mul_zero]

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]

/-- A finite module on which `1 - T` is onto is annihilated by a polynomial `f(T)` with
`f(1) = 1` and `f(0) ≠ 0`. -/
theorem exists_annihilator [Module.Finite ℤ[T;T⁻¹] A]
    (h : Function.Surjective fun x : A => (1 - T 1 : ℤ[T;T⁻¹]) • x) :
    ∃ f : Polynomial ℤ, f.eval 1 = 1 ∧ f.coeff 0 ≠ 0 ∧
      ∀ x : A, symmLaurent f • x = 0 := by
  obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(1 - T 1 : ℤ[T;T⁻¹])}) (⊤ : Submodule ℤ[T;T⁻¹] A) Module.Finite.fg_top
    (by
      intro x _
      obtain ⟨y, rfl⟩ := h x
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr1
  obtain ⟨n, f0, hf0⟩ := r.exists_T_pow
  let ev : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  have hevT : ∀ k : ℤ, ev (T k) = 1 := fun k => by
    show eval₂ (RingHom.id ℤ) (1 : ℤˣ) (T k) = 1
    rw [eval₂_T, one_zpow, Units.val_one]
  have hev : ∀ g : Polynomial ℤ, ev (Polynomial.toLaurent g) = g.eval 1 := fun g =>
    (eval₂_toLaurent _ _ g).trans (by rw [Units.val_one]; rfl)
  have hr : ev r = 1 := by
    have := congrArg ev hc
    rw [map_mul, map_sub, map_one, hevT, sub_self, mul_zero, map_sub, map_one] at this
    exact (sub_eq_zero.1 this.symm)
  have hf : f0.eval 1 = 1 := by rw [← hev, hf0, map_mul, hr, hevT, one_mul]
  have hne : f0 ≠ 0 := fun hz => by simp [hz] at hf
  obtain ⟨f, hfe, hfd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f0 hne 0
  rw [map_zero, sub_zero] at hfe hfd
  have hk : ∀ x : A, Polynomial.toLaurent f • x = 0 := fun x => by
    have hx : Polynomial.toLaurent f0 • x = 0 := by
      rw [hf0, mul_smul]
      exact hr0 _ Submodule.mem_top
    rw [hfe, map_mul, Polynomial.toLaurent_X_pow, mul_smul] at hx
    exact (isUnit_T _).smul_eq_zero.1 hx
  refine ⟨f, ?_, fun h0 => hfd (Polynomial.X_dvd_iff.2 h0), fun x => ?_⟩
  · rw [hfe] at hf
    simpa using hf
  · rw [symmLaurent, mul_smul, hk]

variable {w : ℤ[T;T⁻¹]}

/-- `-(T⁻¹ (1 - T) ^ 2)` undoes `w (1 - w)` where `w` inverts `1 - T`. -/
theorem kappa_smul (hw : ∀ x : A, ((1 - T 1) * w) • x = x) (x : A) :
    (-(T (-1) * (1 - T 1) ^ 2) * (w * (1 - w)) : ℤ[T;T⁻¹]) • x = x := by
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have e : (-(T (-1) * (1 - T 1) ^ 2) * (w * (1 - w)) : ℤ[T;T⁻¹]) =
      ((1 - T 1) * w) * ((1 - T 1) * w) +
        T (-1) * ((1 - T 1) * w) * ((1 - T 1) * w - 1) * (1 - T 1) +
        T (-1) * ((1 - T 1) * w) * ((1 - T 1) * w - 1) * 0 := by
    linear_combination ((1 - T 1) * w) * ((1 - T 1) * w) * hT
  have h0 : (((1 - T 1) * w - 1 : ℤ[T;T⁻¹]) * (1 - T 1)) • x = 0 := by
    rw [mul_smul, sub_smul, one_smul, hw, sub_self]
  rw [e, mul_zero, add_zero, add_smul, mul_smul, hw, hw, mul_assoc, mul_smul, h0, smul_zero,
    add_zero]

/-- A set closed under sums and contains zero, such that `A` is the union of its translates by
powers of `(w (1 - w))⁻¹`, absorbs any element after multiplication by a higher power. -/
theorem pow_nu_smul_mem {L : Submodule ℤ A} (hL : ∀ x ∈ L, w • x ∈ L) {a : A} {N M : ℕ}
    (h : N ≤ M) (ha : (w * (1 - w)) ^ N • a ∈ L) : (w * (1 - w)) ^ M • a ∈ L := by
  induction h with
  | refl => exact ha
  | step _ ih =>
    rw [pow_succ', mul_smul, mul_smul, sub_smul, one_smul]
    exact hL _ (L.sub_mem ih (hL _ ih))

/-- A finite module annihilated by a monic polynomial in `w`, where `w` inverts `1 - T`, has a
finitely generated subgroup stable under `w` and absorbing every element after multiplication
by a power of `w (1 - w)`. -/
theorem exists_lattice [Module.Finite ℤ[T;T⁻¹] A] (hw : ∀ x : A, ((1 - T 1) * w) • x = x)
    {P : Polynomial ℤ} (hP : P.Monic) (hA : ∀ x : A, Polynomial.aeval w P • x = 0) :
    ∃ L : Submodule ℤ A, L.FG ∧ (∀ x ∈ L, w • x ∈ L) ∧
      ∀ a : A, ∃ N : ℕ, (w * (1 - w)) ^ N • a ∈ L := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ[T;T⁻¹]) (M := A)
  classical
  let S : Finset A := (Finset.range P.natDegree ×ˢ s).image fun p => w ^ p.1 • p.2
  let L : Submodule ℤ A := Submodule.span ℤ (S : Set A)
  have hmem : ∀ g ∈ s, ∀ i < P.natDegree, w ^ i • g ∈ L := fun g hg i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(i, g), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, hg⟩, rfl⟩))
  have hmem' : ∀ g ∈ s, ∀ i ≤ P.natDegree, w ^ i • g ∈ L := by
    intro g hg i hi
    rcases hi.eq_or_lt with rfl | hi
    · have h0 := hA g
      rw [hP.as_sum, map_add, map_pow, Polynomial.aeval_X, map_sum, add_smul,
        Finset.sum_smul] at h0
      rw [eq_neg_of_add_eq_zero_left h0]
      refine L.neg_mem (L.sum_mem fun k hk => ?_)
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_smul,
        eq_intCast, Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (hmem g hg k (Finset.mem_range.1 hk))
    · exact hmem g hg i hi
  have hst : ∀ x ∈ L, w • x ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, g⟩, hig, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨hi, hg⟩ := Finset.mem_product.1 hig
      rw [← mul_smul, ← pow_succ']
      exact hmem' g hg _ (Finset.mem_range.1 hi)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact L.smul_mem c hx
  refine ⟨L, Submodule.fg_span S.finite_toSet, hst, fun a => ?_⟩
  let ν : ℤ[T;T⁻¹] := w * (1 - w)
  have hm1 : ∀ {a : A}, (∃ N : ℕ, ν ^ N • a ∈ L) →
      ∃ N : ℕ, ν ^ N • ((T (-1) : ℤ[T;T⁻¹]) • a) ∈ L := by
    rintro a ⟨N, hN⟩
    refine ⟨N + 1, ?_⟩
    have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    have e : ν ^ (N + 1) * T (-1) =
        -(w * w) * ν ^ N + w * T (-1) * ν ^ N * (1 - (1 - T 1) * w) := by
      simp only [ν]
      linear_combination (-(w * w * (w * (1 - w)) ^ N)) * hT
    rw [← mul_smul, e, add_smul]
    refine L.add_mem ?_ ?_
    · rw [mul_smul, neg_smul, mul_smul]
      exact L.neg_mem (hst _ (hst _ hN))
    · rw [mul_smul, sub_smul, one_smul, hw, sub_self, smul_zero]
      exact L.zero_mem
  have hp1 : ∀ {a : A}, (∃ N : ℕ, ν ^ N • a ∈ L) →
      ∃ N : ℕ, ν ^ N • ((T 1 : ℤ[T;T⁻¹]) • a) ∈ L := by
    rintro a ⟨N, hN⟩
    refine ⟨N + 1, ?_⟩
    have e : ν ^ (N + 1) * T 1 =
        (w * (1 - w) - (1 - w)) * ν ^ N + (1 - w) * ν ^ N * (1 - (1 - T 1) * w) := by
      simp only [ν]
      ring
    rw [← mul_smul, e, add_smul]
    refine L.add_mem ?_ ?_
    · rw [mul_smul, sub_smul, mul_smul, sub_smul, one_smul, smul_sub]
      exact L.sub_mem (L.sub_mem (hst _ hN) (hst _ (hst _ hN))) (L.sub_mem hN (hst _ hN))
    · rw [mul_smul, sub_smul (1 : ℤ[T;T⁻¹]) ((1 - T 1) * w), one_smul, hw, sub_self, smul_zero]
      exact L.zero_mem
  have hTn : ∀ (n : ℤ) {a : A}, (∃ N : ℕ, ν ^ N • a ∈ L) →
      ∃ N : ℕ, ν ^ N • ((T n : ℤ[T;T⁻¹]) • a) ∈ L := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih =>
      intro a ha
      rw [show (T ((n : ℤ) + 1) : ℤ[T;T⁻¹]) = T 1 * T n by rw [← T_add, add_comm], mul_smul]
      exact hp1 (ih ha)
    | pred n ih =>
      intro a ha
      rw [show (T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) = T (-1) * T (-n) by
        rw [← T_add, add_comm, sub_eq_add_neg], mul_smul]
      exact hm1 (ih ha)
  have hadd : ∀ {a b : A}, (∃ N : ℕ, ν ^ N • a ∈ L) → (∃ N : ℕ, ν ^ N • b ∈ L) →
      ∃ N : ℕ, ν ^ N • (a + b) ∈ L := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, by
      rw [smul_add]
      exact L.add_mem (pow_nu_smul_mem hst (le_max_left _ _) hN)
        (pow_nu_smul_mem hst (le_max_right _ _) hM)⟩
  have ha : a ∈ Submodule.span ℤ[T;T⁻¹] (s : Set A) := hs ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, ← one_smul ℤ[T;T⁻¹] g, ← pow_zero w]
    exact hmem' g hg 0 (Nat.zero_le _)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy => exact hadd hx hy
  | smul r x _ hx =>
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul]; exact hadd hp hq
    | C_mul_T n c =>
      obtain ⟨N, hN⟩ := hTn n hx
      refine ⟨N, ?_⟩
      rw [mul_smul, eq_intCast C, Int.cast_smul_eq_zsmul, smul_comm]
      exact L.smul_mem c hN

/-- Linear maps out of such a module are the additive maps out of the subgroup that commute
with `1 - T` and its inverse. -/
theorem existsUnique_extend (hw : ∀ x : A, ((1 - T 1) * w) • x = x) {L : Submodule ℤ A}
    (hL : ∀ x ∈ L, w • x ∈ L) (hgen : ∀ a : A, ∃ N : ℕ, (w * (1 - w)) ^ N • a ∈ L)
    {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (f : L →+ M)
    (hf : ∀ x : L, f x = (1 - T 1 : ℤ[T;T⁻¹]) • f ⟨w • (x : A), hL _ x.2⟩) :
    ∃! F : A →ₗ[ℤ[T;T⁻¹]] M, ∀ x : L, F x = f x := by
  let ν : ℤ[T;T⁻¹] := w * (1 - w)
  let κ : ℤ[T;T⁻¹] := -(T (-1) * (1 - T 1) ^ 2)
  have hκν : ∀ (N : ℕ) (x : A), κ ^ N • ν ^ N • x = x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro x
      rw [pow_succ κ, pow_succ' ν, mul_smul, mul_smul, ← mul_smul κ ν, kappa_smul hw, ih]
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hf2 : ∀ x : L, f x =
      ((1 - T 1) * (1 - T 1) : ℤ[T;T⁻¹]) • f ⟨w • w • (x : A), hL _ (hL _ x.2)⟩ := fun x => by
    rw [hf x, hf ⟨w • (x : A), hL _ x.2⟩, mul_smul]
  have hνL : ∀ x ∈ L, ν • x ∈ L := fun x hx => by
    show (w * (1 - w)) • x ∈ L
    rw [mul_smul, sub_smul, one_smul]
    exact hL _ (L.sub_mem hx (hL _ hx))
  have hstep : ∀ x : L, κ • f ⟨ν • (x : A), hνL _ x.2⟩ = f x := by
    intro x
    have e : (⟨ν • (x : A), hνL _ x.2⟩ : L) =
        ⟨w • (x : A), hL _ x.2⟩ - ⟨w • w • (x : A), hL _ (hL _ x.2)⟩ := Subtype.ext <| by
      show (w * (1 - w)) • (x : A) = w • (x : A) - w • w • (x : A)
      rw [mul_smul, sub_smul, one_smul, smul_sub]
    rw [e, map_sub, hf ⟨w • (x : A), hL _ x.2⟩, hf2 x]
    show κ • ((1 - T 1 : ℤ[T;T⁻¹]) • f ⟨w • w • (x : A), _⟩ - f ⟨w • w • (x : A), _⟩) = _
    rw [sub_smul, one_smul, sub_sub_cancel_left, smul_neg, ← mul_smul, ← neg_smul]
    congr 1
    simp only [κ]
    linear_combination (1 - T 1) ^ 2 * hT
  have hind : ∀ (a : A) (N : ℕ) (h : ν ^ N • a ∈ L) (k : ℕ),
      κ ^ (N + k) • f ⟨ν ^ (N + k) • a, pow_nu_smul_mem hL (Nat.le_add_right N k) h⟩ =
        κ ^ N • f ⟨ν ^ N • a, h⟩ := by
    intro a N h k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : (⟨ν ^ (N + (k + 1)) • a, pow_nu_smul_mem hL (Nat.le_add_right _ _) h⟩ : L) =
          ⟨ν • ν ^ (N + k) • a, hνL _ (pow_nu_smul_mem hL (Nat.le_add_right _ _) h)⟩ :=
        Subtype.ext (show ν ^ (N + (k + 1)) • a = ν • ν ^ (N + k) • a by
          rw [← mul_smul, ← pow_succ', add_assoc])
      rw [e, ← ih, ← add_assoc, pow_succ κ, mul_smul]
      exact congrArg (κ ^ (N + k) • ·) (hstep ⟨_, pow_nu_smul_mem hL (Nat.le_add_right _ _) h⟩)
  choose n hn using hgen
  let F₀ : A → M := fun a => κ ^ n a • f ⟨ν ^ n a • a, hn a⟩
  have hF₀ : ∀ (a : A) (N : ℕ) (h : ν ^ N • a ∈ L), F₀ a = κ ^ N • f ⟨ν ^ N • a, h⟩ := by
    intro a N h
    rw [← hind a N h (n a)]
    refine (hind a (n a) (hn a) N).symm.trans ?_
    have : ∀ (i j : ℕ) (hi : ν ^ i • a ∈ L) (hj : ν ^ j • a ∈ L), i = j →
        κ ^ i • f ⟨ν ^ i • a, hi⟩ = κ ^ j • f ⟨ν ^ j • a, hj⟩ := by
      rintro i _ hi hj rfl
      rfl
    exact this _ _ _ _ (add_comm _ _)
  have hadd : ∀ a b, F₀ (a + b) = F₀ a + F₀ b := by
    intro a b
    have ha := pow_nu_smul_mem hL (le_max_left (n a) (n b)) (hn a)
    have hb := pow_nu_smul_mem hL (le_max_right (n a) (n b)) (hn b)
    rw [hF₀ a _ ha, hF₀ b _ hb, hF₀ (a + b) (max (n a) (n b))
      (by rw [smul_add]; exact L.add_mem ha hb), ← smul_add (κ ^ max (n a) (n b)) (f _) (f _),
      ← map_add]
    exact congrArg (fun y => κ ^ (max (n a) (n b)) • f y) (Subtype.ext (smul_add _ _ _))
  have hm1 : ∀ a, F₀ ((T (-1) : ℤ[T;T⁻¹]) • a) = (T (-1) : ℤ[T;T⁻¹]) • F₀ a := by
    intro a
    let y : L := ⟨ν ^ n a • a, hn a⟩
    have e : ν ^ (n a + 1) • (T (-1) : ℤ[T;T⁻¹]) • a = -(w • w • (y : A)) := by
      show ν ^ (n a + 1) • (T (-1) : ℤ[T;T⁻¹]) • a = -(w • w • ν ^ n a • a)
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← neg_smul, ← sub_eq_zero, ← sub_smul]
      have e' : ν ^ (n a + 1) * T (-1) - -(w * w * ν ^ n a) =
          ν ^ n a * T (-1) * w * (1 - (1 - T 1) * w) := by
        simp only [ν]
        linear_combination (-(w * w * (w * (1 - w)) ^ n a)) * hT
      rw [mul_assoc w w, ← mul_assoc] at *
      rw [e', mul_smul, sub_smul, one_smul, hw, sub_self, smul_zero]
    rw [hF₀ _ (n a + 1) (by rw [e]; exact L.neg_mem (hL _ (hL _ y.2)))]
    have e2 : (⟨_, (by rw [e]; exact L.neg_mem (hL _ (hL _ y.2)) :
        ν ^ (n a + 1) • (T (-1) : ℤ[T;T⁻¹]) • a ∈ L)⟩ : L) =
          -⟨w • w • (y : A), hL _ (hL _ y.2)⟩ := Subtype.ext e
    rw [e2, map_neg, smul_neg, ← neg_smul, show F₀ a = κ ^ n a • f y from rfl, hf2 y]
    generalize f ⟨w • w • (y : A), _⟩ = z
    rw [← mul_smul, ← mul_smul]
    congr 1
    simp only [κ, pow_succ]
    ring
  have hTn : ∀ (m : ℤ) (a : A), F₀ ((T m : ℤ[T;T⁻¹]) • a) = (T m : ℤ[T;T⁻¹]) • F₀ a := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      intro a
      have h1 := hm1 ((T ((k : ℤ) + 1) : ℤ[T;T⁻¹]) • a)
      rw [← mul_smul, ← T_add, neg_add_cancel_comm_assoc, ih] at h1
      rw [← one_smul ℤ[T;T⁻¹] (F₀ _), ← T_zero, ← add_neg_cancel (1 : ℤ), T_add, mul_smul, ← h1,
        ← mul_smul, ← T_add, add_comm]
    | pred k ih =>
      intro a
      rw [show (T (-(k : ℤ) - 1) : ℤ[T;T⁻¹]) = T (-1) * T (-k) by
        rw [← T_add, add_comm, sub_eq_add_neg], mul_smul, mul_smul, hm1, ih]
  let φ : A →+ M := AddMonoidHom.mk' F₀ hadd
  let F : A →ₗ[ℤ[T;T⁻¹]] M :=
    { toFun := F₀
      map_add' := hadd
      map_smul' := fun r a => by
        show F₀ (r • a) = r • F₀ a
        induction r using LaurentPolynomial.induction_on' generalizing a with
        | add p q hp hq => rw [add_smul, hadd, hp, hq, add_smul]
        | C_mul_T m c =>
          rw [mul_smul, mul_smul, eq_intCast C, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
            ← hTn]
          exact map_zsmul φ c _ }
  refine ⟨F, fun x => ?_, fun G hG => LinearMap.ext fun a => ?_⟩
  · show F₀ (x : A) = f x
    rw [hF₀ (x : A) 0 (by simpa using x.2), pow_zero, one_smul]
    exact congrArg f (Subtype.ext (by simp))
  · show G a = κ ^ n a • f ⟨ν ^ n a • a, hn a⟩
    rw [← hG, ← map_smul, hκν]

end Alexander.Blanchfield
