/-
Lemmas only: the algebra of circles over two elements at the points of a deformation parameter.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Points of the deformed algebra of circles

For a set `σ` of circles let `pointEval σ` put every variable of `(ZMod 2)[T][X_a : a ∈ ι]` equal
to `T` on `σ` and to `0` off it.  The common kernel of the points missing a marked circle `p` is
that of the algebra `X_a ^ 2 = T * X_a`, `X_p = 0`; at `T = 0` it gives the algebra of the
square-free monomials.  The coefficients of a polynomial at `T = 0` are read off sums of its
values over the subsets of a label, so no normal form is needed.

## Main results

* `FarFloer.KhovanovRank.coeff_sum_pointEval`: the differences of the values.
* `FarFloer.KhovanovRank.map_mem_of_forall_pointEval_eq_zero`,
  `FarFloer.KhovanovRank.exists_pointEval_eq_X_mul`: the kernel at `T = 0`.
* `FarFloer.KhovanovRank.coeff_map_eq_of_split`: an element vanishing where two circles have
  different values is a multiple of their sum up to higher terms.
-/

open MvPolynomial Finset Dowlin

namespace FarFloer.KhovanovRank

variable {ι : Type}

/-- The values of the variables at a set of circles. -/
noncomputable def pointEval (σ : ι → Bool) :
    MvPolynomial ι (Polynomial (ZMod 2)) →+* Polynomial (ZMod 2) :=
  eval fun a => if σ a then Polynomial.X else 0

/-- The value at a variable. -/
@[simp]
theorem pointEval_X (σ : ι → Bool) (a : ι) :
    pointEval σ (X a) = if σ a then Polynomial.X else 0 :=
  eval_X a

/-- The value at a constant. -/
@[simp]
theorem pointEval_C (σ : ι → Bool) (c : Polynomial (ZMod 2)) : pointEval σ (C c) = c :=
  eval_C c

/-- The points of renamed variables. -/
theorem pointEval_rename {E : Type} (f : E → ι) (σ : ι → Bool)
    (q : MvPolynomial E (Polynomial (ZMod 2))) :
    pointEval σ (rename f q) = pointEval (σ ∘ f) q :=
  eval_rename f _ q

variable [Fintype ι]

/-- The value of a monomial. -/
theorem pointEval_monomial (σ : ι → Bool) (m : ι →₀ ℕ) (c : Polynomial (ZMod 2)) :
    pointEval σ (monomial m c) =
      if ∀ a, m a ≠ 0 → σ a = true then c * Polynomial.X ^ ∑ a, m a else 0 := by
  rw [pointEval, eval_monomial, Finsupp.prod_fintype _ _ fun a => pow_zero _]
  split_ifs with h
  · rw [← prod_pow_eq_pow_sum]
    congr 1
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : m a = 0
    · simp [ha]
    · simp [h a ha]
  · push Not at h
    obtain ⟨a, ha, hσ⟩ := h
    rw [prod_eq_zero (mem_univ a) (by simp [Bool.eq_false_iff.2 hσ, ha]), mul_zero]

/-- **The differences of the values.**  The sum of the values at the subsets of a label vanishes
below the degree of the label, where its coefficient is that of the square-free monomial. -/
theorem coeff_sum_pointEval [DecidableEq ι] (q : MvPolynomial ι (Polynomial (ZMod 2)))
    (ℓ : ι → Bool) {j : ℕ} (hj : j ≤ ∑ a, (ℓ a).toNat) :
    (∑ σ ∈ univ.filter fun σ : ι → Bool => ∀ a, σ a ≤ ℓ a, pointEval σ q).coeff j =
      if j = ∑ a, (ℓ a).toNat then (coeff (labelExp ℓ) q).coeff 0 else 0 := by
  induction q using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, sum_add_distrib, Polynomial.coeff_add, coeff_add, hf, hg]
    split_ifs <;> simp
  | monomial m c =>
    rw [coeff_monomial]
    by_cases hfull : ∀ a, m a ≠ 0 ↔ ℓ a = true
    · -- only the label itself contributes
      rw [sum_eq_single ℓ, pointEval_monomial, if_pos fun a => (hfull a).1]
      · have hle : ∀ a, (ℓ a).toNat ≤ m a := fun a => by
          cases hl : ℓ a with
          | false => simp
          | true => simpa [Nat.one_le_iff_ne_zero] using (hfull a).2 hl
        have hsum : ∑ a, (ℓ a).toNat ≤ ∑ a, m a := sum_le_sum fun a _ => hle a
        rw [Polynomial.coeff_mul_X_pow']
        by_cases hm : m = labelExp ℓ
        · subst hm
          simp only [labelExp_apply, if_pos]
          rcases hj.lt_or_eq with h | h
          · simp [h.ne, not_le.2 h]
          · simp [h]
        · rw [if_neg hm, Polynomial.coeff_zero, ite_self, if_neg]
          intro hd
          refine hm (Finsupp.ext fun a => ?_)
          have hsum' : ∑ a, (ℓ a).toNat = ∑ a, m a := le_antisymm hsum (hd.trans hj)
          exact ((sum_eq_sum_iff_of_le fun a _ => hle a).1 hsum' a (mem_univ a)).symm
      · intro σ hσ hne
        rw [pointEval_monomial, if_neg]
        intro h
        refine hne (le_antisymm (mem_filter.1 hσ).2 fun a => ?_)
        cases hl : ℓ a with
        | false => exact Bool.false_le _
        | true => rw [h a ((hfull a).2 hl)]
      · simp
    · -- the contributions cancel in pairs
      rw [if_neg fun hm : m = labelExp ℓ => hfull fun a => by
        subst hm; cases h : ℓ a <;> simp [h],
        Polynomial.coeff_zero, ite_self]
      suffices h0 : ∑ σ ∈ univ.filter (fun σ : ι → Bool => ∀ a, σ a ≤ ℓ a),
          pointEval σ (monomial m c) = 0 by
        rw [h0, Polynomial.coeff_zero]
      by_cases hsub : ∀ a, m a ≠ 0 → ℓ a = true
      · obtain ⟨a, hℓa, hma⟩ : ∃ a, ℓ a = true ∧ m a = 0 := by
          by_contra h
          push Not at h
          exact hfull fun a => ⟨hsub a, h a⟩
        refine sum_involution (fun σ _ => Function.update σ a (!σ a)) (fun σ _ => ?_)
          (fun σ _ _ h => by simpa using congrFun h a) (fun σ hσ => ?_) fun σ _ => ?_
        · have he : pointEval (Function.update σ a (!σ a)) (monomial m c) =
              pointEval σ (monomial m c) := by
            rw [pointEval_monomial, pointEval_monomial]
            refine if_congr (forall_congr' fun b => ?_) rfl rfl
            rcases eq_or_ne b a with rfl | hb
            · simp [hma]
            · rw [Function.update_of_ne hb]
          rw [he, CharTwo.add_self_eq_zero]
        · refine mem_filter.2 ⟨mem_univ _, fun b => ?_⟩
          rcases eq_or_ne b a with rfl | hb
          · rw [hℓa]; exact Bool.le_true _
          · rw [Function.update_of_ne hb]; exact (mem_filter.1 hσ).2 b
        · simp
      · refine sum_eq_zero fun σ hσ => ?_
        rw [pointEval_monomial, if_neg]
        exact fun h => hsub fun a ha => Bool.eq_true_of_true_le ((h a ha) ▸ (mem_filter.1 hσ).2 a)

variable {p : ι}

omit [Fintype ι] in
/-- The labels missing the marked circle have only subsets that miss it. -/
theorem apply_eq_false_of_le {σ ℓ : ι → Bool} (hσ : σ ≤ ℓ) (hℓ : ℓ p = false) : σ p = false :=
  Bool.eq_false_of_le_false (hℓ ▸ hσ p)

/-- **An element vanishing at all points vanishes in the square-free algebra.** -/
theorem map_mem_of_forall_pointEval_eq_zero {q : MvPolynomial ι (Polynomial (ZMod 2))}
    (h : ∀ σ : ι → Bool, σ p = false → pointEval σ q = 0) :
    map Polynomial.constantCoeff q ∈ squareIdeal (ZMod 2) ι ⊔ Ideal.span {X p} := by
  classical
  rw [mem_sup_span_X_iff]
  intro ℓ hℓ
  have h' := coeff_sum_pointEval q ℓ le_rfl
  rw [sum_eq_zero fun σ (hσ : σ ∈ univ.filter fun σ : ι → Bool => ∀ a, σ a ≤ ℓ a) =>
    h σ (apply_eq_false_of_le (mem_filter.1 hσ).2 hℓ),
    Polynomial.coeff_zero, if_pos rfl] at h'
  rw [coeff_map, Polynomial.constantCoeff_apply, ← h']

omit [Fintype ι] in
/-- **An element vanishing in the square-free algebra is `T` times another at all points.** -/
theorem exists_pointEval_eq_X_mul {q : MvPolynomial ι (Polynomial (ZMod 2))}
    (h : map Polynomial.constantCoeff q ∈ squareIdeal (ZMod 2) ι ⊔ Ideal.span {X p}) :
    ∃ q' : MvPolynomial ι (Polynomial (ZMod 2)), ∀ σ : ι → Bool, σ p = false →
      pointEval σ q = Polynomial.X * pointEval σ q' := by
  -- such elements are those with constant part in an ideal
  have hT : ∃ q'' : MvPolynomial ι (Polynomial (ZMod 2)),
      q = map Polynomial.C (map Polynomial.constantCoeff q) + C Polynomial.X * q'' := by
    clear h
    induction q using MvPolynomial.induction_on' with
    | monomial m c =>
      refine ⟨monomial m c.divX, ?_⟩
      rw [map_monomial, map_monomial, C_mul_monomial, ← map_add (monomial m),
        Polynomial.constantCoeff_apply, add_comm, Polynomial.X_mul_divX_add]
    | add f g hf hg =>
      obtain ⟨f', hf'⟩ := hf
      obtain ⟨g', hg'⟩ := hg
      refine ⟨f' + g', ?_⟩
      rw [map_add, map_add, mul_add, add_add_add_comm, ← hf', ← hg']
  obtain ⟨q'', hq''⟩ := hT
  suffices hI : ∀ u ∈ squareIdeal (ZMod 2) ι ⊔ Ideal.span {X p},
      ∃ u' : MvPolynomial ι (Polynomial (ZMod 2)), ∀ σ : ι → Bool, σ p = false →
        pointEval σ (map Polynomial.C u) = Polynomial.X * pointEval σ u' by
    obtain ⟨u', hu'⟩ := hI _ h
    refine ⟨u' + q'', fun σ hσ => ?_⟩
    conv_lhs => rw [hq'']
    rw [map_add, map_add, map_mul, pointEval_C, hu' σ hσ, mul_add]
  intro u hu
  rw [squareIdeal, ← Ideal.span_union] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a, b⟩, rfl⟩ | hx
    · refine ⟨X a + X b, fun σ _ => ?_⟩
      simp only [map_sub, map_pow, map_X, map_add, pointEval_X]
      cases σ a <;> cases σ b <;> simp [CharTwo.add_self_eq_zero, CharTwo.sub_eq_add, sq]
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨0, fun σ hσ => by simp [hσ]⟩
  | zero => exact ⟨0, fun σ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', fun σ hσ => by
      rw [map_add, map_add, map_add, hx' σ hσ, hy' σ hσ, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨x', hx'⟩ := hx
    exact ⟨map Polynomial.C r * x', fun σ hσ => by
      rw [smul_eq_mul, map_mul, map_mul, map_mul, hx' σ hσ, mul_left_comm]⟩

/-- The constant coefficient is the constant part of the value off all circles. -/
theorem coeff_map_labelExp_bot (q : MvPolynomial ι (Polynomial (ZMod 2))) :
    coeff (labelExp fun _ => false) (map Polynomial.constantCoeff q) =
      (pointEval (fun _ => false) q).coeff 0 := by
  classical
  have h := coeff_sum_pointEval q (fun _ => false) (j := 0) (Nat.zero_le _)
  rw [sum_eq_single fun _ => false] at h
  · rw [coeff_map, Polynomial.constantCoeff_apply, h, if_pos (by simp)]
  · exact fun σ hσ hne =>
      absurd (funext fun a => Bool.eq_false_of_le_false ((mem_filter.1 hσ).2 a)) hne
  · simp

/-- The subsets of one circle. -/
theorem sum_filter_le_single [DecidableEq ι] {M : Type*} [AddCommMonoid M] (f : (ι → Bool) → M)
    (a : ι) : ∑ σ ∈ univ.filter (fun σ : ι → Bool => ∀ x, σ x ≤ decide (x = a)), f σ =
      f (fun _ => false) + f fun x => decide (x = a) := by
  rw [← sum_pair fun h : (fun _ => false) = (fun x => decide (x = a)) => by
    simpa using congrFun h a]
  refine sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hσ
    have hoff : ∀ x, x ≠ a → σ x = false := fun x hx =>
      Bool.eq_false_of_le_false (by simpa [hx] using hσ x)
    cases hσa : σ a with
    | false =>
      refine Or.inl (funext fun x => ?_)
      rcases eq_or_ne x a with rfl | hx
      exacts [hσa, hoff x hx]
    | true =>
      refine Or.inr (funext fun x => ?_)
      rcases eq_or_ne x a with rfl | hx
      · simp [hσa]
      · simp [hx, hoff x hx]
  · rintro (rfl | rfl)
    exacts [fun _ => Bool.false_le _, fun _ => le_rfl]

/-- The coefficient of a variable is a difference of two values. -/
theorem coeff_map_labelExp_single [DecidableEq ι] (q : MvPolynomial ι (Polynomial (ZMod 2)))
    (a : ι) :
    coeff (labelExp fun x => decide (x = a)) (map Polynomial.constantCoeff q) =
      (pointEval (fun _ => false) q).coeff 1 + (pointEval (fun x => decide (x = a)) q).coeff 1 := by
  have hsum : ∑ x, (decide (x = a)).toNat = 1 := by
    rw [Fintype.sum_eq_single a] <;> simp +contextual
  have h := coeff_sum_pointEval q (fun x => decide (x = a)) (j := 1) (by rw [hsum])
  rw [sum_filter_le_single, Polynomial.coeff_add,
    if_pos hsum.symm] at h
  rw [coeff_map, Polynomial.constantCoeff_apply, h]

/-- The linear parts of the values are additive over two circles. -/
theorem coeff_one_pointEval_pair [DecidableEq ι] (q : MvPolynomial ι (Polynomial (ZMod 2)))
    {a b : ι} (hab : a ≠ b) :
    (pointEval (fun _ => false) q).coeff 1 + (pointEval (fun x => decide (x = a)) q).coeff 1 +
      ((pointEval (fun x => decide (x = b)) q).coeff 1 +
        (pointEval (fun x => decide (x = a ∨ x = b)) q).coeff 1) = 0 := by
  set ℓ : ι → Bool := fun x => decide (x = a ∨ x = b) with hℓ
  have hsum : ∑ x, (ℓ x).toNat = 2 := by
    rw [Fintype.sum_eq_add a b hab] <;> simp +contextual [hℓ]
  have h := coeff_sum_pointEval q ℓ (j := 1) (by omega)
  rw [if_neg (by omega)] at h
  have hfil : (univ.filter fun σ : ι → Bool => ∀ a, σ a ≤ ℓ a) =
      {fun _ => false, fun x => decide (x = a), fun x => decide (x = b), ℓ} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hσ
      have hoff : ∀ x, x ≠ a → x ≠ b → σ x = false := fun x hxa hxb =>
        Bool.eq_false_of_le_false (by simpa [hℓ, hxa, hxb] using hσ x)
      have key : ∀ f : ι → Bool, σ a = f a → σ b = f b →
          (∀ x, x ≠ a → x ≠ b → f x = false) → σ = f := fun f ha hb hf => funext fun x => by
        by_cases hxa : x = a
        · subst hxa; exact ha
        by_cases hxb : x = b
        · subst hxb; exact hb
        rw [hoff x hxa hxb, hf x hxa hxb]
      cases ha : σ a <;> cases hb : σ b
      · exact Or.inl (key _ ha hb fun _ _ _ => rfl)
      · exact Or.inr (Or.inr (Or.inl (key _ (by simp [ha, hab]) (by simp [hb])
          fun x _ hx => by simp [hx])))
      · exact Or.inr (Or.inl (key _ (by simp [ha]) (by simp [hb, hab.symm])
          fun x hx _ => by simp [hx]))
      · exact Or.inr (Or.inr (Or.inr (key _ (by simp [hℓ, ha]) (by simp [hℓ, hb])
          fun x hxa hxb => by simp [hℓ, hxa, hxb])))
    · rintro (rfl | rfl | rfl | rfl) <;> intro x
      · exact Bool.false_le _
      · rcases eq_or_ne x a with rfl | hx <;> simp [*]
      · rcases eq_or_ne x b with rfl | hx <;> simp [*]
      · exact le_rfl
  have d1 : (fun _ => false : ι → Bool) ∉
      ({fun x => decide (x = a), fun x => decide (x = b), ℓ} : Finset (ι → Bool)) := by
    simp only [mem_insert, mem_singleton]
    rintro (h' | h' | h')
    · simpa using congrFun h' a
    · simpa using congrFun h' b
    · simpa [hℓ] using congrFun h' a
  have d2 : (fun x => decide (x = a)) ∉
      ({fun x => decide (x = b), ℓ} : Finset (ι → Bool)) := by
    simp only [mem_insert, mem_singleton]
    rintro (h' | h')
    · simpa [hab] using congrFun h' a
    · simpa [hℓ, hab.symm] using congrFun h' b
  have d3 : (fun x => decide (x = b)) ≠ ℓ := fun h' => by
    simpa [hℓ, hab] using congrFun h' a
  rw [hfil, sum_insert d1, sum_insert d2, sum_pair d3] at h
  simp only [Polynomial.coeff_add] at h
  linear_combination h

/-- **An element of a split**: if it vanishes where the circles `a ≠ b` have different values,
its constant coefficient is zero and its linear part is the sum of `a` and `b` times the linear
part of its value off all circles. -/
theorem coeff_map_eq_of_split [DecidableEq ι] {q : MvPolynomial ι (Polynomial (ZMod 2))}
    {a b : ι} (hab : a ≠ b) (hbp : b ≠ p)
    (h : ∀ σ : ι → Bool, σ p = false → σ a ≠ σ b → pointEval σ q = 0) :
    (pointEval (fun _ => false) q).coeff 0 = 0 ∧
      ∀ x, x ≠ p → coeff (labelExp fun y => decide (y = x)) (map Polynomial.constantCoeff q) =
        if x = a ∨ x = b then (pointEval (fun _ => false) q).coeff 1 else 0 := by
  have hb := h (fun y => decide (y = b)) (by simp [hbp.symm]) (by simp [hab])
  refine ⟨?_, fun x hxp => ?_⟩
  · rw [show (pointEval (fun _ => false) q).coeff 0 =
      (pointEval (fun y => decide (y = b)) q).coeff 0 from ?_, hb, Polynomial.coeff_zero]
    rw [← coeff_map_labelExp_bot]
    have h0 := coeff_sum_pointEval q (fun y => decide (y = b)) (j := 0) (Nat.zero_le _)
    rw [if_neg (by rw [Fintype.sum_eq_single b] <;> simp +contextual)] at h0
    rw [sum_filter_le_single, Polynomial.coeff_add] at h0
    rw [coeff_map_labelExp_bot]
    exact CharTwo.add_eq_zero.1 h0
  · rw [coeff_map_labelExp_single]
    by_cases hxab : x = a ∨ x = b
    · rw [if_pos hxab, h (fun y => decide (y = x)) (by simp [hxp.symm]), Polynomial.coeff_zero,
        add_zero]
      rcases hxab with rfl | rfl
      · simp [hab.symm]
      · simp [hab]
    · rw [if_neg hxab]
      push Not at hxab
      have hpair := coeff_one_pointEval_pair q hxab.2
      rw [hb, h (fun y => decide (y = x ∨ y = b)) (by simp [hxp.symm, hbp.symm])
        (by simp [hxab.1.symm, hab]), Polynomial.coeff_zero, add_zero, add_zero] at hpair
      exact hpair

end FarFloer.KhovanovRank
