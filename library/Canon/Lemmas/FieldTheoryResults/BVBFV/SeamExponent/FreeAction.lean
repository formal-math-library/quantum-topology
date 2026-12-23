/-
Exponentials of quadratic functions of residual coordinates in a pairing along a seam.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.SlotRight
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Stripped

/-!
# Free actions in a pairing along a seam

The exponential of a quadratic function of the residual coordinates of one of two pieces comes out
of their pairing along a seam.  Products of series with exponents have the sum of these as exponent.
So the exponent of the pairing of two states is the sum of the free actions and of the exponent of
the pairing of their sums over graphs.

## Main results

* `FieldTheoryResults.BVBFV.HasExponent.mul`: exponents add up.
* `BVBFV.IsSeriesSeamPairing.exp_mul_left`, `BVBFV.IsSeriesSeamPairing.exp_mul_right`
* `FieldTheoryResults.BVBFV.hasExponent_of_graphSum`: **the exponent of the pairing of two states.**

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section General

variable {V W : GradedSpace.{0}} {p : V.Point → Prop} {A A' F F' : List V.Point → StateRing}

/-- A multiple. -/
theorem HasShortLists.smul {f : List V.Point → StateRing} (hf : HasShortLists p f)
    (c : StateRing) : HasShortLists p (c • f) := fun K l => by
  choose B hB using fun i => hf i l
  refine ⟨∑ i ∈ Finset.range (K + 1), B i, fun res hres h => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [hB x.2 res hres (lt_of_le_of_lt (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega))) h),
    mul_zero]

/-- A multiple has the same exponent. -/
theorem HasExponent.smul (h : HasExponent p A F) (c : StateRing) : HasExponent p A (c • F) where
  __ := h
  factor := by
    obtain ⟨R, hR, hs, h0, rfl⟩ := h.factor
    refine ⟨c • R, Submodule.smul_mem _ _ hR, hs.smul c, fun l hl hp => ?_,
      (_root_.BVBFV.mul_smul' c (exp A) R).symm⟩
    have h1 := h0 l hl hp
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h1 ⊢
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h1, mul_zero]

/-- **Exponents of products add up.** -/
theorem HasExponent.mul (h' : HasExponent p A' F') (h : HasExponent p A F) :
    HasExponent p (A' + A) (BVBFV.mul F' F) where
  mem := add_mem h'.mem h.mem
  eq_zero l hl := by rw [Pi.add_apply, h'.eq_zero l hl, h.eq_zero l hl, add_zero]
  hasDegree l hl := by rw [Pi.add_apply, h'.hasDegree l hl, h.hasDegree l hl, add_zero]
  real x y := add_mem (h'.real x y) (h.real x y)
  unmarked x y hx := by rw [Pi.add_apply, h'.unmarked x y hx, h.unmarked x y hx, add_zero]
  factor := by
    obtain ⟨R', hR', hs', h0', rfl⟩ := h'.factor
    obtain ⟨R, hR, hs, h0, rfl⟩ := h.factor
    refine ⟨BVBFV.mul R' R, mul_mem hR' hR, hs'.mul hs, fun l hl hp => ?_, ?_⟩
    · rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0 h0' ⊢
      rw [BVBFV.mul, map_list_sum, List.map_map]
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      have h2 : s.1 ≠ [] ∨ s.2.1 ≠ [] := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
        exact (mem_or_mem_of_mem_splits hs hx).imp List.ne_nil_of_mem List.ne_nil_of_mem
      rw [Function.comp_apply, map_mul, map_mul]
      rcases h2 with h2 | h2
      · rw [h0' _ h2 fun x hx => hp x (mem_of_mem_splits_fst hs x hx), zero_mul, mul_zero]
      · rw [h0 _ h2 fun x hx => hp x (mem_of_mem_splits_snd hs x hx), mul_zero, mul_zero]
    · rw [exp_add h'.twist_eq h.twist_eq, mul_assoc', mul_assoc', ← mul_assoc' R',
        ← mul_comm_of_even (twist_exp h.twist_eq) R', mul_assoc']

/-- The exponential of a function with the properties of an exponent has it as exponent. -/
theorem hasExponent_exp (hmem : A ∈ formalFunctions V StateRing) (h0 : ∀ l, l.length ≠ 2 → A l = 0)
    (hd : HasDegree 0 A) (hreal : ∀ x y, A [x, y] ∈ LinearMap.range actionCoeff)
    (hp : ∀ x y, ¬ p x → A [x, y] = 0) : HasExponent p A (exp A) where
  mem := hmem
  eq_zero := h0
  hasDegree := hd
  real := hreal
  unmarked := hp
  factor := ⟨one, one_mem, hasShortLists_of_length 0 fun l hl => if_neg hl.ne', fun l hl _ => by
    rw [one, if_neg fun h => hl (List.length_eq_zero_iff.1 h), map_zero], (mul_one' _).symm⟩

/-- An exponent vanishes on lists with an unmarked entry. -/
theorem HasExponent.eq_zero_of_unmarked (h : HasExponent p A F) {l : List V.Point}
    (hl : ∃ x ∈ l, ¬ p x) : A l = 0 := by
  by_cases h2 : l.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨z, hz, hz'⟩ := hl
    rcases List.mem_pair.1 hz with rfl | rfl
    · exact h.unmarked z y hz'
    · exact (h.mem.2.2 [] [] x z).trans ((congrArg _ (h.unmarked z x hz')).trans (mul_zero _))
  · exact h.eq_zero l h2

/-- The exponential of an exponent does not depend on unmarked variables. -/
theorem HasExponent.insertion_exp_eq_zero (h : HasExponent p A F) {x : V.Point} (hx : ¬ p x) :
    insertion x (exp A) = 0 :=
  funext fun l => exp_eq_zero_of_marked (p := fun x => ¬ p x) (fun _ => h.eq_zero_of_unmarked)
    (x :: l) ⟨x, List.mem_cons_self, hx⟩

/-- The exponential of an exponent is free of the vertex variable. -/
theorem HasExponent.exp_mem_range (h : HasExponent p A F) (l : List V.Point) :
    exp A l ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := by
  refine QuantisationTheory.BVBFV.exp_mem_range (fun k => ?_) l
  by_cases h2 : k.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨t, ht⟩ := h.real x y
    exact ⟨_, (actionCoeff_apply t).symm.trans ht⟩
  · exact ⟨0, (map_zero _).trans (h.eq_zero k h2).symm⟩

/-- A restricted functional does not depend on a variable without image. -/
theorem insertion_comap_eq_zero {L : GradedMap W V 0} {E : List V.Point → StateRing}
    (hE : E ∈ formalFunctionals V StateRing) {x : W.Point} (hx : ∀ y ∈ L.apply x, y.2 = 0) :
    insertion x (comap L E) = 0 := by
  funext l
  rw [insertion, comap_cons]
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
  exact formal_zero hE (hx y hy) k

/-- Variables on which the first factor does not depend stand in the second. -/
theorem mul_append_of_insertion {E : List V.Point → StateRing} (hE : ∀ b, twist b E = E)
    {l : List V.Point} (hl : ∀ x ∈ l, insertion x E = 0) (f : List V.Point → StateRing)
    (k : List V.Point) : BVBFV.mul E f (l ++ k) = BVBFV.mul E (fun k => f (l ++ k)) k := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    rw [List.cons_append, mul_cons, hx, zero_mul', hE]
    exact (zero_add _).trans (ih hl _)

/-- **The product with a restricted functional** on variables with one image, followed by variables
without image. -/
theorem mul_comap_map_append {L : GradedMap W V 0} {e : V.Point → W.Point}
    (he : ∀ v, W.degree (e v).1 = V.degree v.1) {l : List V.Point}
    (hl : ∀ v ∈ l, L.apply (e v) = [v]) {k : List W.Point} (hk : ∀ x ∈ k, ∀ y ∈ L.apply x, y.2 = 0)
    {E : List V.Point → StateRing} (hE : E ∈ formalFunctionals V StateRing)
    (f : List W.Point → StateRing) :
    BVBFV.mul (comap L E) f (l.map e ++ k) = BVBFV.mul E (fun m => f (m.map e ++ k)) l := by
  induction l generalizing E f with
  | nil =>
    rw [List.map_nil, List.nil_append, mul_nil]
    induction k generalizing E f with
    | nil => rw [mul_nil, comap_nil]; rfl
    | cons x k ih =>
      obtain ⟨hx, hk⟩ := List.forall_mem_cons.1 hk
      rw [mul_cons, insertion_comap_eq_zero hE hx, zero_mul', ← comap_twist]
      refine (zero_add _).trans ((ih hk (twist_mem hE _) (insertion x f)).trans ?_)
      simp [twist, insertion, GradedSpace.listDegree]
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.forall_mem_cons.1 hl
    have h : insertion (e v) (comap L E) = comap L (insertion v E) := funext fun m => by
      rw [insertion, comap_cons, hv, List.map_singleton, List.sum_singleton]
    rw [List.map_cons, List.cons_append, mul_cons, mul_cons, ← comap_twist, he, h,
      ih hl (insertion_mem hE v), ih hl (twist_mem hE _)]
    rfl

/-- **A product with a fixed even functional** that is free of the vertex variable is a combination
of values. -/
theorem isConstantCombination_mul {E : List V.Point → StateRing} (hd : HasDegree 0 E)
    (hE : ∀ l, E l ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) {l : List V.Point}
    (hl : ∀ x ∈ l, p x) :
    IsConstantCombination p (V.listDegree l) fun f => BVBFV.mul E f l := by
  refine IsConstantCombination.list_sum _ fun s hs => ?_
  by_cases h : E s.1 = 0
  · simpa [h] using isConstantCombination_zero
  have hs' := (length_and_degree_of_mem_splits hs).2
  rw [show _ = (0 : ℤ) from not_not.1 fun h' => h (hd s.1 h'), zero_add] at hs'
  simp only [← mul_assoc]
  exact IsConstantCombination.const_mul (φ := fun f => f s.2.1)
    ⟨[(1, s.2.1)], by simpa using ⟨fun x hx => hl x (mem_of_mem_splits_snd hs x hx), hs'⟩,
      fun f => by simp⟩ (Subring.mul_mem _ (sign_mem_range hs) (hE _))

end General

section Seam

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι ρ₁ ρ₂ : Type}
  [Fintype ι] {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
  {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
  {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}

omit [Fintype ι] in
/-- The variables of the first piece keep their degrees. -/
theorem degree_leftOuter (x : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point) :
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).degree (leftOuter G x).1 =
      (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).degree x.1 := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, t⟩ := x <;> rfl

/-- **The pairing along the seam commutes with finite combinations** of values at variables of the
first piece. -/
theorem isFieldIntegral_combination_left (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (hc : ∀ x ∈ c, IsOffSeam G.seam₂ x) {d : ℤ}
    {φ : (List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing) → StateRing}
    (hφ : IsConstantCombination (IsOffSeam G.seam₁) d φ) :
    IsFieldIntegral G (fun _ i _ β => φ fun a => Ψ₂ (sideVariables deg₂ false i β ++ a))
      (fieldSeries true Ψ₁ c) d (φ fun a => F (a.map (leftOuter G) ++ c.map (rightOuter G))) := by
  obtain ⟨hF, hF'⟩ := isSeriesSeamPairing_iff_outer.1 hF
  obtain ⟨xs, hxs, hφ⟩ := hφ
  simp only [hφ]
  exact IsFieldIntegral.list_sum_left xs (·.1) (v := fun x => fieldSeries false Ψ₂ x.2)
    (d' := fun x => GradedSpace.listDegree _ x.2) (fun x hx _ =>
      ⟨isSeamIntegral_iff.1 (hF' x.2 c (hxs x hx).1 hc), by simp [(hxs x hx).2]⟩)
    (isSeamIntegral_iff.1 (hF' [] c (by simp) hc)).hasKernelsRight fun k i p β _ => rfl

/-- **The exponential of a quadratic function of residual coordinates of the first piece** comes out
of the pairing along the seam. -/
theorem _root_.BVBFV.IsSeriesSeamPairing.exp_mul_left (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {A F' : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    (hA : HasExponent (fun x => Sum.isLeft x.1) A F') :
    IsSeriesSeamPairing G (BVBFV.mul (exp A) Ψ₂) Ψ₁
      (BVBFV.mul (comap (variableOnFirst G deg₂ deg₁ ι) (exp A)) F) := by
  have hE := exp_mem hA.mem
  refine isSeriesSeamPairing_iff_outer.2 ⟨mul_mem (comap_mem _ hE) h.1, fun a c ha hc =>
    isSeamIntegral_iff.2 ?_⟩
  rw [mul_comap_map_append degree_leftOuter (fun v hv =>
    (apply_of_inl (isOuterVariable_inl_iff.2 ⟨ha v hv, rfl⟩)).1) (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact (apply_of_inr (isOuterVariable_inr_iff.2 ⟨hc v hv, rfl⟩)).1) hE]
  rw [show fieldSeries false (BVBFV.mul (exp A) Ψ₂) a = fun _ i _ β => BVBFV.mul (exp A)
    (fun k => Ψ₂ (sideVariables deg₂ false i β ++ k)) a from funext fun k => funext fun i =>
      funext fun p => funext fun β => mul_append_of_insertion (twist_exp hA.twist_eq)
        (fun x hx => by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
          exact hA.insertion_exp_eq_zero Bool.false_ne_true) Ψ₂ a]
  exact isFieldIntegral_combination_left h hc
    (isConstantCombination_mul hA.hasDegree.exp hA.exp_mem_range ha)

/-- **The exponential of a quadratic function of residual coordinates of the second piece** comes
out of the pairing along the seam. -/
theorem _root_.BVBFV.IsSeriesSeamPairing.exp_mul_right (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {A F' : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hA : HasExponent (fun x => Sum.isLeft x.1) A F') :
    IsSeriesSeamPairing G Ψ₂ (BVBFV.mul (exp A) Ψ₁)
      (BVBFV.mul (comap (variableOnSecond G deg₂ deg₁ ι) (exp A)) F) := by
  have hE := exp_mem hA.mem
  have hx : ∀ b, twist b (comap (variableOnSecond G deg₂ deg₁ ι) (exp A)) =
      comap (variableOnSecond G deg₂ deg₁ ι) (exp A) := fun b => by
    rw [← comap_twist, twist_exp hA.twist_eq]
  refine isSeriesSeamPairing_iff_outer.2 ⟨mul_mem (comap_mem _ hE) h.1, fun a c ha hc =>
    isSeamIntegral_iff.2 ?_⟩
  have h' := mul_comap_map_append (L := variableOnSecond G deg₂ deg₁ ι) degree_rightOuter
    (fun v hv => (apply_of_inr (isOuterVariable_inr_iff.2 ⟨hc v hv, rfl⟩)).2) (k := []) (by simp) hE
    fun k => F (a.map (leftOuter G) ++ k)
  simp only [List.append_nil] at h'
  rw [mul_append_of_insertion hx (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact insertion_comap_eq_zero hE (apply_of_inl (isOuterVariable_inl_iff.2 ⟨ha v hv, rfl⟩)).2),
    h']
  rw [show fieldSeries true (BVBFV.mul (exp A) Ψ₁) c = fun _ i _ β => BVBFV.mul (exp A)
    (fun k => Ψ₁ (sideVariables deg₁ true i β ++ k)) c from funext fun k => funext fun i =>
      funext fun p => funext fun β => mul_append_of_insertion (twist_exp hA.twist_eq)
        (fun x hx => by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
          exact hA.insertion_exp_eq_zero Bool.false_ne_true) Ψ₁ c]
  exact isFieldIntegral_combination h ha
    (isConstantCombination_mul hA.hasDegree.exp hA.exp_mem_range hc)

end Seam

section States

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The exponential of the free action has the free action as exponent. -/
theorem hasExponent_exp_residualAction {P : PolarisedManifold n} (W : ResidualSpace P) :
    HasExponent (fun x => Sum.isLeft x.1) (W.residualAction (ι := ι)) (exp W.residualAction) := by
  refine hasExponent_exp (residualAction_mem W) (residualAction_eq_zero W)
    (hasDegree_residualAction W) (fun x y => ?_) fun x y hx => ?_
  · obtain ⟨x | x, v⟩ := x
    · obtain ⟨y | y, w⟩ := y
      · exact ⟨_, (residualAction_pair W x y v w).symm⟩
      · exact ⟨0, (map_zero _).trans (residualAction_inr W y w ⟨_, v⟩).2.symm⟩
    · exact ⟨0, (map_zero _).trans (residualAction_inr W x v y).1.symm⟩
  · obtain ⟨x | x, v⟩ := x
    · exact absurd rfl hx
    · exact (residualAction_inr W x v y).1

/-- **The exponent of the pairing of two states** is the sum of the free actions of both pieces and
of the exponent of the pairing of the sums over graphs. -/
theorem hasExponent_of_graphSum {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}
    {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
    {F₀ F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W₂.deg W₁.deg)).Point → StateRing}
    (h₀ : IsSeriesSeamPairing G (W₂.graphSum V₂) (W₁.graphSum V₁) F₀)
    {A₀ : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W₂.deg W₁.deg)).Point → StateRing}
    (hA : HasExponent (fun x => Sum.isLeft x.1) A₀ F₀)
    {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
    (h₂ : W₂.IsState V₂ Ψ₂) (h₁ : W₁.IsState V₁ Ψ₁) (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) :
    HasExponent (fun x => Sum.isLeft x.1)
      (comap (variableOnFirst G W₂.deg W₁.deg ι) W₂.residualAction +
        (comap (variableOnSecond G W₂.deg W₁.deg ι) W₁.residualAction + A₀)) F := by
  obtain ⟨T₂, -, rfl⟩ := h₂
  obtain ⟨T₁, -, rfl⟩ := h₁
  rw [exponential_freeAction, exponential_freeAction] at hF
  have h := (((h₀.exp_mul_right (hasExponent_exp_residualAction W₁)).smul_right
    (T₁ ^ Fintype.card ι)).exp_mul_left (hasExponent_exp_residualAction W₂)).smul_left
      (T₂ ^ Fintype.card ι)
  rw [hF.eq h]
  exact (((hasExponent_exp_residualAction W₂).comap
    (fun x hx y hy => (isLeft_of_mem_variableOnFirst hy).trans hx)
    fun x hx y hy => isLeft_of_mem_variableOnFirst hy ▸ hx).mul
      ((((hasExponent_exp_residualAction W₁).comap
        (fun x hx y hy => (isLeft_of_mem_variableOnSecond hy).trans hx)
        fun x hx y hy => isLeft_of_mem_variableOnSecond hy ▸ hx).mul hA).smul _)).smul _

end States

end FieldTheoryResults.BVBFV
