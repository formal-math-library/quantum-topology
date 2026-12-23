/-
Tests for the dotted bubbles and the fake bubbles of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.Bubble
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.RankOne

/-!
# Tests for the dotted bubbles and the fake bubbles

The tests are about `KacMoody.U.dottedBubbles` and `KacMoody.U.fakeBubbles` of
`Canon/KacMoody/Bubble.lean`.

* The dotted bubbles are the classes of the diagrams `KacMoody.bubbleCW` and
  `KacMoody.bubbleCCW` that occur in the relations `KacMoody.extendedRel` of `U`, scaled by
  `(c λ i)⁻¹` and `c λ i`, and so are their unscaled forms in every 2-category presented with
  these generators. Without dots they are a
  generating cup followed by a generating cap.
* Their degrees are `2 d_i (1 - ⟨h_i, λ⟩ + m)` (clockwise) and `2 d_i (1 + ⟨h_i, λ⟩ + m)`
  (counterclockwise), so that positivity is about the bubbles of negative degree and
  normalisation about those of degree zero.
* The inverse series of `KacMoody.inverseCoeff` is the inverse in Mathlib's ring of power
  series, on both sides; its coefficients satisfy the recursion `p_0 = 1`,
  `p_n = -∑_{a < n} q_{n-a} p_a`, and over `ℤ` the inverse of `∑ (b + 1) t^b` is `(1 - t)^2`.
* The bubbles of a given degree `2 d_i a` are the classes of the spans of diagrams
  `KacMoody.cwBubble` and `KacMoody.ccwBubble` of the relations of `U`, of degree `2 d_i a`.
  When the number of dots is not negative they are the dotted bubbles. In degree zero they are
  the identity. The infinite Grassmannian relation holds in the degrees in which one of the
  two bubbles is fake: the coefficient of `t^n` in the product of the two series is zero for
  `1 ≤ n ≤ |⟨h_i, λ⟩|`.
* For `sl₂` the clockwise bubbles in the region `1` are not zero, with any number of dots, and
  the clockwise bubble without dots in the region `2` is zero. The counterclockwise bubble of
  degree `2` in the region `1` is fake; it is the negative of the clockwise bubble with one dot
  and is not zero.
-/

namespace KacMoody.Bubble

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Dotted

variable {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The dotted bubbles of `U` are the classes of the diagrams of the bubble relations of `U`,
scaled by `(c λ i)⁻¹` and `c λ i`, and the general forms of these diagrams are their classes in
every 2-category presented with these generators. -/
theorem U_dottedBubbles_eq_bubble (i : I) (lam : X) (m : ℕ) :
    (U.dottedBubbles k α h Q c i lam).1.1 m =
        cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((((c lam i)⁻¹ : kˣ) : k) • bubbleCW k α lam i m)
          (Submodule.smul_mem _ _ (bubbleCW_mem_cells lam i m)) ∧
      (U.dottedBubbles k α h Q c i lam).1.2 m =
        cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((c lam i : k) • bubbleCCW k α lam i m)
          (Submodule.smul_mem _ _ (bubbleCCW_mem_cells lam i m)) ∧
      bubblePair (k := k) (R := R) i lam m =
        (cell _ _ (bubbleCW k α lam i m) (by exact bubbleCW_mem_cells lam i m),
          cell _ _ (bubbleCCW k α lam i m) (by exact bubbleCCW_mem_cells lam i m)) :=
  ⟨rfl, rfl, rfl⟩

/-- Without dots, the clockwise bubble of `U` is the generating cup `1 ⇒ E_i F_i`, divided by
`c λ i`, followed by the generating cap `E_i F_i ⇒ 1`, and the counterclockwise bubble is the
generating cup `1 ⇒ F_i E_i` followed by `c λ i` times the generating cap `F_i E_i ⇒ 1`. -/
theorem U_dottedBubbles_zero (i : I) (lam : X) :
    (U.dottedBubbles k α h Q c i lam).1.1 0 =
        (((c lam i)⁻¹ : kˣ) : k) • (U.lunit k α h Q c i lam ≫ U.counit k α h Q c i lam) ∧
      (U.dottedBubbles k α h Q c i lam).1.2 0 =
        (c lam i : k) • (U.unit k α h Q c i lam ≫ U.lcounit k α h Q c i lam) := by
  constructor
  · rw [U.lunit_eq_cell, U.counit_eq_cell]
    exact congrArg (_ • ·) (cell_congr (by rw [pow_zero, mul_one]))
  · rw [U.unit_eq_cell, U.lcounit_eq_cell]
    exact congrArg (_ • ·) (cell_congr (by rw [pow_zero, mul_one]))

end Dotted

section Series

/-- The inverse series has the constant term one. -/
theorem inverseCoeff_zero {B : Type*} [Ring B] (q : ℕ → B) : inverseCoeff q 0 = 1 := by
  rw [inverseCoeff, PowerSeries.coeff_invOfUnit, if_pos rfl, inv_one, Units.val_one]

/-- The recursion for the coefficients of the inverse series: the coefficient of `t^(n + 1)` is
`-∑_{a ≤ n} q_{n+1-a} p_a`, a combination of products of the given `q_b` with `b ≥ 1` and of the
coefficients `p_a` of smaller index. -/
theorem inverseCoeff_succ {B : Type*} [Ring B] (q : ℕ → B) (n : ℕ) :
    inverseCoeff q (n + 1) = -∑ a ∈ Finset.range (n + 1), q (n + 1 - a) * inverseCoeff q a := by
  rw [inverseCoeff, PowerSeries.coeff_invOfUnit, if_neg (Nat.succ_ne_zero n), inv_one,
    Units.val_one, neg_one_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Prod.swap_prod_mk, lt_irrefl, if_false, add_zero]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < n + 1 := Finset.mem_range.1 ha
  rw [if_pos ha', PowerSeries.coeff_mk, if_neg (by omega)]
  rfl

/-- For a sequence `q` with `q 0 = 1` in any ring, the coefficients `KacMoody.inverseCoeff q`
are those of the inverse of the power series with the coefficients `q`, on both sides, in
Mathlib's ring of power series. -/
theorem inverseCoeff_mul {B : Type*} [Ring B] (q : ℕ → B) (hq : q 0 = 1) :
    PowerSeries.mk q * PowerSeries.mk (inverseCoeff q) = 1 ∧
      PowerSeries.mk (inverseCoeff q) * PowerSeries.mk q = 1 := by
  have e : (PowerSeries.mk fun b => if b = 0 then 1 else q b) = PowerSeries.mk q := by
    ext b
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hb
    · rw [hb, hq]
    · rfl
  have e' : PowerSeries.mk (inverseCoeff q) = PowerSeries.invOfUnit (PowerSeries.mk q) 1 := by
    ext a
    rw [PowerSeries.coeff_mk, inverseCoeff, e]
  have hc : PowerSeries.constantCoeff (PowerSeries.mk q) = ((1 : Bˣ) : B) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hq, Units.val_one]
  rw [e']
  exact ⟨PowerSeries.mul_invOfUnit _ 1 hc, PowerSeries.invOfUnit_mul _ 1 hc⟩

/-- Over the integers the inverse of the series `∑ (b + 1) t^b = (1 - t)⁻²` has the coefficients
`1, -2, 1, 0` of `(1 - t)²` in the degrees `0, 1, 2, 3`. -/
theorem inverseCoeff_int :
    inverseCoeff (fun b => (b : ℤ) + 1) 0 = 1 ∧ inverseCoeff (fun b => (b : ℤ) + 1) 1 = -2 ∧
      inverseCoeff (fun b => (b : ℤ) + 1) 2 = 1 ∧ inverseCoeff (fun b => (b : ℤ) + 1) 3 = 0 := by
  have h0 := inverseCoeff_zero fun b : ℕ => (b : ℤ) + 1
  have h1 : inverseCoeff (fun b => (b : ℤ) + 1) 1 = -2 := by
    rw [inverseCoeff_succ, Finset.sum_range_one, h0]
    norm_num
  have h2 : inverseCoeff (fun b => (b : ℤ) + 1) 2 = 1 := by
    rw [inverseCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    norm_num
  refine ⟨h0, h1, h2, ?_⟩
  rw [inverseCoeff_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0,
    h1, h2]
  norm_num

end Series

section Fake

variable {k : Type w} [CommRing k] {α : I → X}
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- In a region with `⟨h_i, λ⟩ = -d ≤ 0`, the coefficients of degree at most `d` of the inverse
of the series of the counterclockwise bubbles are the classes of the spans of diagrams
`KacMoody.cwBubble` of the relations of `U`. -/
theorem inverseCoeff_ccw_eq_cell (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d) (a : ℕ)
    (ha : a ≤ d) :
    inverseCoeff (B := End (𝟙 (U.obj k α h Q c lam)))
        (fun b => (U.dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + b).toNat) a =
      cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
        ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i a)
        (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i a)) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases a with _ | n
    · rw [inverseCoeff_zero]
      refine Eq.trans ?_ (cell_congr (hm := one_mem_cells_of_eq _ rfl) ?_)
      · rfl
      · rw [cwBubble_zero_of_nonpos k α h _ lam i (by omega), Algebra.algebraMap_eq_smul_one, smul_smul,
          Units.inv_mul, one_smul]
    · have h4 : cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i (n + 1))
          (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i (n + 1))) =
          cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
            (-∑ a ∈ Finset.range (n + 1), ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i a) *
              ((c lam i : k) • bubbleCCW k α lam i (d - 1 + (n + 1 - a))))
            (neg_mem (Submodule.sum_mem _ fun a _ =>
              mul_mem_cells (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i a))
                (Submodule.smul_mem _ _ (bubbleCCW_mem_cells lam i _)))) :=
        cell_congr (by
          rw [cwBubble_eq_neg_smul_sum k α h _ lam i d hd (Nat.succ_ne_zero n) ha, smul_neg,
            Finset.smul_sum, Finset.smul_sum]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ => ?_)
          rw [smul_mul_assoc, mul_smul_comm])
      have h5 := cell_sum (f := 𝟙 (U.obj k α h Q c lam))
        (g := 𝟙 (U.obj k α h Q c lam)) (Finset.range (n + 1))
        (fun a => ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i a) *
          ((c lam i : k) • bubbleCCW k α lam i (d - 1 + (n + 1 - a))))
        (fun a => mul_mem_cells (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i a))
          (Submodule.smul_mem _ _ (bubbleCCW_mem_cells lam i _)))
      rw [inverseCoeff_succ, h4]
      refine Eq.trans ?_ (congrArg (fun z : 𝟙 (U.obj k α h Q c lam) ⟶
        𝟙 (U.obj k α h Q c lam) => -z) h5).symm
      refine congrArg (fun z : 𝟙 (U.obj k α h Q c lam) ⟶
        𝟙 (U.obj k α h Q c lam) => -z) (Finset.sum_congr rfl fun b hb => ?_)
      have hb' : b < n + 1 := Finset.mem_range.1 hb
      have h1 : (-h i lam - 1 + ((n + 1 - b : ℕ) : ℤ)).toNat = d - 1 + (n + 1 - b) := by omega
      rw [ih b hb' (by omega)]
      refine (End.mul_def _ _).trans ?_
      rw [h1]
      rfl

/-- In a region with `⟨h_i, λ⟩ = d ≥ 0`, the coefficients of degree at most `d` of the inverse
of the series of the clockwise bubbles are the classes of the spans of diagrams
`KacMoody.ccwBubble` of the relations of `U`. -/
theorem inverseCoeff_cw_eq_cell (i : I) (lam : X) (d : ℕ) (hd : h i lam = d) (a : ℕ)
    (ha : a ≤ d) :
    inverseCoeff (B := End (𝟙 (U.obj k α h Q c lam)))
        (fun b => (U.dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + b).toNat) a =
      cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
        ((c lam i : k) • ccwBubble k α h c lam i a)
        (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i a)) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases a with _ | n
    · rw [inverseCoeff_zero]
      refine Eq.trans ?_ (cell_congr (hm := one_mem_cells_of_eq _ rfl) ?_)
      · rfl
      · rw [ccwBubble_zero_of_nonneg k α h _ lam i (by omega), Algebra.algebraMap_eq_smul_one, smul_smul,
          Units.mul_inv, one_smul]
    · have h4 : cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((c lam i : k) • ccwBubble k α h c lam i (n + 1))
          (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i (n + 1))) =
          cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
            (-∑ a ∈ Finset.range (n + 1), ((c lam i : k) • ccwBubble k α h c lam i a) *
              ((((c lam i)⁻¹ : kˣ) : k) • bubbleCW k α lam i (d - 1 + (n + 1 - a))))
            (neg_mem (Submodule.sum_mem _ fun a _ =>
              mul_mem_cells (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i a))
                (Submodule.smul_mem _ _ (bubbleCW_mem_cells lam i _)))) :=
        cell_congr (by
          rw [ccwBubble_eq_neg_smul_sum k α h _ lam i d hd (Nat.succ_ne_zero n) ha, smul_neg,
            Finset.smul_sum, Finset.smul_sum]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ => ?_)
          rw [smul_mul_assoc, mul_smul_comm])
      have h5 := cell_sum (f := 𝟙 (U.obj k α h Q c lam))
        (g := 𝟙 (U.obj k α h Q c lam)) (Finset.range (n + 1))
        (fun a => ((c lam i : k) • ccwBubble k α h c lam i a) *
          ((((c lam i)⁻¹ : kˣ) : k) • bubbleCW k α lam i (d - 1 + (n + 1 - a))))
        (fun a => mul_mem_cells (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i a))
          (Submodule.smul_mem _ _ (bubbleCW_mem_cells lam i _)))
      rw [inverseCoeff_succ, h4]
      refine Eq.trans ?_ (congrArg (fun z : 𝟙 (U.obj k α h Q c lam) ⟶
        𝟙 (U.obj k α h Q c lam) => -z) h5).symm
      refine congrArg (fun z : 𝟙 (U.obj k α h Q c lam) ⟶
        𝟙 (U.obj k α h Q c lam) => -z) (Finset.sum_congr rfl fun b hb => ?_)
      have hb' : b < n + 1 := Finset.mem_range.1 hb
      have h1 : (h i lam - 1 + ((n + 1 - b : ℕ) : ℤ)).toNat = d - 1 + (n + 1 - b) := by omega
      rw [ih b hb' (by omega)]
      refine (End.mul_def _ _).trans ?_
      rw [h1]
      rfl

/-- The bubbles of a given degree of `U`, fake or not, are the classes of the spans of diagrams
`KacMoody.cwBubble` and `KacMoody.ccwBubble` that occur in the relations of `U`, scaled by
`(c λ i)⁻¹` and `c λ i`. -/
theorem U_fakeBubbles_eq_bubble (i : I) (lam : X) (a : ℕ) :
    U.fakeBubbles k α h Q c i lam a =
      (cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i a)
          (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i a)),
        cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((c lam i : k) • ccwBubble k α h c lam i a)
          (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i a))) := by
  refine Prod.ext ?_ ?_
  · by_cases hm : 0 ≤ h i lam - 1 + a
    · exact (if_pos hm).trans (cell_congr (by rw [cwBubble, if_pos hm, bubbleCW]))
    · exact (if_neg hm).trans
        (inverseCoeff_ccw_eq_cell h Q c i lam (-h i lam).toNat (by omega) a (by omega))
  · by_cases hm : 0 ≤ -h i lam - 1 + a
    · exact (if_pos hm).trans (cell_congr (by rw [ccwBubble, if_pos hm, bubbleCCW]))
    · exact (if_neg hm).trans
        (inverseCoeff_cw_eq_cell h Q c i lam (h i lam).toNat (by omega) a (by omega))

/-- When the number of dots is not negative, the bubble of a given degree is the dotted bubble:
the clockwise bubble of degree `2 d_i a` is the one with `⟨h_i, λ⟩ - 1 + a` dots and the
counterclockwise bubble of degree `2 d_i a` is the one with `-⟨h_i, λ⟩ - 1 + a` dots. -/
theorem U_fakeBubbles_of_nonneg (i : I) (lam : X) (a : ℕ) :
    (0 ≤ h i lam - 1 + a → (U.fakeBubbles k α h Q c i lam a).1 =
        (U.dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + a).toNat) ∧
      (0 ≤ -h i lam - 1 + a → (U.fakeBubbles k α h Q c i lam a).2 =
        (U.dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + a).toNat) :=
  ⟨fun hm => if_pos hm, fun hm => if_pos hm⟩

/-- The bubbles of degree zero of `U`, fake or not, are the identity of `1_λ`, in every region
`λ`: the constant terms of the two series of the infinite Grassmannian relation. In a region
with `⟨h_i, λ⟩ = 0` both are fake bubbles with the label `-1`. -/
theorem U_fakeBubbles_zero (i : I) (lam : X) :
    (U.fakeBubbles k α h Q c i lam 0).1 = 𝟙 _ ∧ (U.fakeBubbles k α h Q c i lam 0).2 = 𝟙 _ := by
  constructor
  · by_cases hm : 0 ≤ h i lam - 1 + (0 : ℕ)
    · exact (if_pos hm).trans ((U.dottedBubbles k α h Q c i lam).2.2.2.1 _ (by omega))
    · exact (if_neg hm).trans (inverseCoeff_zero _)
  · by_cases hm : 0 ≤ -h i lam - 1 + (0 : ℕ)
    · exact (if_pos hm).trans ((U.dottedBubbles k α h Q c i lam).2.2.2.2 _ (by omega))
    · exact (if_neg hm).trans (inverseCoeff_zero _)

/-- The infinite Grassmannian relation in the degrees where the counterclockwise bubbles are
fake: in a region with `⟨h_i, λ⟩ = d ≥ 0`, for `1 ≤ n ≤ d` the coefficient of `t^n` in the
product of the series of the counterclockwise bubbles and the series of the clockwise bubbles
of `U` is zero. -/
theorem U_fakeBubbles_sum_comp_of_nonneg (i : I) (lam : X) (d : ℕ) (hd : h i lam = d) (n : ℕ)
    (hn0 : n ≠ 0) (hn : n ≤ d) :
    ∑ a ∈ Finset.range (n + 1), (U.fakeBubbles k α h Q c i lam a).2 ≫
      (U.fakeBubbles k α h Q c i lam (n - a)).1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hfake : ∀ a, a ≤ m + 1 → (U.fakeBubbles k α h Q c i lam a).2 =
      inverseCoeff (B := End (𝟙 (U.obj k α h Q c lam)))
        (fun b => (U.dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + b).toNat) a :=
    fun a ha => if_neg (by omega)
  have hcw : ∀ b, (U.fakeBubbles k α h Q c i lam b).1 =
      (U.dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + b).toNat :=
    fun b => if_pos (by omega)
  rw [Finset.sum_range_succ, Nat.sub_self, (U_fakeBubbles_zero h Q c i lam).1, Category.comp_id,
    hfake _ le_rfl, inverseCoeff_succ]
  refine add_neg_eq_zero.2 (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < m + 1 := Finset.mem_range.1 ha
  rw [hfake a (by omega), hcw]
  exact (End.mul_def _ _).symm

/-- The infinite Grassmannian relation in the degrees where the clockwise bubbles are fake: in
a region with `⟨h_i, λ⟩ = -d ≤ 0`, for `1 ≤ n ≤ d` the coefficient of `t^n` in the product of
the series of the clockwise bubbles and the series of the counterclockwise bubbles of `U` is
zero. -/
theorem U_fakeBubbles_sum_comp_of_nonpos (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d) (n : ℕ)
    (hn0 : n ≠ 0) (hn : n ≤ d) :
    ∑ a ∈ Finset.range (n + 1), (U.fakeBubbles k α h Q c i lam a).1 ≫
      (U.fakeBubbles k α h Q c i lam (n - a)).2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hfake : ∀ a, a ≤ m + 1 → (U.fakeBubbles k α h Q c i lam a).1 =
      inverseCoeff (B := End (𝟙 (U.obj k α h Q c lam)))
        (fun b => (U.dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + b).toNat) a :=
    fun a ha => if_neg (by omega)
  have hccw : ∀ b, (U.fakeBubbles k α h Q c i lam b).2 =
      (U.dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + b).toNat :=
    fun b => if_pos (by omega)
  rw [Finset.sum_range_succ, Nat.sub_self, (U_fakeBubbles_zero h Q c i lam).2, Category.comp_id,
    hfake _ le_rfl, inverseCoeff_succ]
  refine add_neg_eq_zero.2 (Finset.sum_congr rfl fun a ha => ?_)
  have ha' : a < m + 1 := Finset.mem_range.1 ha
  rw [hfake a (by omega), hccw]
  exact (End.mul_def _ _).symm

end Fake

section Degree

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- For the grading of `U`, the clockwise bubble with `m` dots has degree
`2 d_i (1 - ⟨h_i, λ⟩ + m)` and the counterclockwise bubble with `m` dots has degree
`2 d_i (1 + ⟨h_i, λ⟩ + m)`; positivity and normalisation are about the bubbles for which this
degree is negative or zero. -/
theorem U_dottedBubbles_mem_deg (i : I) (lam : X) (m : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.dottedBubbles k α h Q c i lam).1.1 m ∈
        Grading.deg _ _ (2 * (C.d i : ℤ) * (1 - h i lam + m)) ∧
      (U.dottedBubbles k α h Q c i lam).1.2 m ∈
        Grading.deg _ _ (2 * (C.d i : ℤ) * (1 + h i lam + m)) :=
  ⟨mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _ (bubbleCW_mem_homogeneousPart lam i m)),
    mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _ (bubbleCCW_mem_homogeneousPart lam i m))⟩

/-- For the grading of `U`, the clockwise and the counterclockwise bubble with the index `a`,
fake or not, have degree `2 d_i a`. -/
theorem U_fakeBubbles_mem_deg (i : I) (lam : X) (a : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.fakeBubbles k α h Q c i lam a).1 ∈ Grading.deg _ _ (2 * (C.d i : ℤ) * a) ∧
      (U.fakeBubbles k α h Q c i lam a).2 ∈ Grading.deg _ _ (2 * (C.d i : ℤ) * a) := by
  rw [U_fakeBubbles_eq_bubble]
  exact ⟨mk_mem_grading_deg _ _ _
      (Submodule.smul_mem _ _ (cwBubble_mem_homogeneousPart _ lam i a)),
    mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _ (ccwBubble_mem_homogeneousPart _ lam i a))⟩

end Degree

section RankOne

variable (k : Type w) [CommRing k] (Q : Unit → Unit → MvPolynomial (Fin 2) k)

/-- With the bubble parameters one, as in the 2-category of Khovanov and Lauda, the dotted
bubbles of `sl₂` are the plain diagrams. -/
theorem U_dottedBubbles_sl2_eq_bubble (lam : ℤ) (m : ℕ) :
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () lam).1.1 m =
        cell (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam)) (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam))
          (bubbleCW k RankOne.root lam () m) (bubbleCW_mem_cells lam () m) ∧
      (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () lam).1.2 m =
        cell (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam)) (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam))
          (bubbleCCW k RankOne.root lam () m) (bubbleCCW_mem_cells lam () m) := by
  obtain ⟨h1, h2, -⟩ := U_dottedBubbles_eq_bubble (k := k) (α := RankOne.root)
    (R := fun _ _ _ => ∅) RankOne.coroot Q (fun _ _ => 1) () lam m
  exact ⟨h1.trans (cell_congr (by simp)), h2.trans (cell_congr (by simp))⟩

/-- In the 2-category of Khovanov and Lauda of `sl₂` (one colour, weights `ℤ`, simple root `2`,
simple coroot the identity) over a nontrivial ring, the clockwise bubbles in the region `1` are
not zero, with any number of dots: there the bubble without dots has degree zero. -/
theorem U_dottedBubbles_sl2_ne_zero [Nontrivial k] (m : ℕ) :
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 m ≠ 0 := by
  rw [(U_dottedBubbles_sl2_eq_bubble k Q 1 m).1]
  intro h0
  have h1 := congrArg (RankOne.characterU Q 1 1 _ _) h0
  rw [map_zero] at h1
  have h2 := character_cell (RankOne.charHom_U Q 1 1)
    (f := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1))
    (g := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1))
    (Or.inr rfl) (Or.inr rfl) (bubbleCW_mem_cells (k := k) (α := RankOne.root) (1 : ℤ) () m)
  have h3 := h2.symm.trans h1
  simp [bubbleCW, U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom,
    Gen.cod, Gen.lunit, Gen.counit, Gen.dot, Gen.extra, leftDom, leftCod, act, RankOne.root,
    RankOne.support, RankOne.val, RankOne.valLeft] at h3

/-- In the 2-category of Khovanov and Lauda of `sl₂`, the clockwise bubble without dots is zero
in the region `2`, where its degree is negative, and is the identity in the region `1`, where
its degree is zero. -/
theorem U_dottedBubbles_sl2_zero :
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 2).1.1 0 = 0 ∧
      (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 0 = 𝟙 _ :=
  ⟨(U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 2).2.1 0 (by decide),
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).2.2.2.1 0 (by decide)⟩

/-- For `sl₂` and bubble parameters equal to a unit `r`, the clockwise bubble without dots in
the region `1` is still the identity, while its plain diagram is `r` times the identity. -/
theorem U_dottedBubbles_sl2_scaled (r : kˣ) :
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => r) () 1).1.1 0 = 𝟙 _ ∧
      (bubblePair () (1 : ℤ) 0 :
        (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => r) 1) ⟶
            𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => r) 1)) ×
          (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => r) 1) ⟶
            𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => r) 1))).1 = (r : k) • 𝟙 _ :=
  ⟨(U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => r) () 1).2.2.2.1 0 (by decide),
    U.bubblePair_fst_eq_smul_id k RankOne.root RankOne.coroot Q (fun _ _ => r) () 1 0 (by decide)⟩

/-- In the 2-category of Khovanov and Lauda of `sl₂`, the counterclockwise bubble of degree `2`
in the region `1` is fake, with `-1` dots: it is the negative of the clockwise bubble with one
dot. -/
theorem U_fakeBubbles_sl2 :
    (U.fakeBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1 1).2 =
      -(U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 1 := by
  have h1 : ∑ a ∈ Finset.range (1 + 1),
      (U.fakeBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1 a).2 ≫
        (U.fakeBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1 (1 - a)).1 = 0 :=
    U_fakeBubbles_sum_comp_of_nonneg RankOne.coroot Q (fun _ _ => 1) () 1 1 rfl 1 one_ne_zero le_rfl
  have h2 : (U.fakeBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1 1).1 =
      (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 1 :=
    (U_fakeBubbles_of_nonneg (α := RankOne.root) RankOne.coroot Q (fun _ _ => 1) () 1 1).1 (by decide)
  have hz := U_fakeBubbles_zero (α := RankOne.root) RankOne.coroot Q (fun _ _ => 1) () 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hz.1, hz.2,
    Category.id_comp, Category.comp_id, h2] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial ring, the fake
counterclockwise bubble of degree `2` in the region `1` is not zero. -/
theorem U_fakeBubbles_sl2_ne_zero [Nontrivial k] :
    (U.fakeBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1 1).2 ≠ 0 := fun h0 =>
  U_dottedBubbles_sl2_ne_zero k Q 1 (neg_eq_zero.1 ((U_fakeBubbles_sl2 k Q).symm.trans h0))

end RankOne

end KacMoody.Bubble
