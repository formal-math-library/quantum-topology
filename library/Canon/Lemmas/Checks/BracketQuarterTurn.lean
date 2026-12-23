/-
The Kauffman bracket of a coloured framed link at the variables `A` and `u A` with `u² = -1`.
-/
import Canon.Lemmas.Diagram.CableComponents
import Canon.Lemmas.Diagram.CableFamilyDarts
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.LinkPoly.ChebyshevTop
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.WRT.OddLevelRoots

/-!
# The bracket at a quarter turn of the variable

Let `u ^ 2 = -1`.  All exponents of `A` in the Kauffman bracket of a diagram lie in one class modulo
four, so the bracket at `u A` is a power of `u` times the bracket at `A`.  For a framed link whose
components carry the colours `j`, with `B` the linking matrix, the power is `u ^ (-j B j)`.

## Main results

* `Checks.QuarterTurn.bracketAt_mul`: the bracket of a diagram.
* `Checks.QuarterTurn.colourTerm_mul`: the parts of the sum over the colours of a framed link.
-/

namespace Checks.QuarterTurn

open Diagram Finset LinkPoly Polynomial WRT
open scoped Matrix

variable {R : Type*} [CommRing R] {A u : Rˣ}

/-- A power of `u` only depends on the exponent modulo four. -/
theorem zpow_eq_of_dvd (hu : u ^ 2 = -1) {a b : ℤ} (h : 4 ∣ a - b) : u ^ a = u ^ b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + 4 * k by omega, zpow_add, zpow_mul, show u ^ (4 : ℤ) = (u ^ 2) ^ 2 by
    rw [← pow_mul]; rfl, hu]
  simp

/-- The sign `-1` is the square of `u`. -/
theorem neg_one_pow_eq (hu : u ^ 2 = -1) (n : ℕ) : (-1 : Rˣ) ^ n = u ^ (2 * (n : ℤ)) := by
  rw [← hu, zpow_mul]
  rfl

/-- **The bracket at `u A`** of a diagram with `k` components and writhe `w` is `(-1) ^ k u ^ (-w)`
times the bracket at `A`. -/
theorem bracketAt_mul (hu : u ^ 2 = -1) (E : PD) (o : E.Orientation) :
    bracketAt (u * A) E =
      (((-1) ^ E.numComponentsB * u ^ (-E.writhe o) : Rˣ) : R) * bracketAt A E := by
  unfold bracketAt
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hpar := E.isPlanar.numCircles_parity o s
  have hw := writhe_eq_sub E o
  have hc := card_sign_add_card_sign E o
  have hs : (univ.filter fun c => s c = false).card + (univ.filter fun c => s c = true).card =
      E.numCrossings := by
    simpa using card_filter_add_card_filter_not (s := univ) fun c => s c = false
  have hloop : -((u * A : Rˣ) : R) ^ 2 - (((u * A)⁻¹ : Rˣ) : R) ^ 2 =
      ((-1 : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
    have h1 : ((u : R)) ^ 2 = -1 := by simpa using congrArg (Units.val) hu
    have h2 : ((u⁻¹ : Rˣ) : R) ^ 2 = -1 := by
      simpa using congrArg (Units.val) (show (u⁻¹) ^ 2 = -1 by rw [inv_pow, hu, inv_neg, inv_one])
    rw [mul_inv, Units.val_mul, Units.val_mul, mul_pow, mul_pow, h1, h2]
    push_cast
    ring
  have key : u ^ (univ.filter fun c => s c = false).card *
      u⁻¹ ^ (univ.filter fun c => s c = true).card * (-1) ^ E.numCircles s =
        (-1) ^ E.numComponentsB * u ^ (-E.writhe o) := by
    rw [neg_one_pow_eq hu, neg_one_pow_eq hu, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add, ← zpow_add, ← zpow_add]
    refine zpow_eq_of_dvd hu ?_
    omega
  rw [← key, hloop, mul_pow, mul_inv]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
  ring

/-- A symmetric integral form takes values that agree modulo four on vectors that agree modulo
two. -/
theorem four_dvd_sub {ι : Type*} [Fintype ι] {B : Matrix ι ι ℤ} (hB : B.IsSymm) {x y : ι → ℤ}
    (h : ∀ i, 2 ∣ x i - y i) : 4 ∣ x ⬝ᵥ B *ᵥ x - y ⬝ᵥ B *ᵥ y := by
  choose z hz using h
  obtain rfl : x = y + (2 : ℤ) • z := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hz i]
  have hs : z ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
  refine ⟨y ⬝ᵥ B *ᵥ z + z ⬝ᵥ B *ᵥ z, ?_⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hs]
  ring

variable (D : PD) (o : D.Orientation)

/-- The signs of the crossings, each counted as often as copies of its strands cross. -/
theorem sum_sign_mul_eq (m : D.Component → ℤ) :
    ∑ c, D.sign o c * (m (D.overComponent c) * m (D.underComponent c)) =
      m ⬝ᵥ Matrix.of (D.linking o) *ᵥ m := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, PD.linking, sum_filter, mul_sum, sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_eq_single (D.overComponent c) fun a ha => ?_,
    Fintype.sum_eq_single (D.underComponent c) fun b hb => ?_]
  · simp
    ring
  · simp [hb.symm]
  · simp [ha.symm]

/-- The writhe of a cable directed along the diagram. -/
theorem writhe_cable (m : D.Component → ℕ) (oE : (D.cable m).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((D.cableTriple m x.1).1, x.2)) :
    (D.cable m).writhe oE =
      (fun i => (m i : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ fun i => (m i : ℤ) := by
  have hs : ∀ c, (D.cable m).sign oE c = D.sign o (D.cableTriple m c).1 := fun c => by
    unfold PD.sign
    rw [hoE, hoE]
    rfl
  rw [← sum_sign_mul_eq, PD.writhe, sum_congr rfl fun c _ => hs c]
  refine ((D.cableCode m).sum_comp fun z => D.sign o z.1).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  unfold PD.overComponent PD.underComponent PD.strandMult
  split_ifs <;> push_cast <;> ring

/-- **The bracket at `u A` of a link with colours** `j` on its components, with the framings that
the diagram draws. -/
theorem multiBracketAt_chebyshevS_mul (hu : u ^ 2 = -1) (j : D.Component → ℕ) :
    multiBracketAt (u * A) D (fun i => Chebyshev.S R (j i)) =
      (((-1) ^ ∑ i, j i) * u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ
        fun i => (j i : ℤ))) : Rˣ) * multiBracketAt A D fun i => Chebyshev.S R (j i) := by
  have hB : (Matrix.of (D.linking o)).IsSymm := Matrix.IsSymm.ext fun a b =>
    PD.IsPlanar.sum_sign_comm D.isPlanar o (fun d => D.componentOf d = b)
      (fun d => D.componentOf d = a) (fun d => by rw [D.componentOf_edge])
      (fun d => by rw [D.componentOf_opp]) (fun d => by rw [D.componentOf_edge])
      fun d => by rw [D.componentOf_opp]
  unfold multiBracketAt
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hpar : ∀ i, Even (j i + m i) := fun i => by
    by_contra h
    refine mem_support_iff.1 (Fintype.mem_piFinset.1 hm i) ?_
    rw [coeff_chebyshevS_eq_intCast, coeff_chebyshevS_eq_zero_of_odd _ _
      (Nat.not_even_iff_odd.1 h), Int.cast_zero]
  obtain ⟨oE, hoE⟩ := D.exists_orientation_cable m o
  have key : (-1 : Rˣ) ^ (D.cable m).numComponentsB * u ^ (-(D.cable m).writhe oE) =
      (-1) ^ (∑ i, j i) * u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ
        fun i => (j i : ℤ))) := by
    rw [writhe_cable D o m oE hoE, D.numComponents_cable m]
    congr 1
    · rw [neg_one_pow_congr]
      rw [← Nat.even_add, ← sum_add_distrib]
      exact even_sum _ fun i _ => by rw [add_comm]; exact hpar i
    · refine zpow_eq_of_dvd hu ?_
      rw [neg_sub_neg]
      refine four_dvd_sub hB fun i => ?_
      have := hpar i
      rw [Nat.even_iff] at this
      omega
  rw [bracketAt_mul hu _ oE, key]
  ring

/-- The part of the colours `j` in the sum over the colours of a framed diagram. -/
noncomputable def colourTerm (A : Rˣ) (f : D.Component → ℤ) (j : D.Component → ℕ) : R :=
  (∏ c, (Chebyshev.S R (j c)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
    ((twistFactor A (j c) ^ (f c - D.linking o c c) : Rˣ) : R)) *
      multiBracketAt A D fun c => Chebyshev.S R (j c)

/-- The sum over the colours is the sum of its parts. -/
theorem colouredSum_eq_sum (s : Finset ℕ) (f : D.Component → ℤ) :
    colouredSum A s D o f = ∑ j ∈ Fintype.piFinset fun _ => s, colourTerm D o A f j :=
  multiBracketAt_sum_C_mul A D s _ _

/-- The linking matrix of a framed diagram differs from that of the framing that is drawn by a
diagonal matrix. -/
theorem dotProduct_framedLinkingMatrix (f x : D.Component → ℤ) :
    x ⬝ᵥ framedLinkingMatrix D o f *ᵥ x = x ⬝ᵥ Matrix.of (D.linking o) *ᵥ x +
      ∑ c, x c ^ 2 * (f c - D.linking o c c) := by
  have h : framedLinkingMatrix D o f =
      Matrix.of (D.linking o) + Matrix.diagonal fun c => f c - D.linking o c c := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [framedLinkingMatrix]
    · simp [framedLinkingMatrix, hab]
  rw [h, Matrix.add_mulVec, dotProduct_add]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- **A part of the sum over the colours at `u A`** is `u ^ (-j B j)` times that at `A`, where `B`
is the linking matrix of the framed diagram. -/
theorem colourTerm_mul (hu : u ^ 2 = -1) (f : D.Component → ℤ) (j : D.Component → ℕ) :
    colourTerm D o (u * A) f j =
      (u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ framedLinkingMatrix D o f *ᵥ fun i => (j i : ℤ))) : Rˣ) *
        colourTerm D o A f j := by
  have hloop : -(((u * A) ^ 2 : Rˣ) : R) - (((u * A) ^ 2)⁻¹ : Rˣ) =
      -(-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
    rw [mul_pow, hu, neg_one_mul, inv_neg]
    push_cast
    ring
  have htwist : ∀ (n : ℕ) (k : ℤ), twistFactor (u * A) n ^ k =
      u ^ (-((n : ℤ) ^ 2 * k)) * twistFactor A n ^ k := fun n k => by
    have h : twistFactor (u * A) n = u ^ (n * (n + 2)) * twistFactor A n := by
      unfold twistFactor
      rw [mul_pow, mul_left_comm]
    rw [h, mul_zpow, ← zpow_natCast, ← zpow_mul]
    congr 1
    refine zpow_eq_of_dvd hu ?_
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n : ℤ)
    exact ⟨t * k, by push_cast; linear_combination 2 * k * ht⟩
  have hp : (∏ c, ((-1) ^ j c * u ^ (-((j c : ℤ) ^ 2 * (f c - D.linking o c c)))) : Rˣ) *
      ((-1) ^ (∑ i, j i) * u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ
        fun i => (j i : ℤ)))) =
        u ^ (-((fun i => (j i : ℤ)) ⬝ᵥ framedLinkingMatrix D o f *ᵥ fun i => (j i : ℤ))) := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, LinkPoly.prod_zpow_eq_zpow_sum, sum_neg_distrib,
      dotProduct_framedLinkingMatrix, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, ← zpow_add, ← neg_add_rev]
  unfold colourTerm
  rw [multiBracketAt_chebyshevS_mul D o hu, ← hp, hloop]
  simp only [htwist, eval_chebyshevS_neg, Units.val_mul, Units.coe_prod, prod_mul_distrib]
  push_cast
  ring

end Checks.QuarterTurn
