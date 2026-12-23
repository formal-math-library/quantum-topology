import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Exchange

/-!
# The saddle passing a cusp left of the cut

For a sign `s` the line `y = -1/2`, turned by the sign, separates the saddle from a pass-through
sheet in the box left of the cut.  Beside it the saddle alone stays placed as `r` runs down to
`0`, where it is a quadratic fold.

## Main definitions

* `CobordismLow.Sites.Exchange.saddleSide`, `sheetSide`: the sides of the separating line.

## Main results

* `CobordismLow.Sites.Exchange.isAdmissible_saddleSide`: the saddle left of the cut is placed.
-/

open Set Filter Topology Function Canon.Bordism
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {P : Type} [TopologicalSpace P] {r s : C(P, ℝ)} {M : C(P, Fin 2 → Fin 2 → ℝ)}

variable (s) in
/-- The side of the separating line with the saddle. -/
def saddleSide : Set ((Fin 2 → ℝ) × P) := {q | -1 / 2 < s q.2 * q.1 1}

variable (s) in
/-- The side of the separating line with the pass-through sheet. -/
def sheetSide : Set ((Fin 2 → ℝ) × P) := {q | s q.2 * q.1 1 < -1 / 2}

/-- For a sign the absolute value of the last time is that for the sign one. -/
theorem abs_time_eq {a b x y : ℝ} (hb : b = 1 ∨ b = -1) :
    |time a b x y| = |time a 1 x (b * y)| := by
  rw [time_eq_mul hb, abs_mul]
  rcases hb with rfl | rfl <;> simp

/-- In the left box no point lies on the separating line. -/
theorem sign_mul_height_ne (hsign : ∀ p, s p = 1 ∨ s p = -1) (hr : ∀ p, r p ≤ 1)
    {q : (Fin 2 → ℝ) × P} (hq : times r s q ∈ (leftGrid P).span q.2) :
    s q.2 * q.1 1 ≠ -1 / 2 := fun he ↦ by
  obtain ⟨⟨-, hx⟩, ht⟩ := mem_span_leftGrid.1 hq
  have hx' : q.1 0 ≤ 1 / 6 := le_of_lt hx
  have ht' : |time (r q.2) (s q.2) (q.1 0) (q.1 1)| < 1 / 400 := ht
  rw [abs_time_eq (hsign _), he] at ht'
  exact absurd ((le_abs_self _).trans_lt ht') (not_lt.2 (separator (hr _) hx'))

/-- In the left box each point lies on one of the sides of the separating line. -/
theorem mem_side_or (hsign : ∀ p, s p = 1 ∨ s p = -1) (hr : ∀ p, r p ≤ 1)
    {q : (Fin 2 → ℝ) × P} (hq : times r s q ∈ (leftGrid P).span q.2) :
    q ∈ saddleSide s ∨ q ∈ sheetSide s :=
  (sign_mul_height_ne hsign hr hq).lt_or_gt.symm

variable (s) in
/-- The sides of the separating line are open. -/
theorem isOpen_sides : IsOpen (saddleSide s) ∧ IsOpen (sheetSide s) := by
  have h : Continuous fun q : (Fin 2 → ℝ) × P ↦ s q.2 * q.1 1 :=
    (s.continuous.comp continuous_snd).mul ((continuous_apply 1).comp continuous_fst)
  exact ⟨isOpen_Ioi.preimage h, isOpen_Iio.preimage h⟩

/-- The saddle side is closed over the left box. -/
theorem mem_saddleSide_of_closure (hsign : ∀ p, s p = 1 ∨ s p = -1) (hr : ∀ p, r p ≤ 1)
    {q : (Fin 2 → ℝ) × P} (hc : q ∈ closure (saddleSide s))
    (hq : times r s q ∈ (leftGrid P).span q.2) : q ∈ saddleSide s := by
  refine (mem_side_or hsign hr hq).resolve_right fun h ↦ ?_
  obtain ⟨z, hz₁, hz₂⟩ := mem_closure_iff.1 hc _ (isOpen_sides s).2 h
  exact lt_asymm (α := ℝ) hz₂ hz₁

variable (hM : ∀ p, LinearIndependent ℝ (M p))
include hM

/-- The saddle alone in the left box, for `r` between `0` and `1` and a sign `s`. -/
theorem isAdmissible_saddleSide (hr₀ : ∀ p, 0 ≤ r p) (hr₁ : ∀ p, r p ≤ 1)
    (hsign : ∀ p, s p = 1 ∨ s p = -1) :
    IsAdmissible r s M (leftGrid P) fun _ : Fin 1 ↦ saddleSide s where
  frame_indep := hM
  isOpen _ := (isOpen_sides s).1
  eq_of_mem {_ i i'} _ _ := Subsingleton.elim i i'
  mem_of_closure := mem_saddleSide_of_closure hsign hr₁
  abs_le {q i} hqR hq := by
    obtain ⟨⟨h₁, h₂⟩, ht⟩ := mem_span_leftGrid.1 hq
    have ht' : |time (r q.2) (s q.2) (q.1 0) (q.1 1)| < 1 / 400 := ht
    rw [abs_time_eq (hsign _)] at ht'
    have h := abs_le_three_component (hr₀ q.2) hqR
      (_root_.abs_le.2 ⟨h₁.le, show q.1 0 ≤ 2 from h₂.le.trans (by norm_num)⟩) ht'
    rcases hsign q.2 with hs | hs <;> simpa [hs] using h
  slopeY_ne_zero {q i} hqR hq := by
    obtain ⟨-, ht⟩ := mem_span_leftGrid.1 hq
    have ht' : |time (r q.2) (s q.2) (q.1 0) (q.1 1)| < 1 / 400 := ht
    rw [abs_time_eq (hsign _)] at ht'
    rw [slopeY_eq (hsign _)]
    exact Fin.forall_fin_two.2
      ⟨fun h ↦ slopeY_ne_zero_of_le_neg_one_component (hr₀ _) (hr₁ _) hqR h.2 ht',
        fun h ↦ slopeY_ne_zero_of_mem_cut_component (hr₀ _) (hr₁ _) hqR h.1 h.2 ht'⟩
  zero_notMem _ _ _ _ := zero_notMem_last

end CobordismLow.Sites.Exchange
