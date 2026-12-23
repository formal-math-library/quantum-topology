/-
Crossing pairs of points of a circle are the pairs whose chords meet.
-/
import Canon.Lemmas.FareySet.AngleOrder
import Mathlib.Analysis.Convex.Segment

/-!
# Crossing cusps and crossing chords

Points on the boundary circle of a disc are joined by chords, the geodesics of the disc in Klein's
model. Two different pairs of points cross (`FareySet.Crosses`) exactly when their open chords
meet.

## Main results

* `FareySet.crosses_iff_openSegment_inter`: crossing pairs are those whose chords meet.
-/

open Real

namespace FareySet

/-- Twice the signed area of the triangle with the corners `u`, `v`, `w`. -/
private def turn (u v w : ℂ) : ℝ := ((starRingEnd ℂ) (v - u) * (w - u)).im

private theorem turn_eq (u v w : ℂ) :
    turn u v w = (v.re - u.re) * (w.im - u.im) - (v.im - u.im) * (w.re - u.re) := by
  simp [turn]
  ring

private theorem turn_pos {α β γ : Real.Angle} (h : sbtw α β γ) :
    0 < turn α.toCircle β.toCircle γ.toCircle :=
  cross_pos_of_sbtw h

/-- The sign of the triangle determines the cyclic order. -/
private theorem sbtw_of_turn_pos {α β γ : Real.Angle}
    (h : 0 < turn α.toCircle β.toCircle γ.toCircle) : sbtw α β γ := by
  have h1 : α ≠ β := by rintro rfl; simp [turn] at h
  have h2 : α ≠ γ := by rintro rfl; simp [turn] at h
  have h3 : β ≠ γ := by rintro rfl; rw [turn_eq] at h; linarith
  refine (sbtw_or_sbtw h1 h2 h3).resolve_right fun h' => ?_
  have := turn_pos h'
  rw [turn_eq] at h this
  linarith

/-- If a point of the segment from `C` to `D` lies on the line through `A` and `B`, the signed
distances of `C` and `D` from that line balance. -/
private theorem turn_balance {A B C D : ℂ} {s t u v : ℝ} (hst : s + t = 1) (huv : u + v = 1)
    (h : u • C + v • D = s • A + t • B) : u * turn A B C + v * turn A B D = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at hre him
  rw [turn_eq, turn_eq]
  linear_combination (B.re - A.re) * him - (B.im - A.im) * hre +
    ((B.re - A.re) * A.im - (B.im - A.im) * A.re) * (hst - huv)

/-- The two diagonals of an inscribed quadrilateral meet. -/
private theorem openSegment_inter_nonempty {α β γ δ : Real.Angle} (h1 : sbtw α γ β)
    (h2 : sbtw β δ α) :
    (openSegment ℝ (α.toCircle : ℂ) β.toCircle ∩
      openSegment ℝ (γ.toCircle : ℂ) δ.toCircle).Nonempty := by
  have h34 : sbtw γ β δ ∧ sbtw δ α γ := by
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw α
    simp only [hL] at *
    grind
  have p1 := turn_pos h1
  have p2 := turn_pos h2
  have p3 := turn_pos h34.1
  have p4 := turn_pos h34.2
  generalize (α.toCircle : ℂ) = A at *
  generalize (β.toCircle : ℂ) = B at *
  generalize (γ.toCircle : ℂ) = C at *
  generalize (δ.toCircle : ℂ) = D at *
  have hS : turn C B D + turn D A C = turn B D A + turn A C B := by
    simp only [turn_eq]; ring
  have hS0 : turn B D A + turn A C B ≠ 0 := by positivity
  refine ⟨(turn C B D / (turn B D A + turn A C B)) • A +
    (turn D A C / (turn B D A + turn A C B)) • B,
    ⟨_, _, by positivity, by positivity, by rw [← add_div, hS, div_self hS0], rfl⟩,
    turn B D A / (turn B D A + turn A C B), turn A C B / (turn B D A + turn A C B),
    by positivity, by positivity, by rw [← add_div, div_self hS0], ?_⟩
  have key : turn B D A • C + turn A C B • D = turn C B D • A + turn D A C • B := by
    apply Complex.ext <;> simp [turn_eq] <;> ring
  simp only [div_eq_inv_mul, mul_smul, ← smul_add, key]

/-- **Crossing pairs are pairs of crossing chords.** Let the points of a cyclically ordered set lie
on the boundary circle of the unit disc, in their cyclic order. Two pairs of them cross exactly
when they are different and their open chords meet. -/
theorem crosses_iff_openSegment_inter {C : Type*} [CircularOrder C] {θ : C → Real.Angle}
    (hθ : ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) (hinj : Function.Injective θ)
    (a b c d : C) :
    Crosses s(a, b) s(c, d) ↔ s(a, b) ≠ s(c, d) ∧
      (openSegment ℝ ((θ a).toCircle : ℂ) (θ b).toCircle ∩
        openSegment ℝ ((θ c).toCircle : ℂ) (θ d).toCircle).Nonempty := by
  constructor
  · intro h
    refine ⟨fun e => not_crosses_self _ (e ▸ h), ?_⟩
    rw [crosses_iff, hθ, hθ, hθ, hθ] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact openSegment_inter_nonempty h1 h2
    · rw [openSegment_symm ℝ ((θ c).toCircle : ℂ)]
      exact openSegment_inter_nonempty h1 h2
  · rintro ⟨hne, z, ⟨s, t, hs, ht, hst, rfl⟩, u, v, hu, hv, huv, hz⟩
    have hc : ∀ {x y : C}, ((θ x).toCircle : ℂ) = (θ y).toCircle → x = y := fun {x y} e =>
      hinj (by rw [← Real.Angle.arg_toCircle (θ x), ← Real.Angle.arg_toCircle (θ y), e])
    have h0 : ∀ {x y w : C}, turn (θ x).toCircle (θ y).toCircle (θ w).toCircle = 0 →
        x = y ∨ x = w ∨ y = w := by
      intro x y w h
      by_contra! hd
      rcases sbtw_or_sbtw hd.1 hd.2.1 hd.2.2 with h' | h'
      · exact (turn_pos ((hθ _ _ _).1 h')).ne' h
      · refine (turn_pos ((hθ _ _ _).1 h')).ne' ?_
        rw [turn_eq] at h ⊢
        linarith
    have hAB := turn_balance hst huv hz
    have hCD := turn_balance huv hst hz.symm
    rw [crosses_iff, hθ, hθ, hθ, hθ]
    rcases lt_trichotomy (turn (θ a).toCircle (θ b).toCircle (θ c).toCircle) 0 with h | h | h
    · have h' : 0 < turn (θ a).toCircle (θ b).toCircle (θ d).toCircle := by
        by_contra! h'
        nlinarith [mul_neg_of_pos_of_neg hu h, mul_nonpos_of_nonneg_of_nonpos hv.le h']
      refine Or.inl ⟨sbtw_of_turn_pos ?_, sbtw_of_turn_pos ?_⟩
      · rw [turn_eq] at h ⊢; linarith
      · rw [turn_eq] at h' ⊢; linarith
    · have h' : turn (θ a).toCircle (θ b).toCircle (θ d).toCircle = 0 := by
        rw [h, mul_zero, zero_add] at hAB
        exact (mul_eq_zero.1 hAB).resolve_left hv.ne'
      have hx : ∀ {x y : ℂ} {p q : ℝ}, p + q = 1 → 0 < q → p • x + q • y = x → y = x := by
        intro x y p q hpq hq hxy
        have : q • (y - x) = 0 := by
          rw [eq_sub_of_add_eq hpq, sub_smul, one_smul] at hxy
          rw [smul_sub, ← sub_eq_zero.2 hxy]
          abel
        exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hq.ne')
      have hx' : ∀ {x y : ℂ} {p q : ℝ}, p + q = 1 → 0 < p → p • x + q • y = y → x = y :=
        fun hpq hp hxy => hx (by rwa [add_comm]) hp (by rwa [add_comm])
      exfalso
      rcases eq_or_ne a b with rfl | hab
      · rw [← add_smul, hst, one_smul] at hz
        rw [← add_mul, hst, one_mul] at hCD
        rcases h0 hCD with rfl | rfl | rfl
        · rw [← add_smul, huv, one_smul] at hz
          exact hne (by rw [hc hz])
        · exact hne (by rw [hc (hx huv hv hz)])
        · exact hne (by rw [hc (hx' huv hu hz)])
      · rcases (h0 h).resolve_left hab with rfl | rfl <;>
          rcases (h0 h').resolve_left hab with rfl | rfl
        · rw [← add_smul, huv, one_smul] at hz
          exact hab (hc (hx hst ht hz.symm)).symm
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · rw [← add_smul, huv, one_smul] at hz
          exact hab (hc (hx' hst hs hz.symm))
    · have h' : turn (θ a).toCircle (θ b).toCircle (θ d).toCircle < 0 := by
        by_contra! h'
        nlinarith [mul_pos hu h, mul_nonneg hv.le h']
      refine Or.inr ⟨sbtw_of_turn_pos ?_, sbtw_of_turn_pos ?_⟩
      · rw [turn_eq] at h' ⊢; linarith
      · rw [turn_eq] at h ⊢; linarith

end FareySet
