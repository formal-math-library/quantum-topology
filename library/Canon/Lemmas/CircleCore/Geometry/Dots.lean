/-
Some discs of the plane, inside each other.
-/
import Canon.Lemmas.CircleCore.Geometry.Nested

/-!
# Some discs in the bounding disc

Five small discs, and three pairs of large discs round them: two pairs above each other and one side
by side.

## Main definitions and results

* `AdditionalLemmas.CircleCore.DiscFamily.ofEllipses`: single ellipses in some colours.
* `AdditionalLemmas.CircleCore.DiscFamily.dots`: the five discs.
* `AdditionalLemmas.CircleCore.DiscFamily.above`, `AdditionalLemmas.CircleCore.DiscFamily.below`,
  `AdditionalLemmas.CircleCore.DiscFamily.beside`: the pairs.
* `AdditionalLemmas.CircleCore.DiscFamily.isInside_above`,
  `AdditionalLemmas.CircleCore.DiscFamily.isInside_below`,
  `AdditionalLemmas.CircleCore.DiscFamily.isInside_beside`: the five discs lie in these pairs.
-/

open HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

/-- The disc about `(X, T)` with the half-axes `P` and `Q`, in units of `1 / 10000` from the centre
of the bounding disc. -/
def ellipse (X T P Q : ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((9 / 4 * (10000 / P) ^ 2, 9 / 4 * (10000 / Q) ^ 2), X / 10000, 1 / 2 + T / 10000)

section Ellipse

variable {X T P Q X' T' P' Q' : ℝ} {q : ℝ × ℝ}

theorem discHeight_ellipse : discHeight (ellipse X T P Q) q =
    9 / 4 * (((10000 * q.1 - X) / P) ^ 2 + ((10000 * (q.2 - 1 / 2) - T) / Q) ^ 2) - 1 / 2 := by
  unfold discHeight ellipse
  ring

variable (hP : 0 < P) (hQ : 0 < Q) (h : discHeight (ellipse X T P Q) q < 7 / 4)
include hP hQ h

/-- An ellipse lies in a rectangle. -/
theorem abs_lt_of_discHeight_lt :
    |10000 * q.1 - X| < P ∧ |10000 * (q.2 - 1 / 2) - T| < Q := by
  rw [discHeight_ellipse] at h
  have h₁ : ((10000 * q.1 - X) / P) ^ 2 < 1 := by
    nlinarith [sq_nonneg ((10000 * (q.2 - 1 / 2) - T) / Q)]
  have h₂ : ((10000 * (q.2 - 1 / 2) - T) / Q) ^ 2 < 1 := by
    nlinarith [sq_nonneg ((10000 * q.1 - X) / P)]
  rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hP, div_lt_one hP] at h₁
  rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hQ, div_lt_one hQ] at h₂
  exact ⟨h₁, h₂⟩

/-- A small ellipse in a large one. -/
theorem discHeight_ellipse_le
    (h' : ((|X - X'| + P) / P') ^ 2 + ((|T - T'| + Q) / Q') ^ 2 ≤ 1 / 6) :
    discHeight (ellipse X' T' P' Q') q ≤ -1 / 8 := by
  obtain ⟨h₁, h₂⟩ := abs_lt_of_discHeight_lt hP hQ h
  have key {x y y' p p' : ℝ} (hx : |x - y| < p) :
      ((x - y') / p') ^ 2 ≤ ((|y - y'| + p) / p') ^ 2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_right (sq_le_sq' ?_ ?_) (sq_nonneg p')
    · linarith [(abs_lt.1 hx).1, neg_abs_le (y - y')]
    · linarith [(abs_lt.1 hx).2, le_abs_self (y - y')]
  rw [discHeight_ellipse]
  linarith [key (y' := X') (p' := P') h₁, key (y' := T') (p' := Q') h₂]

/-- Ellipses in disjoint rectangles. -/
theorem le_discHeight_ellipse (hP' : 0 < P') (hQ' : 0 < Q')
    (h' : P + P' ≤ |X - X'| ∨ Q + Q' ≤ |T - T'|) : 7 / 4 ≤ discHeight (ellipse X' T' P' Q') q := by
  by_contra! h''
  obtain ⟨h₁, h₂⟩ := abs_lt_of_discHeight_lt hP hQ h
  obtain ⟨h₁', h₂'⟩ := abs_lt_of_discHeight_lt hP' hQ' h''
  have key {x y y' p p' : ℝ} (hx : |x - y| < p) (hx' : |x - y'| < p') : |y - y'| < p + p' := by
    have := abs_sub_le y x y'
    rw [abs_sub_comm y x] at this
    linarith
  exact h'.elim (key h₁ h₁').not_ge (key h₂ h₂').not_ge

/-- An ellipse in the bounding disc. -/
theorem circleHeight_lt_of_discHeight_lt (h' : (|X| + P) ^ 2 + (|T| + Q) ^ 2 ≤ 585937) :
    circleHeight q < -1 / 8 := by
  obtain ⟨h₁, h₂⟩ := abs_lt_of_discHeight_lt hP hQ h
  have key {x y p : ℝ} (hx : |x - y| < p) : x ^ 2 ≤ (|y| + p) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · linarith [(abs_lt.1 hx).1, neg_abs_le y]
    · linarith [(abs_lt.1 hx).2, le_abs_self y]
  unfold circleHeight
  linarith [key h₁, key h₂]

end Ellipse

namespace DiscFamily

/-- Single ellipses in `m` colours. -/
def ofEllipses {m : ℕ} (c : Fin m → ℝ × ℝ × ℝ × ℝ)
    (h₁ : ∀ i, 0 < (c i).2.2.1 ∧ 0 < (c i).2.2.2 := by intro i; fin_cases i <;> norm_num)
    (h₂ : ∀ i, (|(c i).1| + (c i).2.2.1) ^ 2 + (|(c i).2.1| + (c i).2.2.2) ^ 2 ≤ 585937 := by
      intro i; fin_cases i <;> norm_num)
    (h₃ : ∀ i j, i ≠ j → (c i).2.2.1 + (c j).2.2.1 ≤ |(c i).1 - (c j).1| ∨
      (c i).2.2.2 + (c j).2.2.2 ≤ |(c i).2.1 - (c j).2.1| := by
      intro i j h; fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num) :
    DiscFamily m where
  discs i := {ellipse (c i).1 (c i).2.1 (c i).2.2.1 (c i).2.2.2}
  pos {i d} hd := by
    obtain rfl := Finset.mem_singleton.1 hd
    have := (h₁ i).1
    have := (h₁ i).2
    constructor <;> unfold ellipse <;> positivity
  apart {i j d d'} hd hd' h q hq := by
    obtain rfl := Finset.mem_singleton.1 hd
    obtain rfl := Finset.mem_singleton.1 hd'
    exact le_discHeight_ellipse (h₁ i).1 (h₁ i).2 hq (h₁ j).1 (h₁ j).2
      (h₃ i j fun e => by subst e; exact h rfl rfl)
  inside {i d} hd q hq := by
    obtain rfl := Finset.mem_singleton.1 hd
    exact circleHeight_lt_of_discHeight_lt (h₁ i).1 (h₁ i).2 hq (h₂ i)

section OfEllipses

variable {m n : ℕ} {c : Fin n → ℝ × ℝ × ℝ × ℝ} {c' : Fin m → ℝ × ℝ × ℝ × ℝ} {h₁ h₂ h₃ h₁' h₂' h₃'}

/-- Small ellipses in large ones. -/
theorem isInside_ofEllipses {δ γ : Fin n → Fin (m + 1)} (hδ : ∀ i, δ i = 0 ∨ δ i = γ i)
    (h : ∀ i β, γ i = β.succ → ((|(c i).1 - (c' β).1| + (c i).2.2.1) / (c' β).2.2.1) ^ 2 +
      ((|(c i).2.1 - (c' β).2.1| + (c i).2.2.2) / (c' β).2.2.2) ^ 2 ≤ 1 / 6) (β : Fin m) :
    IsInside (((ofEllipses c h₁ h₂ h₃).fold δ).discs β) ((ofEllipses c' h₁' h₂' h₃').discs β) := by
  intro d hd
  obtain ⟨i, hi, hd⟩ := (ofEllipses c h₁ h₂ h₃).mem_fold.1 hd
  obtain rfl := Finset.mem_singleton.1 hd
  exact ⟨_, Finset.mem_singleton_self _, fun q hq =>
    discHeight_ellipse_le (h₁ i).1 (h₁ i).2 hq (h i β (((hδ i).resolve_left fun h₀ =>
      Fin.succ_ne_zero β (hi.symm.trans h₀)).symm.trans hi))⟩

theorem abs_lt_of_mem_region {i : Fin n} {q : ℝ × ℝ}
    (hq : q ∈ region ((ofEllipses c h₁ h₂ h₃).discs i)) :
    |10000 * q.1 - (c i).1| < (c i).2.2.1 ∧ |10000 * (q.2 - 1 / 2) - (c i).2.1| < (c i).2.2.2 := by
  obtain ⟨d, hd, hq⟩ := hq
  obtain rfl := Finset.mem_singleton.1 hd
  exact abs_lt_of_discHeight_lt (h₁ i).1 (h₁ i).2 (hq.trans (by norm_num))

theorem isAbove_ofEllipses {i j : Fin n} (h : (c j).2.1 + (c j).2.2.2 < (c i).2.1 - (c i).2.2.2) :
    IsAbove ((ofEllipses c h₁ h₂ h₃).discs i) ((ofEllipses c h₁ h₂ h₃).discs j) := by
  refine ⟨1 / 2 + ((c j).2.1 + (c j).2.2.2) / 10000, 1 / 2 + ((c i).2.1 - (c i).2.2.2) / 10000,
    by linarith, fun q hq => ?_, fun q hq => ?_⟩
  · linarith [(abs_lt.1 (abs_lt_of_mem_region hq).2).1]
  · linarith [(abs_lt.1 (abs_lt_of_mem_region hq).2).2]

theorem isLeftOf_ofEllipses {i j : Fin n} (h : (c i).1 + (c i).2.2.1 < (c j).1 - (c j).2.2.1) :
    IsLeftOf ((ofEllipses c h₁ h₂ h₃).discs i) ((ofEllipses c h₁ h₂ h₃).discs j) := by
  refine ⟨((c i).1 + (c i).2.2.1) / 10000, ((c j).1 - (c j).2.2.1) / 10000, by linarith,
    fun q hq => ?_, fun q hq => ?_⟩
  · linarith [(abs_lt.1 (abs_lt_of_mem_region hq).1).2]
  · linarith [(abs_lt.1 (abs_lt_of_mem_region hq).1).1]

end OfEllipses

/-- **Five small discs**: to the right above the middle, in the middle, to the left below it, to the
left above it and to the right below it. -/
def dots : DiscFamily 5 :=
  ofEllipses ![(10, 200, 1, 1), (0, 0, 1, 1), (-10, -200, 1, 1), (-10, 200, 1, 1), (10, -200, 1, 1)]

/-- A large disc above the middle, and a flat one below it. -/
def above : DiscFamily 2 :=
  ofEllipses ![(0, 100, 100, 260), (0, -200, 100, 30)]

/-- A flat disc above the middle, and a large one below it. -/
def below : DiscFamily 2 :=
  ofEllipses ![(0, 200, 100, 30), (0, -100, 100, 260)]

/-- Narrow discs to the left and to the right of the middle. -/
def beside : DiscFamily 2 :=
  ofEllipses ![(-10, 0, 9, 550), (10, 0, 9, 550)]

theorem isAbove_above : IsAbove (above.discs 0) (above.discs 1) :=
  isAbove_ofEllipses (by norm_num)

theorem isAbove_below : IsAbove (below.discs 0) (below.discs 1) :=
  isAbove_ofEllipses (by norm_num)

theorem isLeftOf_beside : IsLeftOf (beside.discs 0) (beside.discs 1) :=
  isLeftOf_ofEllipses (by norm_num)

section Inside

variable {δ : Fin 5 → Fin 3}

/-- The dots in the discs of `above`. -/
theorem isInside_above (hδ : ∀ i, δ i = 0 ∨ δ i = ![1, 1, 2, 1, 2] i) :
    ∀ β, IsInside ((dots.fold δ).discs β) (above.discs β) :=
  isInside_ofEllipses hδ (by
    intro i β
    fin_cases i <;> fin_cases β <;> first | exact fun e => absurd e (by decide) | norm_num)

/-- The dots in the discs of `below`. -/
theorem isInside_below (hδ : ∀ i, δ i = 0 ∨ δ i = ![1, 2, 2, 1, 2] i) :
    ∀ β, IsInside ((dots.fold δ).discs β) (below.discs β) :=
  isInside_ofEllipses hδ (by
    intro i β
    fin_cases i <;> fin_cases β <;> first | exact fun e => absurd e (by decide) | norm_num)

/-- The dots in the discs of `beside`. -/
theorem isInside_beside (hδ : ∀ i, δ i = 0 ∨ δ i = ![2, 0, 1, 1, 2] i) :
    ∀ β, IsInside ((dots.fold δ).discs β) (beside.discs β) :=
  isInside_ofEllipses hδ (by
    intro i β
    fin_cases i <;> fin_cases β <;> first | exact fun e => absurd e (by decide) | norm_num)

end Inside

end DiscFamily

end AdditionalLemmas.CircleCore

end
