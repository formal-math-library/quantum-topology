import Canon.Lemmas.AdditionalLemmas.Planar.Points
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two hills of different heights

The functions `x ^ 2 * (12 - 4 * c * x - 3 * x ^ 2) - 2` have a valley at `0` between two peaks, and
the parameter `c` decides which peak is the higher one.

## Main results

* `AdditionalLemmas.isPlanar_hills`: where these functions may be cut.
-/

open HigherBord
open scoped ContDiff

namespace AdditionalLemmas

/-- A valley between two hills. -/
def hills (c x : ℝ) : ℝ :=
  x ^ 2 * (12 - 4 * c * x - 3 * x ^ 2) - 2

theorem contDiff_hills (c : ℝ) : ContDiff ℝ ∞ (hills c) := by
  unfold hills
  fun_prop

theorem hasDerivAt_hills (c x : ℝ) :
    HasDerivAt (hills c) (-12 * x * (x ^ 2 + c * x - 2)) x := by
  have h := ((hasDerivAt_id' x).pow 2).mul
    ((((hasDerivAt_id' x).const_mul (4 * c)).const_sub 12).sub
      (((hasDerivAt_id' x).pow 2).const_mul 3))
  have h' := h.sub_const 2
  refine h'.congr_deriv ?_
  simp
  ring

variable {c x : ℝ}

/-- The valley has height `-2`, and the hills have height at least `3`. -/
theorem hills_of_deriv_eq_zero (hc : |c| ≤ 1) (h : deriv (hills c) x = 0) :
    hills c x = -2 ∨ 3 ≤ hills c x := by
  rw [(hasDerivAt_hills c x).deriv] at h
  rcases mul_eq_zero.1 h with h | h
  · obtain rfl : x = 0 := by linarith
    exact Or.inl (by norm_num [hills])
  · right
    have hx : 1 ≤ x ^ 2 := by
      have h₁ : (2 - x ^ 2) ^ 2 ≤ x ^ 2 := by
        rw [show 2 - x ^ 2 = c * x by linarith, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg x) ((sq_le_one_iff_abs_le_one c).2 hc)
      nlinarith
    have e : hills c x = x ^ 2 * (x ^ 2 + 4) - 2 := by
      rw [hills]
      linear_combination (-4 * x ^ 2) * h
    nlinarith

theorem hills_one_of_deriv_eq_zero (h : deriv (hills 1) x = 0) :
    (x = 0 ∧ hills 1 x = -2) ∨ (x = 1 ∧ hills 1 x = 3) ∨ (x = -2 ∧ hills 1 x = 30) := by
  rw [(hasDerivAt_hills 1 x).deriv] at h
  have h' : x * ((x - 1) * (x + 2)) = 0 := by linear_combination (-1 / 12) * h
  rcases mul_eq_zero.1 h' with rfl | h'
  · exact Or.inl ⟨rfl, by norm_num [hills]⟩
  · rcases mul_eq_zero.1 h' with h' | h'
    · obtain rfl : x = 1 := by linarith
      exact Or.inr (Or.inl ⟨rfl, by norm_num [hills]⟩)
    · obtain rfl : x = -2 := by linarith
      exact Or.inr (Or.inr ⟨rfl, by norm_num [hills]⟩)

theorem hills_neg (c x : ℝ) : hills (-c) x = hills c (-x) := by
  rw [hills, hills]
  ring

theorem hills_neg_one_of_deriv_eq_zero (h : deriv (hills (-1)) x = 0) :
    (x = 0 ∧ hills (-1) x = -2) ∨ (x = -1 ∧ hills (-1) x = 3) ∨ (x = 2 ∧ hills (-1) x = 30) := by
  rw [(hasDerivAt_hills (-1) x).deriv] at h
  have h' : x * ((x + 1) * (x - 2)) = 0 := by linear_combination (-1 / 12) * h
  rcases mul_eq_zero.1 h' with rfl | h'
  · exact Or.inl ⟨rfl, by norm_num [hills]⟩
  · rcases mul_eq_zero.1 h' with h' | h'
    · obtain rfl : x = -1 := by linarith
      exact Or.inr (Or.inl ⟨rfl, by norm_num [hills]⟩)
    · obtain rfl : x = 2 := by linarith
      exact Or.inr (Or.inr ⟨rfl, by norm_num [hills]⟩)

theorem hills_le_of_le_abs (hc : |c| ≤ 1) (hx : 39 / 10 ≤ |x|) : hills c x ≤ -10 := by
  have h₁ : -(c * x) ≤ |x| := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) hc)
  have h₂ : 12 - 4 * c * x - 3 * x ^ 2 ≤ -1 := by
    rw [← sq_abs x]
    nlinarith
  have h₃ : 15 ≤ x ^ 2 := by
    rw [← sq_abs x]
    nlinarith
  rw [hills]
  nlinarith

theorem hills_mem_of_abs_le (hc : |c| ≤ 1) (hx : |x| ≤ 1 / 5) :
    hills c x ∈ Set.Icc (-2) (-13 / 10) := by
  have h₁ : |c * x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) hc
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h₁.trans hx)
  have h₃ : x ^ 2 ≤ 1 / 25 := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  have h₄ := sq_nonneg x
  rw [hills]
  constructor <;> nlinarith

theorem le_hills_one (h₁ : -21 / 10 ≤ x) (h₂ : x ≤ -9 / 10) : 6 ≤ hills 1 x := by
  rw [hills]
  rcases le_total x (-3 / 2) with h | h
  · have h₃ : 9 / 4 ≤ x ^ 2 := by nlinarith
    have h₄ : 7 ≤ 12 - 4 * 1 * x - 3 * x ^ 2 := by nlinarith
    nlinarith
  · have h₃ : 81 / 100 ≤ x ^ 2 := by nlinarith
    have h₄ : 11 ≤ 12 - 4 * 1 * x - 3 * x ^ 2 := by nlinarith
    nlinarith

theorem le_hills (hc : |c| ≤ 1) (h₁ : 8 / 10 ≤ x) (h₂ : x ≤ 11 / 10) : 1 / 10 ≤ hills c x := by
  obtain ⟨-, hc⟩ := abs_le.1 hc
  have h₃ : 64 / 100 ≤ x ^ 2 := by nlinarith
  have h₄ : 39 / 10 ≤ 12 - 4 * c * x - 3 * x ^ 2 := by nlinarith
  rw [hills]
  nlinarith

theorem neg_two_le_hills_one (h₁ : -21 / 10 ≤ x) (h₂ : x ≤ 11 / 10) : -2 ≤ hills 1 x := by
  have : 0 ≤ x ^ 2 * (12 - 4 * 1 * x - 3 * x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith)
  rw [hills]
  linarith

theorem hills_one_le (h : -1 / 10 ≤ x) : hills 1 x ≤ 3 := by
  have : 0 ≤ (x - 1) ^ 2 * (3 * x ^ 2 + 10 * x + 5) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg x])
  rw [hills]
  linarith

/-- The points of the first coordinate around which the hills are cut. -/
def hillsCut : Fin 5 → ℝ :=
  ![-4, -2, 0, 1, 4]

/-- The points of the second coordinate around which the hills are cut. -/
def hillsRow : Fin 3 → ℝ :=
  ![-4, 0, 5]

theorem monotone_hillsCut : Monotone hillsCut := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> (simp [hillsCut]; try norm_num)

theorem monotone_hillsRow : Monotone hillsRow := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> simp [hillsRow]

section Table

variable {a b : ℕ} {f : Fin (a + 1) →o Fin 5} {g : Fin (b + 1) →o Fin 3}

/-- Where the hills may be cut, from the number `A i` of rows below them at the point `i`. -/
theorem isPlanar_hills (hc : |c| ≤ 1) (A : Fin 5 → ℕ)
    (hA : ∀ (i : Fin 5) (r : Fin 3) (x : ℝ), |x - hillsCut i| ≤ 1 / 10 → (r : ℕ) < A i →
      hillsRow r + 1 / 10 ≤ hills c x)
    (hg : ∀ x, deriv (hills c) x = 0 → ∀ j, hillsRow (g j) + 1 / 10 ≤ hills c x ∨
      hills c x + 1 ≤ hillsRow (g j) - 1 / 10)
    (h : ∀ i, (g (Fin.last b) : ℕ) < A (f i) ∨ (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0) :
    IsPlanar (hillsCut ∘ f) (hillsRow ∘ g) (hills c) where
  monotone_left := monotone_hillsCut.comp f.monotone
  monotone_right := monotone_hillsRow.comp g.monotone
  first i z hz := by
    refine (h i).imp (hA _ _ z hz) fun h' => ?_
    have key : ∀ (k : Fin 5) (r : Fin 3), |z - hillsCut k| ≤ 1 / 10 →
        (![0, 3, 1, 3, 0] : Fin 5 → ℕ) k ≤ r → hills c z + 1 ≤ hillsRow r - 1 / 10 := by
      intro k r hz h'
      have hr : -4 ≤ hillsRow r := monotone_hillsRow (Fin.zero_le r)
      obtain ⟨h₁, h₂⟩ := abs_le.1 hz
      fin_cases k <;> simp only [hillsCut, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] at h₁ h₂ h'
      · linarith [hills_le_of_le_abs (x := z) hc (le_abs.2 (Or.inr (by linarith)))]
      · omega
      · have hr : 0 ≤ hillsRow r := monotone_hillsRow (show 1 ≤ r from h')
        linarith [(hills_mem_of_abs_le (x := z) hc (abs_le.2 ⟨by linarith, by linarith⟩)).2]
      · omega
      · linarith [hills_le_of_le_abs (x := z) hc (le_abs.2 (Or.inl (by linarith)))]
    exact key _ _ hz h'
  second z _ _ hd j := hg z hd j

theorem le_hillsRow_add (hc : |c| ≤ 1) (i : Fin 5) (r : Fin 3) (hx : |x - hillsCut i| ≤ 1 / 10)
    (h : (r : ℕ) < (![0, 0, 1, 2, 0] : Fin 5 → ℕ) i) : hillsRow r + 1 / 10 ≤ hills c x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  fin_cases i <;> simp only [hillsCut, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] at h₁ h₂ h
  · omega
  · omega
  · obtain rfl : r = 0 := by omega
    change -4 + 1 / 10 ≤ _
    linarith [(hills_mem_of_abs_le (x := x) hc (abs_le.2 ⟨by linarith, by linarith⟩)).1]
  · have hr : hillsRow r ≤ 0 := monotone_hillsRow (show r ≤ 1 by omega)
    linarith [le_hills (x := x) hc (by linarith) (by linarith)]
  · omega

/-- Where the hills may be cut for every `c`: at the points and rows that the two hills do not
pass. -/
theorem isPlanar_hills_of_abs_le (hc : |c| ≤ 1) (h : ∀ i, (g (Fin.last b) : ℕ) < 2 ∧
    ((g (Fin.last b) : ℕ) < (![0, 0, 1, 2, 0] : Fin 5 → ℕ) (f i) ∨
      (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0)) :
    IsPlanar (hillsCut ∘ f) (hillsRow ∘ g) (hills c) := by
  refine isPlanar_hills hc _ (fun i r x => le_hillsRow_add hc i r) (fun x hx j => ?_)
    fun i => (h i).2
  have hj : (g j : ℕ) < 2 := (Fin.le_def.1 (g.monotone (Fin.le_last j))).trans_lt (h 0).1
  obtain hj | hj : g j = 0 ∨ g j = 1 := by omega
  · rw [hj]
    left
    change -4 + 1 / 10 ≤ _
    rcases hills_of_deriv_eq_zero hc hx with h | h <;> linarith
  · rw [hj]
    change 0 + 1 / 10 ≤ _ ∨ _ ≤ 0 - 1 / 10
    rcases hills_of_deriv_eq_zero hc hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem hillsRow_cut (r : Fin 3) {v : ℝ} (hv : v = -2 ∨ v = 3 ∨ v = 30) :
    hillsRow r + 1 / 10 ≤ v ∨ v + 1 ≤ hillsRow r - 1 / 10 := by
  fin_cases r <;> simp only [hillsRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> rcases hv with rfl | rfl | rfl <;> norm_num

/-- Where the hills with the higher one on the left may be cut. -/
theorem isPlanar_hills_one (h : ∀ i, (g (Fin.last b) : ℕ) < (![0, 3, 1, 2, 0] : Fin 5 → ℕ) (f i) ∨
    (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0) :
    IsPlanar (hillsCut ∘ f) (hillsRow ∘ g) (hills 1) := by
  have hc : |(1 : ℝ)| ≤ 1 := by norm_num
  refine isPlanar_hills hc _ (fun i r x hx hi => ?_) (fun x hx j => hillsRow_cut _
    ((hills_one_of_deriv_eq_zero hx).imp And.right (Or.imp And.right And.right))) h
  rcases eq_or_ne i 1 with rfl | hi'
  · have hr : hillsRow r ≤ 5 := monotone_hillsRow (Fin.le_last r)
    obtain ⟨h₁, h₂⟩ := abs_le.1 hx
    change _ ≤ x - -2 at h₁
    change x - -2 ≤ _ at h₂
    linarith [le_hills_one (x := x) (by linarith) (by linarith)]
  · refine le_hillsRow_add hc i r hx (hi.trans_eq ?_)
    fin_cases i <;> first | rfl | exact absurd rfl hi'

/-- Where the hills with the higher one on the right may be cut. -/
theorem isPlanar_hills_neg_one
    (h : ∀ i, (g (Fin.last b) : ℕ) < (![0, 0, 1, 3, 0] : Fin 5 → ℕ) (f i) ∨
      (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0) :
    IsPlanar (hillsCut ∘ f) (hillsRow ∘ g) (hills (-1)) := by
  have hc : |(-1 : ℝ)| ≤ 1 := by norm_num
  refine isPlanar_hills hc _ (fun i r x hx hi => ?_) (fun x hx j => hillsRow_cut _
    ((hills_neg_one_of_deriv_eq_zero hx).imp And.right (Or.imp And.right And.right))) h
  rcases eq_or_ne i 3 with rfl | hi'
  · have hr : hillsRow r ≤ 5 := monotone_hillsRow (Fin.le_last r)
    obtain ⟨h₁, h₂⟩ := abs_le.1 hx
    change _ ≤ x - 1 at h₁
    change x - 1 ≤ _ at h₂
    rw [hills_neg]
    linarith [le_hills_one (x := -x) (by linarith) (by linarith)]
  · refine le_hillsRow_add hc i r hx (hi.trans_eq ?_)
    fin_cases i <;> first | rfl | exact absurd rfl hi'

end Table

/-- The hills may be changed to a slope that falls from the high hill, or from a place between it
and the valley, to the right side. -/
theorem isPlanar_slope {p t : ℝ} (hp : -2 ≤ p) (hp' : p ≤ -1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsPlanar ![p, 4] ![-4, 5] fun z => (1 - t) * hills 1 z + t * (3 - 5 * z) := by
  have lo : ∀ {m A B : ℝ}, m ≤ A → m ≤ B → m ≤ (1 - t) * A + t * B := fun hA hB => by
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left hB ht]
  have up : ∀ {m A B : ℝ}, A ≤ m → B ≤ m → (1 - t) * A + t * B ≤ m := fun hA hB => by
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left hB ht]
  have hl : ∀ z, -21 / 10 ≤ z → z ≤ -9 / 10 → 6 ≤ (1 - t) * hills 1 z + t * (3 - 5 * z) :=
    fun z h₁ h₂ => lo (le_hills_one h₁ h₂) (by linarith)
  have hy : Monotone (![-4, 5] : Fin 2 → ℝ) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    norm_num
  refine ⟨?_, hy, fun i z hz => ?_, fun z h₁ h₂ hd j => ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    change p ≤ 4
    linarith
  · obtain ⟨h₁, h₂⟩ := abs_le.1 hz
    fin_cases i
    · left
      change -(1 / 10) ≤ z - p at h₁
      change z - p ≤ 1 / 10 at h₂
      change 5 + 1 / 10 ≤ _
      linarith [hl z (by linarith) (by linarith)]
    · right
      change -(1 / 10) ≤ z - 4 at h₁
      change z - 4 ≤ 1 / 10 at h₂
      change _ ≤ -4 - 1 / 10
      have h₃ := hills_le_of_le_abs (c := 1) (x := z) (by norm_num)
        (le_abs.2 (Or.inl (by linarith)))
      linarith [up h₃ (show 3 - 5 * z ≤ -10 by linarith)]
  · have hd' : HasDerivAt (fun z => 3 - 5 * z) (-5) z := by
      simpa using ((hasDerivAt_id' z).const_mul 5).const_sub 3
    replace hd := (((hasDerivAt_hills 1 z).const_mul (1 - t)).add
      (hd'.const_mul t)).deriv.symm.trans hd
    have hq : z * ((z - 1) * (z + 2)) ≤ 0 := by
      by_contra! hq
      have h₃ := mul_nonneg (sub_nonneg.2 ht') hq.le
      obtain rfl : t = 0 := by linarith
      linarith
    change p - 1 / 10 < z at h₁
    rcases le_or_gt z (-2) with hz | hz
    · left
      have hj : (![-4, 5] : Fin 2 → ℝ) j ≤ 5 := hy (Fin.le_last j)
      linarith [hl z (by linarith) (by linarith)]
    · have h₃ : 0 ≤ z := by
        by_contra! h₃
        have := mul_pos_of_neg_of_neg h₃ (mul_neg_of_neg_of_pos (show z - 1 < 0 by linarith)
          (show 0 < z + 2 by linarith))
        linarith
      have h₄ : z ≤ 1 := by
        by_contra! h₄
        have := mul_pos (show 0 < z by linarith) (mul_pos (sub_pos.2 h₄)
          (show 0 < z + 2 by linarith))
        linarith
      have := lo (neg_two_le_hills_one (x := z) (by linarith) (by linarith))
        (show -2 ≤ 3 - 5 * z by linarith)
      have := up (hills_one_le (x := z) (by linarith)) (show 3 - 5 * z ≤ 3 by linarith)
      fin_cases j
      · left
        change -4 + 1 / 10 ≤ _
        linarith
      · right
        change _ ≤ 5 - 1 / 10
        linarith

theorem isPlanar_hills_one_row {x : Fin 2 → ℝ} {y : Fin 1 → ℝ} (hx : x 0 ≤ x 1) (hy : y 0 = 0)
    (h : ∀ i z, |z - x i| ≤ 1 / 10 → 0 + 1 / 10 ≤ hills 1 z ∨ hills 1 z + 1 ≤ 0 - 1 / 10) :
    IsPlanar x y (hills 1) := by
  refine ⟨?_, fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j], fun i z hz => ?_,
    fun z _ _ hd j => ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    exact hx
  · change y 0 + 1 / 10 ≤ _ ∨ _ ≤ y 0 - 1 / 10
    rw [hy]
    exact h i z hz
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hy]
    exact hillsRow_cut 1 ((hills_one_of_deriv_eq_zero hd).imp And.right
      (Or.imp And.right And.right))

/-- The hills may be cut near the high hill and near the valley. -/
theorem isPlanar_fall {x : Fin 2 → ℝ} {y : Fin 1 → ℝ} (h₀ : x 0 ∈ Set.Icc (-2) (-19 / 10))
    (h₁ : x 1 ∈ Set.Icc (-1 / 10) 0) (hy : y 0 = 0) : IsPlanar x y (hills 1) := by
  refine isPlanar_hills_one_row (by linarith [h₀.2, h₁.1]) hy fun i z hz => ?_
  obtain ⟨h₂, h₃⟩ := abs_le.1 hz
  fin_cases i
  · change -(1 / 10) ≤ z - x 0 at h₂
    change z - x 0 ≤ 1 / 10 at h₃
    exact Or.inl (by linarith [le_hills_one (x := z) (by linarith [h₀.1]) (by linarith [h₀.2])])
  · change -(1 / 10) ≤ z - x 1 at h₂
    change z - x 1 ≤ 1 / 10 at h₃
    exact Or.inr (by linarith [(hills_mem_of_abs_le (c := 1) (x := z) (by norm_num)
      (abs_le.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)).2])

/-- The hills may be cut near the valley and near the low hill. -/
theorem isPlanar_rise {x : Fin 2 → ℝ} {y : Fin 1 → ℝ} (h₀ : x 0 ∈ Set.Icc 0 (1 / 10))
    (h₁ : x 1 ∈ Set.Icc (9 / 10) 1) (hy : y 0 = 0) : IsPlanar x y (hills 1) := by
  refine isPlanar_hills_one_row (by linarith [h₀.2, h₁.1]) hy fun i z hz => ?_
  obtain ⟨h₂, h₃⟩ := abs_le.1 hz
  fin_cases i
  · change -(1 / 10) ≤ z - x 0 at h₂
    change z - x 0 ≤ 1 / 10 at h₃
    exact Or.inr (by linarith [(hills_mem_of_abs_le (c := 1) (x := z) (by norm_num)
      (abs_le.2 ⟨by linarith [h₀.1], by linarith [h₀.2]⟩)).2])
  · change -(1 / 10) ≤ z - x 1 at h₂
    change z - x 1 ≤ 1 / 10 at h₃
    exact Or.inl ((zero_add _).trans_le
      (le_hills (by norm_num) (by linarith [h₁.1]) (by linarith [h₁.2])))

end AdditionalLemmas
