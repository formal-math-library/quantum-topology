/-
The half twists of the letters act on the group of the page by the Artin automorphisms.
-/
import Canon.Lemmas.Braid.StraightenHomeo
import Canon.Lemmas.Braid.ArtinWord
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.Braid.PageGroup

/-!
# The action of the half twists on the group of the page

The group of the page of a closed braid on `n` strands is free on the loops `x_0, …, x_{n-1}`
around the points `0, …, n - 1`, and the crossing function of
`Braid.Straighten.exists_page_cocycle` computes the class of a loop from its crossings with the
rays that go up from these points. This file shows that the half twist of a letter acts on this
free group by the Artin automorphism of the letter: a loop around a point away from the two
points of the letter and a loop around both points are fixed by the half twist, and a lasso
that enters the disc which the half twist turns rigidly is carried to a lasso around the other
point.

## Main results

* `Braid.Straighten.exists_loop_artin_true`, `Braid.Straighten.exists_loop_artin_false`: the
  two lassos and their images.
* `Braid.Straighten.exists_mulEquiv_freeGroup_page`: the isomorphism of the group of the page
  with the free group that carries the half twists to the Artin automorphisms.
* `Braid.Straighten.exists_page_cocycle_artin`: the same isomorphism together with its crossing
  function.
-/

open Set MulOpposite

namespace Braid.Straighten

variable {n : ℕ}

/-- The real part of the centre of a letter. -/
theorem centre_re (a : Fin (n - 1) × Bool) : (centre a).re = a.1.val + 1 / 2 := by
  simp [centre]

/-- The centre of a letter is real. -/
theorem centre_im (a : Fin (n - 1) × Bool) : (centre a).im = 0 := by
  simp [centre]

/-- The damping factor lies between `0` and `1`. -/
theorem cutoff_mem_Icc (ρ : ℝ) : cutoff ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A letter on `n` strands has its two points among the points `0, …, n - 1`. -/
theorem val_add_two_le (a : Fin (n - 1) × Bool) : (a.1.val : ℝ) + 2 ≤ n := by
  have h := a.1.isLt
  have h' : a.1.val + 2 ≤ n := by omega
  exact_mod_cast h'

/-- The half twist of a letter sends the points of the real axis at distance between `5 / 8`
and `7 / 8` from the centre, on the right of the centre for a generator and on its left for the
inverse of a generator, into the cut page: they turn about the centre through the lower half
plane. -/
theorem letterMap_one_centre_add_mem_pageCut (a : Fin (n - 1) × Bool) {r : ℝ}
    (h1 : 5 / 8 ≤ |r|) (h2 : |r| ≤ 7 / 8) (hr : if a.2 then 0 < r else r < 0) :
    letterMap a 1 (centre a + r) ∈ pageCut n := by
  obtain ⟨hκ0, hκ1⟩ := cutoff_mem_Icc ‖centre a + (r : ℂ) - centre a‖
  set κ := cutoff ‖centre a + (r : ℂ) - centre a‖ with hκ
  set θ : ℝ := turnAngle a.2 1 * κ with hθ
  have hP : letterMap a 1 (centre a + r) =
      centre a + Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) := by
    rw [letterMap, twist, ← hκ, ← hθ, add_sub_cancel_left]
  have hre : (letterMap a 1 (centre a + r)).re = a.1.val + 1 / 2 + Real.cos θ * r := by
    rw [hP]
    simp [centre_re, Complex.exp_ofReal_mul_I_re]
  have him : (letterMap a 1 (centre a + r)).im = Real.sin θ * r := by
    rw [hP]
    simp [centre_im, Complex.exp_ofReal_mul_I_im]
  have hsign : Real.sin θ * r ≤ 0 := by
    rcases a with ⟨i, b⟩
    cases b
    · have hθ' : θ = Real.pi * κ := by
        simp [hθ, turnAngle, Real.smoothTransition.one_of_one_le le_rfl]
      have hr' : r < 0 := by simpa using hr
      have hs : 0 ≤ Real.sin θ := by
        rw [hθ']
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos])
      nlinarith
    · have hθ' : θ = -(Real.pi * κ) := by
        simp [hθ, turnAngle, Real.smoothTransition.one_of_one_le le_rfl]
      have hr' : 0 < r := by simpa using hr
      have hs : Real.sin θ ≤ 0 := by
        rw [hθ']
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      nlinarith
  have hcos : |Real.cos θ * r| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg r) (Real.abs_cos_le_one θ)
  have hn := val_add_two_le a
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hre]
    have := (abs_le.1 hcos).2
    linarith
  · obtain ⟨hk1, hk2⟩ := hk
    rw [him] at hk2
    rw [hre] at hk1
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at h1
      norm_num at h1
    have hsin : Real.sin θ = 0 := by
      have h0 : Real.sin θ * r = 0 := le_antisymm hsign hk2
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hr0
    have hsq : (Real.cos θ * r) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hsin] at this
      have hc : Real.cos θ ^ 2 = 1 := by linarith [this]
      rw [mul_pow, hc, one_mul]
    have habs : |Real.cos θ * r| = |r| := by
      rw [← sq_eq_sq_iff_abs_eq_abs]
      exact hsq
    rcases le_or_gt 0 (Real.cos θ * r) with hpos | hneg
    · rw [abs_of_nonneg hpos] at habs
      have h3 : (a.1.val : ℝ) + 1 < k.val := by linarith
      have h4 : (k.val : ℝ) < a.1.val + 2 := by linarith
      have h3' : a.1.val + 1 < k.val := by exact_mod_cast h3
      have h4' : k.val < a.1.val + 2 := by exact_mod_cast h4
      omega
    · rw [abs_of_neg hneg] at habs
      have h3 : (k.val : ℝ) < a.1.val := by linarith
      have h4 : (a.1.val : ℝ) < k.val + 1 := by linarith
      have h3' : k.val < a.1.val := by exact_mod_cast h3
      have h4' : a.1.val < k.val + 1 := by exact_mod_cast h4
      omega

/-- The half twist of a letter fixes the points at distance at least `7 / 8` from the centre. -/
theorem letterMap_one_of_le (a : Fin (n - 1) × Bool) {p : ℂ} (h : 7 / 8 ≤ ‖p - centre a‖) :
    letterMap a 1 p = p :=
  twist_of_le _ h

/-- The half twist of a letter is the point reflection in the centre on the disc of radius
`5 / 8`. -/
theorem letterMap_one_of_ge (a : Fin (n - 1) × Bool) {p : ℂ} (h : ‖p - centre a‖ ≤ 5 / 8) :
    letterMap a 1 p = 2 * centre a - p := by
  have hexp : Complex.exp ((turnAngle a.2 1 : ℝ) * Complex.I) = -1 := by
    rcases a with ⟨i, b⟩
    cases b
    · simp [turnAngle, Real.smoothTransition.one_of_one_le le_rfl]
    · simp [turnAngle, Real.smoothTransition.one_of_one_le le_rfl, Complex.exp_neg]
  rw [letterMap, twist_of_ge _ h, hexp]
  ring

/-! ### Points of the page and of the cut page -/

/-- The cut page lies in the page. -/
private theorem pageCut_subset_page' (n : ℕ) : pageCut n ⊆ page n := by
  intro p hp
  refine ⟨hp.1, fun k hk => hp.2 k ?_⟩
  rw [hk]
  simp

/-- The strips around the rays lie in the page. -/
private theorem sheet_subset_page' (k : Fin n) : sheet n k ⊆ page n := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  refine ⟨by have := (abs_lt.1 h1).2; linarith, fun j hj => ?_⟩
  rw [hj] at h2
  simp at h2

/-- A point on the left of the axis of the braid whose real part lies strictly between two
consecutive integers lies in the cut page. -/
private theorem mem_pageCut_of_strip {z : ℂ} (m : ℤ) (hn : z.re < n) (h1 : (m : ℝ) < z.re)
    (h2 : z.re < m + 1) : z ∈ pageCut n := by
  refine ⟨hn, fun k hk => ?_⟩
  rw [hk.1] at h1 h2
  have h1' : m < (k.val : ℤ) := by exact_mod_cast h1
  have h2' : (k.val : ℤ) < m + 1 := by exact_mod_cast h2
  omega

/-- A point at height at least `7 / 8` above or below the real axis lies at distance at least
`7 / 8` from the centre of a letter. -/
private theorem le_norm_sub_centre_of_im (a : Fin (n - 1) × Bool) {z : ℂ} (h : 7 / 8 ≤ |z.im|) :
    7 / 8 ≤ ‖z - centre a‖ := by
  have h1 : (z - centre a).im = z.im := by simp [centre_im]
  calc (7 / 8 : ℝ) ≤ |z.im| := h
    _ = |(z - centre a).im| := by rw [h1]
    _ ≤ ‖z - centre a‖ := Complex.abs_im_le_norm _

/-- A point whose real part differs by at least `7 / 8` from the centre of a letter lies at
distance at least `7 / 8` from the centre. -/
private theorem le_norm_sub_centre_of_re (a : Fin (n - 1) × Bool) {z : ℂ}
    (h : 7 / 8 ≤ |z.re - (a.1.val + 1 / 2)|) : 7 / 8 ≤ ‖z - centre a‖ := by
  have h1 : (z - centre a).re = z.re - (a.1.val + 1 / 2) := by simp [centre_re]
  calc (7 / 8 : ℝ) ≤ |z.re - (a.1.val + 1 / 2)| := h
    _ = |(z - centre a).re| := by rw [h1]
    _ ≤ ‖z - centre a‖ := Complex.abs_re_le_norm _

/-- A property of all the points of a rectangle holds along the segment between two points of
the rectangle. -/
private theorem segment_of_box {P : ℂ → Prop} {a b c d x₁ x₂ y₁ y₂ : ℝ}
    (ha : a ∈ Icc x₁ x₂) (hb : b ∈ Icc y₁ y₂) (hc : c ∈ Icc x₁ x₂) (hd : d ∈ Icc y₁ y₂)
    (h : ∀ z : ℂ, z.re ∈ Icc x₁ x₂ → z.im ∈ Icc y₁ y₂ → P z) (t : unitInterval) :
    P (Path.segment (⟨a, b⟩ : ℂ) ⟨c, d⟩ t) := by
  have h0 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  have hre : (Path.segment (⟨a, b⟩ : ℂ) ⟨c, d⟩ t).re = (1 - (t : ℝ)) • a + (t : ℝ) • c := by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  have him : (Path.segment (⟨a, b⟩ : ℂ) ⟨c, d⟩ t).im = (1 - (t : ℝ)) • b + (t : ℝ) • d := by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  refine h _ ?_ ?_
  · rw [hre]
    exact convex_Icc x₁ x₂ ha hc h0 t.2.1 (by ring)
  · rw [him]
    exact convex_Icc y₁ y₂ hb hd h0 t.2.1 (by ring)

/-! ### The value of a path of the page -/

section Value

variable {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ} {S : Set ℂ}

/-- The path `p` runs in the page and in the set `S`, and `Ψ` gives it the value `v`. -/
private def IsVal (Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ) (S : Set ℂ) {x y : ℂ}
    (p : Path x y) (v : (FreeGroup (Fin n))ᵐᵒᵖ) : Prop :=
  (∀ t, p t ∈ page n ∩ S) ∧ Ψ _ _ p = v

/-- The value of a composite path is the product of the values. -/
private theorem IsVal.trans
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    {x y z : ℂ} {p : Path x y} {q : Path y z} {v w : (FreeGroup (Fin n))ᵐᵒᵖ}
    (hp : IsVal Ψ S p v) (hq : IsVal Ψ S q w) : IsVal Ψ S (p.trans q) (v * w) :=
  ⟨Path.trans_mem hp.1 hq.1,
    by rw [hM p q (fun t => (hp.1 t).1) (fun t => (hq.1 t).1), hp.2, hq.2]⟩

/-- A path of the cut page has the value `1`. -/
private theorem IsVal.cut
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    {x y : ℂ} {p : Path x y} (h : ∀ t, p t ∈ pageCut n ∩ S) : IsVal Ψ S p 1 :=
  ⟨fun t => ⟨pageCut_subset_page' n (h t).1, (h t).2⟩, hC p fun t => (h t).1⟩

/-- A path in the strip around a ray has the value given by the sides of its endpoints. -/
private theorem IsVal.sheet
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (k : Fin n) {x y : ℂ} {p : Path x y} (h : ∀ t, p t ∈ sheet n k ∩ S) :
    IsVal Ψ S p (op (side k y * (side k x)⁻¹)) :=
  ⟨fun t => ⟨sheet_subset_page' k (h t).1, (h t).2⟩, hS k p fun t => (h t).1⟩

end Value
/-! ### Loops of the page that the half twist of a letter fixes -/

/-- The loop of the page that runs below the real axis to the right of the point `k`, goes up,
crosses the ray of `k` to the left and returns below the real axis. -/
private noncomputable def loopAround (n k : ℕ) : Path (base n) (base n) :=
  (Path.segment (base n) ⟨k + 1 / 8, -2⟩).trans <|
  (Path.segment (⟨k + 1 / 8, -2⟩ : ℂ) ⟨k + 1 / 8, 1 / 8⟩).trans <|
  (Path.segment (⟨k + 1 / 8, 1 / 8⟩ : ℂ) ⟨k - 1 / 8, 1 / 8⟩).trans <|
  (Path.segment (⟨k - 1 / 8, 1 / 8⟩ : ℂ) ⟨k - 1 / 8, -2⟩).trans <|
  Path.segment (⟨k - 1 / 8, -2⟩ : ℂ) (base n)

/-- The loop of the page that runs around the two points `i` and `i + 1` at distance more than
`7 / 8` from their midpoint: it crosses the ray of `i + 1` and then the ray of `i`. -/
private noncomputable def loopAroundPair (n i : ℕ) : Path (base n) (base n) :=
  (Path.segment (base n) ⟨i + 7 / 4, -2⟩).trans <|
  (Path.segment (⟨i + 7 / 4, -2⟩ : ℂ) ⟨i + 7 / 4, 5 / 4⟩).trans <|
  (Path.segment (⟨i + 7 / 4, 5 / 4⟩ : ℂ) ⟨i + 9 / 8, 5 / 4⟩).trans <|
  (Path.segment (⟨i + 9 / 8, 5 / 4⟩ : ℂ) ⟨i + 7 / 8, 5 / 4⟩).trans <|
  (Path.segment (⟨i + 7 / 8, 5 / 4⟩ : ℂ) ⟨i + 1 / 8, 5 / 4⟩).trans <|
  (Path.segment (⟨i + 1 / 8, 5 / 4⟩ : ℂ) ⟨i - 1 / 8, 5 / 4⟩).trans <|
  (Path.segment (⟨i - 1 / 8, 5 / 4⟩ : ℂ) ⟨i - 3 / 4, 5 / 4⟩).trans <|
  (Path.segment (⟨i - 3 / 4, 5 / 4⟩ : ℂ) ⟨i - 3 / 4, -2⟩).trans <|
  Path.segment (⟨i - 3 / 4, -2⟩ : ℂ) (base n)

section Loops

variable {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}

/-- The loop around a point `k` other than the two points of the letter `a` stays at distance
at least `7 / 8` from the centre of `a`, and its value is the generator `x_k`. -/
private theorem isVal_loopAround
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (a : Fin (n - 1) × Bool) (k : Fin n)
    (hk : (k.val : ℝ) + 1 ≤ a.1.val ∨ (a.1.val : ℝ) + 2 ≤ k.val) :
    IsVal Ψ {z | 7 / 8 ≤ ‖z - centre a‖} (loopAround n k) (op (FreeGroup.of k)) := by
  have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hfar : ∀ z : ℂ, z.re ∈ Icc ((k.val : ℝ) - 1 / 8) (k.val + 1 / 8) →
      7 / 8 ≤ ‖z - centre a‖ := by
    intro z hz
    refine le_norm_sub_centre_of_re a (le_abs.2 ?_)
    rcases hk with hk | hk
    · exact Or.inr (by linarith [hz.2])
    · exact Or.inl (by linarith [hz.1])
  have hlow : ∀ z : ℂ, z.im ∈ Icc (-2 : ℝ) (-2) → 7 / 8 ≤ ‖z - centre a‖ := fun z hz =>
    le_norm_sub_centre_of_im a (le_abs.2 (Or.inr (by linarith [hz.2])))
  have key : IsVal Ψ {z | 7 / 8 ≤ ‖z - centre a‖} (loopAround n k)
      (1 * (1 * (op (side k ⟨k.val - 1 / 8, 1 / 8⟩ * (side k ⟨k.val + 1 / 8, 1 / 8⟩)⁻¹) *
        (1 * 1)))) := by
    refine (IsVal.cut hC ?_).trans hM <| (IsVal.cut hC ?_).trans hM <|
      (IsVal.sheet hS k ?_).trans hM <| (IsVal.cut hC ?_).trans hM (IsVal.cut hC ?_)
    · exact segment_of_box (x₁ := k.val + 1 / 8) (x₂ := n - 1 / 4) (y₁ := -2) (y₂ := -2)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_im_neg (by linarith [hx.2]) (by linarith [hy.2]),
          hlow z hy⟩
    · exact segment_of_box (x₁ := k.val + 1 / 8) (x₂ := k.val + 1 / 8) (y₁ := -2) (y₂ := 1 / 8)
        ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, le_rfl⟩ ⟨by norm_num, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_strip k.val (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]),
          hfar z ⟨by linarith [hx.1], hx.2⟩⟩
    · exact segment_of_box (x₁ := k.val - 1 / 8) (x₂ := k.val + 1 / 8) (y₁ := 1 / 8) (y₂ := 1 / 8)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨⟨abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          by linarith [hy.1]⟩, hfar z hx⟩
    · exact segment_of_box (x₁ := k.val - 1 / 8) (x₂ := k.val - 1 / 8) (y₁ := -2) (y₂ := 1 / 8)
        ⟨le_rfl, le_rfl⟩ ⟨by norm_num, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by norm_num⟩
        fun z hx hy => ⟨mem_pageCut_of_strip (k.val - 1) (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]),
          hfar z ⟨hx.1, by linarith [hx.2]⟩⟩
    · exact segment_of_box (x₁ := k.val - 1 / 8) (x₂ := n - 1 / 4) (y₁ := -2) (y₂ := -2)
        ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_im_neg (by linarith [hx.2]) (by linarith [hy.2]),
          hlow z hy⟩
  have h1 : side k (⟨k.val - 1 / 8, 1 / 8⟩ : ℂ) = FreeGroup.of k := by
    simp [side]
  have h2 : side k (⟨k.val + 1 / 8, 1 / 8⟩ : ℂ) = 1 := by
    simp [side]
  rw [h1, h2] at key
  simpa using key

end Loops
section Loops

variable {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}

/-- The loop around the two points of the letter `a` stays at distance at least `7 / 8` from
the centre of `a`, and its value is the product `x_i x_{i+1}` of the two generators. -/
private theorem isVal_loopAroundPair
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (a : Fin (n - 1) × Bool) :
    IsVal Ψ {z | 7 / 8 ≤ ‖z - centre a‖} (loopAroundPair n a.1.val)
      (op (FreeGroup.of (⟨a.1.val, by have := a.1.isLt; omega⟩ : Fin n) *
        FreeGroup.of ⟨a.1.val + 1, by have := a.1.isLt; omega⟩)) := by
  have hn := val_add_two_le a
  set k₀ : Fin n := ⟨a.1.val, by have := a.1.isLt; omega⟩ with hk₀
  set k₁ : Fin n := ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ with hk₁
  have hlow : ∀ z : ℂ, z.im ∈ Icc (-2 : ℝ) (-2) → 7 / 8 ≤ ‖z - centre a‖ := fun z hz =>
    le_norm_sub_centre_of_im a (le_abs.2 (Or.inr (by linarith [hz.2])))
  have hhigh : ∀ z : ℂ, z.im ∈ Icc (5 / 4 : ℝ) (5 / 4) → 7 / 8 ≤ ‖z - centre a‖ := fun z hz =>
    le_norm_sub_centre_of_im a (le_abs.2 (Or.inl (by linarith [hz.1])))
  have hv₀ : ((k₀.val : ℕ) : ℝ) = a.1.val := rfl
  have hv₁ : ((k₁.val : ℕ) : ℝ) = a.1.val + 1 := by
    simp [hk₁]
  have key : IsVal Ψ {z | 7 / 8 ≤ ‖z - centre a‖} (loopAroundPair n a.1.val)
      (1 * (1 * (1 * (op (side k₁ ⟨a.1.val + 7 / 8, 5 / 4⟩ *
        (side k₁ ⟨a.1.val + 9 / 8, 5 / 4⟩)⁻¹) *
        (1 * (op (side k₀ ⟨a.1.val - 1 / 8, 5 / 4⟩ * (side k₀ ⟨a.1.val + 1 / 8, 5 / 4⟩)⁻¹) *
        (1 * (1 * 1)))))))) := by
    refine (IsVal.cut hC ?_).trans hM <| (IsVal.cut hC ?_).trans hM <|
      (IsVal.cut hC ?_).trans hM <| (IsVal.sheet hS k₁ ?_).trans hM <|
      (IsVal.cut hC ?_).trans hM <| (IsVal.sheet hS k₀ ?_).trans hM <|
      (IsVal.cut hC ?_).trans hM <| (IsVal.cut hC ?_).trans hM (IsVal.cut hC ?_)
    · exact segment_of_box (x₁ := a.1.val + 7 / 4) (x₂ := n - 1 / 4) (y₁ := -2) (y₂ := -2)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_im_neg (by linarith [hx.2]) (by linarith [hy.2]),
          hlow z hy⟩
    · exact segment_of_box (x₁ := a.1.val + 7 / 4) (x₂ := a.1.val + 7 / 4) (y₁ := -2)
        (y₂ := 5 / 4) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, le_rfl⟩
        ⟨by norm_num, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_strip (a.1.val + 1) (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]),
          le_norm_sub_centre_of_re a (le_abs.2 (Or.inl (by linarith [hx.1])))⟩
    · exact segment_of_box (x₁ := a.1.val + 9 / 8) (x₂ := a.1.val + 7 / 4) (y₁ := 5 / 4)
        (y₂ := 5 / 4) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
        ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_strip (a.1.val + 1) (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]), hhigh z hy⟩
    · exact segment_of_box (x₁ := a.1.val + 7 / 8) (x₂ := a.1.val + 9 / 8) (y₁ := 5 / 4)
        (y₂ := 5 / 4) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
        ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨⟨by rw [hv₁]; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          by linarith [hy.1]⟩, hhigh z hy⟩
    · exact segment_of_box (x₁ := a.1.val + 1 / 8) (x₂ := a.1.val + 7 / 8) (y₁ := 5 / 4)
        (y₂ := 5 / 4) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
        ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_strip a.1.val (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]), hhigh z hy⟩
    · exact segment_of_box (x₁ := a.1.val - 1 / 8) (x₂ := a.1.val + 1 / 8) (y₁ := 5 / 4)
        (y₂ := 5 / 4) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
        ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨⟨by rw [hv₀]; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          by linarith [hy.1]⟩, hhigh z hy⟩
    · exact segment_of_box (x₁ := a.1.val - 3 / 4) (x₂ := a.1.val - 1 / 8) (y₁ := 5 / 4)
        (y₂ := 5 / 4) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
        ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_strip (a.1.val - 1) (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]), hhigh z hy⟩
    · exact segment_of_box (x₁ := a.1.val - 3 / 4) (x₂ := a.1.val - 3 / 4) (y₁ := -2)
        (y₂ := 5 / 4) ⟨le_rfl, le_rfl⟩ ⟨by norm_num, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        ⟨le_rfl, by norm_num⟩
        fun z hx hy => ⟨mem_pageCut_of_strip (a.1.val - 1) (by linarith [hx.2])
          (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]),
          le_norm_sub_centre_of_re a (le_abs.2 (Or.inr (by linarith [hx.2])))⟩
    · exact segment_of_box (x₁ := a.1.val - 3 / 4) (x₂ := n - 1 / 4) (y₁ := -2) (y₂ := -2)
        ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        fun z hx hy => ⟨mem_pageCut_of_im_neg (by linarith [hx.2]) (by linarith [hy.2]),
          hlow z hy⟩
  have h1 : side k₁ (⟨a.1.val + 7 / 8, 5 / 4⟩ : ℂ) = FreeGroup.of k₁ := by
    unfold side
    rw [if_pos]
    show (a.1.val : ℝ) + 7 / 8 < (k₁.val : ℝ)
    rw [hv₁]
    linarith
  have h2 : side k₁ (⟨a.1.val + 9 / 8, 5 / 4⟩ : ℂ) = 1 := by
    unfold side
    rw [if_neg]
    show ¬ (a.1.val : ℝ) + 9 / 8 < (k₁.val : ℝ)
    rw [hv₁]
    linarith
  have h3 : side k₀ (⟨a.1.val - 1 / 8, 5 / 4⟩ : ℂ) = FreeGroup.of k₀ := by
    unfold side
    rw [if_pos]
    show (a.1.val : ℝ) - 1 / 8 < (k₀.val : ℝ)
    rw [hv₀]
    linarith
  have h4 : side k₀ (⟨a.1.val + 1 / 8, 5 / 4⟩ : ℂ) = 1 := by
    unfold side
    rw [if_neg]
    show ¬ (a.1.val : ℝ) + 1 / 8 < (k₀.val : ℝ)
    rw [hv₀]
    linarith
  rw [h1, h2, h3, h4] at key
  simpa using key

end Loops
section Lasso

/-- The real part of a point of a segment. -/
private theorem lasso_seg_re (p q : ℂ) (t : unitInterval) :
    (Path.segment p q t).re = (1 - (t : ℝ)) * p.re + t * q.re := by
  simp [Path.segment_apply, AffineMap.lineMap_apply_module]

/-- The imaginary part of a point of a segment. -/
private theorem lasso_seg_im (p q : ℂ) (t : unitInterval) :
    (Path.segment p q t).im = (1 - (t : ℝ)) * p.im + t * q.im := by
  simp [Path.segment_apply, AffineMap.lineMap_apply_module]

/-- A convex combination of two numbers below a bound is below the bound. -/
private theorem lasso_comb_lt {t x y a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : x < a) (hy : y < a) :
    (1 - t) * x + t * y < a := by
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]

/-- A convex combination of two numbers above a bound is above the bound. -/
private theorem lasso_lt_comb {t x y a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : a < x) (hy : a < y) :
    a < (1 - t) * x + t * y := by
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- A convex combination of two numbers at most a bound is at most the bound. -/
private theorem lasso_comb_le {t x y a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : x ≤ a) (hy : y ≤ a) :
    (1 - t) * x + t * y ≤ a := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 hy)]

/-- A convex combination of two numbers at least a bound is at least the bound. -/
private theorem lasso_le_comb {t x y a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : a ≤ x) (hy : a ≤ y) :
    a ≤ (1 - t) * x + t * y := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 hy)]

/-- The cut page lies in the page. -/
private theorem lasso_pageCut_subset : pageCut n ⊆ page n := by
  intro p hp
  refine ⟨hp.1, fun k hk => hp.2 k ?_⟩
  rw [hk]
  simp

/-- Every sheet lies in the page. -/
private theorem lasso_sheet_subset (k : Fin n) : sheet n k ⊆ page n := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  refine ⟨by linarith [(abs_lt.1 h1).2], fun j hj => ?_⟩
  rw [hj] at h2
  simp at h2

/-- A segment in the open lower half plane, on the left of the axis, lies in the cut page. -/
private theorem lasso_seg_low {x y x' y' : ℝ} (hy : y < 0) (hy' : y' < 0) (hx : x < n)
    (hx' : x' < n) (t : unitInterval) :
    Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t ∈ pageCut n := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [lasso_seg_re]
    exact lasso_comb_lt t.2.1 t.2.2 hx hx'
  · have h := hk.2
    rw [lasso_seg_im] at h
    have h2 := lasso_comb_lt t.2.1 t.2.2 hy hy'
    exact absurd h (not_le.2 h2)

/-- A segment in the open vertical strip between two consecutive integers, on the left of the
axis, lies in the cut page. -/
private theorem lasso_seg_strip (m : ℤ) {x y x' y' : ℝ} (hx : (m : ℝ) < x) (hx2 : x < m + 1)
    (hx' : (m : ℝ) < x') (hx2' : x' < m + 1) (hm : (m : ℝ) + 1 ≤ n) (t : unitInterval) :
    Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t ∈ pageCut n := by
  have h1 : (m : ℝ) < (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t).re := by
    rw [lasso_seg_re]
    exact lasso_lt_comb t.2.1 t.2.2 hx hx'
  have h2 : (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t).re < m + 1 := by
    rw [lasso_seg_re]
    exact lasso_comb_lt t.2.1 t.2.2 hx2 hx2'
  refine ⟨by linarith, fun k hk => ?_⟩
  rw [hk.1] at h1 h2
  have h3 : m < (k.val : ℤ) := by exact_mod_cast h1
  have h4 : (k.val : ℤ) < m + 1 := by exact_mod_cast h2
  omega

/-- A segment in a sheet. -/
private theorem lasso_seg_sheet (k : Fin n) {x y x' y' : ℝ} (hx : (k.val : ℝ) - 1 / 4 < x)
    (hx2 : x < k.val + 1 / 4) (hy : 0 < y) (hx' : (k.val : ℝ) - 1 / 4 < x')
    (hx2' : x' < k.val + 1 / 4) (hy' : 0 < y') (t : unitInterval) :
    Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t ∈ sheet n k := by
  refine ⟨?_, ?_⟩
  · rw [lasso_seg_re, abs_lt]
    have h1 := lasso_lt_comb t.2.1 t.2.2 hx hx'
    have h2 := lasso_comb_lt t.2.1 t.2.2 hx2 hx2'
    constructor <;> linarith
  · rw [lasso_seg_im]
    exact lasso_lt_comb t.2.1 t.2.2 hy hy'

/-- The real part of the centre of a letter. -/
private theorem lasso_centre_re (i : Fin (n - 1)) (b : Bool) :
    (centre ((i, b) : Fin (n - 1) × Bool)).re = i.val + 1 / 2 :=
  centre_re _

/-- The half twist of a letter fixes the segments that lie at depth at least `7 / 8` below the
real axis. -/
private theorem lasso_map_low (i : Fin (n - 1)) (b : Bool) {x y x' y' : ℝ} (hy : y ≤ -(7 / 8))
    (hy' : y' ≤ -(7 / 8)) (t : unitInterval) :
    letterMap (i, b) 1 (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t) =
      Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t := by
  apply letterMap_one_of_le
  have h1 : (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t).im ≤ -(7 / 8) := by
    rw [lasso_seg_im]
    exact lasso_comb_le t.2.1 t.2.2 hy hy'
  have h2 := Complex.abs_im_le_norm (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t - centre (i, b))
  rw [Complex.sub_im, centre_im, sub_zero, abs_of_nonpos (by linarith)] at h2
  linarith

/-- The half twist of a letter fixes the segments on the right of the ring of the letter. -/
private theorem lasso_map_right (i : Fin (n - 1)) (b : Bool) {x y x' y' : ℝ}
    (hx : (i.val : ℝ) + 11 / 8 ≤ x) (hx' : (i.val : ℝ) + 11 / 8 ≤ x') (t : unitInterval) :
    letterMap (i, b) 1 (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t) =
      Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t := by
  apply letterMap_one_of_le
  have h1 : (i.val : ℝ) + 11 / 8 ≤ (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t).re := by
    rw [lasso_seg_re]
    exact lasso_le_comb t.2.1 t.2.2 hx hx'
  have h2 := Complex.abs_re_le_norm (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t - centre (i, b))
  rw [Complex.sub_re, lasso_centre_re, abs_of_nonneg (by linarith)] at h2
  linarith

/-- The half twist of a letter fixes the segments on the left of the ring of the letter. -/
private theorem lasso_map_left (i : Fin (n - 1)) (b : Bool) {x y x' y' : ℝ}
    (hx : x ≤ (i.val : ℝ) - 3 / 8) (hx' : x' ≤ (i.val : ℝ) - 3 / 8) (t : unitInterval) :
    letterMap (i, b) 1 (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t) =
      Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t := by
  apply letterMap_one_of_le
  have h1 : (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t).re ≤ (i.val : ℝ) - 3 / 8 := by
    rw [lasso_seg_re]
    exact lasso_comb_le t.2.1 t.2.2 hx hx'
  have h2 := Complex.abs_re_le_norm (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t - centre (i, b))
  rw [Complex.sub_re, lasso_centre_re, abs_of_nonpos (by linarith)] at h2
  linarith

/-- A point whose squared distance from the centre of a letter is at most `25 / 64` lies in the
disc that the half twist of the letter turns rigidly. -/
private theorem lasso_norm_le (i : Fin (n - 1)) (b : Bool) {x y : ℝ}
    (h : (x - (i.val + 1 / 2)) ^ 2 + y ^ 2 ≤ 25 / 64) :
    ‖(⟨x, y⟩ : ℂ) - centre (i, b)‖ ≤ 5 / 8 := by
  have h1 := Complex.sq_norm ((⟨x, y⟩ : ℂ) - centre (i, b))
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, lasso_centre_re, centre_im] at h1
  have h2 : ‖(⟨x, y⟩ : ℂ) - centre (i, b)‖ ^ 2 ≤ (5 / 8) ^ 2 := by
    rw [h1]
    nlinarith
  exact abs_le_of_sq_le_sq' h2 (by norm_num) |>.2

/-- The half twist of a letter reflects in the centre the segments of the disc of radius
`5 / 8`. -/
private theorem lasso_map_ball (i : Fin (n - 1)) (b : Bool) {x y x' y' : ℝ}
    (h : (x - (i.val + 1 / 2)) ^ 2 + y ^ 2 ≤ 25 / 64)
    (h' : (x' - (i.val + 1 / 2)) ^ 2 + y' ^ 2 ≤ 25 / 64) (t : unitInterval) :
    letterMap (i, b) 1 (Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t) =
      Path.segment (⟨2 * i.val + 1 - x, -y⟩ : ℂ) ⟨2 * i.val + 1 - x', -y'⟩ t := by
  have hmem : Path.segment (⟨x, y⟩ : ℂ) ⟨x', y'⟩ t ∈
      Metric.closedBall (centre ((i, b) : Fin (n - 1) × Bool)) (5 / 8) := by
    have hsub := (convex_closedBall (centre ((i, b) : Fin (n - 1) × Bool)) (5 / 8)).segment_subset
      (x := (⟨x, y⟩ : ℂ)) (y := ⟨x', y'⟩)
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact lasso_norm_le i b h)
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact lasso_norm_le i b h')
    apply hsub
    rw [← Path.range_segment]
    exact mem_range_self t
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  rw [letterMap_one_of_ge _ hmem]
  apply Complex.ext
  · rw [lasso_seg_re, Complex.sub_re, Complex.mul_re, lasso_seg_re, lasso_centre_re, centre_im]
    simp
    ring
  · rw [lasso_seg_im, Complex.sub_im, Complex.mul_im, lasso_seg_im, lasso_centre_re, centre_im]
    simp
    ring

/-- The half twist of a generator sends the segments of the real axis on the right of the centre,
inside the ring, into the cut page. -/
private theorem lasso_map_arc_true (i : Fin (n - 1)) {x x' : ℝ} (hx : (i.val : ℝ) + 9 / 8 ≤ x)
    (hx2 : x ≤ (i.val : ℝ) + 11 / 8) (hx' : (i.val : ℝ) + 9 / 8 ≤ x')
    (hx2' : x' ≤ (i.val : ℝ) + 11 / 8) (t : unitInterval) :
    letterMap (i, true) 1 (Path.segment (⟨x, 0⟩ : ℂ) ⟨x', 0⟩ t) ∈ pageCut n := by
  have h1 := lasso_le_comb t.2.1 t.2.2 hx hx'
  have h2 := lasso_comb_le t.2.1 t.2.2 hx2 hx2'
  have he : Path.segment (⟨x, 0⟩ : ℂ) ⟨x', 0⟩ t = centre ((i, true) : Fin (n - 1) × Bool) +
      (((1 - (t : ℝ)) * x + t * x' - (i.val + 1 / 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [lasso_seg_re, Complex.add_re, lasso_centre_re, Complex.ofReal_re]
      ring
    · rw [lasso_seg_im, Complex.add_im, centre_im, Complex.ofReal_im]
      ring
  rw [he]
  have hpos : 0 < (1 - (t : ℝ)) * x + t * x' - (i.val + 1 / 2) := by linarith
  apply letterMap_one_centre_add_mem_pageCut
  · rw [abs_of_pos hpos]
    linarith
  · rw [abs_of_pos hpos]
    linarith
  · simpa using hpos

/-- The half twist of the inverse of a generator sends the segments of the real axis on the left
of the centre, inside the ring, into the cut page. -/
private theorem lasso_map_arc_false (i : Fin (n - 1)) {x x' : ℝ} (hx : (i.val : ℝ) - 3 / 8 ≤ x)
    (hx2 : x ≤ (i.val : ℝ) - 1 / 8) (hx' : (i.val : ℝ) - 3 / 8 ≤ x')
    (hx2' : x' ≤ (i.val : ℝ) - 1 / 8) (t : unitInterval) :
    letterMap (i, false) 1 (Path.segment (⟨x, 0⟩ : ℂ) ⟨x', 0⟩ t) ∈ pageCut n := by
  have h1 := lasso_le_comb t.2.1 t.2.2 hx hx'
  have h2 := lasso_comb_le t.2.1 t.2.2 hx2 hx2'
  have he : Path.segment (⟨x, 0⟩ : ℂ) ⟨x', 0⟩ t = centre ((i, false) : Fin (n - 1) × Bool) +
      (((1 - (t : ℝ)) * x + t * x' - (i.val + 1 / 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [lasso_seg_re, Complex.add_re, lasso_centre_re, Complex.ofReal_re]
      ring
    · rw [lasso_seg_im, Complex.add_im, centre_im, Complex.ofReal_im]
      ring
  rw [he]
  have hneg : (1 - (t : ℝ)) * x + t * x' - (i.val + 1 / 2) < 0 := by linarith
  apply letterMap_one_centre_add_mem_pageCut
  · rw [abs_of_neg hneg]
    linarith
  · rw [abs_of_neg hneg]
    linarith
  · simpa using hneg

/-- The image under a map of a segment that the map carries onto a segment of a set lies in the
set. -/
private theorem lasso_map_mem {S : Set ℂ} {f : ℂ → ℂ} (hf : Continuous f) {p q p' q' : ℂ}
    (h : ∀ t, f (Path.segment p q t) = Path.segment p' q' t)
    (h' : ∀ t, Path.segment p' q' t ∈ S) (t : unitInterval) :
    ((Path.segment p q).map hf) t ∈ S := by
  change f (Path.segment p q t) ∈ S
  rw [h t]
  exact h' t

/-- The image under a map of a segment whose points the map sends into a set lies in the set. -/
private theorem lasso_map_mem' {S : Set ℂ} {f : ℂ → ℂ} (hf : Continuous f) {p q : ℂ}
    (h : ∀ t, f (Path.segment p q t) ∈ S) (t : unitInterval) :
    ((Path.segment p q).map hf) t ∈ S :=
  h t

/-- The value of a point on the left of a ray. -/
private theorem lasso_side_lt (k : Fin n) {p : ℂ} (h : p.re < k.val) :
    side k p = FreeGroup.of k :=
  if_pos h

/-- The value of a point that is not on the left of a ray. -/
private theorem lasso_side_ge (k : Fin n) {p : ℂ} (h : (k.val : ℝ) ≤ p.re) : side k p = 1 :=
  if_neg (not_lt.2 h)

/-- The real part of the image under a half twist of a point of the disc of radius `5 / 8`. -/
private theorem lasso_map_ball_re (i : Fin (n - 1)) (b : Bool) {x y : ℝ}
    (h : (x - (i.val + 1 / 2)) ^ 2 + y ^ 2 ≤ 25 / 64) :
    (letterMap (i, b) 1 (⟨x, y⟩ : ℂ)).re = 2 * i.val + 1 - x := by
  rw [letterMap_one_of_ge _ (lasso_norm_le i b h), Complex.sub_re, Complex.mul_re,
    lasso_centre_re, centre_im]
  simp
  ring

variable {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}

/-- A path of the cut page is a path of the page on which the crossing function is `1`. -/
private theorem lasso_val_cut
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    {a b : ℂ} {p : Path a b} (hp : ∀ t, p t ∈ pageCut n) :
    (∀ t, p t ∈ page n) ∧ Ψ _ _ p = 1 :=
  ⟨fun t => lasso_pageCut_subset (hp t), hC p hp⟩

/-- A path of a sheet is a path of the page on which the crossing function is given by the
sides of its end points. -/
private theorem lasso_val_sheet
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (k : Fin n) {a b : ℂ} {p : Path a b} (hp : ∀ t, p t ∈ sheet n k) :
    (∀ t, p t ∈ page n) ∧ Ψ _ _ p = op (side k b * (side k a)⁻¹) :=
  ⟨fun t => lasso_sheet_subset k (hp t), hS k p hp⟩

/-- The crossing function of a concatenation of two paths of the page. -/
private theorem lasso_val_trans
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    {a b c : ℂ} {p : Path a b} {q : Path b c} {x y : (FreeGroup (Fin n))ᵐᵒᵖ}
    (hp : (∀ t, p t ∈ page n) ∧ Ψ _ _ p = x) (hq : (∀ t, q t ∈ page n) ∧ Ψ _ _ q = y) :
    (∀ t, (p.trans q) t ∈ page n) ∧ Ψ _ _ (p.trans q) = x * y := by
  refine ⟨fun t => ?_, by rw [hM p q hp.1 hq.1, hp.2, hq.2]⟩
  have h : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact hp.1 s
  · rw [← hs]
    exact hq.1 s

/-- The crossing function does not see a change of the names of the end points. -/
private theorem lasso_val_cast {a b a' b' : ℂ} (γ : Path a' b') (ha : a = a') (hb : b = b') :
    Ψ a b (γ.cast ha hb) = Ψ a' b' γ := by
  subst ha hb
  rfl

/-- (3t) A loop of the page whose class is `x_{i+1}` and whose image under the half twist of the
letter `(i, true)` has the class `x_i`. -/
theorem exists_loop_artin_true
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (i : Fin (n - 1)) :
    ∃ l : Path (base n) (base n), (∀ t, l t ∈ page n) ∧
      Ψ _ _ l = op (FreeGroup.of ⟨i.val + 1, by omega⟩) ∧
      Ψ _ _ (pushLoop (letterMap (i, true) 1) (continuous_letterMap (i, true) 1)
        (letterMap_base (i, true) 1) l) = op (FreeGroup.of ⟨i.val, by omega⟩) := by
  have hin : (i.val : ℝ) + 2 ≤ n := val_add_two_le (i, true)
  have hH := continuous_letterMap (n := n) (i, true) 1
  have hk : (i.val + 1 : ℕ) < n := by omega
  have hk' : i.val < n := by omega
  have hm1 : (((i.val : ℤ) + 1 : ℤ) : ℝ) = (i.val : ℝ) + 1 := by norm_num
  have hm0 : (((i.val : ℤ) : ℤ) : ℝ) = (i.val : ℝ) := by norm_num
  have hm2 : (((i.val : ℤ) - 1 : ℤ) : ℝ) = (i.val : ℝ) - 1 := by norm_num
  have hkv : (((⟨i.val + 1, hk⟩ : Fin n).val : ℕ) : ℝ) = (i.val : ℝ) + 1 := by norm_num
  have hkv' : (((⟨i.val, hk'⟩ : Fin n).val : ℕ) : ℝ) = (i.val : ℝ) := rfl
  -- the loop and its value
  have key1 := lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (base n) (⟨i.val + 11 / 8, -2⟩ : ℂ))
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 11 / 8, -2⟩ : ℂ) ⟨i.val + 11 / 8, 0⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 11 / 8, 0⟩ : ℂ) ⟨i.val + 9 / 8, 0⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 9 / 8, 0⟩ : ℂ) ⟨i.val + 17 / 16, 1 / 8⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_trans hM
    (lasso_val_sheet hS ⟨i.val + 1, hk⟩
      (p := Path.segment (⟨i.val + 17 / 16, 1 / 8⟩ : ℂ) ⟨i.val + 15 / 16, 1 / 8⟩)
      (lasso_seg_sheet ⟨i.val + 1, hk⟩ (by rw [hkv]; linarith) (by rw [hkv]; linarith)
        (by norm_num) (by rw [hkv]; linarith) (by rw [hkv]; linarith) (by norm_num)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val + 15 / 16, 1 / 8⟩ : ℂ) ⟨i.val + 15 / 16, -(1 / 8)⟩)
      (lasso_seg_strip (i.val : ℤ) (by rw [hm0]; linarith) (by rw [hm0]; linarith)
        (by rw [hm0]; linarith) (by rw [hm0]; linarith) (by rw [hm0]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val + 15 / 16, -(1 / 8)⟩ : ℂ) ⟨i.val + 17 / 16, -(1 / 8)⟩)
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 17 / 16, -(1 / 8)⟩ : ℂ) ⟨i.val + 9 / 8, 0⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 9 / 8, 0⟩ : ℂ) ⟨i.val + 11 / 8, 0⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 11 / 8, 0⟩ : ℂ) ⟨i.val + 11 / 8, -2⟩)
      (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
        (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith)))
    (lasso_val_cut hC (p := Path.segment (⟨i.val + 11 / 8, -2⟩ : ℂ) (base n))
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))))))))))
  -- the image of the loop and its value
  have key2 := lasso_val_trans hM
    (lasso_val_cut hC (p := (Path.segment (base n) (⟨i.val + 11 / 8, -2⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_low i true (by norm_num) (by norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 11 / 8, -2⟩ : ℂ) ⟨i.val + 11 / 8, 0⟩).map hH)
      (lasso_map_mem hH (lasso_map_right i true le_rfl le_rfl)
        (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
          (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 11 / 8, 0⟩ : ℂ) ⟨i.val + 9 / 8, 0⟩).map hH)
      (lasso_map_mem' hH (lasso_map_arc_true i (by linarith) (by linarith) (by linarith)
        (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 9 / 8, 0⟩ : ℂ) ⟨i.val + 17 / 16, 1 / 8⟩).map hH)
      (lasso_map_mem hH (lasso_map_ball i true (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
          (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 17 / 16, 1 / 8⟩ : ℂ) ⟨i.val + 15 / 16, 1 / 8⟩).map hH)
      (lasso_map_mem hH (lasso_map_ball i true (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 15 / 16, 1 / 8⟩ : ℂ) ⟨i.val + 15 / 16, -(1 / 8)⟩).map hH)
      (lasso_map_mem hH (lasso_map_ball i true (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip (i.val : ℤ) (by rw [hm0]; linarith) (by rw [hm0]; linarith)
          (by rw [hm0]; linarith) (by rw [hm0]; linarith) (by rw [hm0]; linarith))))
    (lasso_val_trans hM
    (lasso_val_sheet hS ⟨i.val, hk'⟩
      (p := (Path.segment (⟨i.val + 15 / 16, -(1 / 8)⟩ : ℂ) ⟨i.val + 17 / 16, -(1 / 8)⟩).map hH)
      (lasso_map_mem hH (lasso_map_ball i true (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_sheet ⟨i.val, hk'⟩ (by rw [hkv']; linarith) (by rw [hkv']; linarith)
          (by norm_num) (by rw [hkv']; linarith) (by rw [hkv']; linarith) (by norm_num))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 17 / 16, -(1 / 8)⟩ : ℂ) ⟨i.val + 9 / 8, 0⟩).map hH)
      (lasso_map_mem hH (lasso_map_ball i true (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
          (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 9 / 8, 0⟩ : ℂ) ⟨i.val + 11 / 8, 0⟩).map hH)
      (lasso_map_mem' hH (lasso_map_arc_true i (by linarith) (by linarith) (by linarith)
        (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 11 / 8, 0⟩ : ℂ) ⟨i.val + 11 / 8, -2⟩).map hH)
      (lasso_map_mem hH (lasso_map_right i true le_rfl le_rfl)
        (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
          (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith))))
    (lasso_val_cut hC (p := (Path.segment (⟨i.val + 11 / 8, -2⟩ : ℂ) (base n)).map hH)
      (lasso_map_mem hH (lasso_map_low i true (by norm_num) (by norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))))))))))))
  have s1 : side (⟨i.val + 1, hk⟩ : Fin n) (⟨i.val + 15 / 16, 1 / 8⟩ : ℂ) =
      FreeGroup.of ⟨i.val + 1, hk⟩ := by
    apply lasso_side_lt
    rw [hkv]
    change (i.val : ℝ) + 15 / 16 < _
    linarith
  have s2 : side (⟨i.val + 1, hk⟩ : Fin n) (⟨i.val + 17 / 16, 1 / 8⟩ : ℂ) = 1 := by
    apply lasso_side_ge
    rw [hkv]
    change _ ≤ (i.val : ℝ) + 17 / 16
    linarith
  have s3 : side (⟨i.val, hk'⟩ : Fin n)
      (letterMap (i, true) 1 (⟨i.val + 17 / 16, -(1 / 8)⟩ : ℂ)) = FreeGroup.of ⟨i.val, hk'⟩ := by
    apply lasso_side_lt
    rw [hkv', lasso_map_ball_re i true (by ring_nf; norm_num)]
    linarith
  have s4 : side (⟨i.val, hk'⟩ : Fin n)
      (letterMap (i, true) 1 (⟨i.val + 15 / 16, -(1 / 8)⟩ : ℂ)) = 1 := by
    apply lasso_side_ge
    rw [hkv', lasso_map_ball_re i true (by ring_nf; norm_num)]
    linarith
  refine ⟨_, key1.1, ?_, ?_⟩
  · rw [key1.2, s1, s2]
    simp
  · unfold pushLoop
    rw [lasso_val_cast (Ψ := Ψ)]
    simp only [Path.map_trans]
    rw [key2.2, s3, s4]
    simp

/-- (3f) A loop of the page whose class is `x_i` and whose image under the half twist of the
letter `(i, false)` has the class `x_{i+1}`. -/
theorem exists_loop_artin_false
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (i : Fin (n - 1)) :
    ∃ l : Path (base n) (base n), (∀ t, l t ∈ page n) ∧
      Ψ _ _ l = op (FreeGroup.of ⟨i.val, by omega⟩) ∧
      Ψ _ _ (pushLoop (letterMap (i, false) 1) (continuous_letterMap (i, false) 1)
        (letterMap_base (i, false) 1) l) = op (FreeGroup.of ⟨i.val + 1, by omega⟩) := by
  have hin : (i.val : ℝ) + 2 ≤ n := val_add_two_le (i, false)
  have hH := continuous_letterMap (n := n) (i, false) 1
  have hk : (i.val + 1 : ℕ) < n := by omega
  have hk' : i.val < n := by omega
  have hm1 : (((i.val : ℤ) + 1 : ℤ) : ℝ) = (i.val : ℝ) + 1 := by norm_num
  have hm0 : (((i.val : ℤ) : ℤ) : ℝ) = (i.val : ℝ) := by norm_num
  have hm2 : (((i.val : ℤ) - 1 : ℤ) : ℝ) = (i.val : ℝ) - 1 := by norm_num
  have hkv : (((⟨i.val + 1, hk⟩ : Fin n).val : ℕ) : ℝ) = (i.val : ℝ) + 1 := by norm_num
  have hkv' : (((⟨i.val, hk'⟩ : Fin n).val : ℕ) : ℝ) = (i.val : ℝ) := rfl
  -- the loop and its value
  have key1 := lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (base n) (⟨i.val - 3 / 8, -2⟩ : ℂ))
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 3 / 8, -2⟩ : ℂ) (⟨i.val - 3 / 8, 0⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 3 / 8, 0⟩ : ℂ) (⟨i.val - 1 / 8, 0⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 1 / 8, 0⟩ : ℂ) (⟨i.val - 1 / 16, -(1 / 8)⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 1 / 16, -(1 / 8)⟩ : ℂ) (⟨i.val + 1 / 16, -(1 / 8)⟩ : ℂ))
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val + 1 / 16, -(1 / 8)⟩ : ℂ) (⟨i.val + 1 / 16, 1 / 8⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ)) (by rw [hm0]; linarith) (by rw [hm0]; linarith)
        (by rw [hm0]; linarith) (by rw [hm0]; linarith) (by rw [hm0]; linarith)))
    (lasso_val_trans hM
    (lasso_val_sheet hS ⟨i.val, hk'⟩
      (p := Path.segment (⟨i.val + 1 / 16, 1 / 8⟩ : ℂ) (⟨i.val - 1 / 16, 1 / 8⟩ : ℂ))
      (lasso_seg_sheet ⟨i.val, hk'⟩ (by rw [hkv']; linarith) (by rw [hkv']; linarith)
        (by norm_num) (by rw [hkv']; linarith) (by rw [hkv']; linarith) (by norm_num)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 1 / 16, 1 / 8⟩ : ℂ) (⟨i.val - 1 / 8, 0⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 1 / 8, 0⟩ : ℂ) (⟨i.val - 3 / 8, 0⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 3 / 8, 0⟩ : ℂ) (⟨i.val - 3 / 8, -2⟩ : ℂ))
      (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
        (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith)))
    (lasso_val_cut hC
      (p := Path.segment (⟨i.val - 3 / 8, -2⟩ : ℂ) (base n))
      (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))))))))))
  -- the image of the loop and its value
  have key2 := lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (base n) (⟨i.val - 3 / 8, -2⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_low i false (by norm_num) (by norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 3 / 8, -2⟩ : ℂ) (⟨i.val - 3 / 8, 0⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_left i false le_rfl le_rfl)
        (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
          (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 3 / 8, 0⟩ : ℂ) (⟨i.val - 1 / 8, 0⟩ : ℂ)).map hH)
      (lasso_map_mem' hH (lasso_map_arc_false i (by linarith) (by linarith) (by linarith)
        (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 1 / 8, 0⟩ : ℂ) (⟨i.val - 1 / 16, -(1 / 8)⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_ball i false (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
          (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith))))
    (lasso_val_trans hM
    (lasso_val_sheet hS ⟨i.val + 1, hk⟩
      (p := (Path.segment (⟨i.val - 1 / 16, -(1 / 8)⟩ : ℂ) (⟨i.val + 1 / 16, -(1 / 8)⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_ball i false (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_sheet ⟨i.val + 1, hk⟩ (by rw [hkv]; linarith) (by rw [hkv]; linarith)
          (by norm_num) (by rw [hkv]; linarith) (by rw [hkv]; linarith) (by norm_num))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 1 / 16, -(1 / 8)⟩ : ℂ) (⟨i.val + 1 / 16, 1 / 8⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_ball i false (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip ((i.val : ℤ)) (by rw [hm0]; linarith) (by rw [hm0]; linarith)
          (by rw [hm0]; linarith) (by rw [hm0]; linarith) (by rw [hm0]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val + 1 / 16, 1 / 8⟩ : ℂ) (⟨i.val - 1 / 16, 1 / 8⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_ball i false (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 1 / 16, 1 / 8⟩ : ℂ) (⟨i.val - 1 / 8, 0⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_ball i false (by ring_nf; norm_num) (by ring_nf; norm_num))
        (lasso_seg_strip ((i.val : ℤ) + 1) (by rw [hm1]; linarith) (by rw [hm1]; linarith)
          (by rw [hm1]; linarith) (by rw [hm1]; linarith) (by rw [hm1]; linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 1 / 8, 0⟩ : ℂ) (⟨i.val - 3 / 8, 0⟩ : ℂ)).map hH)
      (lasso_map_mem' hH (lasso_map_arc_false i (by linarith) (by linarith) (by linarith)
        (by linarith))))
    (lasso_val_trans hM
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 3 / 8, 0⟩ : ℂ) (⟨i.val - 3 / 8, -2⟩ : ℂ)).map hH)
      (lasso_map_mem hH (lasso_map_left i false le_rfl le_rfl)
        (lasso_seg_strip ((i.val : ℤ) - 1) (by rw [hm2]; linarith) (by rw [hm2]; linarith)
          (by rw [hm2]; linarith) (by rw [hm2]; linarith) (by rw [hm2]; linarith))))
    (lasso_val_cut hC
      (p := (Path.segment (⟨i.val - 3 / 8, -2⟩ : ℂ) (base n)).map hH)
      (lasso_map_mem hH (lasso_map_low i false (by norm_num) (by norm_num))
        (lasso_seg_low (by norm_num) (by norm_num) (by linarith) (by linarith)))))))))))))
  have s1 : side (⟨i.val, hk'⟩ : Fin n) (⟨i.val - 1 / 16, 1 / 8⟩ : ℂ) =
      FreeGroup.of ⟨i.val, hk'⟩ := by
    apply lasso_side_lt
    rw [hkv']
    change (i.val : ℝ) - 1 / 16 < _
    linarith
  have s2 : side (⟨i.val, hk'⟩ : Fin n) (⟨i.val + 1 / 16, 1 / 8⟩ : ℂ) = 1 := by
    apply lasso_side_ge
    rw [hkv']
    change _ ≤ (i.val : ℝ) + 1 / 16
    linarith
  have s3 : side (⟨i.val + 1, hk⟩ : Fin n)
      (letterMap (i, false) 1 (⟨i.val + 1 / 16, -(1 / 8)⟩ : ℂ)) =
      FreeGroup.of ⟨i.val + 1, hk⟩ := by
    apply lasso_side_lt
    rw [hkv, lasso_map_ball_re i false (by ring_nf; norm_num)]
    linarith
  have s4 : side (⟨i.val + 1, hk⟩ : Fin n)
      (letterMap (i, false) 1 (⟨i.val - 1 / 16, -(1 / 8)⟩ : ℂ)) = 1 := by
    apply lasso_side_ge
    rw [hkv, lasso_map_ball_re i false (by ring_nf; norm_num)]
    linarith
  refine ⟨_, key1.1, ?_, ?_⟩
  · rw [key1.2, s1, s2]
    simp
  · unfold pushLoop
    rw [lasso_val_cast (Ψ := Ψ)]
    simp only [Path.map_trans]
    rw [key2.2, s3, s4]
    simp

end Lasso
/-! ### The action of the half twist of a letter on the group of the page -/

/-- The half twist of a letter, as a map of the page to itself. -/
private noncomputable def pageTwist (a : Fin (n - 1) × Bool) : C(↥(page n), ↥(page n)) where
  toFun p := ⟨letterMap a 1 p, (letterMap_mem_page_iff a p).2 p.2⟩
  continuous_toFun :=
    ((continuous_letterMap a 1).comp continuous_subtype_val).subtype_mk _

/-- The half twist of a letter fixes the base point of the page. -/
private theorem pageTwist_base (a : Fin (n - 1) × Bool) :
    pageTwist a ⟨base n, base_mem_page n⟩ = ⟨base n, base_mem_page n⟩ :=
  Subtype.ext (letterMap_base a 1)

/-- The map of the fundamental group of the page induced by the half twist of a letter sends
the class of a loop to the class of its image. -/
private theorem mapOfEq_pageTwist_loopClass (a : Fin (n - 1) × Bool) (l : Path (base n) (base n))
    (hl : ∀ t, l t ∈ page n)
    (hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
      page n) :
    FundamentalGroup.mapOfEq (pageTwist a) (pageTwist_base a)
        (VanKampen.loopClass (base_mem_page n) l hl) =
      VanKampen.loopClass (base_mem_page n)
        (pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l) hl' := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- **The group of the page, its crossing function and the half twists.** The isomorphism `ψ`
of the group of the page with the free group on `x_0, …, x_{n-1}` and the crossing function `Ψ`
of `Braid.Straighten.exists_page_cocycle` can be chosen so that `ψ` carries the action of the
half twist of every letter on the classes of loops to the Artin automorphism of the letter. -/
theorem exists_page_cocycle_artin (n : ℕ) :
    ∃ (ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃* FreeGroup (Fin n))
      (Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ),
      (∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
        (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
        (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1) ∧
      (∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
        Ψ _ _ p = op (side k b * (side k a)⁻¹)) ∧
      (∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n),
        ψ (VanKampen.loopClass (base_mem_page n) l hl) = (Ψ _ _ l).unop) ∧
      ∀ (a : Fin (n - 1) × Bool) (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
        (hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
          page n),
        ψ (VanKampen.loopClass (base_mem_page n)
            (pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l) hl') =
          artinLetterEquiv a (ψ (VanKampen.loopClass (base_mem_page n) l hl)) := by
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hL⟩ := exists_page_cocycle n
  refine ⟨ψ, Ψ, hM, hH, hC, hS, hL, fun a l hl hl' => ?_⟩
  -- the endomorphism of the free group induced by the half twist
  set E : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    ψ.toMonoidHom.comp
      ((FundamentalGroup.mapOfEq (pageTwist a) (pageTwist_base a)).comp ψ.symm.toMonoidHom)
    with hE
  have hEl : ∀ (l : Path (base n) (base n)) (_ : ∀ t, l t ∈ page n),
      E (Ψ _ _ l).unop = (Ψ _ _ (pushLoop (letterMap a 1) (continuous_letterMap a 1)
        (letterMap_base a 1) l)).unop := by
    intro l hl
    have hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
        page n := fun t => (letterMap_mem_page_iff a _).2 (hl t)
    rw [← hL l hl, ← hL _ hl', ← mapOfEq_pageTwist_loopClass a l hl hl']
    simp [hE]
  have hfix : ∀ (l : Path (base n) (base n)) (v : (FreeGroup (Fin n))ᵐᵒᵖ),
      IsVal Ψ {z | 7 / 8 ≤ ‖z - centre a‖} l v → E v.unop = v.unop := by
    intro l v hv
    have h1 := hEl l fun t => (hv.1 t).1
    have h2 : pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l = l :=
      Path.ext (funext fun t => letterMap_one_of_le a (hv.1 t).2)
    rw [h2, hv.2] at h1
    exact h1
  suffices h : E = (artinLetterEquiv a).toMonoidHom by
    rw [hL _ hl', hL l hl, ← hEl l hl, h]
    rfl
  set k₀ : Fin n := ⟨a.1.val, by have := a.1.isLt; omega⟩ with hk₀
  set k₁ : Fin n := ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ with hk₁
  have hne : k₀ ≠ k₁ := by simp [hk₀, hk₁, Fin.ext_iff]
  have hother : ∀ k : Fin n, k ≠ k₀ → k ≠ k₁ → E (FreeGroup.of k) = FreeGroup.of k := by
    intro k h0 h1
    have h0' : k.val ≠ a.1.val := fun h => h0 (Fin.ext h)
    have h1' : k.val ≠ a.1.val + 1 := fun h => h1 (Fin.ext h)
    have hk : (k.val : ℝ) + 1 ≤ a.1.val ∨ (a.1.val : ℝ) + 2 ≤ k.val := by
      rcases Nat.lt_or_ge k.val a.1.val with h | h
      · left
        exact_mod_cast h
      · right
        have h2 : a.1.val + 2 ≤ k.val := by omega
        exact_mod_cast h2
    exact hfix _ _ (isVal_loopAround hM hC hS a k hk)
  have hpair : E (FreeGroup.of k₀) * E (FreeGroup.of k₁) = FreeGroup.of k₀ * FreeGroup.of k₁ := by
    rw [← map_mul]
    exact hfix _ _ (isVal_loopAroundPair hM hC hS a)
  obtain ⟨i, b⟩ := a
  cases b
  · -- the inverse of a generator
    obtain ⟨l, hl, h1, h2⟩ := exists_loop_artin_false hM hC hS i
    have hleft : E (FreeGroup.of k₀) = FreeGroup.of k₁ := by
      have h3 := hEl l hl
      rw [h1, h2] at h3
      exact h3
    have hright : E (FreeGroup.of k₁) =
        (FreeGroup.of k₁)⁻¹ * FreeGroup.of k₀ * FreeGroup.of k₁ := by
      rw [hleft] at hpair
      rw [mul_assoc, ← hpair, inv_mul_cancel_left]
    refine FreeGroup.ext_hom _ _ fun k => ?_
    change E (FreeGroup.of k) = FreeGroup.artinInvHom k₀ k₁ (FreeGroup.of k)
    by_cases h0 : k = k₀
    · rw [h0, hleft, FreeGroup.artinInvHom_of_left]
    · by_cases h1 : k = k₁
      · rw [h1, hright, FreeGroup.artinInvHom_of_right hne]
      · rw [hother k h0 h1, FreeGroup.artinInvHom_of_ne h0 h1]
  · -- a generator
    obtain ⟨l, hl, h1, h2⟩ := exists_loop_artin_true hM hC hS i
    have hright : E (FreeGroup.of k₁) = FreeGroup.of k₀ := by
      have h3 := hEl l hl
      rw [h1, h2] at h3
      exact h3
    have hleft : E (FreeGroup.of k₀) = FreeGroup.of k₀ * FreeGroup.of k₁ * (FreeGroup.of k₀)⁻¹ := by
      rw [hright] at hpair
      rw [← hpair, mul_inv_cancel_right]
    refine FreeGroup.ext_hom _ _ fun k => ?_
    change E (FreeGroup.of k) = FreeGroup.artinHom k₀ k₁ (FreeGroup.of k)
    by_cases h0 : k = k₀
    · rw [h0, hleft, FreeGroup.artinHom_of_left]
    · by_cases h1 : k = k₁
      · rw [h1, hright, FreeGroup.artinHom_of_right hne]
      · rw [hother k h0 h1, FreeGroup.artinHom_of_ne h0 h1]

/-- The group of the page is free on `x_0, …, x_{n-1}`, by an isomorphism that carries the
action of the half twist of every letter on the classes of loops to the Artin automorphism of
the letter. -/
theorem exists_mulEquiv_freeGroup_page (n : ℕ) :
    ∃ ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃* FreeGroup (Fin n),
      ∀ (a : Fin (n - 1) × Bool) (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
        (hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
          page n),
        ψ (VanKampen.loopClass (base_mem_page n)
            (pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l) hl') =
          artinLetterEquiv a (ψ (VanKampen.loopClass (base_mem_page n) l hl)) := by
  obtain ⟨ψ, -, -, -, -, -, -, h⟩ := exists_page_cocycle_artin n
  exact ⟨ψ, h⟩

end Braid.Straighten
