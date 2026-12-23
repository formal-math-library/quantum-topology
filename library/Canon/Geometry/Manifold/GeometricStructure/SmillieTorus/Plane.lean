import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Prelude

namespace SmillieAffine

open Set

/-- A point of `[a, b]` in coordinates: `a + t (b - a)` for some `t ∈ [0, 1]`. -/
theorem mem_segment_coord {a b p : ℂ} (h : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p.re = a.re + t * (b.re - a.re) ∧
      p.im = a.im + t * (b.im - a.im) := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := h
  have ex : x = 1 - y := by linarith
  subst ex
  refine ⟨y, hy, by linarith, ?_, ?_⟩ <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- Along `[a, b]` the functional `cross d (· - o)` is the convex combination of its end values. -/
theorem cross_segment {a b p : ℂ} (d o : ℂ) (h : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p.re = a.re + t * (b.re - a.re) ∧
      p.im = a.im + t * (b.im - a.im) ∧
      cross d (p - o) = (1 - t) * cross d (a - o) + t * cross d (b - o) := by
  obtain ⟨t, h0, h1, hre, him⟩ := mem_segment_coord h
  refine ⟨t, h0, h1, hre, him, ?_⟩
  simp only [cross, Complex.sub_re, Complex.sub_im, hre, him]
  ring

/-- A point of `[a, b]` on the line `cross d (· - o) = 0` through `a`, with `b` off it, is `a`. -/
theorem eq_of_cross_zero {a b p d o : ℂ} (h : p ∈ segment ℝ a b) (ha : cross d (a - o) = 0)
    (hb : cross d (b - o) ≠ 0) (hp : cross d (p - o) = 0) : p = a := by
  obtain ⟨t, -, -, hre, him, hc⟩ := cross_segment d o h
  rw [ha, hp] at hc
  have ht : t = 0 := by
    rcases mul_eq_zero.1 (show t * cross d (b - o) = 0 by linarith) with h | h
    · exact h
    · exact absurd h hb
  subst ht
  apply Complex.ext <;> simp [hre, him]

/-- A common point of `[a, b]` and `[c, d']`, where `a`, `c` lie on the line
`cross d (· - o) = 0` and `b`, `d'` strictly on opposite sides of it, lies on the line. -/
theorem cross_zero_of_opposite {a b c d' p d o : ℂ} (h₁ : p ∈ segment ℝ a b)
    (h₂ : p ∈ segment ℝ c d') (ha : cross d (a - o) = 0) (hc : cross d (c - o) = 0)
    (hbd : cross d (b - o) * cross d (d' - o) < 0) : cross d (p - o) = 0 := by
  obtain ⟨s, hs0, -, -, -, e₁⟩ := cross_segment d o h₁
  obtain ⟨t, ht0, -, -, -, e₂⟩ := cross_segment d o h₂
  rw [ha, mul_zero, zero_add] at e₁
  rw [hc, mul_zero, zero_add] at e₂
  have hst : 0 ≤ s * t := mul_nonneg hs0 ht0
  have key : cross d (p - o) * cross d (p - o) =
      s * t * (cross d (b - o) * cross d (d' - o)) := by
    rw [e₁] at e₂ ⊢
    nth_rewrite 2 [e₂]
    ring
  nlinarith [mul_self_nonneg (cross d (p - o)), mul_nonpos_of_nonneg_of_nonpos hst hbd.le]

/-- Two edges `[a, b]`, `[b, c]` of a nondegenerate triangle meet only in `b`. -/
theorem segment_inter_segment_of_cross_ne {a b c : ℂ} (h : cross (c - a) (b - a) ≠ 0) :
    segment ℝ a b ∩ segment ℝ b c = {b} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩, ?_⟩
  rintro p ⟨h₁, h₂⟩
  obtain ⟨s, -, -, P1re, P1im⟩ := mem_segment_coord h₁
  obtain ⟨t, -, -, P2re, P2im⟩ := mem_segment_coord h₂
  have ht : t * cross (c - a) (b - a) = 0 := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linear_combination (b.re - a.re) * (P2im - P1im) - (b.im - a.im) * (P2re - P1re)
  rcases mul_eq_zero.1 ht with ht | ht
  · subst ht
    apply Complex.ext <;> simp [P2re, P2im]
  · exact absurd ht h

/-- The orientation of the triangle `p, q, r`: twice its signed area. -/
def orient (p q r : ℂ) : ℝ := cross (q - p) (r - p)

/-- The affine dependence of four points of the plane, with the orientations of the triangles
of the other three as coefficients (they sum to zero). -/
theorem orient_dependence (a b c d : ℂ) :
    (orient b c d : ℂ) * a - (orient c d a : ℂ) * b + (orient d a b : ℂ) * c -
      (orient a b c : ℂ) * d = 0 := by
  apply Complex.ext <;>
  · simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im]
    ring

/-- The coefficients of `orient_dependence` sum to zero: both diagonals cut the quadrilateral's
signed area in two. -/
theorem orient_sum (a b c d : ℂ) :
    orient a b c + orient c d a = orient b c d + orient d a b := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

variable {v : Fin 4 → ℂ}

/-- The diagonal `[v 0, v 2]` separates exactly when the triangles `v 0 v 1 v 2` and
`v 2 v 3 v 0` have the same strict orientation. -/
theorem diagSep_zero_iff :
    DiagSep v 0 ↔ 0 < orient (v 0) (v 1) (v 2) * orient (v 2) (v 3) (v 0) := by
  have e₁ : cross (v 2 - v 0) (v 1 - v 0) = -orient (v 0) (v 1) (v 2) := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  have e₃ : cross (v 2 - v 0) (v 3 - v 0) = orient (v 2) (v 3) (v 0) := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  show cross (v (0 + 2) - v 0) (v (0 + 1) - v 0) * cross (v (0 + 2) - v 0) (v (0 + 3) - v 0) < 0 ↔ _
  simp only [zero_add]
  rw [e₁, e₃, neg_mul, neg_lt_zero]

/-- (T5) A quadrilateral whose diagonal `[v 0, v 2]` strictly separates `v 1` from `v 3` is
simple. -/
theorem isSimpleQuadrilateral_of_diagSep (h : DiagSep v 0) : IsSimpleQuadrilateral v := by
  set L : ℂ → ℝ := fun p => cross (v 2 - v 0) (p - v 0) with hL
  have h0 : L (v 0) = 0 := by simp [hL, cross]
  have h2 : L (v 2) = 0 := by simp only [hL, cross, Complex.sub_re, Complex.sub_im]; ring
  have h13 : L (v 1) * L (v 3) < 0 := by simpa [DiagSep] using h
  have h1 : L (v 1) ≠ 0 := fun e => by rw [e, zero_mul] at h13; exact lt_irrefl _ h13
  have h3 : L (v 3) ≠ 0 := fun e => by rw [e, mul_zero] at h13; exact lt_irrefl _ h13
  have h31 : L (v 3) * L (v 1) < 0 := by rwa [mul_comm]
  have h02 : v 0 ≠ v 2 := fun e => by
    apply h1; simp only [hL, ← e, sub_self, cross, Complex.zero_re, Complex.zero_im]; ring
  have ne_of_L : ∀ {p q : ℂ}, L p ≠ L q → p ≠ q := fun hpq e => hpq (by rw [e])
  have h10 : v 1 ≠ v 0 := ne_of_L (by rw [h0]; exact h1)
  have h12 : v 1 ≠ v 2 := ne_of_L (by rw [h2]; exact h1)
  have h30 : v 3 ≠ v 0 := ne_of_L (by rw [h0]; exact h3)
  have h32 : v 3 ≠ v 2 := ne_of_L (by rw [h2]; exact h3)
  have h1_3 : v 1 ≠ v 3 := ne_of_L fun e => by rw [e] at h13; nlinarith [mul_self_nonneg (L (v 3))]
  have k230 : cross (v 0 - v 2) (v 3 - v 2) ≠ 0 := by
    have : cross (v 0 - v 2) (v 3 - v 2) = -L (v 3) := by
      simp only [hL, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [this, neg_ne_zero]; exact h3
  have on01 : ∀ {p}, p ∈ segment ℝ (v 0) (v 1) → L p = 0 → p = v 0 :=
    fun hp e => eq_of_cross_zero hp h0 h1 e
  have on03 : ∀ {p}, p ∈ segment ℝ (v 0) (v 3) → L p = 0 → p = v 0 :=
    fun hp e => eq_of_cross_zero hp h0 h3 e
  have on21 : ∀ {p}, p ∈ segment ℝ (v 2) (v 1) → L p = 0 → p = v 2 :=
    fun hp e => eq_of_cross_zero hp h2 h1 e
  have on23 : ∀ {p}, p ∈ segment ℝ (v 2) (v 3) → L p = 0 → p = v 2 :=
    fun hp e => eq_of_cross_zero hp h2 h3 e
  have opp : ∀ {p a c}, L a = 0 → L c = 0 → (p ∈ segment ℝ a (v 1)) →
      (p ∈ segment ℝ c (v 3)) → L p = 0 :=
    fun ha hc hp hq => cross_zero_of_opposite hp hq ha hc h13
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd e (by simpa using h10)
      | exact absurd e (by simpa using h10.symm)
      | exact absurd e (by simpa using h02)
      | exact absurd e (by simpa using h02.symm)
      | exact absurd e (by simpa using h30)
      | exact absurd e (by simpa using h30.symm)
      | exact absurd e (by simpa using h12)
      | exact absurd e (by simpa using h12.symm)
      | exact absurd e (by simpa using h1_3)
      | exact absurd e (by simpa using h1_3.symm)
      | exact absurd e (by simpa using h32)
      | exact absurd e (by simpa using h32.symm)
  · intro i
    fin_cases i
    ·
      show segment ℝ (v 0) (v 1) ∩ segment ℝ (v 1) (v 2) = {v 1}
      exact segment_inter_segment_of_cross_ne h1
    ·
      show segment ℝ (v 1) (v 2) ∩ segment ℝ (v 2) (v 3) = {v 2}
      refine eq_singleton_iff_unique_mem.2
        ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
      rintro p ⟨hp, hq⟩
      rw [segment_symm] at hp
      exact on23 hq (opp h2 h2 hp hq)
    ·
      show segment ℝ (v 2) (v 3) ∩ segment ℝ (v 3) (v 0) = {v 3}
      exact segment_inter_segment_of_cross_ne k230
    ·
      show segment ℝ (v 3) (v 0) ∩ segment ℝ (v 0) (v 1) = {v 0}
      refine eq_singleton_iff_unique_mem.2
        ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
      rintro p ⟨hp, hq⟩
      rw [segment_symm] at hp
      exact on01 hq (opp h0 h0 hq hp)
  · intro i
    fin_cases i
    · show Disjoint (segment ℝ (v 0) (v 1)) (segment ℝ (v 2) (v 3))
      refine disjoint_left.2 fun p hp hq => h02 ?_
      have e := opp h0 h2 hp hq
      rw [← on01 hp e, on23 hq e]
    · show Disjoint (segment ℝ (v 1) (v 2)) (segment ℝ (v 3) (v 0))
      refine disjoint_left.2 fun p hp hq => h02 ?_
      rw [segment_symm] at hp hq
      have e := opp h2 h0 hp hq
      rw [← on03 hq e, on21 hp e]
    · show Disjoint (segment ℝ (v 2) (v 3)) (segment ℝ (v 0) (v 1))
      refine disjoint_left.2 fun p hp hq => h02 ?_
      have e := opp h0 h2 hq hp
      rw [← on01 hq e, on23 hp e]
    · show Disjoint (segment ℝ (v 3) (v 0)) (segment ℝ (v 1) (v 2))
      refine disjoint_left.2 fun p hp hq => h02 ?_
      rw [segment_symm] at hp hq
      have e := opp h2 h0 hq hp
      rw [← on03 hp e, on21 hq e]

end SmillieAffine
