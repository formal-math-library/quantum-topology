import Canon.Lemmas.Braid.PointFamily.Basic

/-!
# Braids of point families along the boundaries of rectangles

The braid of a family of point sets along the counterclockwise boundary of a rectangle is
expressed by those along its sides, it is, up to conjugation, the product of the braids of two
halves, and it is conjugate to the braid along a circle inside the rectangle.

## Main definitions

* `Braid.linePath p q`: the straight path from `p` to `q` over the unit interval.
* `Braid.rectLoop x₀ x₁ y₀ y₁`: the counterclockwise boundary of a rectangle over a full turn,
  starting at the lower left corner, each side taking a quarter turn.

## Main results

* `Braid.IsPointFamily.exists_split_vertical`, `Braid.IsPointFamily.exists_split_horizontal`:
  cutting a rectangle.
* `Braid.IsPointFamily.isConj_rectLoop_circleMap`: the boundary and a circle.
-/

open Set Real Complex

namespace Braid

variable {m : ℕ} {E : ℂ → Set ℂ} {U : Set ℂ}

/-- The straight path from `p` to `q` over the unit interval. -/
noncomputable def linePath (p q : ℂ) (t : ℝ) : ℂ :=
  p + t • (q - p)

/-- The share of the side number `k` that the boundary loop of a rectangle has run through. -/
noncomputable def sideStep (k : ℕ) (θ : ℝ) : ℝ :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((θ - k * (π / 2)) / (π / 2))

/-- The counterclockwise boundary of the rectangle `[x₀, x₁] × [y₀, y₁]` over a full turn, from
the lower left corner. -/
noncomputable def rectLoop (x₀ x₁ y₀ y₁ θ : ℝ) : ℂ :=
  ((x₀ + (x₁ - x₀) * (sideStep 0 θ - sideStep 2 θ) : ℝ) : ℂ) +
    ((y₀ + (y₁ - y₀) * (sideStep 1 θ - sideStep 3 θ) : ℝ) : ℂ) * I

/-- A straight path is continuous. -/
theorem continuous_linePath (p q : ℂ) : Continuous (linePath p q) := by
  unfold linePath
  fun_prop

/-- The real part along a straight path. -/
@[simp]
theorem linePath_re (p q : ℂ) (t : ℝ) : (linePath p q t).re = p.re + t * (q.re - p.re) := by
  simp [linePath]

/-- The imaginary part along a straight path. -/
@[simp]
theorem linePath_im (p q : ℂ) (t : ℝ) : (linePath p q t).im = p.im + t * (q.im - p.im) := by
  simp [linePath]

/-- The boundary loop of a rectangle is continuous. -/
theorem continuous_rectLoop (x₀ x₁ y₀ y₁ : ℝ) : Continuous (rectLoop x₀ x₁ y₀ y₁) := by
  have h : ∀ k, Continuous (sideStep k) := fun k =>
    continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  exact (continuous_ofReal.comp (continuous_const.add (continuous_const.mul
    ((h 0).sub (h 2))))).add ((continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul ((h 1).sub (h 3))))).mul continuous_const)

/-- The step of a side is `0` before the side. -/
theorem sideStep_of_le {k : ℕ} {θ : ℝ} (h : θ ≤ k * (π / 2)) : sideStep k θ = 0 := by
  rw [sideStep, Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))]

/-- The step of a side is `1` after the side. -/
theorem sideStep_of_ge {k : ℕ} {θ : ℝ} (h : (k + 1) * (π / 2) ≤ θ) : sideStep k θ = 1 := by
  rw [sideStep, Set.projIcc_of_right_le _ ((one_le_div (by positivity)).2 (by linarith))]

/-- The step of a side runs uniformly along it. -/
theorem sideStep_of_mem {k : ℕ} {θ : ℝ} (h : θ ∈ Icc (k * (π / 2)) ((k + 1) * (π / 2))) :
    sideStep k θ = (θ - k * (π / 2)) / (π / 2) := by
  rw [sideStep, Set.projIcc_of_mem]
  exact ⟨div_nonneg (by linarith [h.1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [h.2])⟩

variable {x₀ x₁ y₀ y₁ θ : ℝ}

/-- The first side of the boundary loop. -/
theorem rectLoop_of_mem_zero (h : θ ∈ Icc 0 (π / 2)) :
    rectLoop x₀ x₁ y₀ y₁ θ = linePath ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ (θ / (π / 2)) := by
  have hπ := pi_pos
  have e : sideStep 0 θ = θ / (π / 2) := by
    rw [sideStep_of_mem (by simpa using h)]
    simp
  rw [rectLoop, e, sideStep_of_le (k := 1) (by push_cast; linarith [h.2]),
    sideStep_of_le (k := 2) (by push_cast; linarith [h.2]),
    sideStep_of_le (k := 3) (by push_cast; linarith [h.2])]
  refine Complex.ext ?_ ?_ <;> simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, linePath_re, linePath_im] <;> ring

/-- The second side of the boundary loop. -/
theorem rectLoop_of_mem_one (h : θ ∈ Icc (π / 2) π) :
    rectLoop x₀ x₁ y₀ y₁ θ = linePath ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ ((θ - π / 2) / (π / 2)) := by
  have hπ := pi_pos
  have e : sideStep 1 θ = (θ - π / 2) / (π / 2) := by
    rw [sideStep_of_mem (k := 1) ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩]
    simp
  rw [rectLoop, e, sideStep_of_ge (k := 0) (by push_cast; linarith [h.1]),
    sideStep_of_le (k := 2) (by push_cast; linarith [h.2]),
    sideStep_of_le (k := 3) (by push_cast; linarith [h.2])]
  refine Complex.ext ?_ ?_ <;> simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, linePath_re, linePath_im] <;> ring

/-- The third side of the boundary loop. -/
theorem rectLoop_of_mem_two (h : θ ∈ Icc π (3 * (π / 2))) :
    rectLoop x₀ x₁ y₀ y₁ θ = linePath ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ ((θ - π) / (π / 2)) := by
  have hπ := pi_pos
  have e : sideStep 2 θ = (θ - π) / (π / 2) := by
    rw [sideStep_of_mem (k := 2) ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩]
    push_cast
    ring_nf
  rw [rectLoop, e, sideStep_of_ge (k := 0) (by push_cast; linarith [h.1]),
    sideStep_of_ge (k := 1) (by push_cast; linarith [h.1]),
    sideStep_of_le (k := 3) (by push_cast; linarith [h.2])]
  refine Complex.ext ?_ ?_ <;> simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, linePath_re, linePath_im] <;> ring

/-- The fourth side of the boundary loop. -/
theorem rectLoop_of_mem_three (h : θ ∈ Icc (3 * (π / 2)) (2 * π)) :
    rectLoop x₀ x₁ y₀ y₁ θ = linePath ⟨x₀, y₁⟩ ⟨x₀, y₀⟩ ((θ - 3 * (π / 2)) / (π / 2)) := by
  have hπ := pi_pos
  have e : sideStep 3 θ = (θ - 3 * (π / 2)) / (π / 2) := by
    rw [sideStep_of_mem (k := 3) ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩]
    simp
  rw [rectLoop, e, sideStep_of_ge (k := 0) (by push_cast; linarith [h.1]),
    sideStep_of_ge (k := 1) (by push_cast; linarith [h.1]),
    sideStep_of_ge (k := 2) (by push_cast; linarith [h.1])]
  refine Complex.ext ?_ ?_ <;> simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, linePath_re, linePath_im] <;> ring

/-- The boundary loop of a rectangle closes. -/
theorem rectLoop_two_pi : rectLoop x₀ x₁ y₀ y₁ (2 * π) = rectLoop x₀ x₁ y₀ y₁ 0 := by
  have hπ := pi_pos
  rw [rectLoop_of_mem_three ⟨by linarith, le_rfl⟩, rectLoop_of_mem_zero ⟨le_rfl, by linarith⟩,
    show (2 * π - 3 * (π / 2)) / (π / 2) = 1 by field_simp; ring]
  simp [linePath]

/-- The boundary of the rectangle `[x₀, x₁] × [y₀, y₁]` lies in `U`. -/
def RectBoundaryIn (U : Set ℂ) (x₀ x₁ y₀ y₁ : ℝ) : Prop :=
  ∀ p : ℂ, p.re ∈ Icc x₀ x₁ → p.im ∈ Icc y₀ y₁ →
    p.re = x₀ ∨ p.re = x₁ ∨ p.im = y₀ ∨ p.im = y₁ → p ∈ U

/-- A straight path lies in `U` if, coordinate by coordinate, it stays on the boundary of a
rectangle whose boundary lies in `U`. -/
theorem RectBoundaryIn.linePath_mapsTo (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) {p q : ℂ}
    (hp : p.re ∈ Icc x₀ x₁ ∧ p.im ∈ Icc y₀ y₁) (hq : q.re ∈ Icc x₀ x₁ ∧ q.im ∈ Icc y₀ y₁)
    (hside : p.re = x₀ ∧ q.re = x₀ ∨ p.re = x₁ ∧ q.re = x₁ ∨ p.im = y₀ ∧ q.im = y₀ ∨
      p.im = y₁ ∧ q.im = y₁) : MapsTo (linePath p q) (Icc 0 1) U := fun t ht => by
  have e1 := linePath_re p q t
  have e2 := linePath_im p q t
  have key : ∀ {a b l r : ℝ}, a ∈ Icc l r → b ∈ Icc l r → a + t * (b - a) ∈ Icc l r := by
    intro a b l r ha hb
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]
  refine hB _ (e1 ▸ key hp.1 hq.1) (e2 ▸ key hp.2 hq.2) ?_
  rcases hside with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (by rw [e1, a, b]; ring)
  · exact Or.inr (Or.inl (by rw [e1, a, b]; ring))
  · exact Or.inr (Or.inr (Or.inl (by rw [e2, a, b]; ring)))
  · exact Or.inr (Or.inr (Or.inr (by rw [e2, a, b]; ring)))

/-- The boundary loop lies in `U` when the boundary does. -/
theorem RectBoundaryIn.rectLoop_mapsTo (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) (hx : x₀ ≤ x₁)
    (hy : y₀ ≤ y₁) : MapsTo (rectLoop x₀ x₁ y₀ y₁) (Icc 0 (2 * π)) U := by
  intro θ hθ
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hx0 : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hx⟩
  have hx1 : x₁ ∈ Icc x₀ x₁ := ⟨hx, le_rfl⟩
  have hy0 : y₀ ∈ Icc y₀ y₁ := ⟨le_rfl, hy⟩
  have hy1 : y₁ ∈ Icc y₀ y₁ := ⟨hy, le_rfl⟩
  have hdiv : ∀ {a}, a ≤ θ → θ ≤ a + π / 2 → (θ - a) / (π / 2) ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith)⟩
  rcases le_total θ (π / 2) with h | h
  · rw [rectLoop_of_mem_zero ⟨hθ.1, h⟩]
    exact hB.linePath_mapsTo ⟨hx0, hy0⟩ ⟨hx1, hy0⟩ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by simpa using hdiv (a := 0) hθ.1 (by linarith))
  rcases le_total θ π with h' | h'
  · rw [rectLoop_of_mem_one ⟨h, h'⟩]
    exact hB.linePath_mapsTo ⟨hx1, hy0⟩ ⟨hx1, hy1⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (hdiv h (by linarith))
  rcases le_total θ (3 * (π / 2)) with h'' | h''
  · rw [rectLoop_of_mem_two ⟨h', h''⟩]
    exact hB.linePath_mapsTo ⟨hx1, hy1⟩ ⟨hx0, hy1⟩ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (hdiv h' (by linarith))
  · rw [rectLoop_of_mem_three ⟨h'', hθ.2⟩]
    exact hB.linePath_mapsTo ⟨hx0, hy1⟩ ⟨hx0, hy0⟩ (Or.inl ⟨rfl, rfl⟩)
      (hdiv h'' (by linarith [hθ.2]))

/-- A straight path run backwards is the straight path back, with the inverse braid. -/
theorem PathBraid.linePath_symm {p q : ℂ} {g : BraidGroup (m + 1)}
    (h : PathBraid E (linePath p q) 0 1 g) : PathBraid E (linePath q p) 0 1 g⁻¹ :=
  (h.comp_antitone (φ := fun t => 1 - t) (by fun_prop) (fun _ _ hxy => sub_le_sub_left hxy 1)
    zero_le_one (sub_zero 1) (sub_self 1)).congr fun t _ => by
    show linePath q p t = linePath p q (1 - t)
    refine Complex.ext ?_ ?_ <;> simp only [linePath_re, linePath_im] <;> ring

/-- The braid along a straight path is the product of those along its two parts. -/
theorem IsPointFamily.linePath_trans (hE : IsPointFamily m E U) {p q : ℂ} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hU : MapsTo (linePath p q) (Icc 0 1) U) {g g' : BraidGroup (m + 1)}
    (h : PathBraid E (linePath p (linePath p q s)) 0 1 g)
    (h' : PathBraid E (linePath (linePath p q s) q) 0 1 g') :
    PathBraid E (linePath p q) 0 1 (g * g') := by
  have hs1 : (0 : ℝ) < 1 - s := by linarith [hs.2]
  refine hE.pathBraid_trans (β := s) hs.1.le hs.2.le (continuous_linePath p q).continuousOn hU
    ((h.comp_monotone (φ := fun t => t / s) (by fun_prop)
      (fun a b hab => div_le_div_of_nonneg_right hab hs.1.le) hs.1.le (zero_div s)
      (div_self hs.1.ne')).congr fun t _ => ?_)
    ((h'.comp_monotone (φ := fun t => (t - s) / (1 - s)) (by fun_prop)
      (fun a b hab => div_le_div_of_nonneg_right (by linarith) hs1.le) hs.2.le (by simp)
      (div_self hs1.ne')).congr fun t _ => ?_)
  · show linePath p q t = linePath p (linePath p q s) (t / s)
    simp only [linePath, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs.1.ne']
  · show linePath p q t = linePath (linePath p q s) q ((t - s) / (1 - s))
    have e : q - (p + s • (q - p)) = (1 - s) • (q - p) := by module
    simp only [linePath, e, smul_smul, div_mul_cancel₀ _ hs1.ne']
    module

/-- The braid along the boundary of a rectangle is the product of those along its sides. -/
theorem IsPointFamily.eq_mul_of_rectLoop (hE : IsPointFamily m E U)
    (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    {a b c d g : BraidGroup (m + 1)} (ha : PathBraid E (linePath ⟨x₀, y₀⟩ ⟨x₁, y₀⟩) 0 1 a)
    (hb : PathBraid E (linePath ⟨x₁, y₀⟩ ⟨x₁, y₁⟩) 0 1 b)
    (hc : PathBraid E (linePath ⟨x₁, y₁⟩ ⟨x₀, y₁⟩) 0 1 c)
    (hd : PathBraid E (linePath ⟨x₀, y₁⟩ ⟨x₀, y₀⟩) 0 1 d)
    (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g) : g = a * b * c * d := by
  have hπ := pi_pos
  have hc' := (continuous_rectLoop x₀ x₁ y₀ y₁).continuousOn (s := Icc 0 (2 * π))
  have hm := hB.rectLoop_mapsTo hx hy
  have side : ∀ {p q : ℂ} {k : BraidGroup (m + 1)} {l : ℝ},
      PathBraid E (linePath p q) 0 1 k →
      (∀ θ ∈ Icc l (l + π / 2), rectLoop x₀ x₁ y₀ y₁ θ = linePath p q ((θ - l) / (π / 2))) →
      PathBraid E (rectLoop x₀ x₁ y₀ y₁) l (l + π / 2) k := fun {_ _ _ l} hk heq =>
    (hk.comp_monotone (φ := fun θ => (θ - l) / (π / 2)) (by fun_prop)
      (fun x y hxy => div_le_div_of_nonneg_right (by linarith) (by positivity)) (by linarith)
      (by simp) (by rw [add_sub_cancel_left]; exact div_self (by positivity))).congr heq
  have s0 := side (l := 0) ha fun θ hθ => by
    rw [sub_zero]
    exact rectLoop_of_mem_zero ⟨hθ.1, by linarith [hθ.2]⟩
  have s1 := side (l := π / 2) hb fun θ hθ => rectLoop_of_mem_one ⟨hθ.1, by linarith [hθ.2]⟩
  have s2 := side (l := π) hc fun θ hθ => rectLoop_of_mem_two ⟨hθ.1, by linarith [hθ.2]⟩
  have s3 := side (l := 3 * (π / 2)) hd fun θ hθ =>
    rectLoop_of_mem_three ⟨hθ.1, by linarith [hθ.2]⟩
  rw [zero_add] at s0
  rw [add_halves] at s1
  rw [show π + π / 2 = 3 * (π / 2) by ring] at s2
  rw [show 3 * (π / 2) + π / 2 = 2 * π by ring] at s3
  have sub : ∀ {δ}, δ ≤ 2 * π → Icc (0 : ℝ) δ ⊆ Icc 0 (2 * π) := fun h => Icc_subset_Icc le_rfl h
  have t1 := hE.pathBraid_trans (by positivity) (by linarith) (hc'.mono (sub (by linarith)))
    (hm.mono_left (sub (by linarith))) s0 s1
  have t2 := hE.pathBraid_trans hπ.le (by linarith) (hc'.mono (sub (by linarith)))
    (hm.mono_left (sub (by linarith))) t1 s2
  exact hg.unique (hE.pathBraid_trans (by linarith) (by linarith) hc' hm t2 s3)

/-- A straight path in the family has a braid. -/
theorem IsPointFamily.exists_linePath (hE : IsPointFamily m E U) {p q : ℂ}
    (hU : MapsTo (linePath p q) (Icc 0 1) U) :
    ∃ g : BraidGroup (m + 1), PathBraid E (linePath p q) 0 1 g :=
  hE.exists_pathBraid zero_le_one (continuous_linePath p q).continuousOn hU

/-- The boundary loop of a rectangle has a braid. -/
theorem IsPointFamily.exists_rectLoop (hE : IsPointFamily m E U)
    (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    ∃ g : BraidGroup (m + 1), PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g :=
  hE.exists_pathBraid (by positivity) (continuous_rectLoop x₀ x₁ y₀ y₁).continuousOn
    (hB.rectLoop_mapsTo hx hy)

/-- **Cutting a rectangle by a vertical line.** -/
theorem IsPointFamily.exists_split_vertical (hE : IsPointFamily m E U)
    (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) {t : ℝ} (ht : t ∈ Ioo x₀ x₁) (hy : y₀ ≤ y₁)
    (hl : RectBoundaryIn U x₀ t y₀ y₁) (hr : RectBoundaryIn U t x₁ y₀ y₁)
    {g : BraidGroup (m + 1)} (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g) :
    ∃ c g₁ g₂, PathBraid E (rectLoop x₀ t y₀ y₁) 0 (2 * π) g₁ ∧
      PathBraid E (rectLoop t x₁ y₀ y₁) 0 (2 * π) g₂ ∧ g = c * g₂ * c⁻¹ * g₁ := by
  have hxt := ht.1
  have htx := ht.2
  have yy : y₀ ∈ Icc y₀ y₁ ∧ y₁ ∈ Icc y₀ y₁ := ⟨⟨le_rfl, hy⟩, ⟨hy, le_rfl⟩⟩
  have xl : x₀ ∈ Icc x₀ t ∧ t ∈ Icc x₀ t := ⟨⟨le_rfl, hxt.le⟩, ⟨hxt.le, le_rfl⟩⟩
  have xr : t ∈ Icc t x₁ ∧ x₁ ∈ Icc t x₁ := ⟨⟨le_rfl, htx.le⟩, ⟨htx.le, le_rfl⟩⟩
  have xw : x₀ ∈ Icc x₀ x₁ ∧ x₁ ∈ Icc x₀ x₁ :=
    ⟨⟨le_rfl, (hxt.trans htx).le⟩, ⟨(hxt.trans htx).le, le_rfl⟩⟩
  obtain ⟨am, ham⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₀, y₀⟩) (q := ⟨t, y₀⟩)
    ⟨xl.1, yy.1⟩ ⟨xl.2, yy.1⟩ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨mt, hmt⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨t, y₀⟩) (q := ⟨t, y₁⟩)
    ⟨xl.2, yy.1⟩ ⟨xl.2, yy.2⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨td, htd⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨t, y₁⟩) (q := ⟨x₀, y₁⟩)
    ⟨xl.2, yy.2⟩ ⟨xl.1, yy.2⟩ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨da, hda⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₀, y₁⟩) (q := ⟨x₀, y₀⟩)
    ⟨xl.1, yy.2⟩ ⟨xl.1, yy.1⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨mb, hmb⟩ := hE.exists_linePath (hr.linePath_mapsTo (p := ⟨t, y₀⟩) (q := ⟨x₁, y₀⟩)
    ⟨xr.1, yy.1⟩ ⟨xr.2, yy.1⟩ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨bc, hbc⟩ := hE.exists_linePath (hr.linePath_mapsTo (p := ⟨x₁, y₀⟩) (q := ⟨x₁, y₁⟩)
    ⟨xr.2, yy.1⟩ ⟨xr.2, yy.2⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨ct, hct⟩ := hE.exists_linePath (hr.linePath_mapsTo (p := ⟨x₁, y₁⟩) (q := ⟨t, y₁⟩)
    ⟨xr.2, yy.2⟩ ⟨xr.1, yy.2⟩ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨g₁, hg₁⟩ := hE.exists_rectLoop hl hxt.le hy
  obtain ⟨g₂, hg₂⟩ := hE.exists_rectLoop hr htx.le hy
  have hs : (t - x₀) / (x₁ - x₀) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hne : x₁ - x₀ ≠ 0 := by linarith
  have hab : PathBraid E (linePath ⟨x₀, y₀⟩ ⟨x₁, y₀⟩) 0 1 (am * mb) := by
    have e : linePath ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ ((t - x₀) / (x₁ - x₀)) = ⟨t, y₀⟩ := by
      refine Complex.ext ?_ ?_ <;> simp only [linePath_re, linePath_im] <;> field_simp <;> ring
    exact hE.linePath_trans hs (hB.linePath_mapsTo ⟨xw.1, yy.1⟩ ⟨xw.2, yy.1⟩
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by rwa [e]) (by rwa [e])
  have hcd : PathBraid E (linePath ⟨x₁, y₁⟩ ⟨x₀, y₁⟩) 0 1 (ct * td) := by
    have hs' : (x₁ - t) / (x₁ - x₀) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have e : linePath ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ ((x₁ - t) / (x₁ - x₀)) = ⟨t, y₁⟩ := by
      refine Complex.ext ?_ ?_ <;> simp only [linePath_re, linePath_im] <;> field_simp <;> ring
    exact hE.linePath_trans hs' (hB.linePath_mapsTo ⟨xw.2, yy.2⟩ ⟨xw.1, yy.2⟩
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (by rwa [e]) (by rwa [e])
  refine ⟨am, g₁, g₂, hg₁, hg₂, ?_⟩
  rw [hE.eq_mul_of_rectLoop hB (hxt.trans htx).le hy hab hbc hcd hda hg,
    hE.eq_mul_of_rectLoop hl hxt.le hy ham hmt htd hda hg₁,
    hE.eq_mul_of_rectLoop hr htx.le hy hmb hbc hct hmt.linePath_symm hg₂]
  group

/-- **Cutting a rectangle by a horizontal line.** -/
theorem IsPointFamily.exists_split_horizontal (hE : IsPointFamily m E U)
    (hB : RectBoundaryIn U x₀ x₁ y₀ y₁) {t : ℝ} (ht : t ∈ Ioo y₀ y₁) (hx : x₀ ≤ x₁)
    (hl : RectBoundaryIn U x₀ x₁ y₀ t) (hu : RectBoundaryIn U x₀ x₁ t y₁)
    {g : BraidGroup (m + 1)} (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g) :
    ∃ c g₁ g₂, PathBraid E (rectLoop x₀ x₁ y₀ t) 0 (2 * π) g₁ ∧
      PathBraid E (rectLoop x₀ x₁ t y₁) 0 (2 * π) g₂ ∧ g = g₁ * (c * g₂ * c⁻¹) := by
  have hyt := ht.1
  have hty := ht.2
  have xx : x₀ ∈ Icc x₀ x₁ ∧ x₁ ∈ Icc x₀ x₁ := ⟨⟨le_rfl, hx⟩, ⟨hx, le_rfl⟩⟩
  have yl : y₀ ∈ Icc y₀ t ∧ t ∈ Icc y₀ t := ⟨⟨le_rfl, hyt.le⟩, ⟨hyt.le, le_rfl⟩⟩
  have yu : t ∈ Icc t y₁ ∧ y₁ ∈ Icc t y₁ := ⟨⟨le_rfl, hty.le⟩, ⟨hty.le, le_rfl⟩⟩
  have yw : y₀ ∈ Icc y₀ y₁ ∧ y₁ ∈ Icc y₀ y₁ :=
    ⟨⟨le_rfl, (hyt.trans hty).le⟩, ⟨(hyt.trans hty).le, le_rfl⟩⟩
  obtain ⟨ab, hab⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₀, y₀⟩) (q := ⟨x₁, y₀⟩)
    ⟨xx.1, yl.1⟩ ⟨xx.2, yl.1⟩ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨bf, hbf⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₁, y₀⟩) (q := ⟨x₁, t⟩)
    ⟨xx.2, yl.1⟩ ⟨xx.2, yl.2⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨fe, hfe⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₁, t⟩) (q := ⟨x₀, t⟩)
    ⟨xx.2, yl.2⟩ ⟨xx.1, yl.2⟩ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨ea, hea⟩ := hE.exists_linePath (hl.linePath_mapsTo (p := ⟨x₀, t⟩) (q := ⟨x₀, y₀⟩)
    ⟨xx.1, yl.2⟩ ⟨xx.1, yl.1⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨fc, hfc⟩ := hE.exists_linePath (hu.linePath_mapsTo (p := ⟨x₁, t⟩) (q := ⟨x₁, y₁⟩)
    ⟨xx.2, yu.1⟩ ⟨xx.2, yu.2⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨cd, hcd⟩ := hE.exists_linePath (hu.linePath_mapsTo (p := ⟨x₁, y₁⟩) (q := ⟨x₀, y₁⟩)
    ⟨xx.2, yu.2⟩ ⟨xx.1, yu.2⟩ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨de, hde⟩ := hE.exists_linePath (hu.linePath_mapsTo (p := ⟨x₀, y₁⟩) (q := ⟨x₀, t⟩)
    ⟨xx.1, yu.2⟩ ⟨xx.1, yu.1⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨g₁, hg₁⟩ := hE.exists_rectLoop hl hx hyt.le
  obtain ⟨g₂, hg₂⟩ := hE.exists_rectLoop hu hx hty.le
  have hne : y₁ - y₀ ≠ 0 := by linarith
  have hbc : PathBraid E (linePath ⟨x₁, y₀⟩ ⟨x₁, y₁⟩) 0 1 (bf * fc) := by
    have hs : (t - y₀) / (y₁ - y₀) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have e : linePath ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ ((t - y₀) / (y₁ - y₀)) = ⟨x₁, t⟩ := by
      refine Complex.ext ?_ ?_ <;> simp only [linePath_re, linePath_im] <;> field_simp <;> ring
    exact hE.linePath_trans hs (hB.linePath_mapsTo ⟨xx.2, yw.1⟩ ⟨xx.2, yw.2⟩
      (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by rwa [e]) (by rwa [e])
  have hda : PathBraid E (linePath ⟨x₀, y₁⟩ ⟨x₀, y₀⟩) 0 1 (de * ea) := by
    have hs : (y₁ - t) / (y₁ - y₀) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have e : linePath ⟨x₀, y₁⟩ ⟨x₀, y₀⟩ ((y₁ - t) / (y₁ - y₀)) = ⟨x₀, t⟩ := by
      refine Complex.ext ?_ ?_ <;> simp only [linePath_re, linePath_im] <;> field_simp <;> ring
    exact hE.linePath_trans hs (hB.linePath_mapsTo ⟨xx.1, yw.2⟩ ⟨xx.1, yw.1⟩
      (Or.inl ⟨rfl, rfl⟩)) (by rwa [e]) (by rwa [e])
  refine ⟨ea⁻¹, g₁, g₂, hg₁, hg₂, ?_⟩
  rw [hE.eq_mul_of_rectLoop hB hx (hyt.trans hty).le hab hbc hcd hda hg,
    hE.eq_mul_of_rectLoop hl hx hyt.le hab hbf hfe hea hg₁,
    hE.eq_mul_of_rectLoop hu hx hty.le hfe.linePath_symm hfc hcd hde hg₂]
  group

end Braid
