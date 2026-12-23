/-
Square boxes in the parameter plane of two curves, and the behaviour of two plane curves near a
transversal crossing.
-/
import Mathlib

/-!
# Boxes around crossings

Elementary preparations for the computation of the Gauss linking integral by crossings
(`GaussLinking.gaussLinking_eq_sum_crossings`).  The parameter plane of a pair of curves is
`ℝ × ℝ`; around a parameter pair `p` we use the closed square `GaussLinking.box p ρ` of
half-width `ρ`.

* `GaussLinking.exists_uniform_radius`: finitely many properties of small radii hold for one
  common radius.
* `GaussLinking.exists_box_lower_bound`: near a transversal crossing of two plane curves, the
  squared distance of the two points is at least a multiple of the squared distance of the
  parameters from the crossing parameters.
* `GaussLinking.tendsto_rescaled_sq_dist`: the squared distance, rescaled around the crossing,
  converges to the squared length of the linearisation.
-/

open Set Filter Topology

namespace GaussLinking

/-! ### Boxes -/

/-- The closed square box of half-width `ρ` around a point of the plane. -/
def box (p : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  Icc (p.1 - ρ) (p.1 + ρ) ×ˢ Icc (p.2 - ρ) (p.2 + ρ)

/-- A point lies in the box around `p` when both of its coordinates are within `ρ` of those of
`p`. -/
theorem mem_box {p x : ℝ × ℝ} {ρ : ℝ} : x ∈ box p ρ ↔ |x.1 - p.1| ≤ ρ ∧ |x.2 - p.2| ≤ ρ := by
  simp only [box, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Boxes are compact. -/
theorem isCompact_box (p : ℝ × ℝ) (ρ : ℝ) : IsCompact (box p ρ) :=
  isCompact_Icc.prod isCompact_Icc

/-- Boxes are measurable. -/
theorem measurableSet_box (p : ℝ × ℝ) (ρ : ℝ) : MeasurableSet (box p ρ) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- A box of smaller half-width around the same point is contained in the larger one. -/
theorem box_subset_box (p : ℝ × ℝ) {ρ ρ' : ℝ} (h : ρ' ≤ ρ) : box p ρ' ⊆ box p ρ := by
  intro x hx
  rw [mem_box] at hx ⊢
  exact ⟨hx.1.trans h, hx.2.trans h⟩

/-- The centre of a box lies in it. -/
theorem self_mem_box (p : ℝ × ℝ) {ρ : ℝ} (h : 0 ≤ ρ) : p ∈ box p ρ := by
  rw [mem_box]
  simp [h]

/-- The open square box of half-width `ρ` around a point of the plane. -/
def openBox (p : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  Ioo (p.1 - ρ) (p.1 + ρ) ×ˢ Ioo (p.2 - ρ) (p.2 + ρ)

/-- Open boxes are open. -/
theorem isOpen_openBox (p : ℝ × ℝ) (ρ : ℝ) : IsOpen (openBox p ρ) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The open box is contained in the closed box. -/
theorem openBox_subset_box (p : ℝ × ℝ) (ρ : ℝ) : openBox p ρ ⊆ box p ρ :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- The centre of an open box of positive half-width lies in it. -/
theorem self_mem_openBox (p : ℝ × ℝ) {ρ : ℝ} (h : 0 < ρ) : p ∈ openBox p ρ := by
  simp [openBox, h]

/-- A box of positive half-width is a neighbourhood of its centre. -/
theorem box_mem_nhds (p : ℝ × ℝ) {ρ : ℝ} (h : 0 < ρ) : box p ρ ∈ 𝓝 p :=
  mem_of_superset ((isOpen_openBox p ρ).mem_nhds (self_mem_openBox p h)) (openBox_subset_box p ρ)

/-- Boxes of small half-width around two distinct points are disjoint. -/
theorem exists_disjoint_box {p q : ℝ × ℝ} (h : q ≠ p) :
    ∃ ρ > 0, ∀ ρ', ρ' ≤ ρ → Disjoint (box p ρ') (box q ρ') := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra hcon
    push Not at hcon
    exact h (Prod.ext hcon.1.symm hcon.2.symm)
  rcases hne with h1 | h2
  · refine ⟨|p.1 - q.1| / 3, by have := abs_pos.mpr (sub_ne_zero.mpr h1); positivity,
      fun ρ' hρ' => ?_⟩
    rw [Set.disjoint_left]
    intro x hxp hxq
    rw [mem_box] at hxp hxq
    have : |p.1 - q.1| ≤ |x.1 - p.1| + |x.1 - q.1| := by
      have e : p.1 - q.1 = (x.1 - q.1) - (x.1 - p.1) := by ring
      rw [e]
      have := abs_sub (x.1 - q.1) (x.1 - p.1)
      linarith
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h1)
    linarith [hxp.1, hxq.1]
  · refine ⟨|p.2 - q.2| / 3, by have := abs_pos.mpr (sub_ne_zero.mpr h2); positivity,
      fun ρ' hρ' => ?_⟩
    rw [Set.disjoint_left]
    intro x hxp hxq
    rw [mem_box] at hxp hxq
    have : |p.2 - q.2| ≤ |x.2 - p.2| + |x.2 - q.2| := by
      have e : p.2 - q.2 = (x.2 - q.2) - (x.2 - p.2) := by ring
      rw [e]
      have := abs_sub (x.2 - q.2) (x.2 - p.2)
      linarith
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h2)
    linarith [hxp.2, hxq.2]

/-- A property of radii that holds for some positive radius at each point of a finite set, and is
inherited by smaller radii, holds for one positive radius at all points. -/
theorem exists_uniform_radius {α : Type*} (C : Finset α) (Good : α → ℝ → Prop)
    (hmono : ∀ p ρ ρ', 0 < ρ' → ρ' ≤ ρ → Good p ρ → Good p ρ')
    (hex : ∀ p ∈ C, ∃ ρ > 0, Good p ρ) : ∃ ρ > 0, ∀ p ∈ C, Good p ρ := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ₁, hρ₁, h₁⟩ := ih fun p hp => hex p (Finset.mem_insert_of_mem hp)
    obtain ⟨ρ₂, hρ₂, h₂⟩ := hex a (Finset.mem_insert_self a s)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hmono _ _ _ (lt_min hρ₁ hρ₂) (min_le_right _ _) h₂
    · exact hmono _ _ _ (lt_min hρ₁ hρ₂) (min_le_left _ _) (h₁ p hp)

/-- A small box around an interior point of a rectangle lies in the rectangle. -/
theorem exists_box_subset {p : ℝ × ℝ} {a b c d : ℝ} (h1 : p.1 ∈ Ioo a b) (h2 : p.2 ∈ Ioo c d) :
    ∃ ρ > 0, box p ρ ⊆ Ioo a b ×ˢ Ioo c d := by
  obtain ⟨ha, hb⟩ := h1
  obtain ⟨hc, hd⟩ := h2
  refine ⟨min (min (p.1 - a) (b - p.1)) (min (p.2 - c) (d - p.2)) / 2, ?_, ?_⟩
  · have : 0 < min (min (p.1 - a) (b - p.1)) (min (p.2 - c) (d - p.2)) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    positivity
  · intro x hx
    set r := min (min (p.1 - a) (b - p.1)) (min (p.2 - c) (d - p.2)) with hr
    have hrpos : 0 < r :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have r1 : r ≤ p.1 - a := (min_le_left _ _).trans (min_le_left _ _)
    have r2 : r ≤ b - p.1 := (min_le_left _ _).trans (min_le_right _ _)
    have r3 : r ≤ p.2 - c := (min_le_right _ _).trans (min_le_left _ _)
    have r4 : r ≤ d - p.2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [mem_box] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [abs_le] at hx1 hx2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩


/-- A continuous function which does not vanish at a point is, in absolute value, at least half
its value there on a small box around the point. -/
theorem exists_box_abs_ge {Z : ℝ × ℝ → ℝ} (hZ : Continuous Z) {p : ℝ × ℝ} (hp : Z p ≠ 0) :
    ∃ ρ > 0, ∀ x ∈ box p ρ, |Z p| / 2 ≤ |Z x| := by
  have hpos : 0 < |Z p| := abs_pos.mpr hp
  have hc : Tendsto (fun x => |Z x|) (𝓝 p) (𝓝 |Z p|) := (continuous_abs.comp hZ).tendsto p
  have hev : ∀ᶠ x in 𝓝 p, |Z p| / 2 < |Z x| := hc.eventually_const_lt (by linarith)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, h⟩ := hev
  refine ⟨ε / 2, by positivity, fun x hx => (h ?_).le⟩
  rw [mem_box] at hx
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (by linarith [hx.1]) (by linarith [hx.2])

/-! ### Two plane curves near a transversal crossing -/

/-- A differentiable function is close to its linearisation, on a closed interval. -/
theorem exists_linear_approx {f : ℝ → ℝ} {a s₀ : ℝ} (hf : HasDerivAt f a s₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s, |s - s₀| ≤ ρ → |f s - f s₀ - a * (s - s₀)| ≤ ε * |s - s₀| := by
  have h1 := hf.isLittleO
  have h2 := h1.def hε
  rw [Metric.eventually_nhds_iff] at h2
  obtain ⟨r, hr, h3⟩ := h2
  refine ⟨r / 2, by positivity, fun s hs => ?_⟩
  have h4 := h3 (y := s) (by rw [Real.dist_eq]; linarith)
  simpa [Real.norm_eq_abs, mul_comm] using h4

/-- The quadratic form `|σ a - τ b|²` of two linearly independent vectors of the plane is
bounded below by a positive multiple of `σ² + τ²`. -/
theorem quadratic_lower_bound (a₁ a₂ b₁ b₂ σ τ : ℝ) :
    (a₁ * b₂ - a₂ * b₁) ^ 2 * (σ ^ 2 + τ ^ 2) ≤
      (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) * ((a₁ * σ - b₁ * τ) ^ 2 + (a₂ * σ - b₂ * τ) ^ 2) := by
  nlinarith [sq_nonneg ((a₁ ^ 2 + a₂ ^ 2) * σ - (a₁ * b₁ + a₂ * b₂) * τ),
    sq_nonneg ((b₁ ^ 2 + b₂ ^ 2) * τ - (a₁ * b₁ + a₂ * b₂) * σ)]

/-- An elementary inequality: perturbing `u` by `e` costs at most half of `u²`, up to `e²`. -/
theorem half_sq_sub_le (u e : ℝ) : u ^ 2 / 2 - e ^ 2 ≤ (u + e) ^ 2 := by
  nlinarith [sq_nonneg (u + 2 * e)]

/-- The square of the sum of two absolute values is at most twice the sum of the squares. -/
theorem abs_add_abs_sq_le (σ τ : ℝ) : (|σ| + |τ|) ^ 2 ≤ 2 * (σ ^ 2 + τ ^ 2) := by
  nlinarith [sq_abs σ, sq_abs τ, sq_nonneg (|σ| - |τ|)]

/-- Near a transversal crossing of two plane curves `(f₁, f₂)` and `(g₁, g₂)` the squared distance
of the two points is bounded below by a multiple of the squared distance of the parameters. -/
theorem exists_box_lower_bound {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ s₀ t₀ : ℝ}
    (hf₁ : HasDerivAt f₁ a₁ s₀) (hf₂ : HasDerivAt f₂ a₂ s₀)
    (hg₁ : HasDerivAt g₁ b₁ t₀) (hg₂ : HasDerivAt g₂ b₂ t₀)
    (h₁ : f₁ s₀ = g₁ t₀) (h₂ : f₂ s₀ = g₂ t₀) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ ρ > 0, ∃ m > 0, ∀ x ∈ box (s₀, t₀) ρ,
      m * ((x.1 - s₀) ^ 2 + (x.2 - t₀) ^ 2) ≤ (f₁ x.1 - g₁ x.2) ^ 2 + (f₂ x.1 - g₂ x.2) ^ 2 := by
  set S : ℝ := a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 with hS
  have hD2 : 0 < (a₁ * b₂ - a₂ * b₁) ^ 2 := by positivity
  have hSpos : 0 < S := by
    by_contra hcon
    have h0 : S = 0 := le_antisymm (not_lt.mp hcon) (by positivity)
    have ha₁ : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg b₁, sq_nonneg b₂]
    have ha₂ : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg b₁, sq_nonneg b₂]
    simp [ha₁, ha₂] at hD
  set m₀ : ℝ := (a₁ * b₂ - a₂ * b₁) ^ 2 / S with hm₀
  have hm₀pos : 0 < m₀ := div_pos hD2 hSpos
  set ε : ℝ := min 1 (m₀ / 16) with hε
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ m₀ / 16 := min_le_right _ _
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_linear_approx hf₁ hεpos
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_linear_approx hf₂ hεpos
  obtain ⟨ρ₃, hρ₃, H₃⟩ := exists_linear_approx hg₁ hεpos
  obtain ⟨ρ₄, hρ₄, H₄⟩ := exists_linear_approx hg₂ hεpos
  refine ⟨min (min ρ₁ ρ₂) (min ρ₃ ρ₄), by positivity, m₀ / 4, by positivity, fun x hx => ?_⟩
  rw [mem_box] at hx
  obtain ⟨hx1, hx2⟩ := hx
  simp only at hx1 hx2
  set σ := x.1 - s₀ with hσ
  set τ := x.2 - t₀ with hτ
  have hσ₁ : |σ| ≤ ρ₁ := le_trans hx1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hσ₂ : |σ| ≤ ρ₂ := le_trans hx1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hτ₃ : |τ| ≤ ρ₃ := le_trans hx2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hτ₄ : |τ| ≤ ρ₄ := le_trans hx2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have E₁ := H₁ x.1 hσ₁
  have E₂ := H₂ x.1 hσ₂
  have E₃ := H₃ x.2 hτ₃
  have E₄ := H₄ x.2 hτ₄
  -- the errors
  set e₁ := (f₁ x.1 - f₁ s₀ - a₁ * σ) - (g₁ x.2 - g₁ t₀ - b₁ * τ) with he₁
  set e₂ := (f₂ x.1 - f₂ s₀ - a₂ * σ) - (g₂ x.2 - g₂ t₀ - b₂ * τ) with he₂
  have hd₁ : f₁ x.1 - g₁ x.2 = (a₁ * σ - b₁ * τ) + e₁ := by rw [he₁, h₁]; ring
  have hd₂ : f₂ x.1 - g₂ x.2 = (a₂ * σ - b₂ * τ) + e₂ := by rw [he₂, h₂]; ring
  have he₁b : |e₁| ≤ ε * (|σ| + |τ|) := by
    calc |e₁| ≤ |f₁ x.1 - f₁ s₀ - a₁ * σ| + |g₁ x.2 - g₁ t₀ - b₁ * τ| := abs_sub _ _
      _ ≤ ε * |σ| + ε * |τ| := add_le_add E₁ E₃
      _ = ε * (|σ| + |τ|) := by ring
  have he₂b : |e₂| ≤ ε * (|σ| + |τ|) := by
    calc |e₂| ≤ |f₂ x.1 - f₂ s₀ - a₂ * σ| + |g₂ x.2 - g₂ t₀ - b₂ * τ| := abs_sub _ _
      _ ≤ ε * |σ| + ε * |τ| := add_le_add E₂ E₄
      _ = ε * (|σ| + |τ|) := by ring
  have hst : (|σ| + |τ|) ^ 2 ≤ 2 * (σ ^ 2 + τ ^ 2) := abs_add_abs_sq_le σ τ
  have hε2' : ε ^ 2 ≤ m₀ / 16 := by
    calc ε ^ 2 = ε * ε := by ring
      _ ≤ 1 * (m₀ / 16) := mul_le_mul hε1 hε2 hεpos.le zero_le_one
      _ = m₀ / 16 := one_mul _
  have hsq_of : ∀ e : ℝ, |e| ≤ ε * (|σ| + |τ|) → e ^ 2 ≤ (m₀ / 16) * (2 * (σ ^ 2 + τ ^ 2)) := by
    intro e he
    have h0 : e ^ 2 ≤ (ε * (|σ| + |τ|)) ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
    have hnn : 0 ≤ (|σ| + |τ|) ^ 2 := by positivity
    calc e ^ 2 ≤ (ε * (|σ| + |τ|)) ^ 2 := h0
      _ = ε ^ 2 * (|σ| + |τ|) ^ 2 := by ring
      _ ≤ (m₀ / 16) * (|σ| + |τ|) ^ 2 := mul_le_mul_of_nonneg_right hε2' hnn
      _ ≤ (m₀ / 16) * (2 * (σ ^ 2 + τ ^ 2)) := mul_le_mul_of_nonneg_left hst (by positivity)
  have he₁sq := hsq_of e₁ he₁b
  have he₂sq := hsq_of e₂ he₂b
  have hq : m₀ * (σ ^ 2 + τ ^ 2) ≤ (a₁ * σ - b₁ * τ) ^ 2 + (a₂ * σ - b₂ * τ) ^ 2 := by
    have := quadratic_lower_bound a₁ a₂ b₁ b₂ σ τ
    rw [hm₀, div_mul_eq_mul_div, div_le_iff₀ hSpos]
    linarith
  rw [hd₁, hd₂]
  have hb₁ := half_sq_sub_le (a₁ * σ - b₁ * τ) e₁
  have hb₂ := half_sq_sub_le (a₂ * σ - b₂ * τ) e₂
  linarith

/-- The rescaled squared distance near a crossing converges to the squared length of the
linearisation. -/
theorem tendsto_rescaled_sq_dist {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ s₀ t₀ : ℝ}
    (hf₁ : HasDerivAt f₁ a₁ s₀) (hf₂ : HasDerivAt f₂ a₂ s₀)
    (hg₁ : HasDerivAt g₁ b₁ t₀) (hg₂ : HasDerivAt g₂ b₂ t₀)
    (h₁ : f₁ s₀ = g₁ t₀) (h₂ : f₂ s₀ = g₂ t₀) (y : ℝ × ℝ) :
    Tendsto (fun l : ℝ => ((f₁ (s₀ + l * y.1) - g₁ (t₀ + l * y.2)) ^ 2
        + (f₂ (s₀ + l * y.1) - g₂ (t₀ + l * y.2)) ^ 2) / l ^ 2) (𝓝[>] 0)
      (𝓝 ((a₁ * y.1 - b₁ * y.2) ^ 2 + (a₂ * y.1 - b₂ * y.2) ^ 2)) := by
  have key : ∀ {f : ℝ → ℝ} {a x₀ : ℝ} (hf : HasDerivAt f a x₀) (c : ℝ),
      Tendsto (fun l : ℝ => (f (x₀ + l * c) - f x₀) / l) (𝓝[>] 0) (𝓝 (a * c)) := by
    intro f a x₀ hf c
    have h1 : HasDerivAt (fun l : ℝ => x₀ + l * c) c 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add x₀
    have h2 : HasDerivAt (fun l : ℝ => f (x₀ + l * c)) (a * c) 0 := by
      have hf' : HasDerivAt f a (x₀ + 0 * c) := by simpa using hf
      exact hf'.comp 0 h1
    have h3 := h2.tendsto_slope_zero_right
    refine h3.congr fun l => ?_
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
    ring
  have k₁ := (key hf₁ y.1).sub (key hg₁ y.2)
  have k₂ := (key hf₂ y.1).sub (key hg₂ y.2)
  have k := (k₁.pow 2).add (k₂.pow 2)
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : l ≠ 0 := ne_of_gt hl
  rw [h₁, h₂]
  field_simp
  ring

end GaussLinking
