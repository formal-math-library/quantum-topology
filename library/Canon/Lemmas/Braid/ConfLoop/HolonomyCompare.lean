import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm

/-!
# Holonomies of paths of configurations with the same radii

Paths of configurations of points of the half-plane that have the same radii are compared
through their heights at the angles at which two points are at the same distance from the axis.
No homotopy is used: on a common subdivision into pieces with a constant pattern the braids
between the ends of the pieces are compared.

## Main results

* `Braid.Holonomy.eq_of_tie`: two paths with the same radii, whose heights are in the same
  strict order whenever two points are at the same distance from the axis, have the same
  holonomy.
* `Braid.Holonomy.exists_mul_crossing`: if the paths of a finite family agree in this way except
  at one angle, where two neighbouring points exchange their radial order, then their
  holonomies are `u * σ i * v` or `u * (σ i)⁻¹ * v` with the same `i`, `u`, `v`, according to
  which of the two points is the lower one; the permutation of `u` takes the two positions
  `i`, `i + 1` of the generator to the slots of the two points at the first angle.
-/

open Set

namespace Braid

variable {m : ℕ}

/-! ### Configurations with the same radii -/

/-- A configuration whose points at the same distance from the axis have distinct heights
consists of distinct points. -/
theorem samePattern_self_of_tie {r z : Fin (m + 1) → ℝ}
    (h : ∀ a b, a ≠ b → r a = r b → z a ≠ z b) : SamePattern r z r z := by
  intro a b hab
  by_cases hr : r a = r b
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 (h a b hab hr)))
  · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hr))

/-- Two configurations with the same radii, in which any two points at the same distance from
the axis have their heights in the same strict order, have the same slots. -/
theorem slotPerm_eq_of_tie {r z z' : Fin (m + 1) → ℝ}
    (h : ∀ a b, a ≠ b → r a = r b → 0 < (z a - z b) * (z' a - z' b)) :
    slotPerm r z = slotPerm r z' := by
  have hz : ∀ a b, a ≠ b → r a = r b → z a ≠ z b := fun a b hab hr h0 => by
    have := h a b hab hr
    rw [h0, sub_self, zero_mul] at this
    exact lt_irrefl _ this
  have hz' : ∀ a b, a ≠ b → r a = r b → z' a ≠ z' b := fun a b hab hr h0 => by
    have := h a b hab hr
    rw [h0, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  have hp := samePattern_self_of_tie hz
  have hp' := samePattern_self_of_tie hz'
  -- the keys of the two configurations are in the same order
  have hkey : ∀ a b, radialKey r z a < radialKey r z b → radialKey r z' a < radialKey r z' b := by
    intro a b hlt
    rw [radialKey_lt_iff] at hlt ⊢
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      have hab : a ≠ b := fun h0 => by rw [h0] at h2; exact lt_irrefl _ h2
      have h3 := h a b hab h1
      have h4 : z a - z b < 0 := by linarith
      have h5 := neg_of_mul_pos_right h3 h4.le
      linarith
  symm
  refine Tuple.eq_sort_iff.2 ⟨fun j k hjk => ?_, fun j k hjk hkey' => ?_⟩
  · rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have h1 : radialKey r z' (slotPerm r z' j) ≤ radialKey r z' (slotPerm r z' k) :=
        Tuple.monotone_sort (radialKey r z') hjk
      by_contra hcon
      rw [Function.comp_apply, Function.comp_apply, not_le] at hcon
      exact absurd (hkey _ _ hcon) (not_lt.2 h1)
  · have h1 := radialKey_injective hp hkey'
    exact absurd ((slotPerm r z').injective h1) hjk.ne

/-- The product of the first and the last of four numbers is positive if the products of
consecutive ones are. -/
theorem mul_pos_of_chain {x y w v : ℝ} (h1 : 0 < x * y) (h2 : 0 < y * w) (h3 : 0 < w * v) :
    0 < x * v := by
  have h4 : 0 < x * v * (y * w) ^ 2 := by
    have := mul_pos (mul_pos h1 h2) h3
    have e : x * v * (y * w) ^ 2 = x * y * (y * w) * (w * v) := by ring
    rw [e]
    exact this
  exact pos_of_mul_pos_left h4 (sq_nonneg _)

/-! ### Paths with the same radii -/

/-- The heights of the points `a`, `b` are in the same strict order in the two paths `z`, `z'`
whenever the two points are at the same distance from the axis, at the angles from `α` to
`β`. -/
def TieOn (r z z' : Fin (m + 1) → ℝ → ℝ) (α β : ℝ) (a b : Fin (m + 1)) : Prop :=
  ∀ θ ∈ Icc α β, r a θ = r b θ → 0 < (z a θ - z b θ) * (z' a θ - z' b θ)

/-- The condition `Braid.TieOn` passes to a smaller interval of angles. -/
theorem TieOn.mono {r z z' : Fin (m + 1) → ℝ → ℝ} {α β α' β' : ℝ} {a b : Fin (m + 1)}
    (h : TieOn r z z' α β a b) (hα : α ≤ α') (hβ : β' ≤ β) : TieOn r z z' α' β' a b :=
  fun θ hθ => h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩

/-- The condition `Braid.TieOn` is symmetric in the two paths. -/
theorem TieOn.symm {r z z' : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {a b : Fin (m + 1)}
    (h : TieOn r z z' α β a b) : TieOn r z' z α β a b :=
  fun θ hθ hr => by
    have := h θ hθ hr
    rwa [mul_comm]

/-- **Mixed patterns.** Let two paths of configurations with the same continuous radii have a
constant pattern over an interval of angles, and let the heights of the points `a`, `b` be in
the same strict order in both whenever `a` and `b` are at the same distance from the axis. Then
at any two angles of the interval the points `a`, `b` are in the same strict radial order, or
their heights in the first path at the first angle and in the second path at the second angle
are in the same strict order. -/
theorem PatternOn.mixed {r z z' : Fin (m + 1) → ℝ → ℝ} {α β : ℝ}
    (hr : ∀ a, Continuous (r a)) (hp : PatternOn r z α β) (hp' : PatternOn r z' α β)
    {a b : Fin (m + 1)} (hab : a ≠ b) (htie : TieOn r z z' α β a b) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Icc α β) (h₂ : θ₂ ∈ Icc α β) :
    0 < (r a θ₁ - r b θ₁) * (r a θ₂ - r b θ₂) ∨
      0 < (z a θ₁ - z b θ₁) * (z' a θ₂ - z' b θ₂) := by
  by_cases hrad : 0 < (r a θ₁ - r b θ₁) * (r a θ₂ - r b θ₂)
  · exact Or.inl hrad
  right
  -- the two points are at the same distance from the axis at some angle in between
  have hd : Continuous fun θ => r a θ - r b θ := (hr a).sub (hr b)
  have h0 : (0 : ℝ) ∈ uIcc (r a θ₁ - r b θ₁) (r a θ₂ - r b θ₂) := by
    rw [mem_uIcc]
    rw [not_lt] at hrad
    rcases le_total (r a θ₁ - r b θ₁) 0 with hx | hx <;>
      rcases le_total (r a θ₂ - r b θ₂) 0 with hy | hy
    · have h3 : (r a θ₁ - r b θ₁) * (r a θ₂ - r b θ₂) = 0 :=
        le_antisymm hrad (mul_nonneg_of_nonpos_of_nonpos hx hy)
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inr ⟨hy, h4.ge⟩
      · exact Or.inl ⟨hx, h4.ge⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · have h3 : (r a θ₁ - r b θ₁) * (r a θ₂ - r b θ₂) = 0 :=
        le_antisymm hrad (mul_nonneg hx hy)
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl ⟨h4.le, hy⟩
      · exact Or.inr ⟨h4.le, hx⟩
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_uIcc hd.continuousOn h0
  have hθm : θ ∈ Icc α β := by
    rcases le_total θ₁ θ₂ with hle | hle
    · rw [uIcc_of_le hle] at hθ
      exact ⟨h₁.1.trans hθ.1, hθ.2.trans h₂.2⟩
    · rw [uIcc_of_ge hle] at hθ
      exact ⟨h₂.1.trans hθ.1, hθ.2.trans h₁.2⟩
  have hθr : r a θ = r b θ := sub_eq_zero.1 hθ0
  have k1 : 0 < (z a θ₁ - z b θ₁) * (z a θ - z b θ) := by
    rcases hp θ₁ h₁ θ hθm a b hab with h3 | h3
    · simp only [hθr, sub_self, mul_zero, lt_self_iff_false] at h3
    · exact h3
  have k2 := htie θ hθm hθr
  have k3 : 0 < (z' a θ - z' b θ) * (z' a θ₂ - z' b θ₂) := by
    rcases hp' θ hθm θ₂ h₂ a b hab with h3 | h3
    · simp only [hθr, sub_self, zero_mul, lt_self_iff_false] at h3
    · exact h3
  exact mul_pos_of_chain k1 k2 k3

/-- On an interval over which two paths of configurations with the same continuous radii have a
constant pattern, and in which the heights of any two points at the same distance from the axis
are in the same strict order in both paths, the braids between the two ends agree. -/
theorem PatternOn.transportAt_eq_of_tie {r z z' : Fin (m + 1) → ℝ → ℝ} {α β : ℝ}
    (hr : ∀ a, Continuous (r a)) (hαβ : α ≤ β) (hp : PatternOn r z α β)
    (hp' : PatternOn r z' α β) (htie : ∀ a b, a ≠ b → TieOn r z z' α β a b) :
    transportAt r z α β = transportAt r z' α β := by
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hAA : SamePattern (fun a => r a α) (fun a => z a α) (fun a => r a α) fun a => z' a α :=
    fun a b hab => hp.mixed hr hp' hab (htie a b hab) hα hα
  have hBB : SamePattern (fun a => r a β) (fun a => z a β) (fun a => r a β) fun a => z' a β :=
    fun a b hab => hp.mixed hr hp' hab (htie a b hab) hβ hβ
  have hAB : SamePattern (fun a => r a α) (fun a => z a α) (fun a => r a β) fun a => z' a β :=
    fun a b hab => hp.mixed hr hp' hab (htie a b hab) hα hβ
  have t1 := transport_mul_transport hAA (hp' α hα β hβ) hAB
  have t2 := transport_mul_transport (hp α hα β hβ) hBB hAB
  have e1 : transport (fun a => r a α) (fun a => z a α) (fun a => r a α) (fun a => z' a α) = 1 :=
    transport_eq_one_of_slotPerm_eq
      (slotPerm_eq_of_tie fun a b hab hrab => htie a b hab α hα hrab)
  have e2 : transport (fun a => r a β) (fun a => z a β) (fun a => r a β) (fun a => z' a β) = 1 :=
    transport_eq_one_of_slotPerm_eq
      (slotPerm_eq_of_tie fun a b hab hrab => htie a b hab β hβ hrab)
  rw [e1, one_mul] at t1
  rw [e2, mul_one] at t2
  exact t2.trans t1.symm

/-- **Paths of configurations with the same radii and the same order of heights at equal radii
have the same holonomy.** -/
theorem Holonomy.eq_of_tie {r z z' : Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    {α β : ℝ} {g g' : BraidGroup (m + 1)} (h : Holonomy r z α β g) (h' : Holonomy r z' α β g')
    (htie : ∀ a b, a ≠ b → TieOn r z z' α β a b) : g = g' := by
  -- first for a piece of the first path with a constant pattern
  have aux : ∀ {α β : ℝ} {g' : BraidGroup (m + 1)}, Holonomy r z' α β g' → PatternOn r z α β →
      (∀ a b, a ≠ b → TieOn r z z' α β a b) → g' = transportAt r z α β := by
    intro α β g' h'
    induction h' with
    | piece hαβ hp' =>
      intro hp htie
      exact (hp.transportAt_eq_of_tie hr hαβ hp' htie).symm
    | @trans α β γ g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      intro hp htie
      rw [ih₁ (hp.mono le_rfl h₂.le) fun a b hab => (htie a b hab).mono le_rfl h₂.le,
        ih₂ (hp.mono h₁.le le_rfl) fun a b hab => (htie a b hab).mono h₁.le le_rfl]
      exact hp.transportAt_mul ⟨le_rfl, h₁.le.trans h₂.le⟩ ⟨h₁.le, h₂.le⟩
        ⟨h₁.le.trans h₂.le, le_rfl⟩
  induction h generalizing g' with
  | piece _ hp => exact (aux h' hp htie).symm
  | @trans α β γ g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨g₁', g₂', k1, k2, rfl⟩ := h'.split ⟨h₁.le, h₂.le⟩
    rw [ih₁ k1 fun a b hab => (htie a b hab).mono le_rfl h₂.le,
      ih₂ k2 fun a b hab => (htie a b hab).mono h₁.le le_rfl]

/-! ### A window around one crossing -/

/-- A continuous function that does not vanish at a point keeps its sign near the point. -/
theorem exists_pos_forall_mul_pos {f : ℝ → ℝ} (hf : Continuous f) {θ₀ : ℝ} (h : f θ₀ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η), ∀ θ' ∈ Icc (θ₀ - η) (θ₀ + η),
      0 < f θ * f θ' := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hf continuous_const) θ₀ h1
    have k : ∀ t ∈ Icc (θ₀ - ε / 2) (θ₀ + ε / 2), f t < 0 := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    exact ⟨ε / 2, half_pos hε, fun θ hθ θ' hθ' => mul_pos_of_neg_of_neg (k θ hθ) (k θ' hθ')⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hf) θ₀ h1
    have k : ∀ t ∈ Icc (θ₀ - ε / 2) (θ₀ + ε / 2), 0 < f t := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    exact ⟨ε / 2, half_pos hε, fun θ hθ θ' hθ' => mul_pos (k θ hθ) (k θ' hθ')⟩

/-- A continuous path of configurations has a constant pattern near every angle at which its
points are distinct. -/
theorem exists_patternOn_nhds {r z : Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ a, Continuous (z a)) {θ₀ : ℝ}
    (h0 : ∀ a b, a ≠ b → r a θ₀ ≠ r b θ₀ ∨ z a θ₀ ≠ z b θ₀) :
    ∃ η : ℝ, 0 < η ∧ PatternOn r z (θ₀ - η) (θ₀ + η) := by
  have pair : ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η), ∀ θ' ∈ Icc (θ₀ - η) (θ₀ + η),
        0 < (r p.1.1 θ - r p.1.2 θ) * (r p.1.1 θ' - r p.1.2 θ') ∨
        0 < (z p.1.1 θ - z p.1.2 θ) * (z p.1.1 θ' - z p.1.2 θ') := by
    rintro ⟨⟨a, b⟩, hab⟩
    rcases h0 a b hab with h | h
    · obtain ⟨η, hη, H⟩ := exists_pos_forall_mul_pos ((hr a).sub (hr b)) (sub_ne_zero.2 h)
      exact ⟨η, hη, fun θ hθ θ' hθ' => Or.inl (H θ hθ θ' hθ')⟩
    · obtain ⟨η, hη, H⟩ := exists_pos_forall_mul_pos ((hz a).sub (hz b)) (sub_ne_zero.2 h)
      exact ⟨η, hη, fun θ hθ θ' hθ' => Or.inr (H θ hθ θ' hθ')⟩
  choose ηp hηp hp using pair
  obtain ⟨η, hη, hle⟩ := exists_pos_le_of_finite ηp hηp
  refine ⟨η, hη, fun θ hθ θ' hθ' a b hab => ?_⟩
  have h1 := hle ⟨(a, b), hab⟩
  exact hp ⟨(a, b), hab⟩ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ θ'
    ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩

/-- If `x * y` is positive and `y'` has the sign of `y`, then `x * y'` is positive. -/
theorem mul_pos_of_mul_pos_of_sign {x y y' : ℝ} (h : 0 < x * y) (h1 : y < 0 → y' < 0)
    (h2 : 0 < y → 0 < y') : 0 < x * y' := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left h hy.le) (h1 hy)
  · rw [hy, mul_zero] at h
    exact absurd h (lt_irrefl _)
  · exact mul_pos (pos_of_mul_pos_left h hy.le) (h2 hy)

/-- **The holonomy across one crossing.** Let a finite family of paths of configurations have
the same continuous radii. Let the points `a`, `b` be at the same distance from the axis at the
angle `θ₀`, where no third point is at this distance, let `a` be outside `b` just before `θ₀` and
inside `b` just after, and let the sign `s x` say which of the two is the lower one at `θ₀` in the
path `x`: the point `a` if `s x` is true. Let the heights of any two points at the same distance
from the axis be in the same strict order in all the paths, at all angles from `α` to `β`,
except for `a`, `b` at `θ₀`. Then there are a generator `σ i` and braids `u`, `v` such that the
holonomy of the path `x` from `α` to `β` is `u * σ i * v` if `s x` is true, and
`u * (σ i)⁻¹ * v` otherwise; moreover the permutation of `u` takes the positions `i` and `i + 1`
to the slots of `a` and of `b` at the angle `α`. -/
theorem Holonomy.exists_mul_crossing {ι : Type*} [Finite ι] {r : Fin (m + 1) → ℝ → ℝ}
    {z : ι → Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ x a, Continuous (z x a)) {α β θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo α β) {a b : Fin (m + 1)}
    (hab : a ≠ b) (htie0 : r a θ₀ = r b θ₀)
    (hcross : ∃ η : ℝ, 0 < η ∧ (∀ θ ∈ Ico (θ₀ - η) θ₀, r b θ < r a θ) ∧
      ∀ θ ∈ Ioc θ₀ (θ₀ + η), r a θ < r b θ)
    (hno3 : ∀ c, c ≠ a → c ≠ b → r c θ₀ ≠ r a θ₀) (s : ι → Bool)
    (hs : ∀ x, if s x then z x a θ₀ < z x b θ₀ else z x b θ₀ < z x a θ₀)
    (htie : ∀ x x' c d, c ≠ d → ∀ θ ∈ Icc α β, r c θ = r d θ →
      ¬(θ = θ₀ ∧ (c = a ∧ d = b ∨ c = b ∧ d = a)) →
        0 < (z x c θ - z x d θ) * (z x' c θ - z x' d θ)) :
    ∃ (i : Fin m) (u v : BraidGroup (m + 1)), ∀ x g, Holonomy r (z x) α β g →
      g = u * cond (s x) (BraidGroup.σ (n := m + 1) i) (BraidGroup.σ (n := m + 1) i)⁻¹ * v ∧
      BraidGroup.toPerm (m + 1) u i.castSucc =
        (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ a ∧
      BraidGroup.toPerm (m + 1) u i.succ =
        (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ b := by
  classical
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  by_cases hex : ∃ x₀ g₀, Holonomy r (z x₀) α β g₀
  swap
  · exact ⟨⟨0, hm⟩, 1, 1, fun x g h => absurd ⟨x, g, h⟩ hex⟩
  obtain ⟨x₀, g₀, h₀⟩ := hex
  have hzab : ∀ x, z x a θ₀ ≠ z x b θ₀ := fun x h0 => by
    have := hs x
    rw [h0] at this
    split_ifs at this <;> exact lt_irrefl _ this
  -- the configurations at `θ₀` consist of distinct points
  have hconf : ∀ x c d, c ≠ d → r c θ₀ ≠ r d θ₀ ∨ z x c θ₀ ≠ z x d θ₀ := by
    intro x c d hcd
    by_cases hrcd : r c θ₀ = r d θ₀
    · right
      by_cases hsp : c = a ∧ d = b ∨ c = b ∧ d = a
      · rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzab x
        · exact (hzab x).symm
      · intro h0
        have := htie x x c d hcd θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ hrcd fun h => hsp h.2
        rw [h0, sub_self, zero_mul] at this
        exact lt_irrefl _ this
    · exact Or.inl hrcd
  -- the window
  obtain ⟨η₁, hη₁, hbef, haft⟩ := hcross
  choose ηx hηx hpx using fun x => exists_patternOn_nhds hr (hz x) (hconf x)
  obtain ⟨η₂, hη₂, hη₂le⟩ := exists_pos_le_of_finite ηx hηx
  obtain ⟨η, hη, hηle1, hηle2, hηα, hηβ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ α ≤ θ₀ - η ∧
      θ₀ + η ≤ β := by
    refine ⟨min (min η₁ η₂) (min (θ₀ - α) (β - θ₀)),
      lt_min (lt_min hη₁ hη₂) (lt_min (sub_pos.2 hθ₀.1) (sub_pos.2 hθ₀.2)), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have := (min_le_right (min η₁ η₂) (min (θ₀ - α) (β - θ₀))).trans (min_le_left _ _)
      linarith
    · have := (min_le_right (min η₁ η₂) (min (θ₀ - α) (β - θ₀))).trans (min_le_right _ _)
      linarith
  have hP : ∀ x, PatternOn r (z x) (θ₀ - η) (θ₀ + η) := fun x =>
    (hpx x).mono (by linarith [hη₂le x]) (by linarith [hη₂le x])
  obtain ⟨α', hα'⟩ : ∃ α' : ℝ, α' = θ₀ - η := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = θ₀ + η := ⟨_, rfl⟩
  rw [← hα', ← hβ'] at hP
  have hα'lt : α' < θ₀ := by linarith
  have hβ'gt : θ₀ < β' := by linarith
  have hαα' : α ≤ α' := by linarith
  have hβ'β : β' ≤ β := by linarith
  have hα'm : α' ∈ Icc α' β' := ⟨le_rfl, by linarith⟩
  have hθ₀m : θ₀ ∈ Icc α' β' := ⟨hα'lt.le, hβ'gt.le⟩
  have hβ'm : β' ∈ Icc α' β' := ⟨by linarith, le_rfl⟩
  have hsub : ∀ θ ∈ Icc α' β', θ ∈ Icc α β := fun θ hθ => ⟨hαα'.trans hθ.1, hθ.2.trans hβ'β⟩
  have hbα : r b α' < r a α' := hbef α' ⟨by linarith, hα'lt⟩
  have haβ : r a β' < r b β' := haft β' ⟨hβ'gt, by linarith⟩
  -- a margin around the common radius of `a` and `b`
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ c, c ≠ a → c ≠ b → 2 * κ ≤ |r c θ₀ - r a θ₀| := by
    obtain ⟨κ₀, hκ₀, hle⟩ := exists_pos_le_of_finite
      (fun c : {c : Fin (m + 1) // c ≠ a ∧ c ≠ b} => |r c.1 θ₀ - r a θ₀|)
      (fun c => abs_pos.2 (sub_ne_zero.2 (hno3 c.1 c.2.1 c.2.2)))
    exact ⟨κ₀ / 2, half_pos hκ₀, fun c hca hcb => by
      have := hle ⟨c, hca, hcb⟩
      simp only at this
      linarith⟩
  -- the configuration at `θ₀` with the point `a` pushed out
  obtain ⟨ρ, hρa, hρc⟩ : ∃ ρ : Fin (m + 1) → ℝ, ρ a = r a θ₀ + κ ∧ ∀ c, c ≠ a → ρ c = r c θ₀ :=
    ⟨fun c => if c = a then r a θ₀ + κ else r c θ₀, by simp, fun c hc => by simp [hc]⟩
  have hρb : ρ b = r a θ₀ := by rw [hρc b (Ne.symm hab), htie0]
  have hρlt : ∀ c d, r c θ₀ < r d θ₀ → ρ c < ρ d := by
    intro c d hcd
    by_cases hca : c = a
    · subst hca
      have hdc : d ≠ c := fun h => by rw [h] at hcd; exact lt_irrefl _ hcd
      have hdb : d ≠ b := fun h => by rw [h, htie0] at hcd; exact lt_irrefl _ hcd
      have h1 := hκle d hdc hdb
      rw [abs_of_pos (by linarith)] at h1
      rw [hρa, hρc d hdc]
      linarith
    · by_cases hda : d = a
      · subst hda
        rw [hρa, hρc c hca]
        linarith
      · rw [hρc c hca, hρc d hda]
        exact hcd
  have hρne : ∀ c, c ≠ a → ρ c ≠ ρ a := by
    intro c hca h0
    rw [hρa, hρc c hca] at h0
    by_cases hcb : c = b
    · rw [hcb, ← htie0] at h0
      linarith
    · have h1 := hκle c hca hcb
      rw [h0, add_sub_cancel_left, abs_of_pos hκ] at h1
      linarith
  have hρeq : ∀ c d, c ≠ d → ρ c = ρ d →
      r c θ₀ = r d θ₀ ∧ ¬(c = a ∧ d = b ∨ c = b ∧ d = a) := by
    intro c d hcd h0
    have hca : c ≠ a := fun h => by
      rw [h] at h0 hcd
      exact hρne d (Ne.symm hcd) h0.symm
    have hda : d ≠ a := fun h => by
      rw [h] at h0 hcd
      exact hρne c hcd h0
    refine ⟨by rwa [hρc c hca, hρc d hda] at h0, ?_⟩
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact hca h1
    · exact hda h1
  have hρtie : ∀ x x' c d, c ≠ d → ρ c = ρ d →
      0 < (z x c θ₀ - z x d θ₀) * (z x' c θ₀ - z x' d θ₀) := fun x x' c d hcd h0 =>
    htie x x' c d hcd θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ (hρeq c d hcd h0).1 fun h => (hρeq c d hcd h0).2 h.2
  have hpρ : ∀ x, SamePattern ρ (fun c => z x c θ₀) ρ fun c => z x c θ₀ := fun x =>
    samePattern_self_of_tie fun c d hcd h0 h1 => by
      have := hρtie x x c d hcd h0
      rw [h1, sub_self, zero_mul] at this
      exact lt_irrefl _ this
  -- its slots, which are the same for all the paths
  obtain ⟨e, he⟩ : ∃ e : Fin (m + 1) ≃ Fin (m + 1),
      e = (slotPerm ρ fun c => z x₀ c θ₀)⁻¹ := ⟨_, rfl⟩
  have hord : ∀ x c d, e c < e d ↔ ρ d < ρ c ∨ ρ c = ρ d ∧ z x c θ₀ < z x d θ₀ := by
    intro x c d
    have h1 := slotPerm_inv_lt_iff (hpρ x) (a := c) (b := d)
    rw [slotPerm_eq_of_tie (z' := fun c => z x₀ c θ₀) (hρtie x x₀), ← he] at h1
    exact h1
  have heab : e a < e b := (hord x₀ a b).2 (Or.inl (by rw [hρa, hρb]; linarith))
  have hsucc : (e a : ℕ) + 1 = (e b : ℕ) := by
    by_contra hcon
    have hlt : (e a : ℕ) + 1 < e b := by
      have := Fin.lt_def.1 heab
      omega
    obtain ⟨c, hc⟩ : ∃ c, e c = ⟨(e a : ℕ) + 1, hlt.trans (e b).isLt⟩ :=
      ⟨e.symm ⟨(e a : ℕ) + 1, hlt.trans (e b).isLt⟩, e.apply_symm_apply _⟩
    have hec : (e c : ℕ) = (e a : ℕ) + 1 := by rw [hc]
    have h1 : e a < e c := by rw [Fin.lt_def, hec]; omega
    have h2 : e c < e b := by rw [Fin.lt_def, hec]; exact hlt
    have hca : c ≠ a := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have hcb : c ≠ b := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have h3 : ρ c < ρ a := by
      rcases (hord x₀ a c).1 h1 with h | ⟨h, -⟩
      · exact h
      · exact absurd h.symm (hρne c hca)
    have h4 : ρ b < ρ c := by
      rcases (hord x₀ c b).1 h2 with h | ⟨h, -⟩
      · exact h
      · exact absurd (hρeq c b hcb h).1 (by rw [← htie0]; exact hno3 c hca hcb)
    rw [hρa, hρc c hca] at h3
    rw [hρb, hρc c hca] at h4
    have h5 := hκle c hca hcb
    rw [abs_of_pos (by linarith)] at h5
    linarith
  obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) = (e a : ℕ) :=
    ⟨⟨(e a : ℕ), by have := (e b).isLt; omega⟩, rfl⟩
  have hia : e a = i.castSucc := Fin.ext (by simp [hi])
  have hib : e b = i.succ := Fin.ext (by simp [hi, ← hsucc])
  have hval := slotSwap_trans_val e (N := m + 1) i
  have hswap : ∀ c d, e c < e d → ¬(c = a ∧ d = b) →
      (e.trans (slotSwap (N := m + 1) i)) c < (e.trans (slotSwap (N := m + 1) i)) d := by
    intro c d hcd hns
    have h1 := Fin.lt_def.1 hcd
    have h2 : ¬((e c : ℕ) = i ∧ (e d : ℕ) = i + 1) := by
      rintro ⟨k1, k2⟩
      exact hns ⟨e.injective (Fin.ext (by rw [k1, hi])),
        e.injective (Fin.ext (by rw [k2, hi, hsucc]))⟩
    rw [Fin.lt_def, hval, hval]
    split_ifs <;> omega
  -- two configurations with the points in these slots, before and after the exchange
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ₁ : Fin (m + 1) → ℝ, δ₁ = fun c => -((e c : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂def⟩ : ∃ δ₂ : Fin (m + 1) → ℝ,
      δ₂ = fun c => -(((e.trans (slotSwap (N := m + 1) i)) c : ℕ) : ℝ) := ⟨_, rfl⟩
  have hδ₁ : ∀ c d, e c < e d → δ₁ d < δ₁ c := by
    intro c d hcd
    have h1 : ((e c : ℕ) : ℝ) < ((e d : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 hcd
    rw [hδ₁def]
    simp only
    linarith
  have hδ₂ : ∀ c d, (e.trans (slotSwap (N := m + 1) i)) c <
      (e.trans (slotSwap (N := m + 1) i)) d → δ₂ d < δ₂ c := by
    intro c d hcd
    have h1 : (((e.trans (slotSwap (N := m + 1) i)) c : ℕ) : ℝ) <
        (((e.trans (slotSwap (N := m + 1) i)) d : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 hcd
    rw [hδ₂def]
    simp only
    linarith
  have hδ₁lt : ∀ c d, r c θ₀ < r d θ₀ → δ₁ c < δ₁ d := fun c d hcd =>
    hδ₁ d c ((hord x₀ d c).2 (Or.inl (hρlt c d hcd)))
  have hδ₂lt : ∀ c d, r c θ₀ < r d θ₀ → δ₂ c < δ₂ d := fun c d hcd =>
    hδ₂ d c (hswap d c ((hord x₀ d c).2 (Or.inl (hρlt c d hcd))) fun h => by
      rw [h.1, h.2, htie0] at hcd
      exact lt_irrefl _ hcd)
  have hδ₁ab : δ₁ b < δ₁ a := hδ₁ a b heab
  have hδ₂ab : δ₂ a < δ₂ b := by
    apply hδ₂
    rw [Fin.lt_def, hval, hval]
    have h1 : (e a : ℕ) = i := hi.symm
    have h2 : (e b : ℕ) = i + 1 := by rw [← hsucc, hi]
    rw [h1, h2]
    simp
  have hδsame : ∀ c d, c ≠ d → ¬(c = a ∧ d = b ∨ c = b ∧ d = a) →
      0 < (δ₁ c - δ₁ d) * (δ₂ c - δ₂ d) := by
    intro c d hcd hsp
    rcases lt_trichotomy (e c) (e d) with h | h | h
    · have h1 := hδ₁ c d h
      have h2 := hδ₂ c d (hswap c d h fun k => hsp (Or.inl k))
      exact mul_pos (by linarith) (by linarith)
    · exact absurd (e.injective h) hcd
    · have h1 := hδ₁ d c h
      have h2 := hδ₂ d c (hswap d c h fun k => hsp (Or.inr ⟨k.2, k.1⟩))
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hδ₁inj : ∀ c d, c ≠ d → δ₁ c ≠ δ₁ d := by
    intro c d hcd
    rcases lt_trichotomy (e c) (e d) with h | h | h
    · exact (hδ₁ c d h).ne'
    · exact absurd (e.injective h) hcd
    · exact (hδ₁ d c h).ne
  have hδ₂inj : ∀ c d, c ≠ d → δ₂ c ≠ δ₂ d := by
    intro c d hcd
    rcases lt_trichotomy ((e.trans (slotSwap (N := m + 1) i)) c)
      ((e.trans (slotSwap (N := m + 1) i)) d) with h | h | h
    · exact (hδ₂ c d h).ne'
    · exact absurd ((e.trans (slotSwap (N := m + 1) i)).injective h) hcd
    · exact (hδ₂ d c h).ne
  -- the braid of the exchange
  have hcrossx : ∀ x, transport δ₁ (fun c => z x c θ₀) δ₂ (fun c => z x c θ₀) =
      cond (s x) (BraidGroup.σ (n := m + 1) i) (BraidGroup.σ (n := m + 1) i)⁻¹ := by
    intro x
    have key := transport_of_cross (r := δ₁) (z := fun c => z x c θ₀) (r' := δ₂)
      (z' := fun c => z x c θ₀) (e := e) i hδ₁ hδ₂
    have ea : e.symm i.castSucc = a := by rw [← hia, Equiv.symm_apply_apply]
    have eb : e.symm i.succ = b := by rw [← hib, Equiv.symm_apply_apply]
    rw [ea, eb] at key
    have h1 := hs x
    cases hsx : s x
    · rw [hsx] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      exact key.2 h1
    · rw [hsx] at h1
      simp only [if_true] at h1
      exact key.1 h1
  -- the patterns
  have hT : ∀ x x' c d, c ≠ d → ¬(c = a ∧ d = b ∨ c = b ∧ d = a) →
      TieOn r (z x) (z x') α' β' c d := fun x x' c d hcd hsp θ hθ hrcd =>
    htie x x' c d hcd θ (hsub θ hθ) hrcd fun h => hsp h.2
  have Q1 : ∀ x x', SamePattern (fun c => r c α') (fun c => z x c α') δ₁ fun c => z x' c θ₀ := by
    intro x x' c d hcd
    by_cases hsp : c = a ∧ d = b ∨ c = b ∧ d = a
    · rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (mul_pos (by linarith) (by linarith))
      · exact Or.inl (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · rcases (hP x).mixed hr (hP x') hcd (hT x x' c d hcd hsp) hα'm hθ₀m with h | h
      · exact Or.inl (mul_pos_of_mul_pos_of_sign h
          (fun h1 => by have := hδ₁lt c d (by linarith); linarith)
          (fun h1 => by have := hδ₁lt d c (by linarith); linarith))
      · exact Or.inr h
  have Q2 : ∀ x x', SamePattern δ₂ (fun c => z x c θ₀) (fun c => r c β') fun c => z x' c β' := by
    intro x x' c d hcd
    by_cases hsp : c = a ∧ d = b ∨ c = b ∧ d = a
    · rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · exact Or.inl (mul_pos (by linarith) (by linarith))
    · rcases (hP x).mixed hr (hP x') hcd (hT x x' c d hcd hsp) hθ₀m hβ'm with h | h
      · left
        rw [mul_comm] at h ⊢
        exact mul_pos_of_mul_pos_of_sign h
          (fun h1 => by have := hδ₂lt c d (by linarith); linarith)
          (fun h1 => by have := hδ₂lt d c (by linarith); linarith)
      · exact Or.inr h
  have Q3 : ∀ x, SamePattern δ₁ (fun c => z x c θ₀) (fun c => r c β') fun c => z x c β' := by
    intro x c d hcd
    by_cases hsp : c = a ∧ d = b ∨ c = b ∧ d = a
    · have h1 : r c θ₀ = r d θ₀ := by
        rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htie0
        · exact htie0.symm
      rcases hP x θ₀ hθ₀m β' hβ'm c d hcd with h | h
      · simp only [h1, sub_self, zero_mul, lt_self_iff_false] at h
      · exact Or.inr h
    · rcases (hP x).mixed hr (hP x) hcd (hT x x c d hcd hsp) hθ₀m hβ'm with h | h
      · left
        rw [mul_comm] at h ⊢
        exact mul_pos_of_mul_pos_of_sign h
          (fun h1 => by have := hδ₁lt c d (by linarith); linarith)
          (fun h1 => by have := hδ₁lt d c (by linarith); linarith)
      · exact Or.inr h
  have Q4 : ∀ x, SamePattern δ₁ (fun c => z x c θ₀) δ₂ fun c => z x c θ₀ := by
    intro x c d hcd
    by_cases hsp : c = a ∧ d = b ∨ c = b ∧ d = a
    · right
      rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_self_pos.2 (sub_ne_zero.2 (hzab x))
      · exact mul_self_pos.2 (sub_ne_zero.2 (hzab x).symm)
    · exact Or.inl (hδsame c d hcd hsp)
  have Q5 : ∀ x x', SamePattern δ₁ (fun c => z x c θ₀) δ₁ fun c => z x' c θ₀ :=
    fun x x' c d hcd => Or.inl (mul_self_pos.2 (sub_ne_zero.2 (hδ₁inj c d hcd)))
  have Q6 : ∀ x x', SamePattern δ₂ (fun c => z x c θ₀) δ₂ fun c => z x' c θ₀ :=
    fun x x' c d hcd => Or.inl (mul_self_pos.2 (sub_ne_zero.2 (hδ₂inj c d hcd)))
  have Q7 : ∀ x x' θ, θ ∈ Icc α β → θ ≠ θ₀ → SamePattern (fun c => r c θ) (fun c => z x c θ)
      (fun c => r c θ) fun c => z x' c θ := by
    intro x x' θ hθ hne c d hcd
    by_cases hrcd : r c θ = r d θ
    · exact Or.inr (htie x x' c d hcd θ hθ hrcd fun h => hne h.1)
    · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hrcd))
  have hend : ∀ x x' θ, θ ∈ Icc α β → θ ≠ θ₀ → transport (fun c => r c θ) (fun c => z x c θ)
      (fun c => r c θ) (fun c => z x' c θ) = 1 := fun x x' θ hθ hne =>
    transport_eq_one_of_slotPerm_eq
      (slotPerm_eq_of_tie fun c d hcd hrcd => htie x x' c d hcd θ hθ hrcd fun h => hne h.1)
  -- the braids into and out of the window do not depend on the path
  have hTA : ∀ x, transport (fun c => r c α') (fun c => z x c α') δ₁ (fun c => z x c θ₀) =
      transport (fun c => r c α') (fun c => z x₀ c α') δ₁ (fun c => z x₀ c θ₀) := by
    intro x
    have t1 := transport_mul_transport (Q1 x x) (Q5 x x₀) (Q1 x x₀)
    have t2 := transport_mul_transport (Q7 x x₀ α' (hsub α' hα'm) hα'lt.ne) (Q1 x₀ x₀) (Q1 x x₀)
    rw [transport_eq_one_of_idle (e := e) hδ₁ hδ₁, mul_one] at t1
    rw [hend x x₀ α' (hsub α' hα'm) hα'lt.ne, one_mul] at t2
    exact t1.trans t2.symm
  have hTB : ∀ x, transport δ₂ (fun c => z x c θ₀) (fun c => r c β') (fun c => z x c β') =
      transport δ₂ (fun c => z x₀ c θ₀) (fun c => r c β') (fun c => z x₀ c β') := by
    intro x
    have t1 := transport_mul_transport (Q6 x₀ x) (Q2 x x) (Q2 x₀ x)
    have t2 := transport_mul_transport (Q2 x₀ x₀) (Q7 x₀ x β' (hsub β' hβ'm) hβ'gt.ne') (Q2 x₀ x)
    rw [transport_eq_one_of_idle (e := e.trans (slotSwap (N := m + 1) i)) hδ₂ hδ₂, one_mul] at t1
    rw [hend x₀ x β' (hsub β' hβ'm) hβ'gt.ne', mul_one] at t2
    exact t1.trans t2.symm
  -- the holonomy over the window
  have hwin : ∀ x, transportAt r (z x) α' β' =
      transport (fun c => r c α') (fun c => z x c α') δ₁ (fun c => z x c θ₀) *
        cond (s x) (BraidGroup.σ (n := m + 1) i) (BraidGroup.σ (n := m + 1) i)⁻¹ *
        transport δ₂ (fun c => z x c θ₀) (fun c => r c β') (fun c => z x c β') := by
    intro x
    have s1 := transport_mul_transport (Q1 x x) (Q3 x) (hP x α' hα'm β' hβ'm)
    have s2 := transport_mul_transport (Q4 x) (Q2 x x) (Q3 x)
    rw [transportAt, ← s1, ← s2, hcrossx x, mul_assoc]
  -- the holonomies before and after the window do not depend on the path
  have hα'β : α' ≤ β := hα'm.2.trans hβ'β
  obtain ⟨G₁, G₂₃, hG₁, hG₂₃, -⟩ := h₀.split ⟨hαα', hα'β⟩
  obtain ⟨G₂, G₃, -, hG₃, -⟩ := hG₂₃.split ⟨hα'm.2, hβ'β⟩
  refine ⟨i, G₁ * transport (fun c => r c α') (fun c => z x₀ c α') δ₁ (fun c => z x₀ c θ₀),
    transport δ₂ (fun c => z x₀ c θ₀) (fun c => r c β') (fun c => z x₀ c β') * G₃,
    fun x g h => ⟨?_, ?_⟩⟩
  · obtain ⟨g₁, g₂₃, k₁, k₂₃, rfl⟩ := h.split ⟨hαα', hα'β⟩
    obtain ⟨g₂, g₃, k₂, k₃, rfl⟩ := k₂₃.split ⟨hα'm.2, hβ'β⟩
    have e1 : g₁ = G₁ := Holonomy.eq_of_tie hr k₁ hG₁ fun c d hcd θ hθ hrcd =>
      htie x x₀ c d hcd θ ⟨hθ.1, hθ.2.trans hα'β⟩ hrcd fun h => (hθ.2.trans_lt hα'lt).ne h.1
    have e3 : g₃ = G₃ := Holonomy.eq_of_tie hr k₃ hG₃ fun c d hcd θ hθ hrcd =>
      htie x x₀ c d hcd θ ⟨hαα'.trans (hα'm.2.trans hθ.1), hθ.2⟩ hrcd fun h =>
        (hβ'gt.trans_le hθ.1).ne' h.1
    rw [e1, e3, k₂.eq_transportAt (hP x), hwin x, hTA x, hTB x]
    simp only [mul_assoc]
  · -- the slots at the first angle of the two points of the crossing
    have hslot : slotPerm (fun c => r c α) (fun c => z x c α) =
        slotPerm (fun c => r c α) fun c => z x₀ c α :=
      slotPerm_eq_of_tie fun c d hcd hrcd =>
        htie x x₀ c d hcd α ⟨le_rfl, hθ₀.1.le.trans hθ₀.2.le⟩ hrcd fun h => hθ₀.1.ne h.1
    have hu : BraidGroup.toPerm (m + 1)
        (G₁ * transport (fun c => r c α') (fun c => z x₀ c α') δ₁ (fun c => z x₀ c θ₀)) =
        (slotPerm (fun c => r c α) fun c => z x₀ c α)⁻¹ * e.symm := by
      rw [map_mul, hG₁.toPerm_eq, toPerm_transport (Q1 x₀ x₀),
        slotPerm_eq_of_idle (z := fun c => z x₀ c θ₀) hδ₁]
      group
    have ea : e.symm i.castSucc = a := by rw [← hia, Equiv.symm_apply_apply]
    have eb : e.symm i.succ = b := by rw [← hib, Equiv.symm_apply_apply]
    rw [hu, hslot, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ⟨congrArg _ ea, congrArg _ eb⟩

end Braid
