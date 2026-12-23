import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Tilt
import Canon.Lemmas.CobordismLow.Sites.BirthCritical

/-!
# Straight folds with two critical points become cubics

A straight fold of a birth has two critical points in every member exactly when its slope is
somewhere negative between the two first times.  Then the points and their values move
continuously, and the straight line of functions from the fold to the cubic with the same critical
points and values consists of straight folds: the intervals of the first time move along with the
two first times, which stay on their levels.  The path starts at the fold and is natural in the
parameters.

## Main definitions

* `CobordismLow.Sites.HasTwoCriticalPoints`: the slope is somewhere negative.
* `CobordismLow.Sites.IsStraightFold.lowerCritical`, `upperCritical`: the two critical points.
* `CobordismLow.Sites.IsStraightFold.normalProfile`, `lowerCrossing`, `upperCrossing`,
  `normalGrid`: the path.

## Main results

* `CobordismLow.Sites.isStraightFold_of_criticalPoints`: folds with given critical points are
  straight.
* `CobordismLow.Sites.IsStraightFold.isStraightFold_normal`: the path is straight.
* `CobordismLow.Sites.IsStraightFold.normalProfile_zero`, `lowerCrossing_zero`,
  `upperCrossing_zero`, `normalProfile_one`, `normalProfile_comap`: ends and naturality.
-/

open Set Filter Canon Canon.Bordism
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ}

/-- A point left of which a continuous family of functions is negative and right of which it is
positive moves continuously. -/
theorem continuous_of_global_sign_change {F : ℝ × P → ℝ} (hF : Continuous F) {ξ : P → ℝ}
    (hneg : ∀ s, ∀ x < ξ s, F (x, s) < 0) (hpos : ∀ s x, ξ s < x → 0 < F (x, s)) :
    Continuous ξ := by
  have hc : ∀ x : ℝ, Continuous fun s ↦ F (x, s) := fun x ↦ hF.comp (Continuous.prodMk_right x)
  refine continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨x, h₁, h₂⟩ := exists_between hl
    filter_upwards [(hc x).continuousAt.eventually_lt continuousAt_const (hneg s₀ x h₂)] with s hs
    exact h₁.trans_le (not_lt.1 fun h ↦ (hpos s x h).not_gt hs)
  · obtain ⟨x, h₁, h₂⟩ := exists_between hu
    filter_upwards [continuousAt_const.eventually_lt (hc x).continuousAt (hpos s₀ x h₁)] with s hs
    exact (not_lt.1 fun h ↦ (hneg s x h).not_gt hs).trans_lt h₂

/-- **Folds with given critical points are straight** when the intervals of the first time lie
outside two first times at which the fold is outside the window and those of the last time avoid
the values between the critical ones, which lie in the window. -/
theorem isStraightFold_of_criticalPoints {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
    (hμ : IsSmoothAlongFibres μ univ) (h3 : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (hin : ∀ s, D.lo 0 0 s < p s ∧ q s < D.hi 0 (Fin.last _) s)
    (hfirst : ∀ s j, D.hi 0 j s ≤ p s ∨ q s ≤ D.lo 0 j s) {c₁ c₂ : P → ℝ}
    (hc : ∀ s, p s < c₁ s ∧ c₁ s < c₂ s ∧ c₂ s < q s)
    (h₁ : ∀ s, deriv (fun x ↦ μ (x, s)) (c₁ s) = 0) (h₂ : ∀ s, deriv (fun x ↦ μ (x, s)) (c₂ s) = 0)
    (hp : ∀ s, μ (p s, s) ≤ D.lo 1 0 s) (hq : ∀ s, D.hi 1 (Fin.last _) s ≤ μ (q s, s))
    (hwin : ∀ s, D.lo 1 0 s < μ (c₂ s, s) ∧ μ (c₁ s, s) < D.hi 1 (Fin.last _) s)
    (hgap : ∀ s j, Disjoint (Icc (D.lo 1 j s) (D.hi 1 j s)) (Icc (μ (c₂ s, s)) (μ (c₁ s, s)))) :
    IsStraightFold D μ p q := by
  have hcd : ∀ s, ContDiff ℝ 3 fun x ↦ μ (x, s) := fun s ↦ contDiff_iff_contDiffAt.2 fun x ↦
    (hμ.1 (x, s) trivial).of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  have hout : ∀ s x, x < c₁ s ∨ c₂ s < x → 0 < deriv (fun x ↦ μ (x, s)) x := fun s x hx ↦
    deriv_pos_of_outside (hcd s) (h3 s) (hc s).2.1 (h₁ s) (h₂ s) hx
  refine
    { smooth := hμ
      third := h3
      inside := fun s ↦ ⟨(hin s).1, (hc s).1.trans ((hc s).2.1.trans (hc s).2.2), (hin s).2⟩
      first := hfirst
      left := fun s X _ hX ↦ ⟨?_, hout s X (Or.inl (hX.trans_lt (hc s).1))⟩
      right := fun s X hX _ ↦ ⟨?_, hout s X (Or.inr ((hc s).2.2.trans_le hX))⟩
      rise := fun s X _ j hj ↦ ?_
      window := fun s X _ hd ↦ ?_ }
  · exact ((strictMonoOn_Iic_critical (hcd s) (h3 s) (hc s).2.1 (h₁ s) (h₂ s)).monotoneOn
      (mem_Iic.2 (hX.trans (hc s).1.le)) (mem_Iic.2 (hc s).1.le) hX).trans (hp s)
  · exact (hq s).trans ((strictMonoOn_Ici_critical (hcd s) (h3 s) (hc s).2.1 (h₁ s)
      (h₂ s)).monotoneOn
      (mem_Ici.2 (hc s).2.2.le) (mem_Ici.2 ((hc s).2.2.le.trans hX)) hX)
  · refine hout s X ?_
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have hanti := antitoneOn_of_deriv_nonpos_ends (hcd s) (h3 s) (h₁ s).le (h₂ s).le
    exact Set.disjoint_left.1 (hgap s j) hj
      ⟨hanti ⟨hn.1, hn.2⟩ (right_mem_Icc.2 (hc s).2.1.le) hn.2,
        hanti (left_mem_Icc.2 (hc s).2.1.le) ⟨hn.1, hn.2⟩ hn.1⟩
  · have hlt := value_lt_value (hcd s) (h3 s) (hc s).2.1 (h₁ s) (h₂ s)
    rcases eq_or_eq_of_deriv_eq_zero (hcd s) (h3 s) (hc s).2.1 (h₁ s) (h₂ s) hd with rfl | rfl
    · exact ⟨(hwin s).1.trans hlt, (hwin s).2⟩
    · exact ⟨(hwin s).1, hlt.trans (hwin s).2⟩

/-- Between two first times the slope is somewhere negative in every member. -/
def HasTwoCriticalPoints (μ : ℝ × P → ℝ) (p q : C(P, ℝ)) : Prop :=
  ∀ s, ∃ X ∈ Icc (p s) (q s), deriv (fun x ↦ μ (x, s)) X < 0

namespace IsStraightFold

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q)
  (h2 : HasTwoCriticalPoints μ p q)
include h h2

/-- The two critical points exist. -/
theorem exists_criticalPoints (s : P) : ∃ a b, p s < a ∧ a < b ∧ b < q s ∧
    deriv (fun x ↦ μ (x, s)) a = 0 ∧ deriv (fun x ↦ μ (x, s)) b = 0 := by
  obtain ⟨X, hX, hneg⟩ := h2 s
  exact exists_two_critical (h.contDiff s) (h.deriv_ends s).1 (h.deriv_ends s).2 hX hneg

/-- The lower first time of a critical point. -/
def lowerCritical (s : P) : ℝ := (h.exists_criticalPoints h2 s).choose

/-- The upper first time of a critical point. -/
def upperCritical (s : P) : ℝ := (h.exists_criticalPoints h2 s).choose_spec.choose

/-- The two critical points lie in their order between the two first times. -/
theorem critical_spec (s : P) : p s < h.lowerCritical h2 s ∧
    h.lowerCritical h2 s < h.upperCritical h2 s ∧ h.upperCritical h2 s < q s ∧
    deriv (fun x ↦ μ (x, s)) (h.lowerCritical h2 s) = 0 ∧
    deriv (fun x ↦ μ (x, s)) (h.upperCritical h2 s) = 0 :=
  (h.exists_criticalPoints h2 s).choose_spec.choose_spec

/-- Two critical points in their order are these. -/
theorem eq_critical {s : P} {a b : ℝ} (hab : a < b) (ha : deriv (fun x ↦ μ (x, s)) a = 0)
    (hb : deriv (fun x ↦ μ (x, s)) b = 0) :
    a = h.lowerCritical h2 s ∧ b = h.upperCritical h2 s := by
  obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 s
  have hu := fun x ↦ eq_or_eq_of_deriv_eq_zero (h.contDiff s) (h.third s) hc e₁ e₂ (x := x)
  rcases hu a ha with rfl | rfl <;> rcases hu b hb with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd hc hab.not_gt
  · exact absurd hab (lt_irrefl _)

/-- The least point of the slope lies between the critical points. -/
theorem tiltPoint_mem (s : P) :
    h.tiltPoint s ∈ Ioo (h.lowerCritical h2 s) (h.upperCritical h2 s) := by
  obtain ⟨hp, hc, hq, e₁, e₂⟩ := h.critical_spec h2 s
  obtain ⟨X, hX, hneg⟩ := h2 s
  have hη : deriv (fun x ↦ μ (x, s)) (h.tiltPoint s) < 0 :=
    (isMinOn_iff.1 (h.tiltPoint_spec s).2 X hX).trans_lt hneg
  by_contra hn
  rcases not_and_or.1 hn with hn | hn
  · rcases (not_lt.1 hn).lt_or_eq with hlt | heq
    · exact (deriv_pos_of_outside (h.contDiff s) (h.third s) hc e₁ e₂ (Or.inl hlt)).not_gt hη
    · exact (heq ▸ hη).ne e₁
  · rcases (not_lt.1 hn).lt_or_eq with hlt | heq
    · exact (deriv_pos_of_outside (h.contDiff s) (h.third s) hc e₁ e₂ (Or.inr hlt)).not_gt hη
    · exact (heq ▸ hη).ne e₂

/-- The lower critical point moves continuously. -/
theorem continuous_lowerCritical : Continuous (h.lowerCritical h2) :=
  continuous_of_sign_change (F := fun z ↦ -deriv (fun x ↦ μ (x, z.2)) z.1) h.continuous_slope.neg
    p.continuous h.continuous_tiltPoint
    (fun s ↦ ⟨(h.critical_spec h2 s).1, (h.tiltPoint_mem h2 s).1⟩)
    (fun s x hx ↦ by
      obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 s
      exact neg_neg_of_pos
        (deriv_pos_of_outside (h.contDiff s) (h.third s) hc e₁ e₂ (Or.inl hx.2)))
    fun s x hx ↦ by
      obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 s
      exact neg_pos.2 (deriv_neg_of_mem_Ioo (h.contDiff s) (h.third s) hc e₁ e₂
        ⟨hx.1, hx.2.trans (h.tiltPoint_mem h2 s).2⟩)

/-- The upper critical point moves continuously. -/
theorem continuous_upperCritical : Continuous (h.upperCritical h2) :=
  continuous_of_sign_change (F := fun z ↦ deriv (fun x ↦ μ (x, z.2)) z.1) h.continuous_slope
    h.continuous_tiltPoint q.continuous
    (fun s ↦ ⟨(h.tiltPoint_mem h2 s).2, (h.critical_spec h2 s).2.2.1⟩)
    (fun s x hx ↦ by
      obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 s
      exact deriv_neg_of_mem_Ioo (h.contDiff s) (h.third s) hc e₁ e₂
        ⟨(h.tiltPoint_mem h2 s).1.trans hx.1, hx.2⟩)
    fun s x hx ↦ by
      obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 s
      exact deriv_pos_of_outside (h.contDiff s) (h.third s) hc e₁ e₂ (Or.inr hx.1)

/-- The path from the fold to the cubic with its critical points and values. -/
def normalProfile (z : ℝ × P × I) : ℝ :=
  (1 - (z.2.2 : ℝ)) * μ (z.1, z.2.1) + (z.2.2 : ℝ) * birthCubic (h.lowerCritical h2 z.2.1)
    (h.upperCritical h2 z.2.1) (μ (h.lowerCritical h2 z.2.1, z.2.1))
    (μ (h.upperCritical h2 z.2.1, z.2.1)) z.1

/-- The path starts at the fold. -/
theorem normalProfile_zero (X : ℝ) (s : P) : h.normalProfile h2 (X, s, 0) = μ (X, s) := by
  simp [normalProfile]

/-- The path ends at the cubic. -/
theorem normalProfile_one (X : ℝ) (s : P) : h.normalProfile h2 (X, s, 1) =
    birthCubic (h.lowerCritical h2 s) (h.upperCritical h2 s) (μ (h.lowerCritical h2 s, s))
      (μ (h.upperCritical h2 s, s)) X := by
  simp [normalProfile]

/-- The path is smooth along fibres. -/
theorem isSmoothAlongFibres_normalProfile : IsSmoothAlongFibres (h.normalProfile h2) univ := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  have hl := h.continuous_lowerCritical h2
  have hu := h.continuous_upperCritical h2
  have hd : ∀ r : P × I, h.upperCritical h2 r.1 - h.lowerCritical h2 r.1 ≠ 0 := fun r ↦
    (sub_pos.2 (h.critical_spec h2 r.1).2.1).ne'
  let φ : P × I → ℝ × ℝ × ℝ × ℝ × ℝ := fun r ↦
    ((r.2 : ℝ), (μ (h.lowerCritical h2 r.1, r.1) + μ (h.upperCritical h2 r.1, r.1)) / 2,
      (μ (h.lowerCritical h2 r.1, r.1) - μ (h.upperCritical h2 r.1, r.1)) / 4,
      2 / (h.upperCritical h2 r.1 - h.lowerCritical h2 r.1),
      -(h.lowerCritical h2 r.1 + h.upperCritical h2 r.1) /
        (h.upperCritical h2 r.1 - h.lowerCritical h2 r.1))
  have hφ : Continuous φ := by fun_prop (disch := exact hd)
  have h₁ : IsSmoothAlongFibres (fun z : ℝ × P × I ↦ μ (z.1, z.2.1)) univ :=
    (h.smooth.pullback continuous_fst).mono fun _ _ ↦ trivial
  have h₂ : IsSmoothAlongFibres (fun z : ℝ × P × I ↦ φ z.2) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) ↦ z.2)
      contDiff_snd hφ _
  have h₃ : IsSmoothAlongFibres (fun z : ℝ × P × I ↦ z.1) univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun x : ℝ ↦ x) contDiff_id
  refine ((h₁.prodMk (h₂.prodMk h₃)).comp_contDiff
    (g := fun w : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ (1 - w.2.1.1) * w.1 + w.2.1.1 * (w.2.1.2.1 +
      w.2.1.2.2.1 * ((w.2.1.2.2.2.1 * w.2.2 + w.2.1.2.2.2.2) ^ 3 -
        3 * (w.2.1.2.2.2.1 * w.2.2 + w.2.1.2.2.2.2))))
    (by fun_prop) isOpen_univ).congr isOpen_univ fun z _ ↦ ?_
  simp only [normalProfile, birthCubic, φ]
  field_simp [hd z.2]
  ring

/-- Each function of the path has the critical points and values of the fold. -/
theorem normalProfile_mem (r : P × I) : (fun x ↦ h.normalProfile h2 (x, r)) ∈
    {f : ℝ → ℝ | ContDiff ℝ 3 f ∧ (∀ x, 0 < iteratedDeriv 3 f x) ∧
      deriv f (h.lowerCritical h2 r.1) = 0 ∧ deriv f (h.upperCritical h2 r.1) = 0 ∧
      f (h.lowerCritical h2 r.1) = μ (h.lowerCritical h2 r.1, r.1) ∧
      f (h.upperCritical h2 r.1) = μ (h.upperCritical h2 r.1, r.1)} := by
  obtain ⟨-, hc, -, e₁, e₂⟩ := h.critical_spec h2 r.1
  exact convex_setOf_birth_normalised _ _ _ _ ⟨h.contDiff r.1, h.third r.1, e₁, e₂, rfl, rfl⟩
    (birthCubic_mem hc (value_lt_value (h.contDiff r.1) (h.third r.1) hc e₁ e₂))
    (sub_nonneg.2 r.2.2.2) r.2.2.1 (sub_add_cancel _ _)

/-- Each function of the path takes the values of the fold at its critical points. -/
theorem normalProfile_critical (r : P × I) :
    h.normalProfile h2 (h.lowerCritical h2 r.1, r) = μ (h.lowerCritical h2 r.1, r.1) ∧
      h.normalProfile h2 (h.upperCritical h2 r.1, r) = μ (h.upperCritical h2 r.1, r.1) :=
  (h.normalProfile_mem h2 r).2.2.2.2

/-- The level of the lower first time is taken once, left of the critical points. -/
theorem exists_lowerCrossing (r : P × I) : ∃ x, x < h.lowerCritical h2 r.1 ∧
    h.normalProfile h2 (x, r) = μ (p r.1, r.1) ∧
      ∀ y, h.normalProfile h2 (y, r) = μ (p r.1, r.1) → y = x := by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
  obtain ⟨hp, hc, hq, -, f₂⟩ := h.critical_spec h2 r.1
  refine existsUnique_level_lt hf h3 hc e₁ e₂ ?_
  rw [(h.normalProfile_critical h2 r).2]
  exact (h.left r.1 _ (h.inside r.1).1 le_rfl).1.trans_lt
    (h.window r.1 _ ⟨(hp.trans hc).le, hq.le⟩ f₂).1

/-- The level of the upper first time is taken once, right of the critical points. -/
theorem exists_upperCrossing (r : P × I) : ∃ x, h.upperCritical h2 r.1 < x ∧
    h.normalProfile h2 (x, r) = μ (q r.1, r.1) ∧
      ∀ y, h.normalProfile h2 (y, r) = μ (q r.1, r.1) → y = x := by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
  obtain ⟨hp, hc, hq, f₁, -⟩ := h.critical_spec h2 r.1
  refine existsUnique_level_gt hf h3 hc e₁ e₂ ?_
  rw [(h.normalProfile_critical h2 r).1]
  exact (h.window r.1 _ ⟨hp.le, (hc.trans hq).le⟩ f₁).2.trans_le
    (h.right r.1 _ le_rfl (h.inside r.1).2.2).1

/-- The first time at which the path takes the level of the lower first time. -/
def lowerCrossing (r : P × I) : ℝ := (h.exists_lowerCrossing h2 r).choose

/-- The first time at which the path takes the level of the upper first time. -/
def upperCrossing (r : P × I) : ℝ := (h.exists_upperCrossing h2 r).choose

/-- The two crossings lie outside the critical points. -/
theorem crossing_lt (r : P × I) : h.lowerCrossing h2 r < h.lowerCritical h2 r.1 ∧
    h.upperCritical h2 r.1 < h.upperCrossing h2 r :=
  ⟨(h.exists_lowerCrossing h2 r).choose_spec.1, (h.exists_upperCrossing h2 r).choose_spec.1⟩

/-- The crossings are on their levels. -/
theorem normalProfile_crossing (r : P × I) :
    h.normalProfile h2 (h.lowerCrossing h2 r, r) = μ (p r.1, r.1) ∧
      h.normalProfile h2 (h.upperCrossing h2 r, r) = μ (q r.1, r.1) :=
  ⟨(h.exists_lowerCrossing h2 r).choose_spec.2.1, (h.exists_upperCrossing h2 r).choose_spec.2.1⟩

/-- Points on the level of the lower first time are the lower crossing. -/
theorem eq_lowerCrossing {r : P × I} {y : ℝ} (hy : h.normalProfile h2 (y, r) = μ (p r.1, r.1)) :
    y = h.lowerCrossing h2 r :=
  (h.exists_lowerCrossing h2 r).choose_spec.2.2 y hy

/-- Points on the level of the upper first time are the upper crossing. -/
theorem eq_upperCrossing {r : P × I} {y : ℝ} (hy : h.normalProfile h2 (y, r) = μ (q r.1, r.1)) :
    y = h.upperCrossing h2 r :=
  (h.exists_upperCrossing h2 r).choose_spec.2.2 y hy

/-- The path starts at the given first times. -/
theorem lowerCrossing_zero (s : P) : h.lowerCrossing h2 (s, 0) = p s :=
  (h.eq_lowerCrossing h2 (h.normalProfile_zero h2 _ s)).symm

/-- The path starts at the given first times. -/
theorem upperCrossing_zero (s : P) : h.upperCrossing h2 (s, 0) = q s :=
  (h.eq_upperCrossing h2 (h.normalProfile_zero h2 _ s)).symm

/-- The lower crossing moves continuously. -/
theorem continuous_lowerCrossing : Continuous (h.lowerCrossing h2) := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  refine continuous_of_global_sign_change
    (F := fun z ↦ h.normalProfile h2 z - μ (p z.2.1, z.2.1))
    ((continuousOn_univ.1 (h.isSmoothAlongFibres_normalProfile h2).continuousOn).sub (by fun_prop))
    (fun r x hx ↦ ?_) fun r x hx ↦ ?_
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
    have hlt := (strictMonoOn_Iic_critical hf h3 (h.critical_spec h2 r.1).2.1 e₁ e₂)
      (mem_Iic.2 (hx.trans (h.crossing_lt h2 r).1).le) (mem_Iic.2 (h.crossing_lt h2 r).1.le) hx
    exact sub_neg.2 (hlt.trans_eq (h.normalProfile_crossing h2 r).1)
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
    obtain ⟨hp, hc, hq, -, f₂⟩ := h.critical_spec h2 r.1
    refine sub_pos.2 (not_le.1 fun hle ↦ ?_)
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show μ (p r.1, r.1) ∈ uIcc (h.normalProfile h2 (x, r))
          (h.normalProfile h2 (h.upperCritical h2 r.1, r)) from Icc_subset_uIcc ⟨hle, by
        rw [(h.normalProfile_critical h2 r).2]
        exact ((h.left r.1 _ (h.inside r.1).1 le_rfl).1.trans_lt
          (h.window r.1 _ ⟨(hp.trans hc).le, hq.le⟩ f₂).1).le⟩)
    exact (lt_min hx ((h.crossing_lt h2 r).1.trans hc)).not_ge
      (hy.1.trans (h.eq_lowerCrossing h2 ey).le)

/-- The upper crossing moves continuously. -/
theorem continuous_upperCrossing : Continuous (h.upperCrossing h2) := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  refine continuous_of_global_sign_change
    (F := fun z ↦ h.normalProfile h2 z - μ (q z.2.1, z.2.1))
    ((continuousOn_univ.1 (h.isSmoothAlongFibres_normalProfile h2).continuousOn).sub (by fun_prop))
    (fun r x hx ↦ ?_) fun r x hx ↦ ?_
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
    obtain ⟨hp, hc, hq, f₁, -⟩ := h.critical_spec h2 r.1
    refine sub_neg.2 (not_le.1 fun hle ↦ ?_)
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show μ (q r.1, r.1) ∈ uIcc (h.normalProfile h2 (x, r))
          (h.normalProfile h2 (h.lowerCritical h2 r.1, r)) from Icc_subset_uIcc' ⟨by
        rw [(h.normalProfile_critical h2 r).1]
        exact ((h.window r.1 _ ⟨hp.le, (hc.trans hq).le⟩ f₁).2.trans_le
          (h.right r.1 _ le_rfl (h.inside r.1).2.2).1).le, hle⟩)
    exact (max_lt hx (hc.trans (h.crossing_lt h2 r).2)).not_ge
      ((h.eq_upperCrossing h2 ey).ge.trans hy.2)
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 r
    have hlt := (strictMonoOn_Ici_critical hf h3 (h.critical_spec h2 r.1).2.1 e₁ e₂)
      (mem_Ici.2 (h.crossing_lt h2 r).2.le) (mem_Ici.2 ((h.crossing_lt h2 r).2.trans hx).le) hx
    exact sub_pos.2 ((h.normalProfile_crossing h2 r).2.symm.trans_lt hlt)

omit h2 in
/-- An interval of the first time is left of the lower first time exactly when it is not right of
the upper one. -/
theorem left_iff_not_right (j : Fin (k 0 + 1)) (s : P) :
    D.hi 0 j s ≤ p s ↔ ¬ q s ≤ D.lo 0 j s :=
  ⟨fun hl hr ↦ ((D.lo_lt_hi 0 j s).trans_le hl).not_ge ((h.lt s).le.trans hr),
    fun hr ↦ (h.first s j).resolve_right hr⟩

omit h2 in
/-- A choice by the side of an interval of the first time moves continuously. -/
theorem continuous_left_right (j : Fin (k 0 + 1)) {f g : P × I → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun z : P × I ↦ if D.hi 0 j z.1 ≤ p z.1 then f z else g z := by
  have hclopen : IsClopen {z : P × I | D.hi 0 j z.1 ≤ p z.1} :=
    ⟨isClosed_le (by fun_prop) (by fun_prop), by
      simp only [h.left_iff_not_right, not_le]
      exact isOpen_lt (by fun_prop) (by fun_prop)⟩
  exact Continuous.if (fun z hz ↦ by simp [hclopen.frontier_eq] at hz) hf hg

/-- The translations of the intervals of the first time along the path. -/
def normalShift (r : Fin 2) (j : Fin (k r + 1)) : C(P × I, ℝ) :=
  if hr : r = 0 then
    ⟨fun z ↦ if D.hi r j z.1 ≤ p z.1 then h.lowerCrossing h2 z - p z.1
      else h.upperCrossing h2 z - q z.1, by
      subst hr
      have hl := h.continuous_lowerCrossing h2
      have hu := h.continuous_upperCrossing h2
      exact h.continuous_left_right j (by fun_prop) (by fun_prop)⟩
  else 0

/-- The translation at a parameter. -/
theorem normalShift_zero_apply (j : Fin (k 0 + 1)) (z : P × I) :
    h.normalShift h2 0 j z = if D.hi 0 j z.1 ≤ p z.1 then h.lowerCrossing h2 z - p z.1
      else h.upperCrossing h2 z - q z.1 := by
  simp [normalShift]

/-- The last time is not translated. -/
theorem normalShift_one_apply (j : Fin (k 1 + 1)) (z : P × I) : h.normalShift h2 1 j z = 0 := by
  simp [normalShift]

/-- Translated, the points of the intervals of the first time stay in their order. -/
theorem monotone_add_normalShift (z : P × I) {f : Fin (k 0 + 1) → ℝ} (hf : Monotone f)
    (hm : ∀ j, D.lo 0 j z.1 ≤ f j ∧ f j ≤ D.hi 0 j z.1) :
    Monotone fun j ↦ f j + h.normalShift h2 0 j z := by
  intro i j hij
  have := hf hij
  have := hm i
  have := hm j
  have := D.monotone_lo 0 z.1 hij
  have := D.monotone_hi 0 z.1 hij
  have := h.lt z.1
  have := (h.crossing_lt h2 z).1.trans
    ((h.critical_spec h2 z.1).2.1.trans (h.crossing_lt h2 z).2)
  simp only [h.normalShift_zero_apply h2]
  rcases h.first z.1 i with hi' | hi' <;> rcases h.first z.1 j with hj' | hj' <;>
    split_ifs <;> linarith

/-- The intervals move along with the crossings. -/
def normalGrid : MovingGrid (P × I) k where
  lo r j := (D.lo r j).comp ⟨Prod.fst, continuous_fst⟩ + h.normalShift h2 r j
  hi r j := (D.hi r j).comp ⟨Prod.fst, continuous_fst⟩ + h.normalShift h2 r j
  lo_lt_hi r j z := by simpa using add_lt_add_left (D.lo_lt_hi r j z.1) (h.normalShift h2 r j z)
  monotone_lo r z i j hij := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exact h.monotone_add_normalShift h2 z (D.monotone_lo 0 z.1)
        (fun j ↦ ⟨le_rfl, (D.lo_lt_hi 0 j z.1).le⟩) hij
    · simpa [h.normalShift_one_apply h2] using D.monotone_lo 1 z.1 hij
  monotone_hi r z i j hij := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exact h.monotone_add_normalShift h2 z (D.monotone_hi 0 z.1)
        (fun j ↦ ⟨(D.lo_lt_hi 0 j z.1).le, le_rfl⟩) hij
    · simpa [h.normalShift_one_apply h2] using D.monotone_hi 1 z.1 hij

/-- The intervals start at the given ones. -/
theorem normalGrid_zero (r : Fin 2) (j : Fin (k r + 1)) (s : P) :
    (h.normalGrid h2).lo r j (s, 0) = D.lo r j s ∧
      (h.normalGrid h2).hi r j (s, 0) = D.hi r j s := by
  have e : h.normalShift h2 r j (s, 0) = 0 := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · simp [h.normalShift_zero_apply h2, h.lowerCrossing_zero h2, h.upperCrossing_zero h2]
    · exact h.normalShift_one_apply h2 j _
  simp [normalGrid, e]

/-- **The path to the cubic is straight.** -/
theorem isStraightFold_normal : IsStraightFold (h.normalGrid h2) (h.normalProfile h2)
    ⟨h.lowerCrossing h2, h.continuous_lowerCrossing h2⟩
    ⟨h.upperCrossing h2, h.continuous_upperCrossing h2⟩ := by
  have hlo0 : ∀ j z, (h.normalGrid h2).lo 0 j z = D.lo 0 j z.1 + h.normalShift h2 0 j z :=
    fun _ _ ↦ rfl
  have hhi0 : ∀ j z, (h.normalGrid h2).hi 0 j z = D.hi 0 j z.1 + h.normalShift h2 0 j z :=
    fun _ _ ↦ rfl
  have hlo1 : ∀ j z, (h.normalGrid h2).lo 1 j z = D.lo 1 j z.1 := fun j z ↦ by
    simp [normalGrid, h.normalShift_one_apply h2]
  have hhi1 : ∀ j z, (h.normalGrid h2).hi 1 j z = D.hi 1 j z.1 := fun j z ↦ by
    simp [normalGrid, h.normalShift_one_apply h2]
  refine isStraightFold_of_criticalPoints (h.isSmoothAlongFibres_normalProfile h2)
    (fun z ↦ (h.normalProfile_mem h2 z).2.1) (fun z ↦ ?_) (fun z j ↦ ?_)
    (c₁ := fun z ↦ h.lowerCritical h2 z.1) (c₂ := fun z ↦ h.upperCritical h2 z.1)
    (fun z ↦ ⟨(h.crossing_lt h2 z).1, (h.critical_spec h2 z.1).2.1, (h.crossing_lt h2 z).2⟩)
    (fun z ↦ (h.normalProfile_mem h2 z).2.2.1) (fun z ↦ (h.normalProfile_mem h2 z).2.2.2.1)
    (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) fun z j ↦ ?_
  · have h₀ : D.hi 0 0 z.1 ≤ p z.1 := (h.first z.1 0).resolve_right fun hr ↦
      ((h.inside z.1).1.trans (h.lt z.1)).not_ge hr
    have h₁ : ¬ D.hi 0 (Fin.last _) z.1 ≤ p z.1 := fun hle ↦
      ((h.lt z.1).trans (h.inside z.1).2.2).not_ge hle
    simp only [ContinuousMap.coe_mk, hlo0, hhi0, h.normalShift_zero_apply h2, if_pos h₀, if_neg h₁]
    constructor <;> linarith [(h.inside z.1).1, (h.inside z.1).2.2]
  · simp only [ContinuousMap.coe_mk, hlo0, hhi0, h.normalShift_zero_apply h2]
    split_ifs with hl
    · left; linarith
    · right; linarith [(h.first z.1 j).resolve_left hl]
  · rw [hlo1]
    exact (h.normalProfile_crossing h2 z).1.trans_le (h.left z.1 _ (h.inside z.1).1 le_rfl).1
  · rw [hhi1]
    exact (h.right z.1 _ le_rfl (h.inside z.1).2.2).1.trans_eq
      (h.normalProfile_crossing h2 z).2.symm
  · obtain ⟨v₁, v₂⟩ := h.normalProfile_critical h2 z
    obtain ⟨hp, hc, hq, f₁, f₂⟩ := h.critical_spec h2 z.1
    rw [hlo1, hhi1, v₁, v₂]
    exact ⟨(h.window z.1 _ ⟨(hp.trans hc).le, hq.le⟩ f₂).1,
      (h.window z.1 _ ⟨hp.le, (hc.trans hq).le⟩ f₁).2⟩
  · obtain ⟨v₁, v₂⟩ := h.normalProfile_critical h2 z
    obtain ⟨hp, hc, hq, f₁, f₂⟩ := h.critical_spec h2 z.1
    rw [hlo1, hhi1, v₁, v₂]
    exact disjoint_Icc_criticalValues (h.contDiff z.1) (h.third z.1)
      (L := Icc (D.lo 1 j z.1) (D.hi 1 j z.1)) hc.le f₁ f₂
      (show Icc _ _ ⊆ Icc (p z.1) (q z.1) from Icc_subset_Icc hp.le hq.le)
      fun v hv Y hY hY' ↦ h.rise z.1 Y hY j (hY'.symm ▸ hv)

/-- The path keeps two critical points. -/
theorem hasTwoCriticalPoints_normal : HasTwoCriticalPoints (h.normalProfile h2)
    ⟨h.lowerCrossing h2, h.continuous_lowerCrossing h2⟩
    ⟨h.upperCrossing h2, h.continuous_upperCrossing h2⟩ := fun z ↦ by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.normalProfile_mem h2 z
  obtain ⟨-, hc, -, -, -⟩ := h.critical_spec h2 z.1
  obtain ⟨X, h₁, h₂⟩ := exists_between hc
  exact ⟨X, ⟨((h.crossing_lt h2 z).1.trans h₁).le, (h₂.trans (h.crossing_lt h2 z).2).le⟩,
    deriv_neg_of_mem_Ioo hf h3 hc e₁ e₂ ⟨h₁, h₂⟩⟩

/-- The path and its crossings are natural in the parameters. -/
theorem normalProfile_comap {P' : Type} [TopologicalSpace P'] {D' : MovingGrid P' k}
    {μ' : ℝ × P' → ℝ} {p' q' : C(P', ℝ)} (h' : IsStraightFold D' μ' p' q')
    (h2' : HasTwoCriticalPoints μ' p' q') (φ : C(P', P))
    (hμ : ∀ x s, μ' (x, s) = μ (x, φ s)) (hp : ∀ s, p' s = p (φ s)) (hq : ∀ s, q' s = q (φ s))
    (r : P' × I) : (∀ X, h'.normalProfile h2' (X, r) = h.normalProfile h2 (X, φ r.1, r.2)) ∧
      h'.lowerCrossing h2' r = h.lowerCrossing h2 (φ r.1, r.2) ∧
      h'.upperCrossing h2' r = h.upperCrossing h2 (φ r.1, r.2) := by
  obtain ⟨-, hc, -, e₁, e₂⟩ := h'.critical_spec h2' r.1
  simp only [hμ] at e₁ e₂
  obtain ⟨ha, hb⟩ := h.eq_critical h2 hc e₁ e₂
  have hprof : ∀ X, h'.normalProfile h2' (X, r) = h.normalProfile h2 (X, φ r.1, r.2) := fun X ↦ by
    simp only [normalProfile, ha, hb, hμ]
  refine ⟨hprof, (h.eq_lowerCrossing h2 ?_), (h.eq_upperCrossing h2 ?_)⟩
  · rw [← hprof, (h'.normalProfile_crossing h2' r).1, hμ, hp]
  · rw [← hprof, (h'.normalProfile_crossing h2' r).2, hμ, hq]

end IsStraightFold

end CobordismLow.Sites
