/-
The curves of the oriented smoothing of a crossing of a plane diagram, from a smoothing frame.
-/
import Canon.Lemmas.Diagram.SmoothingFrame

/-!
# The curves of a smoothing frame

A smoothing frame `F : D.SmoothingFrame Q` of a plane diagram `D` gives a new family of closed
curves: the components of `D` away from the crossing, and the curves of the frame.  This file
relates the points of the new curves to the points of `D`.

## Main definitions and results

* `Diagram.PlaneDiagram.SmoothingFrame.win`: the corner curve of a junction.
* `Diagram.PlaneDiagram.SmoothingFrame.OffZone`: the parameter points of `D` outside the corners.
* `Diagram.PlaneDiagram.SmoothingFrame.newCurve`: the new family of curves.
* `Diagram.PlaneDiagram.SmoothingFrame.Org`: a parameter point of `D` is the origin of a parameter
  point of the new family.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

namespace SmoothingFrame

variable {n : ℕ} {D : PlaneDiagram n} {Q : Type}

/-- Shifting both parameters by the same amount keeps the same point of the circles. -/
theorem sameParam_add_right {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) (δ : ℝ) :
    SameParam i j (s + δ) (t + δ) :=
  ⟨h.1, h.2.imp fun k hk => by linarith⟩

/-- The corner curve of the junction `a`: it follows the branch through `cut a` and then the
branch through `cut (!a)`. -/
noncomputable def win (F : D.SmoothingFrame Q) (a : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  PlaneCurve.corner F.ε (D.branch (F.cut a)) (D.branch (F.cut (!a))) t

/-- All branches through the cuts start at the crossing. -/
theorem branch_zero_eq (F : D.SmoothingFrame Q) (a a' : Bool) :
    D.branch (F.cut a) 0 = D.branch (F.cut a') 0 := by
  rw [branch_zero, branch_zero]
  cases a <;> cases a' <;> first | rfl | exact F.cut_eq | exact F.cut_eq.symm

/-- Before the corner, the corner curve is the incoming branch. -/
theorem win_of_le (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : t ≤ -F.ε) :
    F.win a t = D (F.cut a).1 ((F.cut a).2 + t) :=
  PlaneCurve.corner_of_le F.eps_pos (F.branch_zero_eq a (!a)) ht

/-- After the corner, the corner curve is the outgoing branch. -/
theorem win_of_ge (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : F.ε ≤ t) :
    F.win a t = D (F.cut (!a)).1 ((F.cut (!a)).2 + t) :=
  PlaneCurve.corner_of_ge F.eps_pos ht

/-- The corner curves are smooth. -/
theorem contDiff_win (F : D.SmoothingFrame Q) (a : Bool) : ContDiff ℝ ∞ (F.win a) :=
  PlaneCurve.contDiff_corner F.ε (D.contDiff_branch _) (D.contDiff_branch _)

/-- Before the corner, the velocity of the corner curve is that of the incoming branch. -/
theorem deriv_win_of_le (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : t ≤ -F.ε) :
    deriv (F.win a) t = deriv (D (F.cut a).1) ((F.cut a).2 + t) := by
  rw [← deriv_branch]
  exact PlaneCurve.deriv_corner_of_le F.eps_pos (D.contDiff_branch _) (D.contDiff_branch _) ht

/-- After the corner, the velocity of the corner curve is that of the outgoing branch. -/
theorem deriv_win_of_ge (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : F.ε ≤ t) :
    deriv (F.win a) t = deriv (D (F.cut (!a)).1) ((F.cut (!a)).2 + t) := by
  rw [← deriv_branch]
  exact PlaneCurve.deriv_corner_of_ge F.eps_pos (D.contDiff_branch _) (D.contDiff_branch _) ht

/-- The two chart coordinates of a point of a corner are at most `3 ε` in absolute value. -/
theorem abs_corner_coord_le (F : D.SmoothingFrame Q) {t : ℝ} (ht : |t| < F.ε) :
    |t - Real.softPos F.ε t| ≤ 3 * F.ε ∧ |Real.softPos F.ε t| ≤ 3 * F.ε := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hε := F.eps_pos
  constructor
  · rw [Real.sub_softPos_eq_neg hε, abs_neg,
      abs_of_nonneg (Real.softPos_nonneg hε _)]
    exact Real.softPos_le hε (by linarith)
  · rw [abs_of_nonneg (Real.softPos_nonneg hε _)]
    exact Real.softPos_le hε h2.le

/-- The interior of a corner does not meet the diagram `D`. -/
theorem win_ne (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : |t| < F.ε) (k : Fin n) (σ : ℝ) :
    F.win a t ≠ D k σ := by
  intro h
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  obtain ⟨hx, hy⟩ := F.abs_corner_coord_le ht
  have hpos := Real.softPos_pos F.eps_pos h1
  have hlt := Real.lt_softPos F.eps_pos h2
  cases a
  · have h' : D k σ = D.branch (F.cut false) (t - Real.softPos F.ε t) +
        D.branch (F.cut true) (Real.softPos F.ε t) - D (F.cut false).1 (F.cut false).2 := by
      rw [← h, ← branch_zero]
      rfl
    rcases F.sep k σ _ _ hx hy h' with ⟨h0, -⟩ | ⟨h0, -⟩ <;> linarith
  · have h' : D k σ = D.branch (F.cut false) (Real.softPos F.ε t) +
        D.branch (F.cut true) (t - Real.softPos F.ε t) - D (F.cut false).1 (F.cut false).2 := by
      rw [← h, F.cut_eq, ← branch_zero, add_comm]
      rfl
    rcases F.sep k σ _ _ hy hx h' with ⟨h0, -⟩ | ⟨h0, -⟩ <;> linarith

/-- A corner curve does not meet itself near the corner. -/
theorem win_injective (F : D.SmoothingFrame Q) (a : Bool) {t t' : ℝ} (ht : |t| ≤ F.ε)
    (ht' : |t'| ≤ F.ε) (h : F.win a t = F.win a t') : t = t' := by
  have h3 := F.three_eps_le
  have hε := F.eps_pos
  cases a
  · exact F.isChart.corner_injective hε h3 (by linarith) (by linarith) h
  · exact F.isChart.symm.corner_injective hε h3 (by linarith) (by linarith) h

/-- The corner curves of the two junctions do not meet near the corners. -/
theorem win_ne_win (F : D.SmoothingFrame Q) (a : Bool) {t t' : ℝ} (ht : |t| ≤ F.ε)
    (ht' : |t'| ≤ F.ε) : F.win a t ≠ F.win (!a) t' := by
  have h3 := F.three_eps_le
  have hε := F.eps_pos
  cases a
  · exact F.isChart.corner_ne_corner hε h3 (F.branch_zero_eq false true) (by linarith)
      (by linarith)
  · exact F.isChart.symm.corner_ne_corner hε h3 (F.branch_zero_eq true false) (by linarith)
      (by linarith)

/-- The corner curves are immersed near the corners. -/
theorem deriv_win_ne_zero (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : |t| ≤ F.ε) :
    deriv (F.win a) t ≠ 0 := by
  have h3 := F.three_eps_le
  have hε := F.eps_pos
  obtain ⟨hx, hy⟩ := PlaneCurve.abs_softPos_le hε h3 (t := t) (by linarith)
  cases a
  · exact PlaneCurve.deriv_corner_ne_zero F.ε (D.contDiff_branch _) (D.contDiff_branch _)
      (F.indep _ _ hx hy)
  · refine PlaneCurve.deriv_corner_ne_zero F.ε (D.contDiff_branch _) (D.contDiff_branch _) ?_
    have := F.indep _ _ hy hx
    rw [LinearIndependent.pair_iff] at this ⊢
    intro s r hsr
    have := this r s (by rw [add_comm]; exact hsr)
    exact ⟨this.2, this.1⟩

/-- A point of the diagram over a point of a branch near the crossing is that point of the
branch, or the crossing itself on the other branch. -/
theorem sameParam_of_eq_branch (F : D.SmoothingFrame Q) (a : Bool) {k : Fin n} {σ t : ℝ}
    (ht : |t| ≤ 3 * F.ε) (h : D k σ = D (F.cut a).1 ((F.cut a).2 + t)) :
    SameParam k (F.cut a).1 σ ((F.cut a).2 + t) ∨
      (t = 0 ∧ SameParam k (F.cut (!a)).1 σ (F.cut (!a)).2) := by
  have h0 : |(0 : ℝ)| ≤ 3 * F.ε := by
    rw [abs_zero]
    linarith [F.eps_pos]
  cases a
  · have h' : D k σ = D.branch (F.cut false) t + D.branch (F.cut true) 0 -
        D (F.cut false).1 (F.cut false).2 := by
      rw [branch_zero, ← F.cut_eq, add_sub_cancel_right]
      exact h
    rcases F.sep k σ t 0 ht h0 h' with ⟨-, h1⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · rw [add_zero] at h2
      exact Or.inr ⟨h1, h2⟩
  · have h' : D k σ = D.branch (F.cut false) 0 + D.branch (F.cut true) t -
        D (F.cut false).1 (F.cut false).2 := by
      rw [branch_zero, add_sub_cancel_left]
      exact h
    rcases F.sep k σ 0 t h0 ht h' with ⟨h1, h2⟩ | ⟨-, h1⟩
    · rw [add_zero] at h2
      exact Or.inr ⟨h1, h2⟩
    · exact Or.inl h1

/-- A parameter point over a crossing of `D` that lies near a cut is the cut. -/
theorem eq_zero_of_double (F : D.SmoothingFrame Q) {k k' : Fin n} {σ σ' : ℝ}
    (h : D k σ = D k' σ') (hne : ¬ SameParam k k' σ σ') (a : Bool) {t : ℝ}
    (ht : |t| ≤ 3 * F.ε) (hk : SameParam k (F.cut a).1 σ ((F.cut a).2 + t)) : t = 0 := by
  have h1 : D k' σ' = D (F.cut a).1 ((F.cut a).2 + t) := by
    rw [← h]
    exact D.apply_eq_of_sameParam hk
  rcases F.sameParam_of_eq_branch a ht h1 with h2 | ⟨h2, -⟩
  · exact absurd (hk.trans h2.symm) hne
  · exact h2

/-- The two cuts are different points of the circles. -/
theorem sameParam_cut_iff (F : D.SmoothingFrame Q) (a a' : Bool) :
    SameParam (F.cut a).1 (F.cut a').1 (F.cut a).2 (F.cut a').2 ↔ a = a' := by
  constructor
  · intro h
    cases a <;> cases a'
    · rfl
    · exact absurd h F.cut_ne
    · exact absurd h.symm F.cut_ne
    · rfl
  · rintro rfl
    exact SameParam.refl _ _

/-- A parameter point of `D` lies outside the corners: it is not within `ε` of a cut. -/
def OffZone (F : D.SmoothingFrame Q) (x : Fin n × ℝ) : Prop :=
  ∀ (a : Bool) (t : ℝ), |t| < F.ε → ¬ SameParam x.1 (F.cut a).1 x.2 ((F.cut a).2 + t)

/-- A parameter point over a crossing of `D` other than the cuts lies outside the corners. -/
theorem offZone_of_double (F : D.SmoothingFrame Q) {k k' : Fin n} {σ σ' : ℝ}
    (h : D k σ = D k' σ') (hne : ¬ SameParam k k' σ σ')
    (hc : ∀ a, ¬ SameParam k (F.cut a).1 σ (F.cut a).2) : F.OffZone (k, σ) := by
  intro a t ht hk
  have h0 := F.eq_zero_of_double h hne a (t := t) (by linarith [abs_nonneg t, F.eps_pos]) hk
  rw [h0, add_zero] at hk
  exact hc a hk

/-- A parameter point outside the corners on a component through the crossing lies on one of
the two arcs, at distance at least `ε` from both of its ends. -/
theorem exists_arc_of_offZone (F : D.SmoothingFrame Q) {x : Fin n × ℝ} (hx : F.OffZone x)
    (hk : x.1 = (F.cut false).1 ∨ x.1 = (F.cut true).1) :
    ∃ a t, F.ε ≤ t ∧ t ≤ F.len a - F.ε ∧
      SameParam x.1 (F.cut (!a)).1 x.2 ((F.cut (!a)).2 + t) := by
  have hε := F.eps_pos
  rcases F.arc_cover x.1 x.2 hk with ⟨a, ha⟩ | ⟨a, t, ht0, ht1, ha⟩
  · exact absurd (by rwa [add_zero]) (hx a 0 (by rwa [abs_zero]))
  · refine ⟨a, t, ?_, ?_, ha⟩
    · by_contra hlt
      exact hx (!a) t (by rw [abs_lt]; constructor <;> linarith) ha
    · by_contra hlt
      have h1 := sameParam_add_right (F.arc_end a) (t - F.len a)
      have h2 : SameParam x.1 (F.cut (F.nx a)).1 x.2 ((F.cut (F.nx a)).2 + (t - F.len a)) := by
        refine ha.trans ?_
        have e : (F.cut (!a)).2 + t = (F.cut (!a)).2 + F.len a + (t - F.len a) := by ring
        rw [e]
        exact h1
      exact hx (F.nx a) (t - F.len a) (by rw [abs_lt]; constructor <;> linarith) h2

/-! ### The new family of curves -/

/-- The index type of the new family of curves: the components of `D` that do not pass through
the crossing, and the new curves of the frame. -/
abbrev Index (F : D.SmoothingFrame Q) : Type :=
  {k : Fin n // k ≠ (F.cut false).1 ∧ k ≠ (F.cut true).1} ⊕ Q

/-- The new family of curves: the components of `D` away from the crossing are kept, and the
components through the crossing are replaced by the curves of the frame. -/
def newCurve (F : D.SmoothingFrame Q) : F.Index → ℝ → EuclideanSpace ℝ (Fin 2)
  | Sum.inl k => D k.1
  | Sum.inr q => F.curve q

/-- The new curves are smooth. -/
theorem contDiff_newCurve (F : D.SmoothingFrame Q) (j : F.Index) : ContDiff ℝ ∞ (F.newCurve j) := by
  cases j with
  | inl k => exact D.contDiff k.1
  | inr q => exact F.contDiff_curve q

/-- The new curves are closed, of period `2 π`. -/
theorem periodic_newCurve (F : D.SmoothingFrame Q) (j : F.Index) :
    Function.Periodic (F.newCurve j) (2 * Real.pi) := by
  cases j with
  | inl k => exact D.periodic k.1
  | inr q => exact F.periodic_curve q

/-- The parameter on the new curve of the point at the parameter `t` of the window of the
junction `a`. -/
def dev (F : D.SmoothingFrame Q) (a : Bool) (t : ℝ) : ℝ := F.base a + F.speed a * t

/-- In the window of a junction the new curve is the corner curve. -/
theorem curve_dev (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (h1 : -(F.len (F.nx a) - F.ε) ≤ t)
    (h2 : t ≤ F.len a - F.ε) (m : ℤ) :
    F.curve (F.comp a) (F.dev a t + m * (2 * Real.pi)) = F.win a t := by
  rw [(F.periodic_curve _).int_mul m]
  exact F.curve_eq a t h1 h2

/-- In the interior of the window of a junction the velocity of the new curve is the velocity of
the corner curve divided by the speed. -/
theorem hasDerivAt_curve_dev (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ}
    (h1 : -(F.len (F.nx a) - F.ε) < t) (h2 : t < F.len a - F.ε) (m : ℤ) :
    HasDerivAt (F.curve (F.comp a)) ((F.speed a)⁻¹ • deriv (F.win a) t)
      (F.dev a t + m * (2 * Real.pi)) := by
  have hs := F.speed_pos a
  set θ₀ := F.dev a t + m * (2 * Real.pi) with hθ₀
  set h : ℝ → ℝ := fun θ => (θ - m * (2 * Real.pi) - F.base a) / F.speed a with hh
  have hθt : h θ₀ = t := by
    simp only [hh, hθ₀, dev]
    field_simp
    ring
  have hd : HasDerivAt h (F.speed a)⁻¹ θ₀ := by
    have := (((hasDerivAt_id θ₀).sub_const (m * (2 * Real.pi))).sub_const (F.base a)).div_const
      (F.speed a)
    simpa [one_div] using this
  have hw : HasDerivAt (F.win a) (deriv (F.win a) t) (h θ₀) := by
    rw [hθt]
    exact ((F.contDiff_win a).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp := hw.scomp θ₀ hd
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt h θ₀ := hd.continuousAt
  have hmem : Set.Ioo (-(F.len (F.nx a) - F.ε)) (F.len a - F.ε) ∈ nhds (h θ₀) := by
    rw [hθt]
    exact Ioo_mem_nhds h1 h2
  filter_upwards [hcont hmem] with θ hθ
  have e : θ = F.dev a (h θ) + m * (2 * Real.pi) := by
    simp only [hh, dev]
    field_simp
    ring
  show F.curve (F.comp a) θ = F.win a (h θ)
  conv_lhs => rw [e]
  exact F.curve_dev a hθ.1.le hθ.2.le m

/-- The windows of consecutive junctions match: the parameter `t` after the junction `a` is the
parameter `t - len a` before the junction `nx a`. -/
theorem exists_dev_nx (F : D.SmoothingFrame Q) (a : Bool) :
    ∃ m : ℤ, ∀ t, F.dev (F.nx a) (t - F.len a) = F.dev a t + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := F.base_nx a
  refine ⟨m, fun t => ?_⟩
  rw [dev, dev, hm, F.speed_nx]
  ring

/-- The point at the parameter `t` after the cut `cut (!a)` is the point at the parameter
`t - len a` before the cut `cut (nx a)`. -/
theorem sameParam_arc (F : D.SmoothingFrame Q) (a : Bool) (t : ℝ) :
    SameParam (F.cut (!a)).1 (F.cut (F.nx a)).1 ((F.cut (!a)).2 + t)
      ((F.cut (F.nx a)).2 + (t - F.len a)) := by
  have h1 := sameParam_add_right (F.arc_end a) (t - F.len a)
  have e : (F.cut (!a)).2 + t = (F.cut (!a)).2 + F.len a + (t - F.len a) := by ring
  rw [e]
  exact h1

/-- The parameter point `x` of `D` is the origin of the point of parameter `θ` of the new curve
`j`: on a component away from the crossing it is the same point, and on a curve of the frame the
new point lies in the window of a junction `a`, after the corner, at the parameter `t` for which
`x` is the point at the parameter `t` after the cut `cut (!a)`. -/
def Org (F : D.SmoothingFrame Q) (x : Fin n × ℝ) : F.Index → ℝ → Prop
  | Sum.inl k, θ => SameParam x.1 k.1 x.2 θ
  | Sum.inr q, θ => ∃ (a : Bool) (t : ℝ) (m : ℤ), F.comp a = q ∧ F.ε ≤ t ∧ t ≤ F.len a - F.ε ∧
      θ = F.dev a t + m * (2 * Real.pi) ∧ SameParam x.1 (F.cut (!a)).1 x.2 ((F.cut (!a)).2 + t)

/-- After the corner of the junction `a`, the point of the window is a point of the arc that
leaves the junction. -/
theorem org_of_ge (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (h1 : F.ε ≤ t)
    (h2 : t ≤ F.len a - F.ε) (m : ℤ) :
    F.Org ((F.cut (!a)).1, (F.cut (!a)).2 + t) (Sum.inr (F.comp a))
      (F.dev a t + m * (2 * Real.pi)) :=
  ⟨a, t, m, rfl, h1, h2, rfl, SameParam.refl _ _⟩

/-- Before the corner of the junction `a`, the point of the window is a point of the arc that
arrives at the junction. -/
theorem org_of_le (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ}
    (h1 : -(F.len (F.nx a) - F.ε) ≤ t) (h2 : t ≤ -F.ε) (m : ℤ) :
    F.Org ((F.cut a).1, (F.cut a).2 + t) (Sum.inr (F.comp a))
      (F.dev a t + m * (2 * Real.pi)) := by
  obtain ⟨m₀, hm₀⟩ := F.exists_dev_nx (F.nx a)
  have hd := hm₀ (t + F.len (F.nx a))
  rw [F.nx_nx, add_sub_cancel_right] at hd
  have hs := F.sameParam_arc (F.nx a) (t + F.len (F.nx a))
  rw [F.nx_nx, add_sub_cancel_right] at hs
  refine ⟨F.nx a, t + F.len (F.nx a), m + m₀, F.comp_nx a, by linarith, by linarith, ?_, hs.symm⟩
  rw [hd]
  push_cast
  ring

/-- A new point has the same image as its origin. -/
theorem Org.apply_eq {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) : F.newCurve j θ = D x.1 x.2 := by
  cases j with
  | inl k => exact (D.apply_eq_of_sameParam h).symm
  | inr q =>
    obtain ⟨a, t, m, rfl, h1, h2, rfl, hx⟩ := h
    have hε := F.eps_pos
    have h3 := F.two_eps_lt_len (F.nx a)
    show F.curve (F.comp a) _ = _
    rw [F.curve_dev a (by linarith) h2 m, F.win_of_ge a h1]
    exact (D.apply_eq_of_sameParam hx).symm

/-- The velocity of a new curve at a point is a positive multiple of the velocity of `D` at its
origin. -/
theorem Org.exists_deriv_eq {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) : ∃ c : ℝ, 0 < c ∧ deriv (F.newCurve j) θ = c • deriv (D x.1) x.2 := by
  cases j with
  | inl k => exact ⟨1, one_pos, by rw [one_smul]; exact (D.deriv_eq_of_sameParam h).symm⟩
  | inr q =>
    obtain ⟨a, t, m, rfl, h1, h2, rfl, hx⟩ := h
    have hε := F.eps_pos
    rcases lt_or_eq_of_le h2 with h2' | h2'
    · have h3 := F.two_eps_lt_len (F.nx a)
      refine ⟨(F.speed a)⁻¹, inv_pos.2 (F.speed_pos a), ?_⟩
      show deriv (F.curve (F.comp a)) _ = _
      rw [(F.hasDerivAt_curve_dev a (by linarith) h2' m).deriv, F.deriv_win_of_ge a h1,
        D.deriv_eq_of_sameParam hx]
    · obtain ⟨m₀, hm₀⟩ := F.exists_dev_nx a
      have h3 := F.two_eps_lt_len a
      have h4 := F.two_eps_lt_len (F.nx a)
      have hd := hm₀ t
      have ht : t - F.len a = -F.ε := by linarith
      rw [ht] at hd
      have hθ : F.dev a t + m * (2 * Real.pi) =
          F.dev (F.nx a) (-F.ε) + ((m - m₀ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hd]
        push_cast
        ring
      have hs := F.sameParam_arc a t
      rw [ht] at hs
      refine ⟨(F.speed (F.nx a))⁻¹, inv_pos.2 (F.speed_pos _), ?_⟩
      show deriv (F.curve (F.comp a)) _ = _
      rw [hθ, ← F.comp_nx a, (F.hasDerivAt_curve_dev (F.nx a) (by rw [F.nx_nx]; linarith)
        (by linarith) (m - m₀)).deriv, F.deriv_win_of_le (F.nx a) le_rfl,
        D.deriv_eq_of_sameParam (hx.trans hs)]

/-- A new point has only one origin. -/
theorem Org.sameParam {F : D.SmoothingFrame Q} {x x' : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) (h' : F.Org x' j θ) : SameParam x.1 x'.1 x.2 x'.2 := by
  by_contra hne
  have he : D x.1 x.2 = D x'.1 x'.2 := by rw [← h.apply_eq, ← h'.apply_eq]
  have hli := D.transversal he hne
  obtain ⟨c, hc, hd⟩ := h.exists_deriv_eq
  obtain ⟨c', hc', hd'⟩ := h'.exists_deriv_eq
  have h0 : c • deriv (D x.1) x.2 + (-c') • deriv (D x'.1) x'.2 = 0 := by
    rw [← hd, neg_smul, ← hd', add_neg_cancel]
  have := (LinearIndependent.pair_iff.1 hli c (-c') h0).1
  linarith

/-- A parameter point of `D` is the origin of at most one point of the new curves. -/
theorem Org.unique {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j j' : F.Index} {θ θ' : ℝ}
    (h : F.Org x j θ) (h' : F.Org x j' θ') : j = j' ∧ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have hε := F.eps_pos
  have key : ∀ (k : {k : Fin n // k ≠ (F.cut false).1 ∧ k ≠ (F.cut true).1}) (a : Bool),
      x.1 = k.1 → x.1 = (F.cut (!a)).1 → False := by
    intro k a h1 h2
    cases a
    · exact k.2.2 (h1.symm.trans h2)
    · exact k.2.1 (h1.symm.trans h2)
  cases j with
  | inl k =>
    cases j' with
    | inl k' =>
      have h1 : SameParam k.1 k'.1 θ θ' := h.symm.trans h'
      exact ⟨congrArg Sum.inl (Subtype.ext h1.1), h1.2⟩
    | inr q' =>
      obtain ⟨a, t, m, -, -, -, -, hx⟩ := h'
      exact (key k a h.1 hx.1).elim
  | inr q =>
    obtain ⟨a, t, m, rfl, h1, h2, rfl, hx⟩ := h
    cases j' with
    | inl k' => exact (key k' a h'.1 hx.1).elim
    | inr q' =>
      obtain ⟨a', t', m', rfl, h1', h2', rfl, hx'⟩ := h'
      obtain ⟨rfl, rfl⟩ := F.arc_inj a a' t t' (by linarith) (by linarith) (by linarith)
        (by linarith) (hx.symm.trans hx')
      exact ⟨rfl, m - m', by push_cast; ring⟩

/-- Every parameter point of `D` outside the corners is the origin of a point of the new
curves. -/
theorem exists_org (F : D.SmoothingFrame Q) {x : Fin n × ℝ} (hx : F.OffZone x) :
    ∃ j θ, F.Org x j θ := by
  by_cases hk : x.1 = (F.cut false).1 ∨ x.1 = (F.cut true).1
  · obtain ⟨a, t, h1, h2, h3⟩ := F.exists_arc_of_offZone hx hk
    exact ⟨Sum.inr (F.comp a), F.dev a t + (0 : ℤ) * (2 * Real.pi), a, t, 0, rfl, h1, h2, rfl, h3⟩
  · push Not at hk
    exact ⟨Sum.inl ⟨x.1, hk⟩, x.2, SameParam.refl _ _⟩

/-- Every point of the new curves has an origin or lies in the interior of a corner. -/
theorem exists_org_or_corner (F : D.SmoothingFrame Q) (j : F.Index) (θ : ℝ) :
    (∃ x, F.Org x j θ) ∨ ∃ (a : Bool) (t : ℝ) (m : ℤ), j = Sum.inr (F.comp a) ∧ |t| < F.ε ∧
      θ = F.dev a t + m * (2 * Real.pi) := by
  have hε := F.eps_pos
  cases j with
  | inl k => exact Or.inl ⟨(k.1, θ), SameParam.refl _ _⟩
  | inr q =>
    obtain ⟨a, rfl, m, t, h1, h2, rfl⟩ := F.cover q θ
    rcases lt_or_ge t F.ε with h3 | h3
    · rcases eq_or_lt_of_le h1 with h4 | h4
      · have h5 := F.two_eps_lt_len (F.nx a)
        refine Or.inl ⟨_, F.org_of_le a (t := t) (by linarith) (by linarith) m⟩
      · exact Or.inr ⟨a, t, m, rfl, abs_lt.2 ⟨h4, h3⟩, rfl⟩
    · exact Or.inl ⟨_, F.org_of_ge a h3 h2.le m⟩

/-- The origin of a new point may be replaced by the same point of the circles. -/
theorem Org.congr_left {F : D.SmoothingFrame Q} {x x' : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) (hx : SameParam x.1 x'.1 x.2 x'.2) : F.Org x' j θ := by
  cases j with
  | inl k => exact hx.symm.trans h
  | inr q =>
    obtain ⟨a, t, m, hq, h1, h2, hθ, hs⟩ := h
    exact ⟨a, t, m, hq, h1, h2, hθ, hx.symm.trans hs⟩

/-- The parameter of a new point may be changed by a multiple of the period. -/
theorem Org.congr_right {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ θ' : ℝ}
    (h : F.Org x j θ) (k : ℤ) (hθ : θ' = θ + k * (2 * Real.pi)) : F.Org x j θ' := by
  cases j with
  | inl i =>
    obtain ⟨h1, l, hl⟩ := h
    exact ⟨h1, l - k, by rw [hθ]; push_cast; linarith⟩
  | inr q =>
    obtain ⟨a, t, m, hq, h1, h2, rfl, hs⟩ := h
    exact ⟨a, t, m + k, hq, h1, h2, by rw [hθ]; push_cast; ring, hs⟩

/-- The origin of a new point lies outside the corners. -/
theorem Org.offZone {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) : F.OffZone x := by
  have hε := F.eps_pos
  intro a' s hs hx'
  cases j with
  | inl k =>
    have h1 : k.1 = (F.cut a').1 := h.1.symm.trans hx'.1
    cases a'
    · exact k.2.1 h1
    · exact k.2.2 h1
  | inr q =>
    obtain ⟨a, t, m, -, h1, h2, -, hx⟩ := h
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    have h3 := F.two_eps_lt_len a
    have hc : SameParam (F.cut (!a)).1 (F.cut a').1 ((F.cut (!a)).2 + t) ((F.cut a').2 + s) :=
      hx.symm.trans hx'
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · -- before the cut `a'`: on the arc that arrives there
      have h4 := F.sameParam_arc (F.nx a') (s + F.len (F.nx a'))
      rw [F.nx_nx, add_sub_cancel_right] at h4
      have h5 := F.two_eps_lt_len (F.nx a')
      obtain ⟨rfl, h6⟩ := F.arc_inj a (F.nx a') t (s + F.len (F.nx a')) (by linarith)
        (by linarith) (by linarith) (by linarith) (hc.trans h4.symm)
      linarith
    · rw [add_zero] at hc
      exact F.arc_ne_cut a a' t (by linarith) (by linarith) hc
    · -- after the cut `a'`: on the arc that leaves it
      have h5 := F.two_eps_lt_len (!a')
      have hc' : SameParam (F.cut (!a)).1 (F.cut (!(!a'))).1 ((F.cut (!a)).2 + t)
          ((F.cut (!(!a'))).2 + s) := by
        rw [Bool.not_not]
        exact hc
      obtain ⟨rfl, h6⟩ := F.arc_inj a (!a') t s (by linarith) (by linarith) hpos (by linarith) hc'
      linarith

/-- In the interior of a corner the new curve is the corner curve. -/
theorem newCurve_corner (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : |t| < F.ε) (m : ℤ) :
    F.newCurve (Sum.inr (F.comp a)) (F.dev a t + m * (2 * Real.pi)) = F.win a t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h3 := F.two_eps_lt_len a
  have h4 := F.two_eps_lt_len (F.nx a)
  exact F.curve_dev a (by linarith) (by linarith) m

/-- The new curves are immersed. -/
theorem deriv_newCurve_ne_zero (F : D.SmoothingFrame Q) (j : F.Index) (θ : ℝ) :
    deriv (F.newCurve j) θ ≠ 0 := by
  rcases F.exists_org_or_corner j θ with ⟨x, hx⟩ | ⟨a, t, m, rfl, ht, rfl⟩
  · obtain ⟨c, hc, hd⟩ := hx.exists_deriv_eq
    rw [hd]
    exact smul_ne_zero hc.ne' (D.deriv_ne_zero _ _)
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have h3 := F.two_eps_lt_len a
    have h4 := F.two_eps_lt_len (F.nx a)
    show deriv (F.curve (F.comp a)) _ ≠ 0
    rw [(F.hasDerivAt_curve_dev a (by linarith) (by linarith) m).deriv]
    exact smul_ne_zero (inv_pos.2 (F.speed_pos a)).ne' (F.deriv_win_ne_zero a ht.le)

/-- Two different points of the new curves with the same image have different origins: the
double points of the new family are double points of `D`. -/
theorem exists_org_of_eq (F : D.SmoothingFrame Q) {j j' : F.Index} {θ θ' : ℝ}
    (h : F.newCurve j θ = F.newCurve j' θ')
    (hne : ¬ (j = j' ∧ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi))) :
    ∃ x x', F.Org x j θ ∧ F.Org x' j' θ' ∧ ¬ SameParam x.1 x'.1 x.2 x'.2 := by
  rcases F.exists_org_or_corner j θ with ⟨x, hx⟩ | ⟨a, t, m, rfl, ht, rfl⟩
  · rcases F.exists_org_or_corner j' θ' with ⟨x', hx'⟩ | ⟨a', t', m', rfl, ht', rfl⟩
    · exact ⟨x, x', hx, hx', fun hs => hne (hx.unique (hx'.congr_left hs.symm))⟩
    · rw [hx.apply_eq, F.newCurve_corner a' ht' m'] at h
      exact (F.win_ne a' ht' _ _ h.symm).elim
  · rcases F.exists_org_or_corner j' θ' with ⟨x', hx'⟩ | ⟨a', t', m', rfl, ht', rfl⟩
    · rw [hx'.apply_eq, F.newCurve_corner a ht m] at h
      exact (F.win_ne a ht _ _ h).elim
    · rw [F.newCurve_corner a ht m, F.newCurve_corner a' ht' m'] at h
      by_cases ha : a' = a
      · subst ha
        have := F.win_injective a' ht.le ht'.le h
        subst this
        exact (hne ⟨rfl, m - m', by push_cast; ring⟩).elim
      · have ha' : a' = !a := by
          cases a <;> cases a' <;> simp_all
        subst ha'
        exact (F.win_ne_win a ht.le ht'.le h).elim

/-- The double points of the new family are transversal. -/
theorem transversal_newCurve (F : D.SmoothingFrame Q) {j j' : F.Index} {θ θ' : ℝ}
    (h : F.newCurve j θ = F.newCurve j' θ')
    (hne : ¬ (j = j' ∧ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi))) :
    LinearIndependent ℝ ![deriv (F.newCurve j) θ, deriv (F.newCurve j') θ'] := by
  obtain ⟨x, x', hx, hx', hs⟩ := F.exists_org_of_eq h hne
  have he : D x.1 x.2 = D x'.1 x'.2 := by rw [← hx.apply_eq, ← hx'.apply_eq, h]
  have hli := D.transversal he hs
  obtain ⟨c, hc, hd⟩ := hx.exists_deriv_eq
  obtain ⟨c', hc', hd'⟩ := hx'.exists_deriv_eq
  rw [hd, hd']
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro s r hsr
  have := hli (s * c) (r * c') (by rw [mul_smul, mul_smul]; exact hsr)
  exact ⟨(mul_eq_zero.1 this.1).resolve_right hc.ne', (mul_eq_zero.1 this.2).resolve_right hc'.ne'⟩

/-- The new family has no triple points. -/
theorem no_triple_newCurve (F : D.SmoothingFrame Q) {j₁ j₂ j₃ : F.Index} {θ₁ θ₂ θ₃ : ℝ}
    (h : F.newCurve j₁ θ₁ = F.newCurve j₂ θ₂) (h' : F.newCurve j₂ θ₂ = F.newCurve j₃ θ₃) :
    (j₁ = j₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi)) ∨
      (j₂ = j₃ ∧ ∃ k : ℤ, θ₂ - θ₃ = k * (2 * Real.pi)) ∨
      (j₁ = j₃ ∧ ∃ k : ℤ, θ₁ - θ₃ = k * (2 * Real.pi)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h12, h23, h13⟩ := hcon
  obtain ⟨x₁, x₂, hx₁, hx₂, hs12⟩ := F.exists_org_of_eq h (fun hh => h12 hh.1 hh.2.choose
    hh.2.choose_spec)
  obtain ⟨y₂, y₃, hy₂, hy₃, hs23⟩ := F.exists_org_of_eq h' (fun hh => h23 hh.1 hh.2.choose
    hh.2.choose_spec)
  obtain ⟨w₁, w₃, hw₁, hw₃, hs13⟩ := F.exists_org_of_eq (h.trans h') (fun hh => h13 hh.1
    hh.2.choose hh.2.choose_spec)
  have e1 : D x₁.1 x₁.2 = D x₂.1 x₂.2 := by rw [← hx₁.apply_eq, ← hx₂.apply_eq, h]
  have e2 : D x₂.1 x₂.2 = D y₃.1 y₃.2 := by rw [← hx₂.apply_eq, ← hy₃.apply_eq, h']
  rcases D.no_triple e1 e2 with hh | hh | hh
  · exact hs12 hh
  · exact hs23 ((hy₂.sameParam hx₂).trans hh)
  · exact hs13 (((hw₁.sameParam hx₁).trans hh).trans (hy₃.sameParam hw₃))

/-! ### The smoothed diagram -/

/-- The origin of a new point over a parameter point of `D` is unique, so the choice of
overcrossings is carried over without ambiguity. -/
theorem Org.isOver_iff {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) : (∃ y, F.Org y j θ ∧ D.IsOver y.1 y.2) ↔ D.IsOver x.1 x.2 := by
  constructor
  · rintro ⟨y, hy, ho⟩
    exact (D.over_iff_of_sameParam (hy.sameParam h)).1 ho
  · exact fun ho => ⟨x, h, ho⟩

/-- A parameter point of `D` over a crossing other than the smoothed one lies outside the
corners when its partner does. -/
theorem offZone_partner (F : D.SmoothingFrame Q) {x : Fin n × ℝ} (hx : F.OffZone x) {k : Fin n}
    {σ : ℝ} (h : D x.1 x.2 = D k σ) (hne : ¬ SameParam x.1 k x.2 σ) : F.OffZone (k, σ) := by
  have hε := F.eps_pos
  refine F.offZone_of_double h.symm (fun hs => hne hs.symm) fun a ha => ?_
  have h1 : D x.1 x.2 = D (F.cut a).1 ((F.cut a).2 + 0) := by
    rw [add_zero, h]
    exact D.apply_eq_of_sameParam ha
  have h0 : |(0 : ℝ)| ≤ 3 * F.ε := by
    rw [abs_zero]
    linarith
  rcases F.sameParam_of_eq_branch a h0 h1 with h2 | ⟨-, h2⟩
  · rw [add_zero] at h2
    exact hne (h2.trans ha.symm)
  · exact hx (!a) 0 (by rwa [abs_zero]) (by rwa [add_zero])

/-- The plane diagram obtained by smoothing the crossing of a frame: its curves are the new
family, numbered through the bijection `e`, and a branch is an overcrossing when its origin in
`D` is one. -/
noncomputable def diagram (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index) :
    PlaneDiagram m where
  toFun i := F.newCurve (e i)
  contDiff' i := F.contDiff_newCurve (e i)
  periodic' i := F.periodic_newCurve (e i)
  deriv_ne_zero' i t := F.deriv_newCurve_ne_zero (e i) t
  transversal' i j s t h hne :=
    F.transversal_newCurve h fun hh => hne ⟨e.injective hh.1, hh.2⟩
  no_triple' i j k s t u h h' := by
    rcases F.no_triple_newCurve h h' with hh | hh | hh
    · exact Or.inl ⟨e.injective hh.1, hh.2⟩
    · exact Or.inr (Or.inl ⟨e.injective hh.1, hh.2⟩)
    · exact Or.inr (Or.inr ⟨e.injective hh.1, hh.2⟩)
  IsOver i θ := ∃ x, F.Org x (e i) θ ∧ D.IsOver x.1 x.2
  isOver_periodic' i t := by
    constructor
    · rintro ⟨x, hx, ho⟩
      exact ⟨x, hx.congr_right (-1) (by push_cast; ring), ho⟩
    · rintro ⟨x, hx, ho⟩
      exact ⟨x, hx.congr_right 1 (by push_cast; ring), ho⟩
  isOver_crossing' i s := by
    rintro ⟨x, hx, ho⟩
    obtain ⟨k, σ, hk, hne⟩ := D.isOver_crossing ho
    obtain ⟨j', θ', hj'⟩ := F.exists_org (F.offZone_partner hx.offZone hk hne)
    refine ⟨e.symm j', θ', ?_, ?_⟩
    · show F.newCurve (e i) s = F.newCurve (e (e.symm j')) θ'
      rw [e.apply_symm_apply, hx.apply_eq, hj'.apply_eq]
      exact hk
    · rintro ⟨rfl, l, hl⟩
      rw [e.apply_symm_apply] at hx
      exact hne (hx.sameParam (hj'.congr_right l (by linarith)))
  isOver_xor' i j s t h hne := by
    obtain ⟨x, x', hx, hx', hs⟩ := F.exists_org_of_eq h fun hh => hne ⟨e.injective hh.1, hh.2⟩
    have he : D x.1 x.2 = D x'.1 x'.2 := by rw [← hx.apply_eq, ← hx'.apply_eq, h]
    rw [hx.isOver_iff, hx'.isOver_iff]
    exact D.isOver_xor he hs

/-- The curves of the smoothed diagram. -/
theorem diagram_apply (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index) (i : Fin m) (θ : ℝ) :
    F.diagram e i θ = F.newCurve (e i) θ := rfl

/-- The overcrossings of the smoothed diagram. -/
theorem isOver_diagram_iff (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index) {i : Fin m}
    {θ : ℝ} {x : Fin n × ℝ} (h : F.Org x (e i) θ) :
    (F.diagram e).IsOver i θ ↔ D.IsOver x.1 x.2 :=
  h.isOver_iff

/-- The origin of a new point is not over the smoothed crossing. -/
theorem Org.apply_ne {F : D.SmoothingFrame Q} {x : Fin n × ℝ} {j : F.Index} {θ : ℝ}
    (h : F.Org x j θ) : D x.1 x.2 ≠ D (F.cut false).1 (F.cut false).2 := by
  have hε := F.eps_pos
  intro he
  have h1 : D x.1 x.2 = D (F.cut false).1 ((F.cut false).2 + 0) := by rw [add_zero, he]
  have h0 : |(0 : ℝ)| ≤ 3 * F.ε := by
    rw [abs_zero]
    linarith
  rcases F.sameParam_of_eq_branch false h0 h1 with h2 | ⟨-, h2⟩
  · exact h.offZone false 0 (by rwa [abs_zero]) h2
  · exact h.offZone true 0 (by rwa [abs_zero]) (by rwa [add_zero])

/-- The crossings of the smoothed diagram are the crossings of `D` other than the smoothed
one. -/
theorem crossings_diagram (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index) :
    (F.diagram e).crossings = D.crossings \ {D (F.cut false).1 (F.cut false).2} := by
  ext p
  constructor
  · rintro ⟨i, i', s, t, rfl, h2, hne⟩
    obtain ⟨x, x', hx, hx', hs⟩ := F.exists_org_of_eq (j := e i) (j' := e i') (θ := s) (θ' := t)
      h2.symm fun hh => hne ⟨e.injective hh.1, hh.2⟩
    have he : D x.1 x.2 = D x'.1 x'.2 := by
      rw [← hx.apply_eq, ← hx'.apply_eq]
      exact h2.symm
    refine ⟨?_, ?_⟩
    · show F.newCurve (e i) s ∈ D.crossings
      rw [hx.apply_eq]
      exact D.mem_crossings he hs
    · show F.newCurve (e i) s ≠ _
      rw [hx.apply_eq]
      exact hx.apply_ne
  · rintro ⟨⟨k, k', σ, σ', rfl, h2, hne⟩, hp⟩
    have hc : ∀ (l : Fin n) (τ : ℝ), D l τ = D k σ → ∀ a,
        ¬ SameParam l (F.cut a).1 τ (F.cut a).2 := by
      intro l τ hl a ha
      refine hp ?_
      show D k σ = _
      rw [← hl, D.apply_eq_of_sameParam ha]
      cases a
      · rfl
      · exact F.cut_eq.symm
    obtain ⟨j, θ, hj⟩ := F.exists_org (F.offZone_of_double h2.symm hne (hc k σ rfl))
    obtain ⟨j', θ', hj'⟩ := F.exists_org (F.offZone_of_double h2 (fun hs => hne hs.symm)
      (hc k' σ' h2))
    refine ⟨e.symm j, e.symm j', θ, θ', ?_, ?_, ?_⟩
    · show F.newCurve (e (e.symm j)) θ = _
      rw [e.apply_symm_apply, hj.apply_eq]
    · show F.newCurve (e (e.symm j')) θ' = _
      rw [e.apply_symm_apply, hj'.apply_eq]
      exact h2
    · rintro ⟨h3, l, hl⟩
      have h4 : j = j' := e.symm.injective h3
      subst h4
      exact hne (hj.sameParam (hj'.congr_right l (by linarith)))

end SmoothingFrame

end PlaneDiagram

end Diagram
