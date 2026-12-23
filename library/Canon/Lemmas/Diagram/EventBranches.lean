/-
Regular branches of closed plane curves through one point: the arcs that nearby curves have in a
small round disc about the point.
-/
import Canon.Lemmas.Diagram.DiscArcs
import Canon.Lemmas.Diagram.EventDisc
import Canon.Lemmas.Diagram.EventFreeze

/-!
# Regular branches through a point, and nearby curves

At a tangency or a triple point of a family of closed plane curves, finitely many regular branches
pass through one point `x` of the plane.  This file collects what is then true of all systems of
curves that are close to the given one together with their velocities, for instance the curves of
the family at nearby times and the hybrid curves of `Canon/Lemmas/Diagram/EventFreeze.lean`.

* `Diagram.exists_disc_arcs`: there is a round disc about `x` which every nearby system of curves
  meets in exactly one arc per branch, with only the end points of the arcs on the boundary
  circle.
* `Diagram.exists_pos_injOn_of_close`: near a regular point of a curve, nearby curves are
  injective.
* `Diagram.exists_pos_forall_near_of_close`: if two arcs have only one common point, the common
  points of nearby arcs have parameters close to its parameters.
* `Diagram.eventually_freeze_close`: the frozen curves of a smooth family of links are close to
  the curves at the time of the event, together with their velocities, when the two times are
  close to it.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

variable {n : ℕ}

open PlaneDiagram in
/-- **The arcs of nearby curves in a small disc about a point with regular branches.**  Let `γ` be
`n` closed plane curves of class `C¹` and let the parameter points `(κ β, τ β)`, for `β` in a
finite set, be the only ones with image `x`.  Let `w > 0` be such that on the parameter box of
half-width `w` about each `τ β` the curve moves towards `x` before `τ β` and away from `x` after
it.  Then there are a radius `R > 0` and a bound `ε > 0` such that for every system `Q` of
differentiable curves which is `ε`-close to `γ` together with its velocities: a parameter point
that `Q` maps into the closed disc of radius `R` about `x` lies in one of the boxes, and inside
each box the parameters mapped into the closed disc form a closed interval `[a β, b β]` about
`τ β`, those mapped into the open disc its interior. -/
theorem exists_disc_arcs {B : Type*} [Finite B] {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ l, ContDiff ℝ 1 (γ l)) (hper : ∀ l, Function.Periodic (γ l) (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 2)} {κ : B → Fin n} {τ : B → ℝ} (hτ : ∀ β, γ (κ β) (τ β) = x)
    (hx : ∀ l t, γ l t = x → ∃ β, SameParam (κ β) l (τ β) t) {w : ℝ} (hw : 0 < w)
    (hrad : ∀ β t, |t - τ β| ≤ w → t ≠ τ β →
      0 < (t - τ β) * inner ℝ (γ (κ β) t - x) (deriv (γ (κ β)) t)) :
    ∃ R > 0, ∃ ε > 0, ∀ Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ l, Differentiable ℝ (Q l)) →
      (∀ l t, dist (Q l t) (γ l t) ≤ ε ∧ dist (deriv (Q l) t) (deriv (γ l) t) ≤ ε) →
      (∀ l u, dist (Q l u) x ≤ R → ∃ β, OnArc (κ β) (τ β - w) (τ β + w) l u) ∧
      ∃ a b : B → ℝ, ∀ β, a β ∈ Ioo (τ β - w) (τ β) ∧ b β ∈ Ioo (τ β) (τ β + w) ∧
        ∀ t ∈ Icc (τ β - w) (τ β + w), (dist (Q (κ β) t) x ≤ R ↔ t ∈ Icc (a β) (b β)) ∧
          (dist (Q (κ β) t) x < R ↔ t ∈ Ioo (a β) (b β)) := by
  have hcont : ∀ l, Continuous (γ l) := fun l => (hγ l).continuous
  have hcont' : ∀ l, Continuous (deriv (γ l)) := fun l => (hγ l).continuous_deriv_one
  -- finitely many positive numbers have a positive lower bound
  have hmin : ∀ f : B → ℝ, (∀ β, 0 < f β) → ∃ m > 0, ∀ β, m ≤ f β := by
    intro f hf
    rcases isEmpty_or_nonempty B with h | h
    · exact ⟨1, one_pos, fun β => isEmptyElim β⟩
    · obtain ⟨β₀, hβ₀⟩ := Finite.exists_min f
      exact ⟨f β₀, hf β₀, hβ₀⟩
  -- the ends of the boxes are not mapped to `x`
  have hend : ∀ β, 0 < min (dist (γ (κ β) (τ β - w)) x) (dist (γ (κ β) (τ β + w)) x) := by
    intro β
    refine lt_min ?_ ?_
    · rw [dist_pos]
      intro h0
      have h1 := hrad β (τ β - w) (by simp [abs_of_pos hw]) (by linarith)
      rw [h0, sub_self, inner_zero_left, mul_zero] at h1
      exact lt_irrefl _ h1
    · rw [dist_pos]
      intro h0
      have h1 := hrad β (τ β + w) (by simp [abs_of_pos hw]) (by linarith)
      rw [h0, sub_self, inner_zero_left, mul_zero] at h1
      exact lt_irrefl _ h1
  obtain ⟨d₀, hd₀, hd₀le⟩ := hmin _ hend
  obtain ⟨R₁, hR₁, hloc⟩ := exists_pos_forall_mem_closedBall_near hcont hper x κ τ hx hw
  set R := min R₁ d₀ / 2 with hRdef
  have hR : 0 < R := by
    have : 0 < min R₁ d₀ := lt_min hR₁ hd₀
    positivity
  have hRR₁ : 2 * R ≤ R₁ := by
    rw [hRdef]
    linarith [min_le_left R₁ d₀]
  have hRd₀ : 2 * R ≤ d₀ := by
    rw [hRdef]
    linarith [min_le_right R₁ d₀]
  -- the inner parts of the boxes are mapped well inside the disc
  have hsub : ∀ β, ∃ w' > 0, w' < w ∧ ∀ t, |t - τ β| ≤ w' → dist (γ (κ β) t) x < R / 2 := by
    intro β
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1 ((hcont (κ β)).continuousAt (x := τ β))
      (R / 2) (by positivity)
    refine ⟨min (ν / 2) (w / 2), by positivity, by linarith [min_le_right (ν / 2) (w / 2)],
      fun t ht => ?_⟩
    have h1 := hν' (x := t) (by rw [Real.dist_eq]; linarith [min_le_left (ν / 2) (w / 2)])
    rwa [hτ β] at h1
  choose w' hw' hw'w hw'in using hsub
  -- on the outer parts the radial motion of nearby curves has a sign
  have hneg : ∀ β, ∃ η > 0, ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ Icc (τ β - w) (τ β - w' β), dist (P t) (γ (κ β) t) ≤ η ∧
        dist (deriv P t) (deriv (γ (κ β)) t) ≤ η) →
      ∀ t ∈ Icc (τ β - w) (τ β - w' β), 0 < (-1 : ℝ) * inner ℝ (P t - x) (deriv P t) := by
    intro β
    refine exists_pos_forall_mul_inner_pos_of_close isCompact_Icc (hcont _).continuousOn
      (hcont' _).continuousOn fun t ht => ?_
    have h1 := hrad β t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hw' β])
      (by linarith [ht.2, hw' β])
    have h2 : inner ℝ (γ (κ β) t - x) (deriv (γ (κ β)) t) < 0 := by
      by_contra h3
      have h4 := mul_nonpos_of_nonpos_of_nonneg
        (show t - τ β ≤ 0 by linarith [ht.2, hw' β]) (not_lt.1 h3)
      linarith
    linarith
  have hpos : ∀ β, ∃ η > 0, ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ Icc (τ β + w' β) (τ β + w), dist (P t) (γ (κ β) t) ≤ η ∧
        dist (deriv P t) (deriv (γ (κ β)) t) ≤ η) →
      ∀ t ∈ Icc (τ β + w' β) (τ β + w), 0 < (1 : ℝ) * inner ℝ (P t - x) (deriv P t) := by
    intro β
    refine exists_pos_forall_mul_inner_pos_of_close isCompact_Icc (hcont _).continuousOn
      (hcont' _).continuousOn fun t ht => ?_
    have h1 := hrad β t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hw' β])
      (by linarith [ht.1, hw' β])
    have h2 : 0 < inner ℝ (γ (κ β) t - x) (deriv (γ (κ β)) t) := by
      by_contra h3
      have h4 := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ t - τ β by linarith [ht.1, hw' β]) (not_lt.1 h3)
      linarith
    linarith
  choose η₁ hη₁ hη₁P using hneg
  choose η₂ hη₂ hη₂P using hpos
  obtain ⟨m₁, hm₁, hm₁le⟩ := hmin η₁ hη₁
  obtain ⟨m₂, hm₂, hm₂le⟩ := hmin η₂ hη₂
  refine ⟨R, hR, min (R / 2) (min m₁ m₂), lt_min (by positivity) (lt_min hm₁ hm₂),
    fun Q hQ hclose => ⟨fun l u hu => ?_, ?_⟩⟩
  · -- a parameter mapped into the disc lies in a box
    have h1 : γ l u ∈ Metric.closedBall x R₁ := by
      rw [Metric.mem_closedBall]
      have h2 : dist (γ l u) x ≤ dist (Q l u) (γ l u) + dist (Q l u) x := by
        rw [dist_comm (Q l u) (γ l u)]
        exact dist_triangle _ _ _
      linarith [(hclose l u).1, min_le_left (R / 2) (min m₁ m₂)]
    obtain ⟨β, hβ, k, hk⟩ := hloc l u h1
    rw [abs_lt] at hk
    exact ⟨β, hβ.symm, k, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
  · have key : ∀ β, ∃ a b, a ∈ Ioo (τ β - w) (τ β) ∧ b ∈ Ioo (τ β) (τ β + w) ∧
        ∀ t ∈ Icc (τ β - w) (τ β + w), (dist (Q (κ β) t) x ≤ R ↔ t ∈ Icc a b) ∧
          (dist (Q (κ β) t) x < R ↔ t ∈ Ioo a b) := by
      intro β
      have hε₁ : ∀ t, dist (Q (κ β) t) (γ (κ β) t) ≤ R / 2 := fun t =>
        ((hclose (κ β) t).1).trans (min_le_left _ _)
      have hanti : StrictAntiOn (fun t => dist (Q (κ β) t) x) (Icc (τ β - w) (τ β - w' β)) := by
        refine strictAntiOn_dist_of_inner_neg (fun t _ => (hQ (κ β)).differentiableAt)
          fun t ht => ?_
        have h1 := hη₁P β (Q (κ β)) (fun t _ =>
          ⟨((hclose (κ β) t).1).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
            (hm₁le β))), ((hclose (κ β) t).2).trans ((min_le_right _ _).trans
            ((min_le_left _ _).trans (hm₁le β)))⟩) t ht
        linarith
      have hmono : StrictMonoOn (fun t => dist (Q (κ β) t) x) (Icc (τ β + w' β) (τ β + w)) := by
        refine strictMonoOn_dist_of_inner_pos (fun t _ => (hQ (κ β)).differentiableAt)
          fun t ht => ?_
        have h1 := hη₂P β (Q (κ β)) (fun t _ =>
          ⟨((hclose (κ β) t).1).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (hm₂le β))), ((hclose (κ β) t).2).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (hm₂le β)))⟩) t ht
        linarith
      have hin : ∀ t ∈ Icc (τ β - w' β) (τ β + w' β), dist (Q (κ β) t) x < R := by
        intro t ht
        have h1 := hw'in β t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        have h2 := dist_triangle (Q (κ β) t) (γ (κ β) t) x
        linarith [hε₁ t]
      have hout : ∀ t, d₀ ≤ dist (γ (κ β) t) x → R < dist (Q (κ β) t) x := by
        intro t ht
        have h2 : dist (γ (κ β) t) x ≤ dist (Q (κ β) t) (γ (κ β) t) + dist (Q (κ β) t) x := by
          rw [dist_comm (Q (κ β) t) (γ (κ β) t)]
          exact dist_triangle _ _ _
        linarith [hε₁ t]
      obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_Icc_dist_le_iff (γ := Q (κ β)) (x₀ := x) (r := R)
        (m := τ β) (ρ := w) (ρ' := w' β) (hQ (κ β)).continuous.continuousOn (hw' β).le
        (hw'w β).le hanti hmono hin
        (hout _ ((hd₀le β).trans (min_le_left _ _)))
        (hout _ ((hd₀le β).trans (min_le_right _ _)))
      exact ⟨a, b, ⟨ha.1, by linarith [ha.2, hw' β]⟩, ⟨by linarith [hb.1, hw' β], hb.2⟩,
        fun t ht => ⟨h1 t ht, h2 t ht⟩⟩
    choose a b hab using key
    exact ⟨a, b, hab⟩

/-- Near a regular point of a curve, nearby curves are injective: if the velocity of the `C¹`
curve `γ` does not vanish at `t₀`, there are a parameter box about `t₀` and a bound `ε > 0` such
that every curve whose velocity is `ε`-close to that of `γ` on the box is injective on the box. -/
theorem exists_pos_injOn_of_close {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 1 γ)
    {t₀ : ℝ} (h : deriv γ t₀ ≠ 0) :
    ∃ w > 0, ∃ ε > 0, ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ Icc (t₀ - w) (t₀ + w), DifferentiableAt ℝ P t ∧
        dist (deriv P t) (deriv γ t) ≤ ε) → InjOn P (Icc (t₀ - w) (t₀ + w)) := by
  set m := ‖deriv γ t₀‖ / 2 with hm
  have hmpos : 0 < m := by
    have := norm_pos_iff.2 h
    positivity
  obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
    (hγ.continuous_deriv_one.continuousAt (x := t₀)) (m / 8) (by positivity)
  have hvar : ∀ u ∈ Icc (t₀ - ν / 2) (t₀ + ν / 2), ‖deriv γ u - deriv γ t₀‖ ≤ m / 8 := by
    intro u hu
    have h1 := hν' (x := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    rw [dist_eq_norm] at h1
    exact h1.le
  refine ⟨ν / 2, by positivity, m / 4, by positivity, fun P hP t ht t' ht' hPt => ?_⟩
  have hsub : uIcc t t' ⊆ Icc (t₀ - ν / 2) (t₀ + ν / 2) := uIcc_subset_Icc ht ht'
  refine eq_of_apply_eq_of_deriv_close (γ := γ) hmpos ?_ (fun u hu => ?_) (fun u hu => ?_) hPt
  · have h1 := hvar t ht
    have h2 := norm_sub_norm_le (deriv γ t₀) (deriv γ t)
    rw [norm_sub_rev] at h2
    linarith
  · have h1 := hvar u (hsub hu)
    have h2 := hvar t ht
    have h3 : deriv γ u - deriv γ t = (deriv γ u - deriv γ t₀) - (deriv γ t - deriv γ t₀) := by
      abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)
  · have h1 := hP u (hsub hu)
    rw [← dist_eq_norm]
    exact ⟨h1.1, h1.2⟩

/-- If two arcs have only one common point, the common points of nearby arcs are close to it.
Let `γ₁`, `γ₂` be continuous on the compact parameter sets `K₁`, `K₂`, with `(s₀, t₀)` the only
pair of parameters with the same image.  Then for every `η > 0` there is `ε > 0` such that for
all curves `P₁`, `P₂` which are `ε`-close to `γ₁` on `K₁` and to `γ₂` on `K₂`, every pair of
parameters with the same image under `P₁` and `P₂` lies within `η` of `(s₀, t₀)`. -/
theorem exists_pos_forall_near_of_close {E : Type*} [MetricSpace E] {γ₁ γ₂ : ℝ → E}
    {K₁ K₂ : Set ℝ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h₁ : ContinuousOn γ₁ K₁)
    (h₂ : ContinuousOn γ₂ K₂) {s₀ t₀ : ℝ}
    (h : ∀ a ∈ K₁, ∀ b ∈ K₂, γ₁ a = γ₂ b → a = s₀ ∧ b = t₀) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ P₁ P₂ : ℝ → E, (∀ a ∈ K₁, dist (P₁ a) (γ₁ a) ≤ ε) →
      (∀ b ∈ K₂, dist (P₂ b) (γ₂ b) ≤ ε) →
      ∀ a ∈ K₁, ∀ b ∈ K₂, P₁ a = P₂ b → |a - s₀| < η ∧ |b - t₀| < η := by
  set S : Set (ℝ × ℝ) := (K₁ ×ˢ K₂) ∩ {p | η ≤ |p.1 - s₀| ∨ η ≤ |p.2 - t₀|} with hS
  have hSc : IsCompact S := by
    have h3 : IsClosed {p : ℝ × ℝ | η ≤ |p.1 - s₀|} := isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {p : ℝ × ℝ | η ≤ |p.2 - t₀|} := isClosed_le continuous_const (by fun_prop)
    exact (hK₁.prod hK₂).inter_right (h3.union h4)
  have hf : ContinuousOn (fun p : ℝ × ℝ => dist (γ₁ p.1) (γ₂ p.2)) S := by
    have h3 : ContinuousOn (fun p : ℝ × ℝ => γ₁ p.1) (K₁ ×ˢ K₂) :=
      h₁.comp continuousOn_fst (fun p hp => hp.1)
    have h4 : ContinuousOn (fun p : ℝ × ℝ => γ₂ p.2) (K₁ ×ˢ K₂) :=
      h₂.comp continuousOn_snd (fun p hp => hp.2)
    exact (continuous_dist.comp_continuousOn (h3.prodMk h4)).mono inter_subset_left
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun P₁ P₂ _ _ a ha b hb _ => ?_⟩
    by_contra hcon
    have : (a, b) ∈ S := ⟨⟨ha, hb⟩, by
      by_contra h4
      exact hcon ⟨not_le.1 fun h5 => h4 (Or.inl h5), not_le.1 fun h5 => h4 (Or.inr h5)⟩⟩
    rw [hSe] at this
    exact this
  · obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hSne hf
    have hpos : 0 < dist (γ₁ p₀.1) (γ₂ p₀.2) := by
      refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
      obtain ⟨e1, e2⟩ := h p₀.1 hp₀.1.1 p₀.2 hp₀.1.2 (dist_eq_zero.1 h0.symm)
      rcases hp₀.2 with h5 | h5
      · rw [e1, sub_self, abs_zero] at h5
        linarith
      · rw [e2, sub_self, abs_zero] at h5
        linarith
    refine ⟨dist (γ₁ p₀.1) (γ₂ p₀.2) / 3, by positivity, fun P₁ P₂ hP₁ hP₂ a ha b hb hab => ?_⟩
    by_contra hcon
    have hmem : (a, b) ∈ S := ⟨⟨ha, hb⟩, by
      by_contra h4
      exact hcon ⟨not_le.1 fun h5 => h4 (Or.inl h5), not_le.1 fun h5 => h4 (Or.inr h5)⟩⟩
    have h6 : dist (γ₁ p₀.1) (γ₂ p₀.2) ≤ dist (γ₁ a) (γ₂ b) := hmin hmem
    have h7 : dist (γ₁ a) (γ₂ b) ≤ dist (P₁ a) (γ₁ a) + dist (P₂ b) (γ₂ b) := by
      rw [dist_comm (P₁ a) (γ₁ a), ← hab]
      exact dist_triangle _ _ _
    linarith [hP₁ a ha, hP₂ b hb]

/-- The frozen curves of a smooth family of closed curves in space are close to the curves at the
time `e`, together with their velocities, when the two times are close to `e`: for every `ε > 0`,
for all `(s, t, v')` near `(e, e, v)` the vertical projections of the frozen curves and their
velocities are `ε`-close to those of the curves at the time `e`, at all parameters. -/
theorem eventually_freeze_close {F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (e v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 ((e, e, v) : ℝ × ℝ × ℝ), ∀ l τ,
      dist (vertProj (freeze F e χ l (a, τ))) (vertProj (F e l τ)) < ε ∧
        dist (deriv (fun x => vertProj (freeze F e χ l (a, x))) τ)
          (deriv (fun x => vertProj (F e l x)) τ) < ε := by
  refine eventually_all.2 fun l => ?_
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => vertProj (freeze F e χ l z) :=
    vertProjL.contDiff.comp (contDiff_freeze hF hχ l)
  have hh1 : ContDiff ℝ 1 fun z : (ℝ × ℝ × ℝ) × ℝ => vertProj (freeze F e χ l z) :=
    hh.of_le (by norm_cast)
  have hp : ∀ a : ℝ × ℝ × ℝ,
      Function.Periodic (fun x => vertProj (freeze F e χ l (a, x))) (2 * Real.pi) := by
    intro a x
    have := periodic_freeze (χ := χ) (e := e) hper l a x
    simp only at this
    simp only [this]
  have h1 := Reidemeister.eventually_forall_dist_lt Real.two_pi_pos hh1.continuous hp (e, e, v) hε
  have h2 := Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
    (Reidemeister.continuous_deriv_curve hh1)
    (fun a => Reidemeister.periodic_deriv (hp a)) (e, e, v) hε
  filter_upwards [h1, h2] with a ha1 ha2 τ
  have e1 : ∀ x, vertProj (freeze F e χ l ((e, e, v), x)) = vertProj (F e l x) := fun x => by
    rw [freeze_diag]
  refine ⟨?_, ?_⟩
  · have := ha1 τ
    rwa [e1] at this
  · have := ha2 τ
    simp only [e1] at this
    exact this

end Diagram
