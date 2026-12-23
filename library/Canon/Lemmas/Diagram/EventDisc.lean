/-
Round discs about a point of a plane diagram: the arcs inside, and curves that move radially.
-/
import Canon.Diagram.PlaneMoves
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Round discs about a point of a diagram

The Reidemeister moves of `Canon/Diagram/PlaneMoves.lean` are described by what a closed round
disc contains of a diagram (`Diagram.PlaneDiagram.MeetsDisc`).  This file provides the tools that
produce such discs about a given point of the plane.

* `Diagram.exists_Icc_dist_le_iff`: a curve that approaches a point monotonically, stays in a
  round disc about it and then recedes monotonically meets the closed disc in a closed parameter
  interval and the open disc in its interior.
* `Diagram.strictMonoOn_dist_of_inner_pos`, `Diagram.strictAntiOn_dist_of_inner_neg`: the distance
  to a point is strictly monotone along a curve whose velocity points away from, or towards, the
  point.
* `Diagram.exists_pos_mul_inner_of_deriv_eq_zero`: near a parameter where the velocity vanishes and
  the acceleration does not, a curve moves away from its position there, on both sides.
* `Diagram.PlaneDiagram.meetsDisc_of_boxes`, `Diagram.PlaneDiagram.meetsDisc_of_box`: if a diagram
  is known inside parameter boxes and stays outside the disc elsewhere, the disc meets it in the
  arcs found in the boxes.
-/

open Set

namespace Diagram

/-! ### A curve that enters and leaves a round disc -/

/-- A curve that approaches a point monotonically, stays inside a round disc about it for a while
and then recedes monotonically crosses the boundary circle exactly twice: the parameters mapped
into the closed disc form a closed interval, and those mapped into the open disc form its
interior. -/
theorem exists_Icc_dist_le_iff {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {x₀ : E}
    {r m ρ ρ' : ℝ} (hγ : ContinuousOn γ (Icc (m - ρ) (m + ρ))) (hρ : 0 ≤ ρ') (hρ' : ρ' ≤ ρ)
    (hanti : StrictAntiOn (fun τ => dist (γ τ) x₀) (Icc (m - ρ) (m - ρ')))
    (hmono : StrictMonoOn (fun τ => dist (γ τ) x₀) (Icc (m + ρ') (m + ρ)))
    (hin : ∀ τ ∈ Icc (m - ρ') (m + ρ'), dist (γ τ) x₀ < r)
    (hout₁ : r < dist (γ (m - ρ)) x₀) (hout₂ : r < dist (γ (m + ρ)) x₀) :
    ∃ a b, a ∈ Ioo (m - ρ) (m - ρ') ∧ b ∈ Ioo (m + ρ') (m + ρ) ∧
      (∀ τ ∈ Icc (m - ρ) (m + ρ), dist (γ τ) x₀ ≤ r ↔ τ ∈ Icc a b) ∧
      ∀ τ ∈ Icc (m - ρ) (m + ρ), dist (γ τ) x₀ < r ↔ τ ∈ Ioo a b := by
  have hf : ContinuousOn (fun τ => dist (γ τ) x₀) (Icc (m - ρ) (m + ρ)) :=
    continuous_dist.comp_continuousOn (hγ.prodMk continuousOn_const)
  have hin₁ : dist (γ (m - ρ')) x₀ < r := hin _ ⟨le_rfl, by linarith⟩
  have hin₂ : dist (γ (m + ρ')) x₀ < r := hin _ ⟨by linarith, le_rfl⟩
  -- the entry parameter
  obtain ⟨a, ha, hra⟩ : ∃ a ∈ Ioo (m - ρ) (m - ρ'), dist (γ a) x₀ = r := by
    have h := intermediate_value_Ioo' (show m - ρ ≤ m - ρ' by linarith)
      (hf.mono (Icc_subset_Icc le_rfl (by linarith)))
    exact h ⟨hin₁, hout₁⟩
  -- the exit parameter
  obtain ⟨b, hb, hrb⟩ : ∃ b ∈ Ioo (m + ρ') (m + ρ), dist (γ b) x₀ = r := by
    have h := intermediate_value_Ioo (show m + ρ' ≤ m + ρ by linarith)
      (hf.mono (Icc_subset_Icc (by linarith) le_rfl))
    exact h ⟨hin₂, hout₂⟩
  have haL : a ∈ Icc (m - ρ) (m - ρ') := ⟨ha.1.le, ha.2.le⟩
  have hbR : b ∈ Icc (m + ρ') (m + ρ) := ⟨hb.1.le, hb.2.le⟩
  -- the value of the distance on the five pieces of the interval
  have key : ∀ τ ∈ Icc (m - ρ) (m + ρ),
      (τ < a → r < dist (γ τ) x₀) ∧ (a < τ → τ < b → dist (γ τ) x₀ < r) ∧
        (b < τ → r < dist (γ τ) x₀) := by
    intro τ hτ
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · have := hanti ⟨hτ.1, by linarith [ha.2]⟩ haL h
      simpa [hra] using this
    · rcases le_or_gt τ (m - ρ') with h3 | h3
      · have := hanti haL ⟨hτ.1, h3⟩ h1
        simpa [hra] using this
      · rcases le_or_gt τ (m + ρ') with h4 | h4
        · exact hin τ ⟨h3.le, h4⟩
        · have := hmono ⟨h4.le, hτ.2⟩ hbR h2
          simpa [hrb] using this
    · have := hmono hbR ⟨by linarith [hb.1], hτ.2⟩ h
      simpa [hrb] using this
  refine ⟨a, b, ha, hb, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := key τ hτ
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra h'
        exact absurd (k1 (not_le.1 h')) (not_lt.2 h)
      · by_contra h'
        exact absurd (k3 (not_le.1 h')) (not_lt.2 h)
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with rfl | h1
      · exact hra.le
      · rcases h2.eq_or_lt with rfl | h2
        · exact hrb.le
        · exact (k2 h1 h2).le
  · obtain ⟨k1, k2, k3⟩ := key τ hτ
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra h'
        rcases (not_lt.1 h').eq_or_lt with rfl | h''
        · exact absurd hra h.ne
        · exact absurd (k1 h'') (not_lt.2 h.le)
      · by_contra h'
        rcases (not_lt.1 h').eq_or_lt with rfl | h''
        · exact absurd hrb h.ne
        · exact absurd (k3 h'') (not_lt.2 h.le)
    · rintro ⟨h1, h2⟩
      exact k2 h1 h2

/-- Along a differentiable curve whose velocity points away from a point, the distance to this
point increases strictly. -/
theorem strictMonoOn_dist_of_inner_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {x₀ : E} {α β : ℝ} (hγ : ∀ τ ∈ Icc α β, DifferentiableAt ℝ γ τ)
    (h : ∀ τ ∈ Icc α β, 0 < inner ℝ (γ τ - x₀) (deriv γ τ)) :
    StrictMonoOn (fun τ => dist (γ τ) x₀) (Icc α β) := by
  have hd : ∀ τ ∈ Icc α β, HasDerivAt (fun τ => ‖γ τ - x₀‖ ^ 2)
      (2 * inner ℝ (γ τ - x₀) (deriv γ τ)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => γ τ - x₀) (deriv γ τ) τ :=
      ((hγ τ hτ).hasDerivAt).sub_const x₀
    exact h1.norm_sq
  have hmono : StrictMonoOn (fun τ => ‖γ τ - x₀‖ ^ 2) (Icc α β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α β)
      (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    have hτ' : τ ∈ Icc α β := interior_subset hτ
    rw [(hd τ hτ').deriv]
    have := h τ hτ'
    positivity
  intro s hs t ht hst
  have h1 := hmono hs ht hst
  simp only [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- Along a differentiable curve whose velocity points towards a point, the distance to this
point decreases strictly. -/
theorem strictAntiOn_dist_of_inner_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {x₀ : E} {α β : ℝ} (hγ : ∀ τ ∈ Icc α β, DifferentiableAt ℝ γ τ)
    (h : ∀ τ ∈ Icc α β, inner ℝ (γ τ - x₀) (deriv γ τ) < 0) :
    StrictAntiOn (fun τ => dist (γ τ) x₀) (Icc α β) := by
  have hd : ∀ τ ∈ Icc α β, HasDerivAt (fun τ => ‖γ τ - x₀‖ ^ 2)
      (2 * inner ℝ (γ τ - x₀) (deriv γ τ)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => γ τ - x₀) (deriv γ τ) τ :=
      ((hγ τ hτ).hasDerivAt).sub_const x₀
    exact h1.norm_sq
  have hanti : StrictAntiOn (fun τ => ‖γ τ - x₀‖ ^ 2) (Icc α β) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc α β)
      (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    have hτ' : τ ∈ Icc α β := interior_subset hτ
    rw [(hd τ hτ').deriv]
    have := h τ hτ'
    linarith
  intro s hs t ht hst
  have h1 := hanti hs ht hst
  simp only [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- Near a point where the velocity of a curve vanishes and its acceleration does not, the curve
moves away from that point on both sides: the inner product of the position relative to the point
and the velocity has the sign of the parameter difference. -/
theorem exists_pos_mul_inner_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {t₀ : ℝ} (hγ : ContDiff ℝ 2 γ) (h0 : deriv γ t₀ = 0)
    (h2 : deriv (deriv γ) t₀ ≠ 0) :
    ∃ ρ > 0, ∀ τ, τ ≠ t₀ → |τ - t₀| ≤ ρ →
      0 < (τ - t₀) * inner ℝ (γ τ - γ t₀) (deriv γ τ) := by
  set A : E := deriv (deriv γ) t₀ with hA
  have hApos : 0 < ‖A‖ := norm_pos_iff.2 h2
  have hd1 : ∀ τ, HasDerivAt γ (deriv γ τ) τ := fun τ =>
    ((hγ.differentiable (by norm_num)) τ).hasDerivAt
  have hd2 : HasDerivAt (deriv γ) A t₀ := (hγ.differentiable_deriv_two t₀).hasDerivAt
  -- the velocity is `(τ - t₀) • A` up to a small relative error
  have hlittle := hd2.isLittleO
  have hε : (0 : ℝ) < ‖A‖ / 4 := by positivity
  have hev := hlittle.def hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hvel : ∀ τ, |τ - t₀| ≤ ρ / 2 → ‖deriv γ τ - (τ - t₀) • A‖ ≤ ‖A‖ / 4 * |τ - t₀| := by
    intro τ hτ
    have h := hball (show dist τ t₀ < ρ by rw [Real.dist_eq]; linarith)
    simpa [h0, Real.norm_eq_abs] using h
  refine ⟨ρ / 2, by positivity, fun τ hne hτ => ?_⟩
  set d : ℝ := τ - t₀ with hd
  have hdne : d ≠ 0 := sub_ne_zero.2 hne
  have hdpos : 0 < |d| := abs_pos.2 hdne
  -- the position is `(d ^ 2 / 2) • A` up to a small relative error
  set φ : ℝ → E := fun x => γ x - γ t₀ - ((x - t₀) ^ 2 / 2) • A with hφ
  have hφd : ∀ x, HasDerivAt φ (deriv γ x - (x - t₀) • A) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x - t₀) ^ 2 / 2) (x - t₀) x := by
      have h0 : HasDerivAt (fun x : ℝ => x - t₀) 1 x := (hasDerivAt_id' x).sub_const t₀
      have h := (h0.pow 2).div_const 2
      have e : ((2 : ℕ) : ℝ) * (x - t₀) ^ (2 - 1) * 1 / 2 = x - t₀ := by norm_num
      rw [e] at h
      exact h
    have h2' := h1.smul_const A
    exact ((hd1 x).sub_const (γ t₀)).sub h2'
  have hφ0 : φ t₀ = 0 := by simp [hφ]
  have hφbound : ‖φ τ‖ ≤ ‖A‖ / 4 * |d| * |d| := by
    have hseg : ∀ x ∈ uIcc t₀ τ, ‖deriv γ x - (x - t₀) • A‖ ≤ ‖A‖ / 4 * |d| := by
      intro x hx
      have hx' : |x - t₀| ≤ |d| := by
        rcases le_total t₀ τ with hle | hle
        · rw [uIcc_of_le hle] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), hd, abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [uIcc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), hd, abs_of_nonpos (by linarith)]
          linarith [hx.1]
      refine (hvel x (hx'.trans hτ)).trans ?_
      gcongr
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun x => deriv γ x - (x - t₀) • A) (s := uIcc t₀ τ)
      (fun x _ => (hφd x).hasDerivWithinAt) hseg (convex_uIcc t₀ τ) left_mem_uIcc right_mem_uIcc
    rw [hφ0, sub_zero] at hmv
    simpa [Real.norm_eq_abs, hd] using hmv
  set ψ : E := deriv γ τ - d • A with hψ
  have hψbound : ‖ψ‖ ≤ ‖A‖ / 4 * |d| := hvel τ hτ
  have e1 : γ τ - γ t₀ = (d ^ 2 / 2) • A + φ τ := by simp [hφ, hd]
  have e2 : deriv γ τ = d • A + ψ := by simp [hψ]
  rw [e1, e2]
  have expand : d * inner ℝ ((d ^ 2 / 2) • A + φ τ) (d • A + ψ) =
      d ^ 4 / 2 * ‖A‖ ^ 2 + (d ^ 3 / 2) * inner ℝ A ψ + d ^ 2 * inner ℝ (φ τ) A +
        d * inner ℝ (φ τ) ψ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [expand]
  have b1 : |inner ℝ A ψ| ≤ ‖A‖ * (‖A‖ / 4 * |d|) :=
    (abs_real_inner_le_norm A ψ).trans (by gcongr)
  have b2 : |inner ℝ (φ τ) A| ≤ ‖A‖ / 4 * |d| * |d| * ‖A‖ :=
    (abs_real_inner_le_norm (φ τ) A).trans (by gcongr)
  have b3 : |inner ℝ (φ τ) ψ| ≤ ‖A‖ / 4 * |d| * |d| * (‖A‖ / 4 * |d|) :=
    (abs_real_inner_le_norm (φ τ) ψ).trans (by gcongr)
  have hd4 : d ^ 4 = |d| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
  have t1 : -(|d| ^ 3 / 2 * (‖A‖ * (‖A‖ / 4 * |d|))) ≤ d ^ 3 / 2 * inner ℝ A ψ := by
    have : |d ^ 3 / 2 * inner ℝ A ψ| ≤ |d| ^ 3 / 2 * (‖A‖ * (‖A‖ / 4 * |d|)) := by
      rw [abs_mul, abs_div, abs_pow, abs_two]
      gcongr
    exact (abs_le.1 this).1
  have t2 : -(|d| ^ 2 * (‖A‖ / 4 * |d| * |d| * ‖A‖)) ≤ d ^ 2 * inner ℝ (φ τ) A := by
    have : |d ^ 2 * inner ℝ (φ τ) A| ≤ |d| ^ 2 * (‖A‖ / 4 * |d| * |d| * ‖A‖) := by
      rw [abs_mul, abs_pow]
      gcongr
    exact (abs_le.1 this).1
  have t3 : -(|d| * (‖A‖ / 4 * |d| * |d| * (‖A‖ / 4 * |d|))) ≤ d * inner ℝ (φ τ) ψ := by
    have : |d * inner ℝ (φ τ) ψ| ≤ |d| * (‖A‖ / 4 * |d| * |d| * (‖A‖ / 4 * |d|)) := by
      rw [abs_mul]
      gcongr
    exact (abs_le.1 this).1
  have hmain : 0 < |d| ^ 4 * ‖A‖ ^ 2 / 16 := by positivity
  rw [hd4]
  nlinarith [t1, t2, t3, hmain]

namespace PlaneDiagram

variable {n : ℕ}

/-! ### The arcs of a diagram inside a round disc -/

/-- If the parameters of a diagram that are mapped into a closed round disc, or into the open
disc, are known inside some parameter boxes on the circles (there they form closed intervals,
resp. the open intervals with the same end points), and every point of the circles outside the
boxes is mapped outside the closed disc, then the disc meets the diagram exactly in the arcs over
these intervals. -/
theorem meetsDisc_of_boxes {ι : Type*} (D : PlaneDiagram n) (x₀ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (i : ι → Fin n) (lo hi a b : ι → ℝ)
    (hsub : ∀ l, Icc (a l) (b l) ⊆ Icc (lo l) (hi l))
    (hbox : ∀ l, ∀ τ ∈ Icc (lo l) (hi l),
      (dist (D (i l) τ) x₀ ≤ r ↔ τ ∈ Icc (a l) (b l)) ∧
        (dist (D (i l) τ) x₀ < r ↔ τ ∈ Ioo (a l) (b l)))
    (hout : ∀ j u, (∀ l, ¬ OnArc (i l) (lo l) (hi l) j u) → r < dist (D j u) x₀) :
    D.MeetsDisc x₀ r (fun j u => ∃ l, OnArc (i l) (a l) (b l) j u)
      (fun j u => ∃ l, InArc (i l) (a l) (b l) j u) := by
  have hper : ∀ (j : Fin n) (u : ℝ) (k : ℤ), D j (u + k * (2 * Real.pi)) = D j u :=
    fun j u k => (D.periodic j).int_mul k u
  constructor
  · intro j u
    rw [Metric.mem_closedBall]
    constructor
    · intro h
      by_contra hno
      have hall : ∀ l, ¬ OnArc (i l) (lo l) (hi l) j u := by
        intro l hl
        obtain ⟨rfl, k, hk⟩ := hl
        have h' : dist (D (i l) (u + k * (2 * Real.pi))) x₀ ≤ r := by rwa [hper]
        exact hno ⟨l, rfl, k, ((hbox l _ hk).1).1 h'⟩
      exact absurd (hout j u hall) (not_lt.2 h)
    · rintro ⟨l, rfl, k, hk⟩
      rw [← hper (i l) u k]
      exact ((hbox l _ (hsub l hk)).1).2 hk
  · intro j u
    rw [Metric.mem_ball]
    constructor
    · intro h
      by_contra hno
      have hall : ∀ l, ¬ OnArc (i l) (lo l) (hi l) j u := by
        intro l hl
        obtain ⟨rfl, k, hk⟩ := hl
        have h' : dist (D (i l) (u + k * (2 * Real.pi))) x₀ < r := by rwa [hper]
        exact hno ⟨l, rfl, k, ((hbox l _ hk).2).1 h'⟩
      exact absurd (hout j u hall) (not_lt.2 h.le)
    · rintro ⟨l, rfl, k, hk⟩
      rw [← hper (i l) u k]
      exact ((hbox l _ (hsub l (Ioo_subset_Icc_self hk))).2).2 hk

/-- The disc lemma for one arc, in the form used by the first Reidemeister move. -/
theorem meetsDisc_of_box (D : PlaneDiagram n) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (i : Fin n) (lo hi a b : ℝ) (hsub : Icc a b ⊆ Icc lo hi)
    (hbox : ∀ τ ∈ Icc lo hi,
      (dist (D i τ) x₀ ≤ r ↔ τ ∈ Icc a b) ∧ (dist (D i τ) x₀ < r ↔ τ ∈ Ioo a b))
    (hout : ∀ j u, ¬ OnArc i lo hi j u → r < dist (D j u) x₀) :
    D.MeetsDisc x₀ r (OnArc i a b) (InArc i a b) := by
  have h := D.meetsDisc_of_boxes x₀ r (fun _ : Unit => i) (fun _ => lo) (fun _ => hi)
    (fun _ => a) (fun _ => b) (fun _ => hsub) (fun _ => hbox) (fun j u hju => hout j u (hju ()))
  refine ⟨fun j u => (h.1 j u).trans ⟨fun ⟨_, hl⟩ => hl, fun hl => ⟨(), hl⟩⟩,
    fun j u => (h.2 j u).trans ⟨fun ⟨_, hl⟩ => hl, fun hl => ⟨(), hl⟩⟩⟩

end PlaneDiagram

end Diagram
