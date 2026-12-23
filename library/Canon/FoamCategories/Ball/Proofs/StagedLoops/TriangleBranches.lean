/-
The three branches over a double point of the rest on the line of its level.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.ArcMiddle
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Roots
import Canon.FoamCategories.Ball.Proofs.StagedLoops.SweptRegular

/-!
# The branches of a triangle of a sweep

On the line of the level of a double point of the rest the middle of the arc passes over that
point as well.  When the line is lifted by `u β`, each branch of the rest meets the arc in one
point, which leaves the double point with a speed.

## Main results

* `FloerLinks.Sweep.IsSweepRest.middle_meet_iff`: where the middle meets the rest.
* `FloerLinks.Sweep.IsSweepRest.planeDet_middle`: the sign of such a crossing.
* `FloerLinks.Sweep.exists_branch_roots`: **the crossings of a branch with lifted lines.**
-/

noncomputable section

open FoamCat Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (vertProj planeDet SameParam)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M K : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}
  {r : ℝ → ℝ}

/-- Equal shadows have equal coordinates. -/
theorem vertProj_eq_iff_coord {p q : Space} : vertProj p = vertProj q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by simp [vertProj, h.1, h.2]⟩
  · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h

/-- The velocity of a link in the shadow. -/
theorem deriv_shadow (K : Link (𝓡 3) Space n) (j : Fin n) (θ : ℝ) :
    deriv (fun u => vertProj (K j u)) θ = vertProj (deriv (K j) θ) :=
  Diagram.deriv_vertProj_comp ((K.contDiff j).differentiable (by simp) θ)

/-- The gap over a smooth position is smooth. -/
theorem contDiff_restGap (M : Link (𝓡 3) Space n) (hr : ContDiff ℝ ∞ r) (j : Fin n) :
    ContDiff ℝ ∞ (restGap M r j) :=
  (contDiff_linkCoord M j 1).sub (contDiff_const.mul (hr.comp (contDiff_linkCoord M j 0)))

/-- The lines are smooth. -/
theorem contDiff_sideLine (c σ t : ℝ) : ContDiff ℝ ∞ (sideLine c σ t) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _

/-- Over a line the gap is the level up to a factor. -/
theorem restGap_sideLine (hσ : σ = 1 ∨ σ = -1) (hc : c ≠ 0) (t : ℝ) (j : Fin n) :
    restGap M (sideLine c σ t) j = fun v => -(σ / c) * (level M c σ j v - t) := by
  funext v
  rcases hσ with rfl | rfl <;> simp only [restGap, sideLine, level] <;> field_simp <;> ring

/-- The velocity of the level. -/
theorem deriv_level (M : Link (𝓡 3) Space n) (c σ : ℝ) (j : Fin n) (θ : ℝ) :
    deriv (level M c σ j) θ = deriv (M j) θ 0 - σ * c * deriv (M j) θ 1 := by
  have hM : HasDerivAt (M j) (deriv (M j) θ) θ :=
    ((M.contDiff j).differentiable (by simp) θ).hasDerivAt
  exact ((hasDerivAt_coord hM 0).sub ((hasDerivAt_coord hM 1).const_mul (σ * c))).deriv

/-- **The crossings of a branch with lifted lines**: on an interval where the level rises through
the value of the line, a lifted line meets the branch once, the gap falls or rises there as the
side says, and the crossing leaves with a speed. -/
theorem exists_branch_roots (M : Link (𝓡 3) Space n) (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {l : Fin n} {τ lo hi t : ℝ} (hτ : τ ∈ Ioo lo hi)
    (ht : level M c σ l τ = t) (hup : ∀ v ∈ Icc lo hi, 0 < deriv (level M c σ l) v)
    (hβ₁ : β (M l τ 0) = 1) :
    ∃ s : ℝ → ℝ,
      (∀ᶠ u in 𝓝 (0 : ℝ), s u ∈ Ioo lo hi ∧
        (∀ v ∈ Icc lo hi, restGap M (fun z => sideLine c σ t z + u * β z) l v = 0 ↔ v = s u) ∧
        0 < -σ * deriv (restGap M (fun z => sideLine c σ t z + u * β z) l) (s u)) ∧
      Tendsto (fun u => (s u - τ) / u) (𝓝[≠] 0)
        (𝓝 (-4 * σ * c / deriv (level M c σ l) τ)) ∧
      Tendsto (fun u => M l (s u) 0) (𝓝 0) (𝓝 (M l τ 0)) ∧
      Tendsto (fun u => (M l (s u) 0 - M l τ 0) / u) (𝓝[≠] 0)
        (𝓝 (deriv (M l) τ 0 * (-4 * σ * c / deriv (level M c σ l) τ))) := by
  have hG : ContDiff ℝ ∞ (restGap M (sideLine c σ t) l) :=
    contDiff_restGap M (contDiff_sideLine c σ t) l
  have hq : ContDiff ℝ ∞ (fun v => 4 * β (M l v 0)) :=
    contDiff_const.mul (hβ.comp (contDiff_linkCoord M l 0))
  have hG' : ∀ v, deriv (restGap M (sideLine c σ t) l) v =
      -(σ / c) * deriv (level M c σ l) v := fun v => by
    rw [restGap_sideLine hσ hc.ne' t l]
    exact ((((contDiff_level M c σ l).differentiable (by simp) v).hasDerivAt.sub_const
      t).const_mul _).deriv
  have hgap : ∀ u, restGap M (fun z => sideLine c σ t z + u * β z) l =
      fun v => restGap M (sideLine c σ t) l v - u * (4 * β (M l v 0)) := fun u => by
    funext v
    simp only [restGap]
    ring
  have hgap' : ∀ u v, deriv (restGap M (fun z => sideLine c σ t z + u * β z) l) v =
      deriv (restGap M (sideLine c σ t) l) v - u * deriv (fun v => 4 * β (M l v 0)) v :=
      fun u v => by
    rw [hgap]
    exact ((hG.differentiable (by simp) v).hasDerivAt.sub
      ((hq.differentiable (by simp) v).hasDerivAt.const_mul u)).deriv
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨s, hs, hne, hlim, hspeed⟩ := exists_roots (hG.of_le (by simp)) (hq.of_le (by simp)) hτ
    (by rw [restGap_sideLine hσ hc.ne' t l]; simp [ht]) (fun v hv => by
      rw [hG', hG', show -(σ / c) * deriv (level M c σ l) τ *
        (-(σ / c) * deriv (level M c σ l) v) = σ * σ * (deriv (level M c σ l) τ *
        deriv (level M c σ l) v) / c ^ 2 by ring, hσ2, one_mul]
      have := hup v hv
      have := hup τ (Ioo_subset_Icc_self hτ)
      positivity) (by simp [hβ₁])
  have hspeed' : Tendsto (fun u => (s u - τ) / u) (𝓝[≠] 0)
      (𝓝 (-4 * σ * c / deriv (level M c σ l) τ)) := by
    convert hspeed using 2
    rw [hG', hβ₁, mul_one]
    have := (hup τ (Ioo_subset_Icc_self hτ)).ne'
    rcases hσ with rfl | rfl <;> field_simp
  have hX := (contDiff_linkCoord M l 0).continuous
  refine ⟨s, hs.mono fun u ⟨hm, hu, hpos⟩ => ⟨hm, fun v hv => ?_, ?_⟩, hspeed',
    (hX.tendsto τ).comp hlim, ?_⟩
  · rw [← hu v hv, hgap]
    exact sub_eq_zero
  · rw [hgap']
    rw [hG' τ] at hpos
    refine pos_of_mul_pos_right (a := deriv (level M c σ l) τ / c) ?_
      (div_pos (hup τ (Ioo_subset_Icc_self hτ)) hc).le
    exact hpos.trans_eq (by ring)
  · have hM : HasDerivAt (M l) (deriv (M l) τ) τ :=
      ((M.contDiff l).differentiable (by simp) τ).hasDerivAt
    refine (((hasDerivAt_coord hM 0).tendsto_slope.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, hne⟩)).mul hspeed').congr' ?_
    filter_upwards [hne] with u hu
    have : s u - τ ≠ 0 := sub_ne_zero.2 hu
    simp only [Function.comp_apply, slope_def_field]
    field_simp

namespace IsSweepRest

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
  (hK : ∀ j θ, K j θ = sweptCurve M i ρ σ r j θ)

include h hK

/-- Over the interval the middle runs on the graph of `4 r` at the height `4 σ`. -/
theorem middle_apply {φ : ℝ} (hφ : φ ∈ Ioo θ₁ θ₂) (hX : |M i φ 0| ≤ 1) :
    K i φ 0 = M i φ 0 ∧ K i φ 1 = 4 * r (M i φ 0) ∧ K i φ 2 = 4 * σ := by
  have hab : φ ∈ Icc a b := Ioo_subset_Icc_self
    ⟨h.turn_mem.1.trans hφ.1, hφ.2.trans h.turn_mem.2.2⟩
  rw [h.swept_apply_one hK hab, h.swept_apply_two hK hab, h.radius_eq_four hφ hX]
  exact ⟨swept_apply_zero hK i φ, rfl, rfl⟩

/-- **The middle meets the rest where the gap vanishes at its place.** -/
theorem middle_meet_iff {φ : ℝ} (hφ : φ ∈ Ioo θ₁ θ₂) (hX : |M i φ 0| ≤ 1) {l : Fin n} {v : ℝ}
    (hv : OffArc i a b l v) :
    vertProj (K i φ) = vertProj (K l v) ↔ M i φ 0 = M l v 0 ∧ restGap M r l v = 0 := by
  obtain ⟨e₀, e₁, -⟩ := h.middle_apply hK hφ hX
  rw [vertProj_eq_iff_coord, h.swept_off hK hv, e₀, e₁, restGap, sub_eq_zero]
  exact and_congr_right fun e => by rw [e, eq_comm]

/-- **The sign of a crossing of the middle with the rest.** -/
theorem planeDet_middle (hr : ContDiff ℝ ∞ r) {φ : ℝ} (hφ : φ ∈ Ioo θ₁ θ₂)
    (hX : |M i φ 0| ≤ 1) {l : Fin n} {v : ℝ} (hv : OffArc i a b l v)
    (e : M i φ 0 = M l v 0) :
    planeDet (deriv (fun u => vertProj (K i u)) φ) (deriv (fun u => vertProj (K l u)) v) =
      deriv (fun u => M i u 0) φ * deriv (restGap M r l) v := by
  obtain ⟨d₀, d₁⟩ := h.deriv_swept_arc hK hr
    (show φ ∈ Ioo a b from ⟨h.turn_mem.1.trans hφ.1, hφ.2.trans h.turn_mem.2.2⟩)
  have h4 := h.radius_eq_four hφ hX
  have hM : HasDerivAt (M l) (deriv (M l) v) v :=
    ((M.contDiff l).differentiable (by simp) v).hasDerivAt
  have hg : deriv (restGap M r l) v =
      deriv (M l) v 1 - 4 * (deriv r (M l v 0) * deriv (M l) v 0) :=
    ((hasDerivAt_coord hM 1).sub (((hr.differentiable (by simp) (M l v 0)).hasDerivAt.comp v
      (hasDerivAt_coord hM 0)).const_mul 4)).deriv
  rw [deriv_shadow, deriv_shadow, h.deriv_swept_off hK hr hv, hg]
  simp only [planeDet, vertProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, d₀, d₁, h.deriv_radius_crest h4, h4, e]
  ring

end IsSweepRest

end FloerLinks.Sweep

end
