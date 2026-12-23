/-
Presentations with normal tubes: straight on whole discs at the ends, immersed along the cores.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Ends
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Immersed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.EndPush
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.TransversalEnds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Normal tubes

A surgery presentation is brought, by an isotopy with fixed ends, to one with soft tubes that are
immersed along their cores and straight on discs of radius `3 / 2` at the ends of the arcs, and
with a tangle in normal form near the faces.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsNormalTubes`
* `FiniteTypeFoundations.RelativeKirby.exists_normalTubes`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- Soft tubes that are immersed along the cores and run straight into the cube with the speed `c`
on discs of radius `3 / 2` over the parameters within `η` of the ends, of a tangle in normal form
near the faces. -/
structure IsNormalTubes (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f)
    (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (c η : ℝ) : Prop where
  soft : IsSoftTubes S B K J
  vertical : S.toTangleB.HasVerticalEnds
  blackboard : S.HasBlackboardEnds
  speed_pos : 0 < c
  length_pos : 0 < η
  length_le : η ≤ 1 / 4
  length_lt : c * η < 1
  straight : ∀ a b t w, t ∈ Icc 0 η → ‖w‖ ≤ 3 / 2 →
    K a (endParam b (t, w)) = straightEnd c (a, b) (t, w)
  arc_immersed : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (K a) (t, 0))
  circle_immersed : ∀ j t, Bijective (fderiv ℝ (J j) (t, 0))

/-- Where a tube is straight its differential is that of the straight one. -/
theorem fderiv_straight {K : ℝ × ℂ → Space} {a : ArcIndex g f} {b : Bool} {c η : ℝ} (hη : 0 < η)
    (hst : ∀ t w, t ∈ Icc 0 η → ‖w‖ ≤ 3 / 2 → K (endParam b (t, w)) = straightEnd c (a, b) (t, w))
    {t : ℝ} (ht : t ∈ Icc 0 η) {w : ℂ} (hw : ‖w‖ ≤ 3 / 2)
    (hd : DifferentiableAt ℝ K (endParam b (t, w))) (v : ℝ × ℂ) :
    fderiv ℝ K (endParam b (t, w)) (endParamLinear b v) = endLinear a b (c * v.1, v.2) := by
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  set U : Set (ℝ × ℂ) := Icc 0 η ×ˢ closedBall (0 : ℂ) (3 / 2)
  have hU : UniqueDiffWithinAt ℝ U (t, w) :=
    ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self (by norm_num))⟩)) (t, w)
      ⟨ht, mem_closedBall_zero_iff.2 hw⟩
  have h1 : HasFDerivWithinAt (fun q => K (endParam b q))
      ((fderiv ℝ K (endParam b (t, w))).comp (endParamLinear b)) U (t, w) :=
    (hd.hasFDerivAt.comp (t, w) (hasFDerivAt_endParam b _)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun q => K (endParam b q))
      ((endLinear a b : ℝ × ℂ →L[ℝ] Space).comp L) U (t, w) := by
    refine ((hasFDerivAt_endChart a b (L (t, w))).comp (t, w) L.hasFDerivAt).hasFDerivWithinAt.congr
      (fun q hq => ?_) ?_
    · exact hst q.1 q.2 hq.1 (mem_closedBall_zero_iff.1 hq.2)
    · exact hst t w ht hw
  exact DFunLike.congr_fun (hU.eq h1 h2) v

/-- The affine identification of a box of width and height two with the cube is the identity in
the coordinates. -/
theorem boxToCubeLinear_two {T : TangleB (g + f) k} (hw : T.width = 2) (hh : T.height = 2)
    (v : ℝ × ℝ × ℝ) : boxToCubeLinear T v = !₂[v.1, v.2.1, v.2.2] := by
  ext i
  fin_cases i <;> simp [boxToCubeLinear, hw, hh]

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- Over the parameters where the tubes are straight the arcs are vertical and the framing is
`(0, -1, 0)` up to a positive factor and the velocity. -/
private theorem exists_frame_straight (h : IsSoftTubes S B K J) {c η : ℝ} (hη : 0 < η)
    (hη4 : η ≤ 1 / 4)
    (hst : ∀ a b t w, t ∈ Icc 0 η → ‖w‖ ≤ 3 / 2 →
      K a (endParam b (t, w)) = straightEnd c (a, b) (t, w))
    (a : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc 0 η ∪ Icc (1 - η) 1) :
    (deriv (S.arc (finSumFinEquiv a)) t).1 = 0 ∧ (deriv (S.arc (finSumFinEquiv a)) t).2.1 = 0 ∧
      ∃ p q : ℝ, 0 < p ∧ S.arcFrame (finSumFinEquiv a) t =
        p • (0, -1, 0) + q • deriv (S.arc (finSumFinEquiv a)) t := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
  obtain ⟨b, s, hs, hts⟩ : ∃ (b : Bool) (s : ℝ), s ∈ Icc 0 η ∧
      ((t, 0) : ℝ × ℂ) = endParam b (s, 0) := by
    rcases ht with ht | ht
    · exact ⟨false, t, ht, rfl⟩
    · exact ⟨true, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [endParam]⟩
  have hd : DifferentiableAt ℝ (K a) (endParam b (s, 0)) :=
    hts ▸ (h.arc_core a t ht01).1.self_of_nhds.differentiableAt (by simp)
  have hD := fderiv_straight hη (fun t w => hst a b t w) hs (by norm_num) hd
  rw [← hts] at hD
  set σ : ℝ := if b then -1 else 1
  have hσ : σ * σ = 1 := by cases b <;> simp [σ]
  have hv : fderiv ℝ (K a) (t, 0) (1, 0) = endLinear a b (c * σ, 0) := by
    rw [← hD (σ, 0), endParamLinear_apply]
    exact congrArg _ (Prod.ext hσ.symm rfl)
  have hn : fderiv ℝ (K a) (t, 0) (0, 1) = endLinear a b (0, 1) := by
    simpa [endParamLinear_apply] using hD (0, 1)
  rw [h.fderiv_arc a ht01, boxToCubeLinear_two h.width h.height] at hv
  obtain ⟨l, m, hl, hlm⟩ := h.fderiv_arc_framing a ht01
  rw [hn, boxToCubeLinear_two h.width h.height, boxToCubeLinear_two h.width h.height] at hlm
  have v0 := congrArg (fun x : Space => x 0) hv
  have v1 := congrArg (fun x : Space => x 1) hv
  have f0 := congrArg (fun x : Space => x 0) hlm
  have f1 := congrArg (fun x : Space => x 1) hlm
  have f2 := congrArg (fun x : Space => x 2) hlm
  simp [endLinear] at v0 v1 f0 f1 f2
  refine ⟨v0, v1, 1 / (12 * l), -m / l, by positivity, ?_⟩
  ext
  · simp [v0] at f0 ⊢
    exact f0.resolve_left hl.ne'
  · simp [v1] at f1 ⊢
    field_simp
    linarith
  · simp
    field_simp
    linarith

/-- Near the ends the framing becomes `(0, -1, 0)` by adding velocities and stretching. -/
private theorem exists_blackboard (h : IsSoftTubes S B K J) {c η : ℝ} (hη : 0 < η)
    (hη4 : η ≤ 1 / 4)
    (hst : ∀ a b t w, t ∈ Icc 0 η → ‖w‖ ≤ 3 / 2 →
      K a (endParam b (t, w)) = straightEnd c (a, b) (t, w)) :
    ∃ S' : FramedTangleB (g + f) k, S.FixedEndIsotopic S' ∧ IsSoftTubes S' B K J ∧
      S'.toTangleB.HasVerticalEnds ∧ S'.HasBlackboardEnds := by
  classical
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((η / 2 - t * (1 - t)) * (4 / η))
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul (contDiff_const.sub contDiff_id))).mul contDiff_const)
  have hχ0 : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc 0 η ∪ Icc (1 - η) 1 → χ t = 0 := by
    intro t ht hnot
    simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hnot
    have h1 := hnot.1 ht.1
    have h2 : t < 1 - η := by
      by_contra h'
      exact absurd ht.2 (not_le.2 (hnot.2 (not_lt.1 h')))
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    nlinarith
  have hχ1 : ∀ t ∈ Icc 0 (η / 4) ∪ Icc (1 - η / 4) 1, χ t = 1 := by
    intro t ht
    refine Real.smoothTransition.one_of_one_le ?_
    rw [mul_div, one_le_div hη]
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hχm : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let v : Fin (g + f) → ℝ → ℝ × ℝ × ℝ := fun i t =>
    (1 - χ t) • S.arcFrame i t + χ t • (0, -1, 0)
  have hcomb : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, 0 < l ∧
      v i t = l • S.arcFrame i t + r • deriv (S.arc i) t := by
    intro i t ht
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    by_cases hz : t ∈ Icc 0 η ∪ Icc (1 - η) 1
    · obtain ⟨-, -, p, q, hp, e⟩ := h.exists_frame_straight hη hη4 hst a hz
      refine ⟨1 - χ t + χ t / p, -(χ t * q / p), ?_, ?_⟩
      · rcases (hχm t).1.eq_or_lt with h0 | h0
        · rw [← h0]; norm_num
        · have := div_pos h0 hp
          linarith [(hχm t).2]
      · simp only [v, e, smul_add, smul_smul]
        rw [show χ t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (χ t / p * p) • (0, -1, 0) by
          rw [div_mul_cancel₀ _ hp.ne']]
        module
    · exact ⟨1, 0, one_pos, by simp [v, hχ0 t ht hz]⟩
  let S' : FramedTangleB (g + f) k :=
    { S with
      arcFrame := v
      arcFrame_not_tangent := fun i t ht r e => by
        obtain ⟨l, r', hl, hv⟩ := hcomb i t ht
        rw [hv] at e
        refine S.arcFrame_not_tangent i t ht ((r - r') / l) ?_
        have e2 : l • S.arcFrame i t = (r - r') • deriv (S.arc i) t := by
          rw [sub_smul, ← e]; abel
        rw [div_eq_inv_mul, mul_smul, ← e2, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
      arcFrame_zero := fun i => by
        simp [v, hχ1 0 (Or.inl ⟨le_rfl, by linarith⟩)]
      arcFrame_one := fun i => by
        simp [v, hχ1 1 (Or.inr ⟨by linarith, le_rfl⟩)]
      arcFrame_contDiff := fun i =>
        ((contDiff_const.sub hχs).smul (S.arcFrame_contDiff i)).add (hχs.smul contDiff_const) }
  have hiso : S.FixedEndIsotopic S' :=
    FramedTangleB.fixedEndIsotopic_of_eq_smul_add rfl hcomb fun j t => ⟨1, 0, one_pos, by simp [S']⟩
  refine ⟨S', hiso, { h with
    width := h.width, height := h.height, circle_core := h.circle_core,
    arc_core := fun a t ht => ?_ }, fun i => ⟨η, hη, fun t ht => ?_⟩,
    fun i => ⟨η / 4, by positivity, fun t ht => ?_⟩⟩
  · obtain ⟨hs, hc, C, D, hC, hD⟩ := h.arc_core a t ht
    obtain ⟨l, r, hl, hv⟩ := hcomb (finSumFinEquiv a) t ht
    refine ⟨hs, hc, C / l, D - C / l * r, div_pos hC hl, ?_⟩
    rw [hD]
    show C • boxToCubeLinear S.toTangleB _ + D • _ =
      (C / l) • boxToCubeLinear S.toTangleB (v _ t) + (D - C / l * r) • _
    rw [(hasDerivAt_boxToCube ((S.arc_contDiff _).differentiable (by simp) t)).deriv, hv]
    ext n
    fin_cases n <;> simp [boxToCubeLinear] <;> field_simp <;> ring
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨h1, h2, -⟩ := h.exists_frame_straight hη hη4 hst a ht
    exact ⟨h1, h2⟩
  · show (1 - χ t) • S.arcFrame i t + χ t • _ = _
    simp [hχ1 t ht]

end IsSoftTubes

/-- **A surgery presentation in the box of width and height two has normal tubes** with any small
speed, after an isotopy with fixed ends. -/
theorem exists_normalTubes {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) (hw : S.width = 2) (hh : S.height = 2) :
    ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, ∃ (S' : FramedTangleB (g + f) k)
      (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (η : ℝ),
      S.FixedEndIsotopic S' ∧ IsNormalTubes S' B K J c η := by
  obtain ⟨K₀, J₀, hT, hF⟩ := hS
  obtain ⟨c₀, hc₀, hends⟩ := (IsSoftTubes.of_areTubesOf hw hh hT hF).exists_straight_ends
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨S₁, K₁, δ, hiso, h₁, hδ, hst⟩ := hends c hc
  have hd : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have hst₁ : IsStraightNear K₁ c (min δ (1 / 4)) (min δ (1 / 4)) := fun a w t ht hw' =>
    hst a w t (ht.trans_le (min_le_left _ _)) (hw'.trans_le (min_le_left _ _))
  obtain ⟨K₂, J₂, h₂, hst₂, hKb, hJb⟩ := h₁.exists_immersed hst₁ hc.1 hd
    ((min_le_right _ _).trans_lt (by norm_num)) hd ((min_le_right _ _).trans (by norm_num))
  obtain ⟨K₃, J₃, η, h₃, hη, hη4, hcη, hst₃, hKg, hJg⟩ := h₂.exists_end_push hc.1 (half_pos hd)
    fun a w t ht hw' => hst₂ a w t ht (hw'.trans_le (by linarith))
  obtain ⟨S₂, hiso₂, h₄, hv, hb⟩ := h₃.exists_blackboard hη hη4 hst₃
  exact ⟨S₂, K₃, J₃, η, hiso.trans hiso₂,
    { soft := h₄
      vertical := hv
      blackboard := hb
      speed_pos := hc.1
      length_pos := hη
      length_le := hη4
      length_lt := hcη
      straight := hst₃
      arc_immersed := fun a t ht => by rw [(hKg a t ht).fderiv_eq]; exact hKb a t ht
      circle_immersed := fun j t => by rw [(hJg j t).fderiv_eq]; exact hJb j t }⟩

end FiniteTypeFoundations.RelativeKirby

end
