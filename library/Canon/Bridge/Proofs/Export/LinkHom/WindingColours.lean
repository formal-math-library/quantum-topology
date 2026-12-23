/-
The winding colour of a frame is its colour on the left.
-/
import Canon.Bridge.Proofs.Export.LinkHom.WindingReading
import Canon.Export.LinkHom.WindingColour
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction

/-!
# The winding colour is the colour on the left

The winding numbers of the components of a diagram are those of the shadow of the link of period
one, so the parity on the left of the shadow is the one on the left of the diagram.

## Main results

* `Export.isWindingColour_leftColour`: the colour on the left of a frame is a winding colour;
* `Export.IsWindingColour.eq_leftColour`: there is no other.
-/

noncomputable section

open Set Filter Real
open scoped Topology
open Diagram (coordPairL)

namespace Export

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)

/-- The curve of a component seen from a point, as a complex loop of period one. -/
theorem view_eq (i : Fin F.n) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Canon.toComplex (F.link.toPeriodOne.shadow i t) - Canon.toComplex (coordPairL q) =
      Canon.toComplex (coordPairL (F.diagram i (2 * π * t) - q)) := by
  rw [F.shadow_eq, map_sub, map_sub]

/-- A point off the shadow is one off the diagram. -/
theorem forall_shadow_ne_iff (i : Fin F.n) (q : EuclideanSpace ℝ (Fin 2)) :
    (∀ t, F.link.toPeriodOne.shadow i t ≠ coordPairL q) ↔ ∀ t, F.diagram i t ≠ q := by
  refine ⟨fun h t e => h (t / (2 * π)) ?_, fun h t e => h _ (Diagram.coordPairL_injective
    ((F.shadow_eq i t).symm.trans e))⟩
  rw [F.shadow_eq, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), e]

/-- The winding number of a component is the winding of its shadow. -/
theorem isWindingNumber_iff {i : Fin F.n} {q : EuclideanSpace ℝ (Fin 2)} {k : ℤ} :
    IsWindingNumber F.diagram i q k ↔
      (∀ t, F.diagram i t ≠ q) ∧ F.link.toPeriodOne.shadowWinding i (coordPairL q) = k := by
  refine and_congr_right fun hq => ?_
  have hlog := Canon.Link.hasLogShift_shadowWinding (L := F.link.toPeriodOne) i
    ((forall_shadow_ne_iff F i q).2 hq)
  set m := F.link.toPeriodOne.shadowWinding i (coordPairL q)
  obtain ⟨Θ, hΘc, hΘe, hΘp⟩ := hlog
  have hper : ∀ t, F.diagram i (2 * π * (t / (2 * π))) = F.diagram i t := fun t => by
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  have hdir : ∀ t, F.diagram i t - q = ‖F.diagram i t - q‖ •
      !₂[Real.cos (Θ (t / (2 * π))).im, Real.sin (Θ (t / (2 * π))).im] := by
    intro t
    set v := F.diagram i t - q with hv
    have he : Complex.exp (Θ (t / (2 * π))) = Canon.toComplex (coordPairL v) := by
      refine (hΘe _).trans ((view_eq F i q _).trans ?_)
      rw [hper]
    have h0 := congrArg Complex.re he
    have h1 := congrArg Complex.im he
    simp only [Complex.exp_re, Complex.exp_im, Canon.toComplex_re, Canon.toComplex_im,
      Diagram.coordPairL_apply] at h0 h1
    have hn : ‖v‖ = Real.exp (Θ (t / (2 * π))).re := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← h0, ← h1, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq (Real.exp_pos _).le]
    ext j
    rw [hn]
    fin_cases j <;> simp [← h0, ← h1]
  have hend : (Θ (2 * π / (2 * π))).im = (Θ (0 / (2 * π))).im + 2 * π * m := by
    have h := congrArg Complex.im (hΘp 0)
    rw [zero_add] at h
    rw [div_self (by positivity : (2 * π) ≠ 0), zero_div, h]
    simp [mul_comm]
  constructor
  · rintro ⟨θ, hθc, hθ, hθe⟩
    have hint : ∀ t, ∃ l : ℤ, θ t - (Θ (t / (2 * π))).im = l * (2 * π) := by
      intro t
      have hne : ‖F.diagram i t - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq t))
      have h := smul_right_injective _ hne ((hθ t).symm.trans (hdir t))
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      simp at h0 h1
      obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
      exact ⟨l, by rw [hl]; ring⟩
    choose l hl using hint
    have hconst : l (2 * π) = l 0 := by
      have hc : Continuous fun t => (l t : ℝ) := by
        have : (fun t => (l t : ℝ)) = fun t => (θ t - (Θ (t / (2 * π))).im) / (2 * π) := by
          funext t; rw [hl]; field_simp
        rw [this]; fun_prop
      exact PreconnectedSpace.constant (α := ℝ) inferInstance
        (Int.isClosedEmbedding_coe_real.continuous_iff.2 hc)
    have h1 := hl (2 * π)
    rw [hconst, ← hl 0, hθe, hend] at h1
    have h2 : (k : ℝ) = m := by
      have : (2 * π) * ((k : ℝ) - m) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    exact_mod_cast h2.symm
  · rintro rfl
    exact ⟨fun t => (Θ (t / (2 * π))).im, by fun_prop, hdir, hend⟩

/-- The point to the left of the shadow is the left point of the diagram. -/
theorem shadow_add_turnLeft (i : Fin F.n) (t h : ℝ) :
    F.link.toPeriodOne.shadow i t + h • Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) t) =
      coordPairL (leftPoint F.diagram i (2 * π * t) (2 * π * h)) := by
  have hd : deriv (F.link.toPeriodOne.shadow i) t =
      (2 * π) • coordPairL (deriv (F.diagram i) (2 * π * t)) := by
    have h1 : HasDerivAt (fun s => F.diagram i (2 * π * s))
        ((2 * π) • deriv (F.diagram i) (2 * π * t)) t :=
      ((F.diagram.contDiff i).differentiable (by simp) _).hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * π))
    have h2 := (coordPairL.hasFDerivAt.comp_hasDerivAt t h1)
    rw [map_smul] at h2
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => F.shadow_eq i s)).deriv
  rw [hd, F.shadow_eq, leftPoint, map_add, map_smul]
  congr 1
  simp [Canon.Link.turnLeft, Diagram.coordPairL_apply, Prod.ext_iff]
  constructor <;> ring

/-- A parity on the left of the diagram is that on the left of the shadow. -/
theorem leftOdd_eq_of_isLeftParity {i : Fin F.n} {t : ℝ} {b : Bool}
    (hb : IsLeftParity F.diagram i (2 * π * t) b) : F.link.toPeriodOne.leftOdd i t = b := by
  refine Canon.Link.leftOdd_eq ?_
  have hm : Tendsto (fun h : ℝ => 2 * π * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) =>
      show 0 < 2 * π * h by positivity⟩
    exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [hm.eventually hb] with h hh
  obtain ⟨w, hw, hodd⟩ := hh
  rw [shadow_add_turnLeft]
  unfold Canon.Link.windingOdd
  have e : ∑ j : Fin F.n, F.link.toPeriodOne.shadowWinding j
      (coordPairL (leftPoint F.diagram i (2 * π * t) (2 * π * h))) = ∑ j, w j :=
    Finset.sum_congr rfl fun j _ => ((isWindingNumber_iff F).1 (hw j)).2
  show decide (Odd (∑ j : Fin F.n, F.link.toPeriodOne.shadowWinding j
      (coordPairL (leftPoint F.diagram i (2 * π * t) (2 * π * h))))) = b
  rw [e]
  cases b
  · exact decide_eq_false fun h => by simpa using hodd.2 h
  · exact decide_eq_true (hodd.1 rfl)

/-- Away from crossings the diagram has a parity on the left, that of the shadow. -/
theorem isLeftParity_leftOdd {i : Fin F.n} {t : ℝ}
    (hs : ¬F.link.toPeriodOne.IsDoublePoint (i, t)) :
    IsLeftParity F.diagram i (2 * π * t) (F.link.toPeriodOne.leftOdd i t) := by
  have hgen := F.toDrawing.generic
  have h := Canon.Link.eventually_windingOdd_of_crosses hgen hs
    (c := fun h => F.link.toPeriodOne.shadow i t +
      h • Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) t))
    (c₀ := Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) t))
    (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) t))).const_add
          (F.link.toPeriodOne.shadow i t))
    (by simp) (Canon.Link.planeCross_turnLeft_pos (hgen.immersed i t))
  have hm : Tendsto (fun h : ℝ => h / (2 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) =>
      show 0 < h / (2 * π) by positivity⟩
    exact ((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hm.eventually h] with h hh
  obtain ⟨⟨hoff, hodd⟩, -⟩ := hh
  rw [shadow_add_turnLeft, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at hoff hodd
  refine ⟨fun j => F.link.toPeriodOne.shadowWinding j
    (coordPairL (leftPoint F.diagram i (2 * π * t) h)), fun j => (isWindingNumber_iff F).2
      ⟨(forall_shadow_ne_iff F j _).1 (hoff j), rfl⟩, ?_⟩
  rw [← hodd]
  exact decide_eq_true_iff

/-- Short shifts of a parameter, read with period one. -/
theorem tendsto_div_two_pi :
    Tendsto (fun a : ℝ => a / (2 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) =>
    show 0 < h / (2 * π) by positivity⟩
  exact ((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- **The colour on the left of a frame is a winding colour.** -/
theorem isWindingColour_leftColour :
    IsWindingColour F fun q => F.leftColour ((X.1.codeDartPoint X.2).symm q) := by
  refine ⟨fun d => ?_, fun l t => ?_⟩
  · set t₀ := F.par d / (2 * π) with ht₀
    obtain ⟨v, hv⟩ := Canon.Link.exists_eventually_leftOdd_eq (L := F.link.toPeriodOne)
      F.toDrawing.generic (F.comp d) t₀ (X.2.out d)
    have hcol := leftColour_dart_eq F d hv
    have hne : ∀ᶠ a in 𝓝[>] (0 : ℝ), ¬F.link.toPeriodOne.IsDoublePoint
        (F.comp d, if X.2.out d then t₀ + a else t₀ - a) := by
      refine (show Tendsto (fun a : ℝ => if X.2.out d then t₀ + a else t₀ - a) (𝓝[>] 0)
        (𝓝[≠] t₀) from tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩).eventually
          (F.toDrawing.eventually_not_isDoublePoint (F.comp d) t₀)
      · have : Continuous fun a : ℝ => if X.2.out d then t₀ + a else t₀ - a := by
          cases X.2.out d <;> simp <;> fun_prop
        exact (this.tendsto' 0 t₀ (by simp)).mono_left nhdsWithin_le_nhds
      · refine eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_
        cases X.2.out d <;> simp <;> linarith
    filter_upwards [tendsto_div_two_pi.eventually (hv.and hne)] with a ⟨hva, hna⟩
    have he : (if X.2.out d then F.par d + a else F.par d - a) =
        2 * π * (if X.2.out d then t₀ + a / (2 * π) else t₀ - a / (2 * π)) := by
      rw [ht₀]
      cases X.2.out d <;> simp <;> field_simp
    rw [he]
    exact cast (congrArg _ (hva.trans hcol.symm)) (isLeftParity_leftOdd F hna)
  · have hfree : ¬F.link.toPeriodOne.IsDoublePoint ((F.loop l).1, t / (2 * π)) :=
      F.toDrawing.not_isDoublePoint_free l _
    have h := isLeftParity_leftOdd F hfree
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), ← leftColour_loop_eq F l] at h
    exact h

/-- **The winding colour of a frame is its colour on the left.** -/
theorem IsWindingColour.eq_leftColour {k : ClarkMorrisonWalker.CodePoint X → Bool}
    (hk : IsWindingColour F k) :
    k = fun q => F.leftColour ((X.1.codeDartPoint X.2).symm q) := by
  funext q
  rcases q with d | l
  · refine (leftColour_dart_eq F d ?_).symm
    have hm : Tendsto (fun a : ℝ => 2 * π * a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) =>
        show 0 < 2 * π * h by positivity⟩
      exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [hm.eventually (hk.1 d)] with a ha
    refine leftOdd_eq_of_isLeftParity F (cast (congrArg
      (fun u => IsLeftParity F.diagram (F.comp d) u (k (Sum.inl d))) ?_) ha)
    cases X.2.out d <;> simp <;> field_simp
  · refine Eq.trans ?_ (leftColour_loop_eq F l 0).symm
    exact (leftOdd_eq_of_isLeftParity F (hk.2 l _)).symm

end Export

end
