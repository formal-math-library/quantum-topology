/-
A map to the circle on the overlap of two open subsets of a ball is a quotient of maps on them.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Splitting a map to the circle

Let `U` and `V` be open and cover a closed ball.  A map `f` to the circle on `U ∩ V` glues the
two trivial line bundles to one on the ball.  It is the image of a continuous family of projections
of `ℂ × ℂ`, and such a family has a fixed unit section: one carries a vector out along the radii in
small steps, projecting each time.  So `f` is `h / g` with `g` and `h` maps to the circle on `U`
and `V`.

## Main results

* `LowDimensionalTopology.Tower.exists_fixed_section`: the section.
* `LowDimensionalTopology.Tower.exists_circle_splitting`: the splitting.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **A fixed section.**  A continuous family of idempotent homogeneous maps over a closed ball
fixes a nowhere zero section if it fixes a non-zero vector over the centre. -/
theorem exists_fixed_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {R : ℝ} (hR : 0 ≤ R) {π : closedBall (0 : E) R → F → F}
    (hπ : Continuous fun p : closedBall (0 : E) R × F => π p.1 p.2)
    (hsmul : ∀ x (c : ℝ) w, π x (c • w) = c • π x w) (hidem : ∀ x w, π x (π x w) = π x w)
    {w₀ : F} (hw₀ : w₀ ≠ 0) (hfix : π ⟨0, mem_closedBall_self hR⟩ w₀ = w₀) :
    ∃ w : C(closedBall (0 : E) R, F), ∀ x, π x (w x) = w x ∧ w x ≠ 0 := by
  have hX : CompactSpace (closedBall (0 : E) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hS : CompactSpace (sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hu := CompactSpace.uniformContinuous_of_continuous (α := closedBall (0 : E) R ×
    sphere (0 : F) 1) (hπ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hu 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hR hδ.le) hN
  -- the radial contraction in `k` of `N` steps
  have hmem : ∀ (k : ℕ) (x : closedBall (0 : E) R),
      (min (k : ℝ) N / N) • x.1 ∈ closedBall (0 : E) R := fun k x => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (mem_closedBall_zero_iff.1 x.2)
    rw [div_le_one hN0]
    exact min_le_right _ _
  let c : ℕ → C(closedBall (0 : E) R, closedBall (0 : E) R) := fun k =>
    ⟨fun x => ⟨_, hmem k x⟩, by fun_prop⟩
  have key : ∀ k, ∃ w : C(closedBall (0 : E) R, F), ∀ x, π (c k x) (w x) = w x ∧ ‖w x‖ = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousMap.const _ (‖w₀‖⁻¹ • w₀), fun x => ?_⟩
      have h0 : c 0 x = ⟨0, mem_closedBall_self hR⟩ := Subtype.ext (by simp [c])
      exact ⟨by rw [h0, ContinuousMap.const_apply, hsmul, hfix],
        norm_smul_inv_norm hw₀⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      have hne : ∀ x, π (c (k + 1) x) (w x) ≠ 0 := fun x h0 => by
        have hd : dist (c (k + 1) x) (c k x) < δ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          show ‖(min ((k + 1 : ℕ) : ℝ) N / N) • x.1 - (min (k : ℝ) N / N) • x.1‖ < δ
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hN0]
          have h1 : |min ((k + 1 : ℕ) : ℝ) N - min (k : ℝ) N| ≤ 1 :=
            (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
          calc |min ((k + 1 : ℕ) : ℝ) N - min (k : ℝ) N| / N * ‖x.1‖ ≤ 1 / N * R := by
                gcongr
                exact mem_closedBall_zero_iff.1 x.2
            _ < δ := by
                rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hN0, mul_comm]
                exact (div_lt_iff₀ hδ).1 hN
        have h := hclose (a := (c (k + 1) x, ⟨w x, mem_sphere_zero_iff_norm.2 (hw x).2⟩))
          (b := (c k x, ⟨w x, mem_sphere_zero_iff_norm.2 (hw x).2⟩))
          (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd)
        simp only [Function.comp_apply, h0, (hw x).1, dist_zero_left, (hw x).2] at h
        exact lt_irrefl 1 h
      have hc : Continuous fun x => π (c (k + 1) x) (w x) :=
        hπ.comp ((c (k + 1)).continuous.prodMk w.continuous)
      refine ⟨⟨fun x => ‖π (c (k + 1) x) (w x)‖⁻¹ • π (c (k + 1) x) (w x),
        (hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hc⟩, fun x => ⟨?_, ?_⟩⟩
      · simp only [ContinuousMap.coe_mk, hsmul, hidem]
      · exact norm_smul_inv_norm (hne x)
  obtain ⟨w, hw⟩ := key N
  refine ⟨w, fun x => ?_⟩
  have hcN : c N x = x := Subtype.ext (by simp [c, div_self hN0.ne'])
  have h := hw x
  rw [hcN] at h
  exact ⟨h.1, norm_ne_zero_iff.1 (h.2.symm ▸ one_ne_zero)⟩

/-- A function which is zero off an open set is continuous if it is continuous on the set and
bounded by a continuous function that vanishes off it. -/
theorem continuous_of_bound {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] {W : Set X}
    (hW : IsOpen W) {F₀ : X → F} (hin : ContinuousOn F₀ W) {b : X → ℝ} (hb : Continuous b)
    (hle : ∀ x, ‖F₀ x‖ ≤ b x) (hzero : ∀ x ∉ W, b x = 0) : Continuous F₀ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ W
  · exact hin.continuousAt (hW.mem_nhds hx)
  · have h0 : F₀ x = 0 := norm_le_zero_iff.1 (hzero x hx ▸ hle x)
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm hle (hzero x hx ▸ hb.continuousAt.tendsto)

/-- A non-zero complex function gives a map to the circle. -/
def phase {X : Type*} [TopologicalSpace X] (s : C(X, ℂ)) (hs : ∀ x, s x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨(‖s x‖ : ℂ)⁻¹ * s x, mem_sphere_zero_iff_norm.2 (by simp [hs x])⟩,
    ((Complex.continuous_ofReal.comp s.continuous.norm).inv₀ fun x => by simp [hs x]).mul
      s.continuous |>.subtype_mk _⟩

/-- **Splitting.**  A map to the circle on the overlap of two open sets that cover a closed ball
is a quotient of maps to the circle on the two sets. -/
theorem exists_circle_splitting {R : ℝ} (hR : 0 ≤ R) {U V : Set (closedBall (0 : E) R)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (f : C(↥(U ∩ V), Circle)) :
    ∃ (g : C(U, Circle)) (h : C(V, Circle)), ∀ x : ↥(U ∩ V),
      h ⟨x.1, x.2.2⟩ = f x * g ⟨x.1, x.2.1⟩ := by
  classical
  obtain ⟨θ, hθU, hθV, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hV.isClosed_compl (disjoint_left.2 fun x hx hx' => by
      rcases hUV.symm ▸ mem_univ x with h | h
      exacts [hx h, hx' h])
  set a : closedBall (0 : E) R → ℝ := fun x => Real.sin (Real.pi / 2 * θ x) with ha
  set b : closedBall (0 : E) R → ℝ := fun x => Real.cos (Real.pi / 2 * θ x) with hb
  have hac : Continuous a := by simp only [ha]; fun_prop
  have hbc : Continuous b := by simp only [hb]; fun_prop
  have haU : ∀ x ∉ U, a x = 0 := fun x hx => by simp [ha, hθU hx]
  have hbV : ∀ x ∉ V, b x = 0 := fun x hx => by simp [hb, hθV hx]
  have hab : ∀ x, (a x : ℂ) ^ 2 + (b x : ℂ) ^ 2 = 1 := fun x => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    simp [ha, hb]
  -- the overlap map, off the overlap arbitrary
  let F : closedBall (0 : E) R → Circle := fun x => if h : x ∈ U ∩ V then f ⟨x, h⟩ else 1
  have hFc : ContinuousOn (fun x => (F x : ℂ)) (U ∩ V) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).congr fun x =>
      (congrArg Subtype.val (show F x.1 = f x from dif_pos x.2)).symm
  set B : closedBall (0 : E) R → ℂ := fun x => (a x : ℂ) * b x * conj (F x : ℂ) with hB
  have hBc : Continuous B := by
    refine continuous_of_bound (hU.inter hV) ?_ ((hac.mul hbc).abs)
      (fun x => by simp [hB, abs_mul, Circle.norm_coe]) fun x hx => ?_
    · exact ((Complex.continuous_ofReal.comp hac).mul
        (Complex.continuous_ofReal.comp hbc)).continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn hFc)
    · rcases not_and_or.1 hx with h | h
      · simp [haU x h]
      · simp [hbV x h]
  have hF1 : ∀ x, (F x : ℂ) * conj (F x : ℂ) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  -- the projection to the line
  let π : closedBall (0 : E) R → ℂ × ℂ → ℂ × ℂ := fun x w =>
    ((a x : ℂ) ^ 2 * w.1 + B x * w.2, conj (B x) * w.1 + (b x : ℂ) ^ 2 * w.2)
  have hidem : ∀ x w, π x (π x w) = π x w := fun x w => by
    simp only [π, hB, map_mul, Complex.conj_ofReal, Complex.conj_conj, Prod.mk.injEq]
    constructor
    · linear_combination ((a x : ℂ) ^ 2 * w.1 + (a x : ℂ) * b x * conj (F x : ℂ) * w.2) * hab x +
        (a x : ℂ) ^ 2 * (b x : ℂ) ^ 2 * w.1 * hF1 x
    · linear_combination ((a x : ℂ) * b x * (F x : ℂ) * w.1 + (b x : ℂ) ^ 2 * w.2) * hab x +
        (a x : ℂ) ^ 2 * (b x : ℂ) ^ 2 * w.2 * hF1 x
  obtain ⟨w₀, hw₀, hfix⟩ : ∃ w₀, w₀ ≠ 0 ∧ π ⟨0, mem_closedBall_self hR⟩ w₀ = w₀ := by
    set o : closedBall (0 : E) R := ⟨0, mem_closedBall_self hR⟩
    by_cases h : π o (1, 0) = 0
    · refine ⟨π o (0, 1), fun h' => ?_, hidem _ _⟩
      have h1 : (a o : ℂ) ^ 2 = 0 := by simpa [π] using congrArg Prod.fst h
      have h2 : (b o : ℂ) ^ 2 = 0 := by simpa [π] using congrArg Prod.snd h'
      simpa [h1, h2] using hab o
    · exact ⟨_, h, hidem _ _⟩
  obtain ⟨w, hw⟩ := exists_fixed_section hR (π := π)
    (by
      simp only [π]
      fun_prop)
    (fun x c v => by simp [π, mul_left_comm]) hidem hw₀ hfix
  -- the coordinates of the section in the two frames
  set s : closedBall (0 : E) R → ℂ := fun x =>
    (a x : ℂ) * (w x).1 + (b x : ℂ) * conj (F x : ℂ) * (w x).2 with hs
  set t : closedBall (0 : E) R → ℂ := fun x =>
    (a x : ℂ) * (F x : ℂ) * (w x).1 + (b x : ℂ) * (w x).2 with ht
  have hts : ∀ x, t x = (F x : ℂ) * s x := fun x => by
    simp only [hs, ht]
    linear_combination -(b x : ℂ) * (w x).2 * hF1 x
  have hs0 : ∀ x, s x ≠ 0 := fun x h0 => by
    obtain ⟨hw1, hw2⟩ := hw x
    refine hw2 ?_
    rw [← hw1]
    refine Prod.ext ?_ ?_
    · show (a x : ℂ) ^ 2 * _ + B x * _ = 0
      simp only [hB]
      linear_combination (a x : ℂ) * h0
    · show conj (B x) * _ + (b x : ℂ) ^ 2 * _ = 0
      simp only [hB, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      linear_combination (b x : ℂ) * (F x : ℂ) * h0 - (b x : ℂ) ^ 2 * (w x).2 * hF1 x
  have hsc : ContinuousOn s U := by
    refine (((Complex.continuous_ofReal.comp hac).mul
      (continuous_fst.comp w.continuous)).continuousOn).add (ContinuousOn.mul ?_
      (continuous_snd.comp w.continuous).continuousOn)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_bound (W := Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val) ?_
      ((hbc.comp continuous_subtype_val).abs) (fun x => by simp [domRestrict, Circle.norm_coe])
      fun x hx => by simp [hbV x.1 hx]
    exact ((Complex.continuous_ofReal.comp hbc).comp continuous_subtype_val).continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn (hFc.comp continuous_subtype_val.continuousOn
        fun x hx => ⟨x.2, hx⟩))
  have htc : ContinuousOn t V := by
    refine (ContinuousOn.mul ?_ (continuous_fst.comp w.continuous).continuousOn).add
      (((Complex.continuous_ofReal.comp hbc).mul
        (continuous_snd.comp w.continuous)).continuousOn)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_bound (W := Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) ?_
      ((hac.comp continuous_subtype_val).abs) (fun x => by simp [domRestrict, Circle.norm_coe])
      fun x hx => by simp [haU x.1 hx]
    exact ((Complex.continuous_ofReal.comp hac).comp continuous_subtype_val).continuousOn.mul
      (hFc.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩)
  refine ⟨phase ⟨_, hsc.domRestrict⟩ fun x => hs0 x,
    phase ⟨_, htc.domRestrict⟩ fun x => by
      show t x ≠ 0
      rw [hts]
      exact mul_ne_zero (Circle.coe_ne_zero _) (hs0 x), fun x => Circle.ext ?_⟩
  have hF : F x = f x := dif_pos x.2
  show (‖t x‖ : ℂ)⁻¹ * t x = (f x : ℂ) * ((‖s x‖ : ℂ)⁻¹ * s x)
  rw [hts, norm_mul, Circle.norm_coe, one_mul, hF]
  ring

end LowDimensionalTopology.Tower
