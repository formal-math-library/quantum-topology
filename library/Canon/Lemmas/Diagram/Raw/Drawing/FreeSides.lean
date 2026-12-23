/-
The two sides of a free curve of a drawing, and of one that appears when a bigon is removed.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.BigonChange
import Canon.Lemmas.Diagram.Raw.Drawing.StraightStretch

/-!
# The sides of a free curve

Close to a simple point of a curve every point off the drawing is on one of the two sides.  So at
every point of a free curve the two sides are in the two regions next to it, and the left one is
the same all along.  When a bigon is removed, an arc outside the set that has come to lie on a
free curve has on its two sides the regions that go to the two next to that curve.

## Main results

* `Diagram.RawPD.ComplexDrawing.eventually_mem_or_mem`: the two sides fill a neighbourhood.
* `Diagram.RawPD.ComplexDrawing.PartData.eq_sides_of_free`: the sides of a free curve.
* `Diagram.RawPD.ComplexDrawing.BigonChange.regionMap_free_sides`: the sides of a curve that has
  lost its crossings.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- A set that contains with a point its component off the drawing and contains one side of a
simple point, together with one that contains the other side, fill a neighbourhood of the point
off the drawing. -/
theorem eventually_mem_or_mem {i : Fin k} {t : ℝ} (hs : A.IsSimple i t) {w : ℂ}
    (hw : cross (A.velocity i t) w ≠ 0) {s s' : Set ℂ}
    (hcomp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ → ∀ x ∈ S, ∀ y ∈ S, x ∈ s → y ∈ s)
    (hcomp' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ →
      ∀ x ∈ S, ∀ y ∈ S, x ∈ s' → y ∈ s')
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * w ∈ s)
    (h' : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * (-w) ∈ s') :
    ∀ᶠ q in 𝓝 (A.curve i t), q ∉ A.support → q ∈ s ∨ q ∈ s' := by
  obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ := A.exists_thin_region hs hw
  obtain ⟨η', hη', R', hR', T', hTpre', hTsub', hT'⟩ :=
    A.exists_thin_region hs (w₁ := -w) (by rw [cross_neg_right]; exact neg_ne_zero.2 hw)
  set p := A.curve i t
  set c := cross w (A.velocity i t)
  have hc : c ≠ 0 := by
    simp only [c]
    rw [cross_swap]
    exact neg_ne_zero.2 hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (by rw [cross_eq_im]; simp)
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set ρ := min R R' * ‖w‖ / 2
  have hρ : 0 < ρ := div_pos (mul_pos (lt_min hR hR') hnw) two_pos
  let f : ℂ → ℝ → ℝ := fun q u => cross w (A.curve i u - q)
  have hf : ∀ q, Continuous (f q) := fun q => by
    simp only [f, cross_eq_im]
    exact Complex.continuous_im.comp (continuous_const.mul ((A.continuous_curve i).sub
      continuous_const))
  have hder : HasDerivAt (f p) c t := by
    have h1 := ((A.hasDerivAt i t).sub_const p).const_mul (starRingEnd ℂ w)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have he : f p = Complex.imCLM ∘ fun u => starRingEnd ℂ w * (A.curve i u - p) :=
      funext fun u => cross_eq_im _ _
    rw [he, show c = Complex.imCLM (starRingEnd ℂ w * A.velocity i t) from cross_eq_im _ _]
    exact h2
  have hfp : f p t = 0 := by simp [f, p, cross_eq_im]
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuous_iff.1 (A.continuous_curve i) t ρ hρ
  obtain ⟨δ₁, hδ₁, hsign⟩ : ∃ δ₁ > 0, ∀ u, |u - t| < δ₁ → u ≠ t → 0 < c * ((u - t) * f p u) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).const_mul c
    have h2 : ∀ᶠ u in 𝓝[≠] t, 0 < c * slope (f p) t u :=
      h1.eventually (lt_mem_nhds (mul_self_pos.2 hc))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
    obtain ⟨δ₁, hδ₁, h2⟩ := h2
    refine ⟨δ₁, hδ₁, fun u hu hne => ?_⟩
    have h3 := h2 (y := u) (by rwa [Real.dist_eq]) hne
    rw [slope_def_field, hfp, sub_zero] at h3
    have h4 : c * ((u - t) * f p u) = (u - t) ^ 2 * (c * (f p u / (u - t))) := by
      field_simp [sub_ne_zero.2 hne]
    rw [h4]
    exact mul_pos (by positivity [sub_ne_zero.2 hne]) h3
  set δ := min (min η η') (min δ₀ δ₁) / 2 with hδdef
  have hδ : 0 < δ := div_pos (lt_min (lt_min hη hη') (lt_min hδ₀ hδ₁)) two_pos
  have hδη : δ < η ∧ δ < η' ∧ δ < δ₀ ∧ δ < δ₁ := by
    have := min_le_left (min η η') (min δ₀ δ₁)
    have := min_le_right (min η η') (min δ₀ δ₁)
    have := min_le_left η η'
    have := min_le_right η η'
    have := min_le_left δ₀ δ₁
    have := min_le_right δ₀ δ₁
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hplus : 0 < c * f p (t + δ) := by
    have := hsign (t + δ) (by rw [add_sub_cancel_left, abs_of_pos hδ]; exact hδη.2.2.2)
      (by linarith)
    rw [add_sub_cancel_left, mul_left_comm] at this
    exact (mul_pos_iff_of_pos_left hδ).1 this
  have hminus : c * f p (t - δ) < 0 := by
    have := hsign (t - δ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδη.2.2.2)
      (by linarith)
    rw [sub_sub_cancel_left, neg_mul, mul_neg, neg_pos, mul_left_comm] at this
    exact neg_of_mul_neg_right this hδ.le
  have hcont : ∀ u, Continuous fun q => c * f q u := fun u => by
    simp only [f, cross_eq_im]
    fun_prop
  filter_upwards [((hcont (t + δ)).tendsto p).eventually (lt_mem_nhds hplus),
    ((hcont (t - δ)).tendsto p).eventually (gt_mem_nhds hminus),
    Metric.ball_mem_nhds p hρ] with q hq₁ hq₂ hqd hq
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Icc (t - δ) (t + δ), c * f q u = 0 :=
    intermediate_value_Icc (by linarith) ((continuous_const.mul (hf q)).continuousOn)
      ⟨hq₂.le, hq₁.le⟩
  have hfu : f q u = 0 := (mul_eq_zero.1 hu0).resolve_left hc
  set lam := ((A.curve i u - q) / w).re
  have hz : A.curve i u - q = lam * w := by
    have h1 : A.curve i u - q = w * ((A.curve i u - q) / w) := by field_simp
    have h2 : f q u = cross w (A.curve i u - q) := rfl
    rw [h1, cross_mul_self_left, hfu, eq_comm, mul_eq_zero] at h2
    have him := h2.resolve_left (Complex.normSq_pos.2 hw0).ne'
    calc A.curve i u - q = w * ((A.curve i u - q) / w) := h1
      _ = w * (lam : ℂ) := congrArg (w * ·) (Complex.ext rfl (by simpa using him))
      _ = lam * w := mul_comm _ _
  have hlam0 : lam ≠ 0 := fun h0 => hq (by
    rw [h0, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hz
    exact hz ▸ A.curve_mem_support i u)
  have habs : |u - t| ≤ δ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlamR : |lam| < min R R' := by
    have h1 : ‖A.curve i u - q‖ < 2 * ρ := by
      have h2 := hclose u (by rw [Real.dist_eq]; linarith [hδη.2.2.1])
      rw [Metric.mem_ball, dist_eq_norm] at hqd
      rw [dist_eq_norm] at h2
      have := norm_sub_le_norm_sub_add_norm_sub (A.curve i u) p q
      rw [norm_sub_rev p q] at this
      linarith
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, show 2 * ρ = min R R' * ‖w‖ by
      simp only [ρ]; ring] at h1
    exact lt_of_mul_lt_mul_right h1 hnw.le
  have hqe : q = A.curve i u + (-lam : ℝ) * w := by
    rw [Complex.ofReal_neg, neg_mul, ← hz]
    ring
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  · left
    obtain ⟨ε, hε, hεI⟩ := (h.and (Ioo_mem_nhdsGT hR)).exists
    refine hcomp T hTpre hTsub _ (hT t (by simpa using hη) w (by simpa using hη) ε hεI) q ?_ hε
    rw [hqe]
    refine hT u (by linarith [hδη.1]) w (by simpa using hη) _ ⟨neg_pos.2 hneg, ?_⟩
    rw [← abs_of_neg hneg]
    exact hlamR.trans_le (min_le_left _ _)
  · right
    obtain ⟨ε, hε, hεI⟩ := (h'.and (Ioo_mem_nhdsGT hR')).exists
    refine hcomp' T' hTpre' hTsub' _
      (hT' t (by simpa using hη') (-w) (by simpa using hη') ε hεI) q ?_ hε
    rw [hqe, Complex.ofReal_neg, neg_mul, ← mul_neg]
    refine hT' u (by linarith [hδη.2.1]) (-w) (by simpa using hη') _ ⟨hpos, ?_⟩
    rw [← abs_of_pos hpos]
    exact hlamR.trans_le (min_le_right _ _)

namespace PartData

variable {ι : Type} [DecidableEq ι] [Finite ι] {L : ℕ} (M : A.PartData ι L)

omit [DecidableEq ι] [Finite ι] in
/-- The points off the parts with given winding numbers contain with a point its component off
the drawing. -/
theorem mem_of_partWinding_eq (v : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) :
    ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ → ∀ x ∈ S, ∀ y ∈ S,
      x ∈ {q | (∀ p, q ∉ M.partSet p) ∧ (fun p => M.partWinding p q) = v} →
        y ∈ {q | (∀ p, q ∉ M.partSet p) ∧ (fun p => M.partWinding p q) = v} := by
  intro S hS hsub x hx y hy hxs
  have hd : ∀ p, Disjoint S (M.partSet p) := fun p =>
    disjoint_left.2 fun q hq hq' => hsub hq (M.partSet_subset_support p hq')
  exact ⟨fun p h => (hd p).le_bot ⟨hy, h⟩,
    (M.partWinding_eq_of_isPreconnected hS hd hy hx).trans hxs.2⟩

open Classical in
/-- **The sides of a free curve**: at every point they are the two regions next to it, and the
left one is the one on the left at the parameter zero. -/
theorem eq_sides_of_free (hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i) (j : Fin L)
    {t : ℝ} {w : ℂ} (hw : 0 < cross (A.velocity (M.free j) t) w)
    {vR vL : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ}
    (hR : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ p, A.curve (M.free j) t + ε * (-w) ∉ M.partSet p) ∧
      (fun p => M.partWinding p (A.curve (M.free j) t + ε * (-w))) = vR)
    (hL : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ p, A.curve (M.free j) t + ε * w ∉ M.partSet p) ∧
      (fun p => M.partWinding p (A.curve (M.free j) t + ε * w)) = vL) :
    s(vR, vL) = s(M.innerValue j, M.outerValue j) ∧
      vL = if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) 0 +
          ε * (A.velocity (M.free j) 0 * Complex.I) ∈ Jordan.inside (M.loopSet j)
        then M.innerValue j else M.outerValue j := by
  constructor
  · have hnear := eventually_mem_or_mem (M.isSimple_free j t) hw.ne'
      (M.mem_of_partWinding_eq vL) (M.mem_of_partWinding_eq vR) hL hR
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have key : ∀ q, dist q (A.curve (M.free j) t) < δ → (∀ p, q ∉ M.partSet p) →
        (fun p => M.partWinding p q) = vR ∨ (fun p => M.partWinding p q) = vL := by
      intro q hd hoff
      have hsupp : q ∉ A.support := fun ⟨i, u, hu⟩ =>
        let ⟨p, hp⟩ := M.curve_mem_partSet hcov i u
        hoff p (hu ▸ hp)
      rcases hball hd hsupp with h | h
      exacts [.inr h.2, .inl h.2]
    obtain ⟨q, hq, -, hqoff, hqv⟩ := M.exists_dist_lt_partWinding_eq_innerValue j t hδ
    obtain ⟨q', hq', -, hqoff', hqv'⟩ := M.exists_dist_lt_partWinding_eq_outerValue j t hδ
    have hne := M.innerValue_ne_outerValue j
    rcases key q hq hqoff with h | h <;> rcases key q' hq' hqoff' with h' | h' <;>
      rw [funext hqv] at h <;> rw [funext hqv'] at h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']
    · rw [h, h', Sym2.eq_swap]
    · exact absurd (h.trans h'.symm) hne
  · have h0 : 0 < cross (A.velocity (M.free j) 0) (A.velocity (M.free j) 0 * Complex.I) := by
      rw [cross_mul_self_left, Complex.I_im, mul_one]
      exact Complex.normSq_pos.2 (A.velocity_ne_zero _ _)
    have hmove := eventually_mem_iff_of_simple (A := A) (i := M.free j)
      (a := min 0 t - 1) (b := max 0 t + 1) (fun u _ => M.isSimple_free j u)
      (M.mem_of_partWinding_eq _) (σ := 1) (t := 0) (t' := t)
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
      ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
      (by rwa [one_mul]) (by rwa [one_mul]) (M.eventually_partWinding_eq_ite j 0 h0.ne')
    obtain ⟨ε, hε, hε'⟩ := (hL.and hmove).exists
    exact hε.2.symm.trans hε'.2

end PartData

variable {P' : RawPD} {o' : P'.Orientation} {k' : ℕ} {B : P'.ComplexDrawing o' k'}
  {ι ι' : Type} [DecidableEq ι] [Finite ι] [DecidableEq ι'] [Finite ι'] {L L' : ℕ}

open Classical in
/-- **The sides of a curve that has lost its crossings.** -/
theorem BigonChange.regionMap_free_sides (W : BigonChange A B) (M : A.PartData ι L)
    (M' : B.PartData ι' L') (hcov : ∀ i, (∃ d, B.comp d = i) ∨ ∃ j, M'.free j = i)
    {g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ)}
    (hg : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ W.K → (∀ p, x ∉ M'.partSet p) ∧
      g (fun p => M.partWinding p x) = fun p => M'.partWinding p x)
    {j : Fin L'} {d : P.Dart} (hj : M'.free j = W.component (A.comp d)) (hd : o.out d = true)
    (hesc : ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ W.K) :
    s(g (M.sideValue d), g (M.sideValue (P.edge d))) = s(M'.innerValue j, M'.outerValue j) ∧
      g (M.sideValue (P.edge d)) = if ∀ᶠ ε : ℝ in 𝓝[>] 0, B.curve (M'.free j) 0 +
          ε * (B.velocity (M'.free j) 0 * Complex.I) ∈ Jordan.inside (M'.loopSet j)
        then M'.innerValue j else M'.outerValue j := by
  obtain ⟨θ, hθ, hout⟩ := hesc
  have hcl := W.isCompact.isClosed
  set t := A.par d + o.sgn d * θ
  set v := A.velocity (A.comp d) t
  have hs : o.sgn d = 1 := o.sgn_of_out hd
  have hpt : B.curve (M'.free j) t = A.arcPoint d θ := by
    rw [hj]; exact W.agree _ _ (.inl hout)
  have hvel : B.velocity (M'.free j) t = v := by
    rw [hj]; exact velocity_eq_of_agree hcl (fun u hu => W.agree _ u (.inl hu)) hout
  have hv : 0 < cross v (v * Complex.I) := by
    rw [cross_mul_self_left, Complex.I_im, mul_one]
    exact Complex.normSq_pos.2 (A.velocity_ne_zero _ _)
  have hθ' : A.len d - θ ∈ Ioo 0 (A.len (P.edge d)) := by
    rw [A.len_edge]; constructor <;> linarith [hθ.1, hθ.2]
  have hR := M.eventually_eq_regionMap M' hcl hg hθ hout (w := -(v * Complex.I)) (by
    rw [hs, Complex.ofReal_one, one_mul, cross_neg_right]
    rw [show A.velocity (A.comp d) (A.par d + 1 * θ) = v by simp only [v, t, hs]]
    linarith)
  have hL := M.eventually_eq_regionMap M' hcl hg hθ' (w := v * Complex.I)
    (by rwa [A.arcPoint_edge]) (by
      rw [← A.velocity_eq_of_sameParam (A.sameParam_arc d θ), o.sgn_edge, hs, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_mul, cross_neg_left]
      rw [show A.velocity (A.comp d) (A.par d + 1 * θ) = v by simp only [v, t, hs]]
      linarith)
  rw [A.arcPoint_edge, ← hpt] at hL
  rw [← hpt] at hR
  exact M'.eq_sides_of_free hcov j (w := v * Complex.I) (by rw [hvel]; exact hv) hR hL

end Diagram.RawPD.ComplexDrawing

end
