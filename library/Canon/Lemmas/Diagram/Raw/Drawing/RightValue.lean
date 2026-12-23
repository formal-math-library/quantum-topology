/-
The region on the right of a drawn curve at a parameter where it is simple.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap

/-!
# The region on the right of a curve

At a simple parameter point, run through forwards or backwards, the winding numbers about the
parts take one value just to the right of the curve.  It is the same along a simple stretch and in
all directions to the right; along the arc of a dart it is the value on the side of the dart.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.PartData.rightValue`;
* `Diagram.RawPD.ComplexDrawing.PartData.rightValue_eq_of_simple`,
  `Diagram.RawPD.ComplexDrawing.PartData.rightValue_dart`,
  `Diagram.RawPD.ComplexDrawing.PartData.rightValue_free`,
  `Diagram.RawPD.ComplexDrawing.PartData.rightValue_mem`;
* `Diagram.RawPD.ComplexDrawing.PartData.rightValue_free_pair`: the two sides of a free curve.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing.PartData

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {ι : Type} {L : ℕ}
  (M : A.PartData ι L)

/-- The winding numbers about the parts just to the right of the curve `i` at `t`, run through
with the sign `s`. -/
def rightValue (i : Fin k) (t s : ℝ) : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ :=
  Classical.epsilon fun v => ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (∀ p, A.curve i t + ε * -(s * A.velocity i t * Complex.I) ∉ M.partSet p) ∧
    (fun p => M.partWinding p (A.curve i t + ε * -(s * A.velocity i t * Complex.I))) = v

/-- The value on the right is attained at the points just to the right. -/
theorem eventually_rightValue {i : Fin k} {t s : ℝ} (hs : A.IsSimple i t) (hs0 : s ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ p, A.curve i t + ε * -(s * A.velocity i t * Complex.I) ∉ M.partSet p) ∧
      (fun p => M.partWinding p (A.curve i t + ε * -(s * A.velocity i t * Complex.I))) =
        M.rightValue i t s := by
  classical
  have h : ∃ v, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ p, A.curve i t + ε * -(s * A.velocity i t * Complex.I) ∉ M.partSet p) ∧
      (fun p => M.partWinding p (A.curve i t + ε * -(s * A.velocity i t * Complex.I))) = v := by
    have hw : cross (A.velocity i t) (-(s * A.velocity i t * Complex.I)) ≠ 0 := by
      rw [cross_neg_right, neg_ne_zero, mul_comm (s : ℂ), mul_assoc, cross_mul_self_left]
      refine mul_ne_zero (Complex.normSq_pos.2 (A.velocity_ne_zero i t)).ne' ?_
      simpa using hs0
    obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ := A.exists_thin_region hs hw
    have hmem : ∀ ε ∈ Ioo 0 R,
        A.curve i t + ε * -(s * A.velocity i t * Complex.I) ∈ T := fun ε hε =>
      hT t (by simpa using hη) _ (by simpa using hη) ε hε
    have hoff : ∀ p, Disjoint T (M.partSet p) := fun p =>
      disjoint_left.2 fun q hq hq' => hTsub hq (M.partSet_subset_support p hq')
    refine ⟨fun p => M.partWinding p
      (A.curve i t + (R / 2 : ℝ) * -(s * A.velocity i t * Complex.I)), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact ⟨fun p hp => (hoff p).le_bot ⟨hmem ε hε, hp⟩, M.partWinding_eq_of_isPreconnected hTpre
      hoff (hmem ε hε) (hmem _ ⟨by linarith, half_lt_self hR⟩)⟩
  exact Classical.epsilon_spec h

/-- **One value along a simple stretch**, and in every direction to the right. -/
theorem eventually_eq_rightValue {i : Fin k} {a b : ℝ} (hs : ∀ u ∈ Ioo a b, A.IsSimple i u)
    {t t' s : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) (hs0 : s ≠ 0) {w : ℂ}
    (hw : cross (s * A.velocity i t') w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ p, A.curve i t' + ε * w ∉ M.partSet p) ∧
      (fun p => M.partWinding p (A.curve i t' + ε * w)) = M.rightValue i t s := by
  refine eventually_mem_iff_of_simple (A := A)
    (s := {q | (∀ p, q ∉ M.partSet p) ∧ (fun p => M.partWinding p q) = M.rightValue i t s})
    hs (fun S hS hsub x hx y hy hxs => ?_) (σ := -s) ht ht' ?_ ?_
    (M.eventually_rightValue (hs t ht) hs0)
  · have hd : ∀ p, Disjoint S (M.partSet p) := fun p =>
      disjoint_left.2 fun q hq hq' => hsub hq (M.partSet_subset_support p hq')
    exact ⟨fun p h => (hd p).le_bot ⟨hy, h⟩,
      (M.partWinding_eq_of_isPreconnected hS hd hy hx).trans hxs.2⟩
  · rw [cross_neg_right, mul_comm (s : ℂ), mul_assoc, cross_mul_self_left]
    have h1 : ((s : ℂ) * Complex.I).im = s := by simp
    rw [h1]
    nlinarith [Complex.normSq_pos.2 (A.velocity_ne_zero i t), mul_self_pos.2 hs0]
  · rw [cross_real_mul_left] at hw
    linarith

/-- The value on the right is the same along a simple stretch. -/
theorem rightValue_eq_of_simple {i : Fin k} {a b : ℝ} (hs : ∀ u ∈ Ioo a b, A.IsSimple i u)
    {t t' s s' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) (hss : 0 < s * s') :
    M.rightValue i t' s' = M.rightValue i t s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hss
  have hs0' : s' ≠ 0 := fun h => by simp [h] at hss
  have hw : cross (s * A.velocity i t') (-(s' * A.velocity i t' * Complex.I)) < 0 := by
    rw [cross_real_mul_left, cross_neg_right, mul_comm (s' : ℂ), mul_assoc, cross_mul_self_left]
    have h1 : ((s' : ℂ) * Complex.I).im = s' := by simp
    rw [h1]
    nlinarith [mul_pos hss (Complex.normSq_pos.2 (A.velocity_ne_zero i t'))]
  obtain ⟨ε, h1, h2⟩ := ((M.eventually_eq_rightValue hs ht ht' hs0 hw).and
    (M.eventually_rightValue (hs t' ht') hs0')).exists
  exact h2.2.symm.trans h1.2

/-- The value on the right at another parameter of the same point. -/
theorem rightValue_eq_of_sameParam {i j : Fin k} {t u : ℝ} (h : SameParam i j t u) (s : ℝ) :
    M.rightValue i t s = M.rightValue j u s := by
  unfold rightValue
  rw [A.curve_eq_of_sameParam h, A.velocity_eq_of_sameParam h]

variable [Finite ι]

/-- The value on the right is that of a region. -/
theorem rightValue_mem [DecidableEq ι] {i : Fin k} {t s : ℝ} (hs : A.IsSimple i t) (hs0 : s ≠ 0) :
    M.rightValue i t s ∈ M.values := by
  obtain ⟨ε, h1, h2⟩ := (M.eventually_rightValue hs hs0).exists
  rw [← h2]
  exact M.partWinding_mem_values h1

/-- Along the arc of a dart it is the value on the side of the dart. -/
theorem rightValue_dart [DecidableEq ι] (d : P.Dart) {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) :
    M.rightValue (A.comp d) (A.par d + o.sgn d * θ) (o.sgn d) = M.sideValue d := by
  have hs := A.isSimple_arc d hθ
  have hs0 : o.sgn d ≠ 0 := fun h => by
    have := o.sgn_mul_self d
    simp [h] at this
  have hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ))
      (-(o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ) * Complex.I)) < 0 := by
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
    exact Complex.normSq_pos.2
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hs0) (A.velocity_ne_zero _ _))
  obtain ⟨ε, h1, h2⟩ := ((M.eventually_partWinding_eq_sideValue hθ hw).and
    (M.eventually_rightValue hs hs0)).exists
  exact h2.2.symm.trans (funext h1.2)

open Classical in
/-- The sides of a free curve, run through backwards: the left of the curve. -/
theorem rightValue_free [DecidableEq ι] (j : Fin L) :
    M.rightValue (M.free j) 0 (-1) =
      if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free j) 0 + ε * (A.velocity (M.free j) 0 * Complex.I) ∈
        Jordan.inside (M.loopSet j)
      then M.innerValue j else M.outerValue j := by
  have hw : cross (A.velocity (M.free j) 0) (A.velocity (M.free j) 0 * Complex.I) ≠ 0 := by
    rw [cross_mul_self_left, Complex.I_im, mul_one]
    exact (Complex.normSq_pos.2 (A.velocity_ne_zero _ _)).ne'
  have he : -(((-1 : ℝ) : ℂ) * A.velocity (M.free j) 0 * Complex.I) =
      A.velocity (M.free j) 0 * Complex.I := by push_cast; ring
  obtain ⟨ε, h1, h2⟩ := ((M.eventually_partWinding_eq_ite j 0 hw).and
    (M.eventually_rightValue (M.isSimple_free j 0) (s := -1) (by norm_num))).exists
  rw [he] at h2
  exact h2.2.symm.trans h1.2

/-- **The two sides of a free curve**: the regions on its right and on its left are the inner and
the outer one. -/
theorem rightValue_free_pair [DecidableEq ι] (j : Fin L) (t : ℝ) {s : ℝ} (hs0 : s ≠ 0) :
    s(M.rightValue (M.free j) t s, M.rightValue (M.free j) t (-s)) =
      s(M.innerValue j, M.outerValue j) := by
  set v := A.velocity (M.free j) t with hv
  set w := -((s : ℂ) * v * Complex.I) with hw
  set p := A.curve (M.free j) t with hp
  have hsim := M.isSimple_free j t
  have hv0 : v ≠ 0 := A.velocity_ne_zero _ _
  have hcr : cross v w ≠ 0 := by
    rw [hw, cross_neg_right, neg_ne_zero, mul_comm (s : ℂ), mul_assoc, cross_mul_self_left]
    exact mul_ne_zero (Complex.normSq_pos.2 hv0).ne' (by simpa using hs0)
  -- the points near `p` are displaced points of the curve
  obtain ⟨ηp, hηp, Rp, hRp, Tp, hTp, hTp', hTpm⟩ := A.exists_thin_region hsim hcr
  obtain ⟨ηm, hηm, Rm, hRm, Tm, hTm, hTm', hTmm⟩ :=
    A.exists_thin_region hsim (w₁ := -w) (by rwa [cross_neg_right, neg_ne_zero])
  have hg := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (A.hasDerivAt (M.free j)))
    ((A.continuous_velocity (M.free j)).continuousAt (x := t))
  set f : ℝ × ℝ → ℂ := fun q => A.curve (M.free j) q.1 + q.2 • w
  have hf : HasStrictFDerivAt f (((1 : ℝ →L[ℝ] ℝ).smulRight v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      + ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w)) (t, 0) :=
    (hg.hasStrictFDerivAt.comp (f := Prod.fst) (t, (0 : ℝ)) hasStrictFDerivAt_fst).add
      (hasStrictFDerivAt_snd.smul_const w)
  have hsurj : LinearMap.range ((((1 : ℝ →L[ℝ] ℝ).smulRight v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      + ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) : ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    refine ⟨(cross z w / cross v w, cross v z / cross v w), ?_⟩
    have hcr' : v.re * w.im - v.im * w.re ≠ 0 := hcr
    show (cross z w / cross v w) • v + (cross v z / cross v w) • w = z
    refine Complex.ext ?_ ?_ <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        cross]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hcr']
      ring
  have hnhds : f '' {q | |q.1 - t| < min ηp ηm ∧ |q.2| < min Rp Rm} ∈ 𝓝 p := by
    have hm := hf.map_nhds_eq_of_surj hsurj
    rw [show f (t, 0) = p by simp [f, hp]] at hm
    rw [← hm]
    refine image_mem_map ?_
    have h1 : IsOpen {q : ℝ × ℝ | |q.1 - t| < min ηp ηm} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {q : ℝ × ℝ | |q.2| < min Rp Rm} := isOpen_lt (by fun_prop) continuous_const
    refine IsOpen.mem_nhds (h1.inter h2) ?_
    simp [hηp, hηm, hRp, hRm]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  -- such a point off the drawing has one of the two values on the sides
  have key : ∀ q, dist q p < δ → (∀ i, q ∉ M.partSet i) →
      (fun i => M.partWinding i q) = M.rightValue (M.free j) t s ∨
        (fun i => M.partWinding i q) = M.rightValue (M.free j) t (-s) := by
    intro q hq hoff
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hball hq
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0
    · refine .inr ?_
      obtain ⟨ε, h1, h2⟩ := ((M.eventually_rightValue hsim (neg_ne_zero.2 hs0)).and
        (Ioo_mem_nhdsGT hRm)).exists
      rw [← h1.2]
      have e : -(((-s : ℝ) : ℂ) * v * Complex.I) = -w := by rw [hw]; push_cast; ring
      refine M.partWinding_eq_of_isPreconnected hTm
        (fun i => disjoint_left.2 fun y hy hy' => hTm' hy (M.partSet_subset_support i hy')) ?_ ?_
      · have := hTmm a (lt_of_lt_of_le ha (min_le_right _ _)) (-w) (by simpa using hηm) (-b)
          ⟨neg_pos.2 hb0, lt_of_le_of_lt (neg_le_abs b) (lt_of_lt_of_le hb (min_le_right _ _))⟩
        simpa [f] using this
      · rw [e]
        exact hTmm t (by simpa using hηm) _ (by simpa using hηm) ε h2
    · exact absurd (show f (a, 0) ∈ M.partSet (.inr j) from ⟨a, by simp [f]⟩) (hoff _)
    · refine .inl ?_
      obtain ⟨ε, h1, h2⟩ := ((M.eventually_rightValue hsim hs0).and
        (Ioo_mem_nhdsGT hRp)).exists
      rw [← h1.2]
      refine M.partWinding_eq_of_isPreconnected hTp
        (fun i => disjoint_left.2 fun y hy hy' => hTp' hy (M.partSet_subset_support i hy')) ?_ ?_
      · have := hTpm a (lt_of_lt_of_le ha (min_le_left _ _)) w (by simpa using hηp) b
          ⟨hb0, lt_of_le_of_lt (le_abs_self b) (lt_of_lt_of_le hb (min_le_left _ _))⟩
        simpa [f] using this
      · exact hTpm t (by simpa using hηp) _ (by rw [← hw, sub_self, norm_zero]; exact hηp) ε h2
  obtain ⟨q, hq, -, hoff, hin⟩ := M.exists_dist_lt_partWinding_eq_innerValue j t hδ
  obtain ⟨q', hq', -, hoff', hout⟩ := M.exists_dist_lt_partWinding_eq_outerValue j t hδ
  have hne := M.innerValue_ne_outerValue j
  rcases key q hq hoff with h1 | h1 <;> rcases key q' hq' hoff' with h2 | h2 <;>
    rw [funext hin] at h1 <;> rw [funext hout] at h2 <;> rw [h1, h2] at hne ⊢
  all_goals first | exact absurd rfl hne | exact Sym2.eq_swap

end Diagram.RawPD.ComplexDrawing.PartData

end
