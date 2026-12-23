/-
After surgery on the edge from a leaf to a disk-leaf, the strand through the disk-leaf winds once
around the axis of the leaf.
-/
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Knot.CircleWinding

/-!
# The strand through the disk-leaf winds around the leaf

Surgery on the edge from a leaf to a disk-leaf, in the standard model `ℝ × ℂ`, is realised by the
surgery map `Clasper.claspSurgery` of the clasp.  The vertical axis runs through the hole of the
leaf and is not moved.  This file shows that the image of the vertical line over `26/5`, which
runs through the disk-leaf, winds once around the axis.

## Main definitions and results

* `Circle.angle_sub_eq_of_homotopy_loop`: a homotopy of closed curves in the circle keeps the
  increment of the angle over a period.
* `Clasper.claspSurgery_snd_ne_zero`: the surgery map carries no point off the axis and off the
  two cores to the axis.
* `Clasper.claspStrand`: the path in the plane traced by the strand through the disk-leaf after
  surgery.
* `Clasper.exists_angle_claspStrand`: seen from the axis, the direction of this path has a
  continuous angle which increases by `2π`.

## The computation

The line over `26/5` is closed to the loop `t ↦ stdFlip false (leafLoop t)` by an arc which the
surgery map does not move and which stays on the side `26/5 ≤ Re ζ` of the line.  The image of
this loop under the surgery map is homotopic, off the axis, to a parallel of the first core
(`Clasper.loopHomotopy`, `Clasper.claspSurgery_stdFlip_loopHomotopy_one`), a circle of radius
greater than `1` about the point `1` of the plane, which runs once around the origin.
-/

open scoped Manifold ContDiff Topology

namespace Circle

/-- A homotopy of closed curves in the circle keeps the increment of the angle over a period.
Here `F (u, ·)` is the curve at the time `u`, which takes the same value at `a` and at `b`; the
curve at the time `0` has the continuous angle function `β` and the curve at the time `1` the
continuous angle function `β'`. -/
theorem angle_sub_eq_of_homotopy_loop {F : ℝ × ℝ → Circle} (hF : Continuous F) {a b : ℝ}
    (hab : ∀ u, F (u, a) = F (u, b)) {β β' : ℝ → ℝ} (hβ : Continuous β) (hβ' : Continuous β')
    (hF0 : ∀ t, F (0, t) = exp (β t)) (hF1 : ∀ t, F (1, t) = exp (β' t)) :
    β b - β a = β' b - β' a := by
  obtain ⟨G, hG⟩ := exists_lift_plane ⟨F, hF⟩
  have hG' : ∀ p, exp (G p) = F p := hG
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add (f := fun u : ℝ => G (u, b))
    (g := fun u : ℝ => G (u, a)) (G.continuous.comp (continuous_id.prodMk continuous_const))
    (G.continuous.comp (continuous_id.prodMk continuous_const))
    (fun u => by rw [hG', hG', hab u])
  obtain ⟨n, hn⟩ := exists_int_forall_eq_add (f := fun t : ℝ => G (0, t)) (g := β)
    (G.continuous.comp (continuous_const.prodMk continuous_id)) hβ
    (fun t => by rw [hG', hF0])
  obtain ⟨n', hn'⟩ := exists_int_forall_eq_add (f := fun t : ℝ => G (1, t)) (g := β')
    (G.continuous.comp (continuous_const.prodMk continuous_id)) hβ'
    (fun t => by rw [hG', hF1])
  have e1 := hm 0
  have e2 := hm 1
  have e3 := hn a
  have e4 := hn b
  have e5 := hn' a
  have e6 := hn' b
  linarith

end Circle

noncomputable section

namespace Clasper

/-! ### The surgery map of the clasp and the axis of the leaf -/

/-- The union of the two chart domains of the edge from a leaf to a disk-leaf lies between the
heights `-1` and `1`. -/
theorem abs_fst_lt_one_of_mem_leafEdge_nhd {q : ℝ × ℂ}
    (hq : q ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) : |q.1| < 1 := by
  have hD : ∀ p ∈ diskLeafDomain, |p.1| < 1 := by
    rintro p (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  rcases hq with hq | ⟨p, hp, rfl⟩
  · exact hD q hq.1
  · rw [stdFlip_false_apply]
    exact hD p hp

/-- The union of the two chart domains of the edge from a leaf to a disk-leaf does not meet the
vertical axis, which runs through the hole of the leaf. -/
theorem snd_ne_zero_of_mem_leafEdge_nhd {q : ℝ × ℂ}
    (hq : q ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) : q.2 ≠ 0 := by
  rcases hq with hq | ⟨p, hp, rfl⟩
  · intro h0
    have h2 : (2 : ℝ) / 5 < ‖q.2‖ := hq.2
    rw [h0, norm_zero] at h2
    norm_num at h2
  · rw [stdFlip_false_apply]
    intro h0
    have h1 : p.2 = 26 / 5 := (sub_eq_zero.1 h0).symm
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
    · rw [h1] at h2
      norm_num at h2
    · rw [h1] at h3
      norm_num at h3

/-- The surgery map of the clasp fixes every point outside the two chart domains. -/
theorem claspSurgery_of_notMem_leafEdge_nhd {q : ℝ × ℂ}
    (hq : q ∉ leafDomain ∪ stdFlip false '' diskLeafDomain) : claspSurgery q = q := by
  obtain ⟨K, -, hK, hfix⟩ := exists_isCompact_claspSurgery_leafEdge_nhd
  exact hfix q fun h => hq (hK h)

/-- The two cores of the clasp lie in the two chart domains. -/
theorem claspCores_subset_leafEdge_nhd :
    claspCores ⊆ leafDomain ∪ stdFlip false '' diskLeafDomain := by
  intro q hq
  rcases mem_claspCores.1 hq with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1
  · exact Or.inr ⟨_, (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1.1, rfl⟩

/-- The surgery map of the clasp maps no point off the vertical axis and off the two cores to
the axis. -/
theorem claspSurgery_snd_ne_zero {q : ℝ × ℂ} (hq : q ∉ claspCores) (h0 : q.2 ≠ 0) :
    (claspSurgery q).2 ≠ 0 := by
  intro h
  have hy : claspSurgery q ∉ leafDomain ∪ stdFlip false '' diskLeafDomain := fun hy =>
    snd_ne_zero_of_mem_leafEdge_nhd hy h
  have h1 : claspSurgery (claspSurgery q) = claspSurgery q :=
    claspSurgery_of_notMem_leafEdge_nhd hy
  have h2 : claspSurgery q = q :=
    injOn_claspSurgery (fun hc => hy (claspCores_subset_leafEdge_nhd hc)) hq h1
  exact h0 (h2 ▸ h)

/-! ### The strand through the disk-leaf -/

/-- The vertical line over `26/5`, which runs through the disk-leaf, does not meet the two cores
of the clasp. -/
theorem strand_notMem_claspCores (h : ℝ) : ((h, 26 / 5) : ℝ × ℂ) ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · have h1 : (stdTube (t, 0)).2.re = 26 / 5 := by
      rw [ht]
      norm_num
    rw [(stdTube_coords t 0).2.1] at h1
    simp only [Complex.zero_re, zero_div, add_zero] at h1
    linarith [Real.cos_le_one t]
  · rw [stdFlip_false_apply] at ht
    have h0 : (stdTube (t, 0)).2 = 0 := by
      have h1 : (26 / 5 : ℂ) - (stdTube (t, 0)).2 = 26 / 5 := congrArg Prod.snd ht
      linear_combination -h1
    have h1 := (stdTube_coords t 0).2.1
    have h2 := (stdTube_coords t 0).2.2
    rw [h0] at h1 h2
    simp only [Complex.zero_re, Complex.zero_im, zero_div, add_zero] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The plane coordinate of the image under the surgery map of the clasp of the point at the
height `h` of the vertical line over `26/5`: the path in the plane traced by the strand through
the disk-leaf after surgery on the edge from a leaf to a disk-leaf. -/
def claspStrand (h : ℝ) : ℂ := (claspSurgery (h, 26 / 5)).2

/-- After surgery the strand through the disk-leaf does not meet the vertical axis. -/
theorem claspStrand_ne_zero (h : ℝ) : claspStrand h ≠ 0 :=
  claspSurgery_snd_ne_zero (strand_notMem_claspCores h) (by norm_num)

/-- The surgery map does not move the strand through the disk-leaf outside the heights between
`-1` and `1`. -/
theorem claspSurgery_strand_of_one_le_abs {h : ℝ} (hh : 1 ≤ |h|) :
    claspSurgery (h, 26 / 5) = (h, 26 / 5) :=
  claspSurgery_of_notMem_leafEdge_nhd fun hq =>
    absurd (abs_fst_lt_one_of_mem_leafEdge_nhd hq) (not_lt.2 hh)

/-- Outside the heights between `-1` and `1` the path of the strand stays at the point
`26/5`. -/
theorem claspStrand_of_one_le_abs {h : ℝ} (hh : 1 ≤ |h|) : claspStrand h = 26 / 5 := by
  rw [claspStrand, claspSurgery_strand_of_one_le_abs hh]

/-- The direction of a positive real number is `1`. -/
theorem dir_ofReal_of_pos {r : ℝ} (hr : 0 < r) : Jordan.dir (r : ℂ) = 1 := by
  have h := Jordan.dir_ofReal_mul hr 1
  rwa [Circle.coe_one, mul_one] at h

/-- The angle of the circle `t ↦ 1 + R e^{i(t + π)}` of radius `R > 1` about the point `1`
increases by `2π` over a period: the circle runs once around the origin. -/
theorem angle_add_two_pi_sub_of_circle {R : ℝ} (hR : 1 < R) {g : ℝ → ℝ} (hg : Continuous g)
    (hexp : ∀ t : ℝ, Jordan.dir
      (1 + (R : ℂ) * Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I)) = Circle.exp (g t))
    (a : ℝ) : g (a + 2 * Real.pi) - g a = 2 * Real.pi := by
  have hne : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t : ℝ,
      (s : ℂ) + (R : ℂ) * Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro s hs0 hs1 t h
    have h1 : (R : ℂ) * Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) = -(s : ℂ) :=
      eq_neg_of_add_eq_zero_right h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0] at h2
    linarith
  have hF : Continuous fun p : ℝ × ℝ => Jordan.dir ((Real.smoothTransition p.1 : ℂ) +
      (R : ℂ) * Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * Complex.I)) :=
    Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun p =>
      hne _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) _
  have key := Circle.angle_sub_eq_of_homotopy_loop hF (a := a) (b := a + 2 * Real.pi)
    (fun u => by
      have e : ((a + 2 * Real.pi + Real.pi : ℝ) : ℂ) * Complex.I =
          ((a + Real.pi : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast
        ring
      simp only [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
    (β := fun t => t + Real.pi) (β' := g) (by fun_prop) hg
    (fun t => by
      simp only [Real.smoothTransition.zero, Complex.ofReal_zero, zero_add]
      rw [← Circle.coe_exp]
      exact Jordan.dir_ofReal_mul (by linarith) _)
    (fun t => by
      simp only [Real.smoothTransition.one, Complex.ofReal_one]
      exact hexp t)
  linarith

/-- **The strand through the disk-leaf winds once around the leaf.**  After surgery on the edge
from a leaf to a disk-leaf, realised by the surgery map of the clasp, the strand through the
disk-leaf avoids the vertical axis, which runs through the hole of the leaf, and its direction
seen from the axis has a continuous angle that increases by `2π` from the height `-1` to the
height `1`: the strand runs once around the axis. -/
theorem exists_angle_claspStrand :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ h, Jordan.dir (claspStrand h) = Circle.exp (θ h)) ∧
      θ 1 - θ (-1) = 2 * Real.pi := by
  have hσ : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2) :=
    contDiff_stdFlip_false.comp (contDiff_loopHomotopy contDiff_smoothTransition_fst _)
  have hcore : ∀ p : ℝ × ℝ,
      stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2) ∉ claspCores :=
    fun p => stdFlip_loopHomotopy_notMem_claspCores (hσ p.1).1 (hσ p.1).2 (by norm_num)
      (by norm_num) p.2
  set Λ : ℝ × ℝ → ℂ := fun p =>
    (claspSurgery (stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2))).2
    with hΛ
  have hΛc : Continuous Λ :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := claspSurgery) (smoothPosAt_claspSurgery (hcore p)).1.continuousAt
        hin.continuous.continuousAt)
  have hΛ0 : ∀ p, Λ p ≠ 0 := fun p => claspSurgery_snd_ne_zero (hcore p) fun h0 => by
    have h1 := le_stdFlip_loopHomotopy_snd_re (hσ p.1).1 (hσ p.1).2
      (by norm_num : (0 : ℝ) < 1 / 8000) (by norm_num) p.2
    rw [h0] at h1
    norm_num at h1
  have hF : Continuous fun p => Jordan.dir (Λ p) :=
    Jordan.continuousOn_dir.comp_continuous hΛc hΛ0
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane ⟨_, hF⟩
  have hG' : ∀ p, Circle.exp (G p) = Jordan.dir (Λ p) := hG
  have hΛzero : ∀ t, Λ (0, t) = (claspSurgery (stdFlip false (leafLoop t))).2 := fun t => by
    simp only [hΛ, Real.smoothTransition.zero, loopHomotopy_zero]
  have hΛone : ∀ t : ℝ, Λ (1, t) = 1 + (((2 + 1 / 80 / 20 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) := fun t => by
    simp only [hΛ, Real.smoothTransition.one, claspSurgery_stdFlip_loopHomotopy_one]
    unfold claspParallel stdTube
    simp only [Complex.ofReal_re]
  have hper : ∀ u t, Λ (u, t + 2 * Real.pi) = Λ (u, t) := fun u t => by
    simp only [hΛ]
    rw [loopHomotopy_periodic _ _ t]
  have hθc : ∀ u : ℝ, Continuous fun t : ℝ => G (u, t) := fun u =>
    G.continuous.comp (continuous_const.prodMk continuous_id)
  -- over a period the angle increases by `2π`
  have hinc : G (0, -(Real.pi / 6) + 2 * Real.pi) - G (0, -(Real.pi / 6)) = 2 * Real.pi := by
    have key := Circle.angle_sub_eq_of_homotopy_loop hF (a := -(Real.pi / 6))
      (b := -(Real.pi / 6) + 2 * Real.pi) (fun u => by rw [hper])
      (β := fun t => G (0, t)) (β' := fun t => G (1, t)) (hθc 0) (hθc 1)
      (fun t => (hG' (0, t)).symm) (fun t => (hG' (1, t)).symm)
    rw [key]
    exact angle_add_two_pi_sub_of_circle (R := 2 + 1 / 80 / 20) (by norm_num) (hθc 1)
      (fun t => by rw [hG', hΛone]) _
  -- on the rest of the period the curve is fixed by the surgery map, real and positive
  have hclose : ∀ t, Real.pi / 6 ≤ t → t ≤ 2 * Real.pi - Real.pi / 6 →
      Jordan.dir (Λ (0, t)) = 1 := by
    intro t h1 h2
    have hc0 : Real.cos t ≤ Real.cos (Real.pi / 6) := by
      rcases le_total t Real.pi with ht | ht
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ht h1
      · rw [← Real.cos_two_pi_sub t]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have hc6 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / 6)
      rw [Real.sin_pi_div_six] at this
      linarith
    have hc6pos : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hfix : claspSurgery (stdFlip false (leafLoop t)) = stdFlip false (leafLoop t) := by
      refine claspSurgery_of_notMem_leafEdge_nhd fun hq => ?_
      rcases lt_or_ge (Real.cos t) (1 / 2) with hc | hc
      · have hmem : leafLoop t ∈ diskLeafDomain := by
          rcases hq with hq | ⟨p, hp, hpq⟩
          · exact absurd hq.1 (stdFlip_leafLoop_notMem t)
          · have h3 := congrArg (stdFlip false) hpq
            rw [stdFlip_false_involutive, stdFlip_false_involutive] at h3
            exact h3 ▸ hp
        have h0 := leafLoop_snd_eq_zero_of_mem hmem
        have h3 := norm_leafLoop_snd t
        rw [h0, norm_zero] at h3
        have h4 := expNegInvGlue.pos_of_pos (show 0 < 1 / 2 - Real.cos t by linarith)
        linarith
      · have habs := abs_fst_lt_one_of_mem_leafEdge_nhd hq
        rw [stdFlip_false_apply] at habs
        have habs' : |2 * Real.sin t| < 1 := habs
        rw [abs_lt] at habs'
        have e1 := Real.sin_sq_add_cos_sq t
        have hs : Real.sin t ^ 2 < 1 / 4 := by nlinarith [habs'.1, habs'.2]
        nlinarith [mul_nonneg (sub_nonneg.2 hc0)
          (by linarith : 0 ≤ Real.cos (Real.pi / 6) + Real.cos t)]
    have hre : (26 / 5 - (leafLoop t).2 : ℂ) =
        ((26 / 5 + 10 * expNegInvGlue (1 / 2 - Real.cos t) : ℝ) : ℂ) := by
      rw [leafLoop_snd]
      push_cast
      ring
    rw [hΛzero, hfix, stdFlip_false_apply]
    show Jordan.dir (26 / 5 - (leafLoop t).2) = 1
    rw [hre]
    exact dir_ofReal_of_pos (by
      have := expNegInvGlue.nonneg (1 / 2 - Real.cos t)
      linarith)
  have hconst : G (0, 2 * Real.pi - Real.pi / 6) = G (0, Real.pi / 6) := by
    have hcl : Continuous fun t : ℝ =>
        max (Real.pi / 6) (min (2 * Real.pi - Real.pi / 6) t) := by fun_prop
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add
      (f := fun t : ℝ => G (0, max (Real.pi / 6) (min (2 * Real.pi - Real.pi / 6) t)))
      (g := fun _ : ℝ => (0 : ℝ)) ((hθc 0).comp hcl) continuous_const
      (fun t => by
        rw [hG', hclose _ (le_max_left _ _)
          (max_le (by linarith [Real.pi_pos]) (min_le_left _ _))]
        simp)
    have h1 := hm (Real.pi / 6)
    have h2 := hm (2 * Real.pi - Real.pi / 6)
    have e1 : max (Real.pi / 6) (min (2 * Real.pi - Real.pi / 6) (Real.pi / 6)) =
        Real.pi / 6 := by
      rw [min_eq_right (by linarith [Real.pi_pos]), max_self]
    have e2 : max (Real.pi / 6)
        (min (2 * Real.pi - Real.pi / 6) (2 * Real.pi - Real.pi / 6)) =
        2 * Real.pi - Real.pi / 6 := by
      rw [min_self, max_eq_right (by linarith [Real.pi_pos])]
    simp only [e1] at h1
    simp only [e2] at h2
    linarith
  -- the strand, parametrised by its height
  have hstrand : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → Λ (0, Real.arcsin (y / 2)) = claspStrand y := by
    intro y hy1 hy2
    have hcos : 1 / 2 ≤ Real.cos (Real.arcsin (y / 2)) := by
      rw [Real.cos_arcsin]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    rw [hΛzero, leafLoop_of_half_le_cos hcos, Real.sin_arcsin (by linarith) (by linarith),
      stdFlip_false_apply]
    show (claspSurgery (2 * (y / 2), 26 / 5 - 0)).2 = claspStrand y
    rw [sub_zero, mul_div_cancel₀ y (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have hclamp : ∀ h : ℝ, claspStrand (max (-1) (min 1 h)) = claspStrand h := by
    intro h
    rcases le_or_gt h (-1) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, claspStrand_of_one_le_abs (by simp),
        claspStrand_of_one_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
    · rcases le_or_gt h 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1.le]
      · rw [min_eq_left h2.le, max_eq_right (by norm_num), claspStrand_of_one_le_abs (by simp),
          claspStrand_of_one_le_abs (by rw [abs_of_pos (by linarith)]; linarith)]
  refine ⟨fun h => G (0, Real.arcsin (max (-1) (min 1 h) / 2)),
    (hθc 0).comp (Real.continuous_arcsin.comp
      ((continuous_const.max (continuous_const.min continuous_id)).div_const 2)),
    fun h => ?_, ?_⟩
  · rw [hG', hstrand _ (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _)), hclamp]
  · have ha : Real.arcsin (1 / 2) = Real.pi / 6 :=
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have e1 : max (-1 : ℝ) (min 1 1) / 2 = 1 / 2 := by norm_num
    have e2 : max (-1 : ℝ) (min 1 (-1)) / 2 = -(1 / 2) := by norm_num
    simp only [e1, e2, Real.arcsin_neg, ha]
    have e3 : -(Real.pi / 6) + 2 * Real.pi = 2 * Real.pi - Real.pi / 6 := by ring
    rw [e3] at hinc
    linarith

end Clasper
