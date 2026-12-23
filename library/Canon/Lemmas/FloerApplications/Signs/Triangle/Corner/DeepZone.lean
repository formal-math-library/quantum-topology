/-
The part of the triangle deep at the middle vertex, in both coordinates of that vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepEnds
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart

/-!
# Deep at the middle vertex

Near the origin of the punctured strip two coordinates of the middle end are used: the one at the
puncture, in which chart families stand still, and that of the strip turned to that end, in which
operators are glued.  Their abscissas agree on the edges and their times differ by at most one.  An
abscissa that is the first one above a level and the second one two steps below it moves
smoothly between them.

## Main definitions

* `FarFloer.Signs.cornerZone`: the part below a level.
* `FarFloer.Signs.mixedAbscissa`, `FarFloer.Signs.levelPoint`: the abscissa between the two, and
  its point on the level.

## Main results

* `FarFloer.Signs.contDiffOn_mixedAbscissa`, `FarFloer.Signs.mixedAbscissa_edge`: smoothness and
  the edges.
* `FarFloer.Signs.cornerCoord_cornerPoint_le`: the times.
-/

open scoped ContDiff Topology
open Set Filter Complex HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

variable {N : ℝ} {p : ℝ × ℝ}

/-- The part of the triangle below the level `-N` at the middle vertex. -/
def cornerZone (N : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ FloerAnalysis.triangleStrip | (cornerCoord p).2 < -N}

/-- The abscissa at the puncture above the level `-N - 1`, that of the turned strip below
`-N - 2`. -/
def mixedAbscissa (N : ℝ) (p : ℝ × ℝ) : ℝ :=
  (cornerCoord p).1 + Real.smoothTransition (-(cornerCoord p).2 - N - 1) *
    ((cornerCoordinate p).1 - (cornerCoord p).1)

/-- The point of an abscissa on the level `-N - 1`. -/
def levelPoint (N s : ℝ) : ℝ × ℝ :=
  holoMap (cornerInv 0) (s, -(N + 1))

/-- The zone is a neighbourhood in the strip of each of its points. -/
theorem cornerZone_mem_nhdsWithin (hp : p ∈ cornerZone N) :
    cornerZone N ∈ 𝓝[HeegaardFloer.strip] p := by
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.1.2)
  have h := (contDiffOn_cornerCoord.continuousOn.snd p hp.1).eventually_lt continuousWithinAt_const
    (show (cornerCoord p).2 < -N from hp.2)
  have hle : 𝓝[HeegaardFloer.strip] p ≤ 𝓝[FloerAnalysis.triangleStrip] p :=
    nhdsWithin_le_iff.2 hT
  filter_upwards [hT, h.filter_mono hle] with a ha hlt using ⟨ha, hlt⟩

/-- Deep at the middle vertex the points are left of the middle line and at small times. -/
theorem cornerZone_subset (hN : 1 ≤ N) (hp : p ∈ cornerZone N) :
    p.1 < 1 / 2 ∧ |p.2| < 1 / 4 := by
  refine ⟨?_, abs_snd_lt_of_cornerCoord_lt (by linarith [hp.2])⟩
  have hp2 : (cornerCoord p).2 < -1 := by linarith [hp.2]
  set z := equivRealProdCLM.symm p with hz
  have hlog : Real.log ‖cornerExp 0 z - 1‖ / Real.pi < -1 :=
    (im_cornerMap (c := 0) z).symm.trans_lt hp2
  rw [div_lt_iff₀ Real.pi_pos] at hlog
  have hsmall : ‖cornerExp 0 z - 1‖ < 1 := by
    rcases (norm_nonneg (cornerExp 0 z - 1)).lt_or_eq with h | h
    · exact (Real.log_neg_iff h).1 (by linarith [Real.pi_pos])
    · exact h ▸ one_pos
  have hre : 0 < (cornerExp 0 z).re := by
    have := (Complex.re_le_norm (-(cornerExp 0 z - 1))).trans_lt (by rwa [norm_neg])
    simp at this
    linarith
  by_contra hge
  have h1 : (cornerExp 0 z).re ≤ 0 := by
    rw [cornerExp, Complex.exp_re]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;>
      simp [hz, equivRealProdCLM_symm_apply] <;> nlinarith [Real.pi_pos, hp.1.1.1.2, not_lt.1 hge]
  linarith

/-- The mixed abscissa lies in the unit interval. -/
theorem mixedAbscissa_mem (hN : 1 ≤ N) (hp : p ∈ cornerZone N) :
    mixedAbscissa N p ∈ Icc (0 : ℝ) 1 := by
  have h1 := cornerCoord_fst_mem hp.1
  have h2 := (cornerCoordinate_mem hp.1 (cornerZone_subset hN hp).1).1.1
  have h0 := Real.smoothTransition.nonneg (-(cornerCoord p).2 - N - 1)
  have h01 := Real.smoothTransition.le_one (-(cornerCoord p).2 - N - 1)
  constructor <;> simp only [mixedAbscissa] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The point on the level: it lies in the zone, with the abscissa. -/
theorem levelPoint_mem {s : ℝ} (hN : 1 ≤ N) (hs : s ∈ Icc (0 : ℝ) 1) :
    levelPoint N s ∈ cornerZone N ∧ cornerCoord (levelPoint N s) = (s, -(N + 1)) ∧
      ContDiffAt ℝ ∞ (levelPoint N) s := by
  obtain ⟨h1, h2, h3⟩ := cornerInv_point (w := (s, -(N + 1))) hs (show -(N + 1) < 0 by linarith)
  refine ⟨⟨h1, ?_⟩, h2, h3.comp s (contDiffAt_id.prodMk contDiffAt_const)⟩
  rw [show cornerCoord (levelPoint N s) = (s, -(N + 1)) from h2]
  show -(N + 1) < -N
  linarith

/-- **The mixed abscissa is smooth** on the zone. -/
theorem contDiffOn_mixedAbscissa (hN : 1 ≤ N) :
    ContDiffOn ℝ ∞ (mixedAbscissa N) (cornerZone N) := by
  have hc : ContDiffOn ℝ ∞ cornerCoord (cornerZone N) :=
    contDiffOn_cornerCoord.mono fun a ha => ha.1
  have hq : ContDiffOn ℝ ∞ cornerCoordinate (cornerZone N) :=
    contDiffOn_cornerCoordinate.mono fun a ha => ⟨ha.1, (cornerZone_subset hN ha).1⟩
  exact (contDiff_fst.comp_contDiffOn hc).add
    ((Real.smoothTransition.contDiff.comp_contDiffOn
      (((contDiff_snd.comp_contDiffOn hc).neg.sub contDiffOn_const).sub contDiffOn_const)).mul
      ((contDiff_fst.comp_contDiffOn hq).sub (contDiff_fst.comp_contDiffOn hc)))

/-- The point of the mixed abscissa is smooth. -/
theorem contDiffOn_levelPoint_mixed (hN : 1 ≤ N) :
    ContDiffOn ℝ ∞ (fun a => levelPoint N (mixedAbscissa N a)) (cornerZone N) := fun a ha =>
  (levelPoint_mem hN (mixedAbscissa_mem hN ha)).2.2.comp_contDiffWithinAt a
    (contDiffOn_mixedAbscissa hN a ha)

/-- **On the edge the two abscissas agree.** -/
theorem mixedAbscissa_edge (hN : 1 ≤ N) (hp : p ∈ cornerZone N) (h0 : p.1 = 0) :
    mixedAbscissa N p = (cornerCoord p).1 := by
  have hs := (cornerZone_subset hN hp).1
  obtain ⟨hq, hq2⟩ := cornerCoordinate_mem hp.1 hs
  have hw : ContactIndependence.halfPlanePoint (cornerCoordinate p) =
      (1 + ContactIndependence.halfPlanePoint p) / (1 - ContactIndependence.halfPlanePoint p) := by
    have h := ContactIndependence.halfPlanePoint_cornerPoint hq2
    rw [cornerPoint_cornerCoordinate hp.1 hs] at h
    have h1 := (halfPlanePoint_left hp.1 hs).1
    have h2 := ContactIndependence.add_one_ne_zero hq2
    rw [eq_div_iff h2] at h
    rw [eq_div_iff h1]
    linear_combination -h
  have him : (ContactIndependence.halfPlanePoint p).im = 0 := by
    simp [ContactIndependence.halfPlanePoint, Complex.exp_im, h0]
  have hu : ((ContactIndependence.halfPlanePoint (cornerCoordinate p))⁻¹).im = 0 := by
    rw [hw, inv_div, div_im]
    simp [him]
  have hre : 0 ≤ (1 + (ContactIndependence.halfPlanePoint (cornerCoordinate p))⁻¹).re := by
    have h1 : ‖(ContactIndependence.halfPlanePoint (cornerCoordinate p))⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (ContactIndependence.one_lt_norm_halfPlanePoint hq2).le
    generalize (ContactIndependence.halfPlanePoint (cornerCoordinate p))⁻¹ = v at h1 ⊢
    have := (Complex.re_le_norm (-v)).trans ((norm_neg v).le.trans h1)
    simp at this ⊢
    linarith
  have hc := congrArg Prod.fst (cornerCoord_cornerPoint hq hq2).1
  rw [cornerPoint_cornerCoordinate hp.1 hs, Complex.log_im,
    Complex.arg_eq_zero_iff.2 ⟨hre, by simp [hu]⟩] at hc
  simp only [zero_div, add_zero] at hc
  simp [mixedAbscissa, hc]

/-- In the turned coordinates the times at the puncture are later by at most one. -/
theorem cornerCoord_cornerPoint_le {q : ℝ × ℝ} (hs : q ∈ HeegaardFloer.strip) (hq : q.2 ≤ -1) :
    cornerPoint q ∈ FloerAnalysis.triangleStrip ∧ (cornerCoord (cornerPoint q)).2 ≤ q.2 + 1 := by
  have hq0 : q.2 < 0 := by linarith
  refine ⟨(cornerPoint_mem hs hq0).1, ?_⟩
  rw [show (cornerCoord (cornerPoint q)).2 = _ from
    congrArg Prod.snd (cornerCoord_cornerPoint hs hq0).1]
  set u := (ContactIndependence.halfPlanePoint q)⁻¹
  have hun : ‖u‖ ≤ 1 / 2 := by
    rw [norm_inv, ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])).trans h1
  have h2 : (1 / 2 : ℝ) ≤ ‖1 + u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h3 := Real.log_le_log (by norm_num) h2
  rw [one_div, Real.log_inv] at h3
  have h5 : (Real.log 2 - Real.log ‖1 + u‖) / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  show q.2 + (Real.log 2 - Real.log ‖1 + u‖) / Real.pi ≤ q.2 + 1
  linarith

/-- **Two steps below the level** the mixed abscissa is that of the turned strip, near the point. -/
theorem eventually_mixedAbscissa_eq {q : ℝ × ℝ} (hN : 1 ≤ N) (hs : q ∈ HeegaardFloer.strip)
    (hq : q.2 ≤ -(N + 4)) :
    cornerPoint q ∈ cornerZone N ∧
      ∀ᶠ a in 𝓝[HeegaardFloer.strip] q, cornerPoint a ∈ cornerZone N ∧
        mixedAbscissa N (cornerPoint a) = a.1 := by
  have key : ∀ a ∈ HeegaardFloer.strip, a.2 < -(N + 3) → cornerPoint a ∈ cornerZone N ∧
      mixedAbscissa N (cornerPoint a) = a.1 := by
    intro a ha hat
    obtain ⟨hmem, hle⟩ := cornerCoord_cornerPoint_le ha (by linarith)
    refine ⟨⟨hmem, by linarith⟩, ?_⟩
    rw [mixedAbscissa, Real.smoothTransition.one_of_one_le (by linarith),
      ContactIndependence.cornerCoordinate_cornerPoint (by linarith) ha.1]
    ring
  exact ⟨(key q hs (by linarith)).1, eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_snd continuous_const).mem_nhds (show q.2 < -(N + 3) by linarith))
      |>.and self_mem_nhdsWithin |>.mono fun a ha => key a ha.2 ha.1⟩

end FarFloer.Signs

end
