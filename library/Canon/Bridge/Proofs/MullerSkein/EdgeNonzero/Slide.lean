import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Landing
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftArcHomotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftTangle

/-!
# The slide of an arc as a smooth family

In the boxes at the marked points an arc of a diagram and its slid arc are joined by segments,
`Canon.MarkedSurface.ShiftBoxes.unslideSegment`.  As the slide moves the points along the lines
of constant first coordinate, monotonically, this is a smooth family of immersed arcs, meeting the
boundary exactly at their ends, which lie on the landing pieces of the boundary; before the
unslid arc is reached they meet only where the arc meets itself inside.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.contMDiffOn_unslideSegment`;
* `Canon.MarkedSurface.ShiftBoxes.mfderivWithin_unslideSegment_ne_zero`;
* `Canon.MarkedSurface.ShiftBoxes.unslideSegment_mem_boundary_iff`;
* `Canon.MarkedSurface.ShiftBoxes.unslideSegment_meet`;
* `Canon.MarkedSurface.ShiftBoxes.unslideSegment_end`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

/-- The differential of the coordinates of a box has no kernel. -/
lemma BoundaryBox.eq_zero_of_differential_coord {p : S.carrier} (K : BoundaryBox S p)
    {x : S.carrier} (hx : x ∈ K.nbhd) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : differential (𝓡∂ 2) (𝓡 2) K.coord x a = 0) : a = 0 := by
  by_contra hne
  obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff x
  have h0 : ¬(a 0 = 0 ∧ a 1 = 0) := fun h => hne (by ext i; fin_cases i; exacts [h.1, h.2])
  have hpos : 0 < k * (a 0 * (k • !₂[-a 1, a 0] : EuclideanSpace ℝ (Fin 2)) 1 -
      (k • !₂[-a 1, a 0] : EuclideanSpace ℝ (Fin 2)) 0 * a 1) := by
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rcases not_and_or.1 h0 with h | h
    · nlinarith [mul_self_pos.2 (mul_ne_zero hk h), sq_nonneg (k * a 1)]
    · nlinarith [mul_self_pos.2 (mul_ne_zero hk h), sq_nonneg (k * a 0)]
  simpa [ha] using (K.isPositiveFrame_iff x hx _ _).1 ((hkf _ _).2 hpos)

namespace ShiftBoxes

variable (B : ShiftBoxes S) (D : CurveDiagram S) {i : Fin D.numCurves}

lemma mem_paramDomain_of_mem_Icc (hi : D.isArc i = true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ paramDomain (D.isArc i) := by
  rw [hi]
  exact ht

lemma continuousOn_curve_Icc (hi : D.isArc i = true) :
    ContinuousOn (D.curve i) (Icc 0 1) :=
  (D.isTransverse.continuousOn i).mono fun _ ht => mem_paramDomain_of_mem_Icc D hi ht

/-- In a box the segment from a point of a slid curve, of either kind, to the point of the curve
stays in the box. -/
lemma segment_slideCurve_mem_param {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) {q : S.marked}
    (hq : D.curve i t ∈ (B.box q).nbhd) :
    B.slideCurve D i t ∈ (B.box q).nbhd ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • (B.box q).coord (B.slideCurve D i t) + u • (B.box q).coord (D.curve i t) ∈
        (B.box q).coord '' (B.box q).nbhd := by
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · have hb := notMem_boundary_inner D hin
    obtain ⟨hs, hc⟩ := B.slide_mem hq hb
    rw [B.slideCurve_inner D hin]
    refine ⟨hs, fun u hu => ?_⟩
    rw [hc]
    set v := (B.box q).coord (D.curve i t)
    by_cases h : ∀ k, |v k| < 2
    · -- the square is convex
      refine (B.box q).mem_image _ ?_ fun k => abs_le.2 ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPlane_zero]
        nlinarith [B.coord_pos hq hb]
      · obtain ⟨a, b⟩ := abs_lt.1 (shiftPlane_mem_square (B.coord_pos hq hb) h k)
        obtain ⟨a', b'⟩ := abs_lt.1 (h k)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        constructor <;> nlinarith [hu.1, hu.2]
    · push Not at h
      rw [shiftPlane_eq_self h, ← add_smul, sub_add_cancel, one_smul]
      exact mem_image_of_mem _ hq
  · exact B.segment_slideCurve_mem D hi (by cases b <;> simp [endParam]) hq

/-- The family begins at the slid curves. -/
lemma unslideSegment_zero_param {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    B.unslideSegment D i (0, t) = B.slideCurve D i t := by
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h
      simp [B.unslideSegment_eq D (q := (0, t)) hp,
        (B.box p).point_coord _ (B.segment_slideCurve_mem_param D ht hp).1]
    · rw [unslideSegment, dif_neg h, B.slideCurve_inner D hin,
        B.slide_eq_self fun p hp => absurd ⟨p, hp⟩ h]
  · exact B.unslideSegment_zero D hi (by cases b <;> simp [endParam])

/-- In a box the segment from the slid arc to the arc is straight. -/
lemma coord_unslideSegment {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ paramDomain (D.isArc i)) {p : S.marked} (hp : D.curve i t ∈ (B.box p).nbhd) :
    B.unslideSegment D i (u, t) ∈ (B.box p).nbhd ∧
      (B.box p).coord (B.unslideSegment D i (u, t)) =
        (1 - u) • (B.box p).coord (B.slideCurve D i t) + u • (B.box p).coord (D.curve i t) := by
  rw [B.unslideSegment_eq D (q := (u, t)) hp]
  exact (B.box p).point_mem ((B.segment_slideCurve_mem_param D ht hp).2 u hu)

/-- Outside the boxes the family is constant. -/
lemma unslideSegment_of_forall_notMem {q : ℝ × ℝ}
    (h : ∀ p, D.curve i q.2 ∉ (B.box p).nbhd) : B.unslideSegment D i q = D.curve i q.2 := by
  rw [unslideSegment, dif_neg fun ⟨p, hp⟩ => h p hp]

/-- The family stays in the box of the arc and enters no other. -/
lemma mem_nbhd_of_unslideSegment_mem {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ paramDomain (D.isArc i)) {p : S.marked}
    (h : B.unslideSegment D i (u, t) ∈ (B.box p).nbhd) : D.curve i t ∈ (B.box p).nbhd := by
  by_cases hq : ∃ q, D.curve i t ∈ (B.box q).nbhd
  · obtain ⟨q, hq⟩ := hq
    obtain rfl := B.eq_of_mem_nbhd h (B.coord_unslideSegment D hu ht hq).1
    exact hq
  · rwa [B.unslideSegment_of_forall_notMem D (q := (u, t)) fun q hq' => hq ⟨q, hq'⟩] at h

/-- In a box the end of an arc is the marked point. -/
lemma eq_of_end_mem_nbhd (hi : D.isArc i = true) {b : Bool} {p : S.marked}
    (hp : D.curve i (endParam b) ∈ (B.box p).nbhd) :
    (⟨_, D.isTransverse.end_mem_marked hi b⟩ : S.marked) = p :=
  B.eq_of_mem_nbhd (B.box ⟨_, D.isTransverse.end_mem_marked hi b⟩).mem_nbhd hp

/-- The slide keeps the first coordinate. -/
lemma coord_slideCurve_zero {t : ℝ} (ht : t ∈ paramDomain (D.isArc i))
    {p : S.marked} (hp : D.curve i t ∈ (B.box p).nbhd) :
    (B.box p).coord (B.slideCurve D i t) 0 = (B.box p).coord (D.curve i t) 0 := by
  rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
  · rw [B.slideCurve_inner D h, (B.slide_mem hp (notMem_boundary_inner D h)).2, shiftPlane_zero]
  · obtain rfl := B.eq_of_end_mem_nbhd D hi hp
    rw [B.slideCurve_end D hi, (B.edgePlace_mem _ _).2,
      ((B.box _).coord_zero_iff _ hp).2 (B.mem_boundary (D.isTransverse.end_mem_marked hi b))]
    simp

/-- The ends of the family run along the landing pieces. -/
theorem unslideSegment_end (hi : D.isArc i = true) (u : ℝ) (b : Bool) :
    B.unslideSegment D i (u, endParam b) =
      B.tailPath ⟨_, D.isTransverse.end_mem_marked hi b⟩
        ((1 - u) * B.endCoord ⟨_, D.isTransverse.end_mem_marked hi b⟩
          (endVelocity S (D.curve i) b)) := by
  set p : S.marked := ⟨_, D.isTransverse.end_mem_marked hi b⟩ with hp
  have hn : D.curve i (endParam b) ∈ (B.box p).nbhd := (B.box p).mem_nbhd
  rw [B.unslideSegment_eq D (q := (u, endParam b)) hn, B.slideCurve_end D hi, ← hp,
    (B.edgePlace_mem _ _).2, show (B.box p).coord (D.curve i (endParam b)) = 0 from
      (B.box p).coord_self, tailPath]
  congr 1
  ext k
  fin_cases k <;> simp [endCoord]

/-- The family joins the slid arc to the arc smoothly. -/
theorem contMDiffOn_unslideSegment :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (B.unslideSegment D i)
      (Icc 0 1 ×ˢ paramDomain (D.isArc i)) := by
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ paramDomain (D.isArc i)
  have hcur : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => D.curve i q.2) Q :=
    (D.isTransverse.contMDiffOn i).comp contDiff_snd.contMDiff.contMDiffOn
      fun q hq => hq.2
  have hsl : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => B.slideCurve D i q.2) Q :=
    (B.contMDiffOn_slideCurve D i).comp contDiff_snd.contMDiff.contMDiffOn
      fun q hq => hq.2
  rintro ⟨u, t⟩ hut
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    set K := B.box p
    set T : Set (ℝ × ℝ) := Q ∩ (fun q : ℝ × ℝ => D.curve i q.2) ⁻¹' K.nbhd
    have hT : T ∈ 𝓝[Q] (u, t) := inter_mem self_mem_nhdsWithin
      ((hcur.continuousOn _ hut).eventually_mem (K.isOpen_nbhd.mem_nhds hp))
    refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hT
    have hseg : ∀ q ∈ T, B.slideCurve D i q.2 ∈ K.nbhd ∧
        (1 - q.1) • K.coord (B.slideCurve D i q.2) + q.1 • K.coord (D.curve i q.2) ∈
          K.coord '' K.nbhd := fun q hq =>
      ⟨(B.segment_slideCurve_mem_param D hq.1.2 hq.2).1,
        (B.segment_slideCurve_mem_param D hq.1.2 hq.2).2 _ hq.1.1⟩
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => K.coord (B.slideCurve D i q.2)) T :=
      contMDiffOn_iff_contDiffOn.1
        (K.contMDiffOn_coord.comp (hsl.mono inter_subset_left) fun q hq => (hseg q hq).1)
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => K.coord (D.curve i q.2)) T :=
      contMDiffOn_iff_contDiffOn.1
        (K.contMDiffOn_coord.comp (hcur.mono inter_subset_left) fun q hq => hq.2)
    have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
        (1 - q.1) • K.coord (B.slideCurve D i q.2) + q.1 • K.coord (D.curve i q.2)) T :=
      ((contDiffOn_const.sub contDiffOn_fst).smul h1).add (contDiffOn_fst.smul h2)
    exact ((K.contMDiffOn_point.comp h3.contMDiffOn fun q hq => (hseg q hq).2).congr
      fun q hq => B.unslideSegment_eq D hq.2) _ ⟨hut, hp⟩
  · push Not at h
    have hev : ∀ᶠ y in 𝓝 (D.curve i t), B.slide y = y :=
      (B.exists_box_or_eventually_eq (D.curve i t)).resolve_left fun ⟨p, hp⟩ => h p hp
    have hin : t ∈ innerDomain (D.isArc i) :=
      (mem_innerDomain_or_eq_endParam hut.2).resolve_right
        fun ⟨hi, b, hb⟩ => h ⟨_, D.isTransverse.end_mem_marked hi b⟩
          (by rw [show t = endParam b from hb]; exact (B.box _).mem_nbhd)
    refine (hcur _ hut).congr_of_eventuallyEq ?_
      (B.unslideSegment_of_forall_notMem D (q := (u, t)) h)
    have hin' : ∀ᶠ q in 𝓝[Q] ((u, t) : ℝ × ℝ), q.2 ∈ innerDomain (D.isArc i) :=
      (continuous_snd.continuousWithinAt (s := Q) (x := (u, t))).eventually_mem
        ((isOpen_innerDomain _).mem_nhds hin)
    filter_upwards [(hcur.continuousOn _ hut).eventually hev, hin', self_mem_nhdsWithin]
      with q hq hq' hqQ
    by_cases h' : ∃ p, D.curve i q.2 ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h'
      rw [B.unslideSegment_eq D hp, B.slideCurve_inner D hq', hq, ← add_smul, sub_add_cancel,
        one_smul, (B.box p).point_coord _ hp]
    · exact B.unslideSegment_of_forall_notMem D fun p hp => h' ⟨p, hp⟩

/-- The family is on the boundary where the curves are. -/
theorem unslideSegment_mem_boundary_iff_curve {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ paramDomain (D.isArc i)) :
    B.unslideSegment D i (u, t) ∈ S.boundary ↔ D.curve i t ∈ S.boundary := by
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    obtain ⟨hn, hc⟩ := B.coord_unslideSegment D hu ht hp
    rw [← (B.box p).coord_zero_iff _ hn, ← (B.box p).coord_zero_iff _ hp, hc,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, B.coord_slideCurve_zero D ht hp,
      ← add_smul, sub_add_cancel, one_smul]
  · rw [B.unslideSegment_of_forall_notMem D (q := (u, t)) fun p hp => h ⟨p, hp⟩]

/-- The family of an arc meets the boundary exactly at the ends. -/
theorem unslideSegment_mem_boundary_iff (hi : D.isArc i = true) {u t : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.unslideSegment D i (u, t) ∈ S.boundary ↔ t = 0 ∨ t = 1 := by
  refine (B.unslideSegment_mem_boundary_iff_curve D hu
    (mem_paramDomain_of_mem_Icc D hi ht)).trans ⟨fun hb => ?_, ?_⟩
  · rcases mem_innerDomain_or_eq_endParam (mem_paramDomain_of_mem_Icc D hi ht) with
      h | ⟨-, b, rfl⟩
    · exact absurd hb (notMem_boundary_inner D h)
    · cases b <;> simp [endParam]
  · rintro (rfl | rfl)
    · exact B.mem_boundary (D.isTransverse.end_mem_marked hi false)
    · exact B.mem_boundary (D.isTransverse.end_mem_marked hi true)

/-- The curves of the family are immersed. -/
theorem mfderivWithin_unslideSegment_ne_zero {u t : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ paramDomain (D.isArc i)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => B.unslideSegment D i (u, s))
      (paramDomain (D.isArc i)) t ≠ 0 := by
  set Γ : ℝ → S.carrier := fun s => B.unslideSegment D i (u, s) with hΓ
  have hΓs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ Γ (paramDomain (D.isArc i)) :=
    (B.contMDiffOn_unslideSegment D).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun s hs => ⟨hu, hs⟩
  have hcont := D.isTransverse.continuousOn i
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    set K := B.box p
    intro hzero
    obtain ⟨hΓn, -⟩ := B.coord_unslideSegment D hu ht hp
    have hsn := (B.segment_slideCurve_mem_param D ht hp).1
    have hcd := K.hasDerivWithinAt_coord (a := D.isArc i) (c := D.curve i) (t := t)
      (((D.isTransverse.contMDiffOn i) t ht).mdifferentiableWithinAt (by simp)) hp
    have hsd := K.hasDerivWithinAt_coord (a := D.isArc i) (c := B.slideCurve D i) (t := t)
      ((B.contMDiffOn_slideCurve D i t ht).mdifferentiableWithinAt (by simp)) hsn
    have hΓd := K.hasDerivWithinAt_coord (a := D.isArc i) (c := Γ) (t := t)
      ((hΓs t ht).mdifferentiableWithinAt (by simp)) hΓn
    set c' := differential (𝓡∂ 2) (𝓡 2) K.coord (D.curve i t)
      (curveVelocityWithin S (D.isArc i) (D.curve i) t) with hc'
    set a' := differential (𝓡∂ 2) (𝓡 2) K.coord (B.slideCurve D i t)
      (curveVelocityWithin S (D.isArc i) (B.slideCurve D i) t) with ha'
    have hev : ∀ᶠ s in 𝓝[paramDomain (D.isArc i)] t, D.curve i s ∈ K.nbhd :=
      (hcont t ht).eventually_mem (K.isOpen_nbhd.mem_nhds hp)
    have huniq : UniqueDiffWithinAt ℝ (paramDomain (D.isArc i)) t := uniqueDiffOn_paramDomain (D.isArc i) t ht
    have hcomb : (1 - u) • a' + u • c' = 0 := by
      have h1 := (hsd.const_smul (1 - u)).add (hcd.const_smul u)
      have h2 := h1.congr_of_eventuallyEq (f₁ := fun s => K.coord (Γ s))
        ((hev.and self_mem_nhdsWithin).mono fun s hs =>
          (B.coord_unslideSegment D hu hs.2 hs.1).2)
        (B.coord_unslideSegment D hu ht hp).2
      have h3 : differential (𝓡∂ 2) (𝓡 2) K.coord (Γ t) (curveVelocityWithin S (D.isArc i) Γ t) = 0 := by
        have hv : curveVelocityWithin S (D.isArc i) Γ t = 0 := by
          show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) Γ (paramDomain (D.isArc i)) t (1 : ℝ) = 0
          rw [hzero]
          rfl
        rw [hv]
        exact map_zero _
      exact (huniq.eq_deriv _ h2 hΓd).trans h3
    -- the first coordinates have one derivative
    have h00 : a' 0 = c' 0 := by
      have e1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hsd
      have e2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hcd
      exact huniq.eq_deriv _ e1 (e2.congr_of_eventuallyEq
        ((hev.and self_mem_nhdsWithin).mono fun s hs => B.coord_slideCurve_zero D hs.2 hs.1)
        (B.coord_slideCurve_zero D ht hp))
    have hc0 : c' 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hcomb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, h00] at this
      linarith
    rcases mem_innerDomain_or_eq_endParam ht with
      hin | ⟨hi, b, rfl⟩
    · have hb := notMem_boundary_inner D hin
      have hv0 : 0 < K.coord (D.curve i t) 0 := B.coord_pos hp hb
      set v := K.coord (D.curve i t)
      have hshd : HasFDerivAt shiftPlane (fderiv ℝ shiftPlane v) v :=
        ((contDiffOn_shiftPlane.contDiffAt ((isOpen_lt continuous_const
          (PiLp.continuous_apply 2 _ 0)).mem_nhds hv0)).differentiableAt (by simp)).hasFDerivAt
      have haT : a' = fderiv ℝ shiftPlane v c' := by
        refine huniq.eq_deriv _ hsd ((hshd.comp_hasDerivWithinAt t hcd).congr_of_eventuallyEq
          ?_ ?_)
        · have hin' : ∀ᶠ s in 𝓝[paramDomain (D.isArc i)] t, s ∈ innerDomain (D.isArc i) :=
            nhdsWithin_le_nhds ((isOpen_innerDomain _).mem_nhds hin)
          filter_upwards [show ∀ᶠ s in 𝓝[paramDomain (D.isArc i)] t, D.curve i s ∈ K.nbhd from hev,
            hin'] with s hs hs'
          rw [B.slideCurve_inner D hs']
          exact (B.slide_mem hs (notMem_boundary_inner D hs')).2
        · rw [B.slideCurve_inner D hin]
          exact (B.slide_mem hp hb).2
      obtain ⟨d, hd, hdet⟩ := exists_pos_fderiv_shiftPlane hv0
      have hT0 : ∀ a, fderiv ℝ shiftPlane v a 0 = a 0 := fun a => congrArg
        (fun L : _ →L[ℝ] ℝ => L a)
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hshd).unique
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
      have h1 : a' 1 = d * c' 1 := by
        have := hdet (EuclideanSpace.single 0 1) c'
        rw [hT0, hT0, ← haT, hc0] at this
        simpa using this
      have hc1 : c' 1 = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hcomb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, h1] at this
        have hpos : 0 < (1 - u) * d + u := by
          rcases hu.1.eq_or_lt with rfl | hu0
          · simpa using hd
          · nlinarith [hu.2]
        exact (mul_eq_zero.1 (show ((1 - u) * d + u) * c' 1 = 0 by linarith)).resolve_left hpos.ne'
      have hc : c' = 0 := by ext k; fin_cases k; exacts [hc0, hc1]
      refine D.isTransverse.2.2.1 i t ht ?_
      exact K.eq_zero_of_differential_coord hp hc
    · obtain rfl := B.eq_of_end_mem_nbhd D hi hp
      refine (D.isTransverse.2.2.2.1 i hi b).2
        (B.mem_boundary (D.isTransverse.end_mem_marked hi b)) ?_
      have hz : curveVelocityWithin S (D.isArc i) (D.curve i) (endParam b) 0 = 0 :=
        (K.differential_zero_iff hp (B.mem_boundary (D.isTransverse.end_mem_marked hi b)) _).1 hc0
      rw [hi] at hz
      simp [endVelocity, hz]
  · push Not at h
    have hin : t ∈ innerDomain (D.isArc i) :=
      (mem_innerDomain_or_eq_endParam ht).resolve_right
        fun ⟨hi, b, hb⟩ => h ⟨_, D.isTransverse.end_mem_marked hi b⟩
          (by rw [hb]; exact (B.box _).mem_nbhd)
    have hev : ∀ᶠ y in 𝓝 (D.curve i t), B.slide y = y :=
      (B.exists_box_or_eventually_eq (D.curve i t)).resolve_left fun ⟨p, hp⟩ => h p hp
    have he : Γ =ᶠ[𝓝[paramDomain (D.isArc i)] t] D.curve i := by
      filter_upwards [(hcont t ht).eventually hev,
        nhdsWithin_le_nhds ((isOpen_innerDomain _).mem_nhds hin)] with s hs hs'
      show B.unslideSegment D i (u, s) = _
      by_cases h' : ∃ p, D.curve i s ∈ (B.box p).nbhd
      · obtain ⟨p, hp⟩ := h'
        rw [B.unslideSegment_eq D (q := (u, s)) hp, B.slideCurve_inner D hs', hs, ← add_smul,
          sub_add_cancel, one_smul, (B.box p).point_coord _ hp]
      · exact B.unslideSegment_of_forall_notMem D (q := (u, s)) fun p hp => h' ⟨p, hp⟩
    intro hzero
    refine D.isTransverse.2.2.1 i t ht ?_
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve i) (paramDomain (D.isArc i)) t (1 : ℝ) = 0
    rw [← he.mfderivWithin_eq (B.unslideSegment_of_forall_notMem D (q := (u, t)) h), hzero]
    rfl

/-- Before the curves themselves are reached the family meets only where the curves meet
inside. -/
theorem unslideSegment_meet {j : Fin D.numCurves} {u s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ paramDomain (D.isArc i)) (ht : t ∈ paramDomain (D.isArc j))
    (he : B.unslideSegment D i (u, s) = B.unslideSegment D j (u, t)) :
    (i = j ∧ s = t) ∨ (s ∈ innerDomain (D.isArc i) ∧ t ∈ innerDomain (D.isArc j) ∧
        D.curve i s = D.curve j t) ∨
      (u = 1 ∧ D.isArc i = true ∧ D.isArc j = true ∧ ∃ a b : Bool, ¬(i = j ∧ a = b) ∧
        s = endParam a ∧ t = endParam b ∧ D.curve i s = D.curve j t) := by
  have hb := B.unslideSegment_mem_boundary_iff_curve D hu hs
  rw [he, B.unslideSegment_mem_boundary_iff_curve D hu ht] at hb
  rcases mem_innerDomain_or_eq_endParam hs with hs' | ⟨hi, a, rfl⟩
  · rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b, rfl⟩
    · refine Or.inr (Or.inl ⟨hs', ht', ?_⟩)
      by_cases h : ∃ p, D.curve i s ∈ (B.box p).nbhd
      · obtain ⟨p, hp⟩ := h
        have hpt := B.mem_nbhd_of_unslideSegment_mem D hu ht
          (he ▸ (B.coord_unslideSegment D hu hs hp).1)
        have e := (B.coord_unslideSegment D hu hs hp).2
        rw [he, (B.coord_unslideSegment D hu ht hpt).2, B.slideCurve_inner D hs',
          B.slideCurve_inner D ht', (B.slide_mem hp (notMem_boundary_inner D hs')).2,
          (B.slide_mem hpt (notMem_boundary_inner D ht')).2] at e
        set v := (B.box p).coord (D.curve i s)
        set w := (B.box p).coord (D.curve j t)
        have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e
        have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPlane_zero,
          shiftPlane_one] at e0 e1
        have h0 : w 0 = v 0 := by linarith
        rw [h0] at e1
        have hv : 0 < v 0 := B.coord_pos hp (notMem_boundary_inner D hs')
        have h1 : w 1 = v 1 := by
          rcases lt_trichotomy (w 1) (v 1) with hlt | heq | hgt
          · have := shiftHeight_strictMono hv hlt
            rcases hu.1.eq_or_lt with rfl | hu0
            · linarith
            · nlinarith [hu.2]
          · exact heq
          · have := shiftHeight_strictMono hv hgt
            rcases hu.1.eq_or_lt with rfl | hu0
            · linarith
            · nlinarith [hu.2]
        have hvw : v = w := by ext k; fin_cases k; exacts [h0.symm, h1.symm]
        rw [← (B.box p).point_coord _ hp, ← (B.box p).point_coord _ hpt]
        exact congrArg (B.box p).point hvw
      · push Not at h
        have hnt : ∀ p, D.curve j t ∉ (B.box p).nbhd := fun p hpt => h p <|
          B.mem_nbhd_of_unslideSegment_mem D hu hs
            (he.symm ▸ (B.coord_unslideSegment D hu ht hpt).1)
        rwa [B.unslideSegment_of_forall_notMem D (q := (u, s)) h,
          B.unslideSegment_of_forall_notMem D (q := (u, t)) hnt] at he
    · exact absurd (hb.1 (B.mem_boundary (D.isTransverse.end_mem_marked hj b)))
        (notMem_boundary_inner D hs')
  · rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b, rfl⟩
    · exact absurd (hb.2 (B.mem_boundary (D.isTransverse.end_mem_marked hi a)))
        (notMem_boundary_inner D ht')
    · by_cases hab : i = j ∧ a = b
      · exact Or.inl ⟨hab.1, by rw [hab.2]⟩
      have hn := (B.coord_unslideSegment D hu hs
        (show D.curve i (endParam a) ∈
          (B.box ⟨_, D.isTransverse.end_mem_marked hi a⟩).nbhd from (B.box _).mem_nbhd)).1
      have hp := B.eq_of_end_mem_nbhd D hj
        (B.mem_nbhd_of_unslideSegment_mem D hu ht (he ▸ hn))
      have hpq : D.curve i (endParam a) = D.curve j (endParam b) :=
        (congrArg Subtype.val hp).symm
      refine Or.inr (Or.inr ⟨?_, hi, hj, a, b, hab, rfl, rfl, hpq⟩)
      by_contra hu1
      rw [B.unslideSegment_end D hi, B.unslideSegment_end D hj, hp] at he
      have hmem : ∀ x, (1 - u) * B.endCoord ⟨_, D.isTransverse.end_mem_marked hi a⟩ x ∈
          Icc (0 : ℝ) 2 := fun x => by
        obtain ⟨h1, h2⟩ := shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2)
          (B.box ⟨_, D.isTransverse.end_mem_marked hi a⟩).coord
            (⟨_, D.isTransverse.end_mem_marked hi a⟩ : S.marked) x 1 /
          differential (𝓡∂ 2) (𝓡 2) (B.box ⟨_, D.isTransverse.end_mem_marked hi a⟩).coord
            (⟨_, D.isTransverse.end_mem_marked hi a⟩ : S.marked) x 0)
        exact ⟨mul_nonneg (by linarith [hu.2]) h1.le,
          by simp only [endCoord]; nlinarith [hu.1, hu.2]⟩
      have := mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hu1))
        (B.tailPath_injOn _ (hmem _) (hmem _) he)
      refine B.endCoord_ne D hi hj hpq hab ?_
      rw [hp]
      exact this

end ShiftBoxes

end Canon.MarkedSurface

end
