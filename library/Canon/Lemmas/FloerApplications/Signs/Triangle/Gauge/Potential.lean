/-
The operator on the triangle in a gauge.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Exists
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps

/-!
# The operator in a gauge on the triangle

Composed with the fold of a corner a gauge on the triangle is a gauge along the folded
representative, so at that corner it has the limit and the potential of a gauge on the strip.
Thus the potential in a gauge is a potential of the normal forms, a gauge changes the admitted
sections, and it carries the operator of the representative to the normal form.

## Main definitions

* `FarFloer.Signs.triangleFieldChange`: the change of sections by an invertible field.
* `FarFloer.Signs.IsTriangleGauge.change`: the change of sections by a gauge.

## Main results

* `FarFloer.Signs.IsTriangleGauge.isTrianglePotential`: the potential in a gauge.
* `FarFloer.Signs.IsTriangleGauge.exists_endLimit`: the limits of a gauge at the three ends.
* `FarFloer.Signs.IsTriangleGauge.triangleModelOperator_eq`: the operator in a gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  cornerRep scaleBy IsOverTriangle triangleTargets triangleSections triangleForms triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Where the map of the plane is the identity the potential in a composed gauge is the same. -/
theorem gaugePotential_reparam (r : StripRep d X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {ι : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (h : ∀ᶠ q in 𝓝 p, ι q = q) :
    gaugePotential (reparam r ι) (fun q => G (ι q)) p = gaugePotential r G p := by
  have e : (fun q => G (ι q)) =ᶠ[𝓝[strip] p] G :=
    nhdsWithin_le_nhds (h.mono fun q hq => congrArg G hq)
  have e0 : ι p = p := h.self_of_nhds
  simp only [gaugePotential, e.fderivWithin_eq (congrArg G e0)]
  show (Ring.inverse (G (ι p))).comp (_ + (r.coframe (ι p)).comp
    ((FloerAnalysis.Gauge.mulI d).comp ((r.frame (ι p)).comp _)) +
      (r.potential (ι p)).comp (G (ι p))) = _
  rw [e0]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {δ : ℝ}

namespace IsTriangleGauge

/-- A gauge is invertible. -/
theorem isUnit (hG : IsTriangleGauge F r x y v k G) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    IsUnit (G p) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (hG.bijective p hp)

/-- A gauge intertwines `i` with the structure in the frame. -/
theorem frameStructure_mul (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    frameStructure r p * G p = G p * FloerAnalysis.Gauge.mulI d := by
  ext w : 1
  show r.coframe p (Complex.I • r.frame p (G p w)) = G p (Complex.I • w)
  rw [← hG.map_smul_I p hp w]
  exact DFunLike.congr_fun (hr.2.1 p hp).2 _

/-- Its inverse intertwines the structure with `i`. -/
theorem inverse_mul_frameStructure (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    Ring.inverse (G p) * frameStructure r p =
      FloerAnalysis.Gauge.mulI d * Ring.inverse (G p) := by
  calc Ring.inverse (G p) * frameStructure r p
      = Ring.inverse (G p) * (frameStructure r p * G p) * Ring.inverse (G p) := by
        rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ (hG.isUnit hp), mul_one]
    _ = _ := by
        rw [hG.frameStructure_mul hr hp, ← mul_assoc,
          Ring.inverse_mul_cancel _ (hG.isUnit hp), one_mul]

/-- With the fold of the left end it is a gauge along the folded representative. -/
theorem isGauge_leftFold (hG : IsTriangleGauge F r x y v k G) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsGauge F.ab (reparam r (leftFold δ)) x x 0 (fun p => G (leftFold δ p)) := by
  have hm : ∀ p ∈ strip, leftFold δ p ∈ triangleStrip := fun p hp => leftFold_mem hδ hp
  refine ⟨hG.contDiffOn.comp (contDiff_leftFold δ).contDiffOn hm,
    fun p hp => hG.bijective _ (hm p hp), fun p hp w => hG.map_smul_I _ (hm p hp) w,
    fun t w => ?_, fun t w => ?_,
    convergesAtEnd_of_endMap (ε := 1) (T := 1) (by simpa using hG.left) fun p _ hT => ?_,
    convergesAtEnd_of_endMap (ε := -1) (T := 2)
      (by simpa [shiftEnd_zero] using hG.left) fun p _ hT => ?_⟩
  · obtain ⟨-, h2⟩ := leftFold_zero hδ t
    show r.frame (leftFold δ (0, t)) (G (leftFold δ (0, t)) w) =
      F.ab.frameβ (r.map (leftFold δ (0, t))) w
    rw [show leftFold δ (0, t) = (0, (leftFold δ (0, t)).2) from rfl]
    exact hG.edge_lower _ h2 w
  · exact hG.edge_one (leftFold δ (1, t)).2 w
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    show (r.frameInChart x (leftFold δ p)).comp (G (leftFold δ p)) = _
    rw [(leftFold_eq hδ hδ1 p).1 (Or.inl (by linarith)), show endMap 1 p = p by simp [endMap_apply]]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    show (r.frameInChart x (leftFold δ p)).comp (G (leftFold δ p)) = _
    rw [(leftFold_eq hδ hδ1 p).2 hT, show endMap (-1) p = (p.1, -p.2) by simp [endMap_apply]]

/-- With the fold of the right end it is a gauge along the folded representative. -/
theorem isGauge_rightFold (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsGauge (shiftAngle F.ac k) (reparam r (rightFold δ)) v v 0 (fun p => G (rightFold δ p)) := by
  have hm : ∀ p ∈ strip, rightFold δ p ∈ triangleStrip := fun p hp => rightFold_mem hδ hp
  refine ⟨hG.contDiffOn.comp (contDiff_rightFold δ).contDiffOn hm,
    fun p hp => hG.bijective _ (hm p hp), fun p hp w => hG.map_smul_I _ (hm p hp) w,
    fun t w => ?_, fun t w => ?_,
    convergesAtEnd_of_endMap (ε := -1) (T := 2)
      (by simpa [shiftAngle] using hG.right) fun p _ hT => ?_,
    convergesAtEnd_of_endMap (ε := 1) (T := 1)
      (by simpa [shiftEnd_zero, shiftAngle] using hG.right) fun p _ hT => ?_⟩
  · obtain ⟨-, h2⟩ := leftFold_zero hδ (-t)
    show r.frame (rightFold δ (0, t)) (G (rightFold δ (0, t)) w) =
      F.ac.frameβ (r.map (rightFold δ (0, t))) w
    rw [show rightFold δ (0, t) = (0, -(leftFold δ (0, -t)).2) from rfl]
    exact hG.edge_upper _ (neg_pos.2 h2) w
  · show r.frame (1, (rightFold δ (1, t)).2) (G (1, (rightFold δ (1, t)).2) w) =
      F.ac.frameα (r.map (1, (rightFold δ (1, t)).2)) w
    rw [hG.edge_one, F.frame_α _ (map_mem_of_image_eq (hr.2.2.2.2.1 _).1)]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    show (r.frameInChart v (rightFold δ p)).comp (G (rightFold δ p)) = _
    rw [(rightFold_eq hδ hδ1 p).2 (by linarith),
      show endMap (-1) p = (p.1, -p.2) by simp [endMap_apply]]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    show (r.frameInChart v (rightFold δ p)).comp (G (rightFold δ p)) = _
    rw [(rightFold_eq hδ hδ1 p).1 (Or.inl (by linarith)),
      show endMap 1 p = p by simp [endMap_apply]]

/-- With the fold of the middle corner it is a gauge along the folded representative. -/
theorem isGauge_cornerFold (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ) :
    IsGauge F.bc (reparam (cornerRep r K) cornerFold) y y 0
      (fun q => G (cornerPoint (cornerFold q))) := by
  have hm : ∀ q ∈ strip, cornerPoint (cornerFold q) ∈ triangleStrip := fun q hq =>
    (cornerPoint_mem (cornerFold_mem hq).1 (cornerFold_mem hq).2).1
  have hs : ContDiff ℝ ∞ cornerFold :=
    contDiff_fst.prodMk ((contDiff_foldTime 1).comp contDiff_snd)
  refine ⟨hG.contDiffOn.comp (contDiffOn_cornerPoint.comp hs.contDiffOn
      fun q hq => (cornerFold_mem hq).2) hm,
    fun q hq => hG.bijective _ (hm q hq), fun q hq w => hG.map_smul_I _ (hm q hq) w,
    fun t w => ?_, fun t w => ?_,
    convergesAtEnd_of_endMap (ε := 1) (T := 2) (by simpa using hG.corner) fun p _ hT => ?_,
    convergesAtEnd_of_endMap (ε := -1) (T := 2)
      (by simpa [shiftEnd_zero] using hG.corner) fun p _ hT => ?_⟩
  · obtain ⟨e, h2⟩ := (cornerPoint_edge
      ((foldTime_le one_pos t).trans_lt (by norm_num : -(1 : ℝ) < 0))).1
    show r.frame (cornerPoint (0, foldTime 1 t)) (G (cornerPoint (0, foldTime 1 t)) w) =
      F.bc.frameβ (r.map (cornerPoint (0, foldTime 1 t))) w
    rw [show cornerPoint (0, foldTime 1 t) = (0, (cornerPoint (0, foldTime 1 t)).2) from
      Prod.ext e rfl, hG.edge_upper _ h2,
      F.frame_γ _ (map_mem_of_image_eq ((hr.2.2.2.2.1 _).2.2 h2))]
  · obtain ⟨e, h2⟩ := (cornerPoint_edge
      ((foldTime_le one_pos t).trans_lt (by norm_num : -(1 : ℝ) < 0))).2
    show r.frame (cornerPoint (1, foldTime 1 t)) (G (cornerPoint (1, foldTime 1 t)) w) =
      F.bc.frameα (r.map (cornerPoint (1, foldTime 1 t))) w
    rw [show cornerPoint (1, foldTime 1 t) = (0, (cornerPoint (1, foldTime 1 t)).2) from
      Prod.ext e rfl, hG.edge_lower _ h2,
      F.frame_β _ (map_mem_of_image_eq ((hr.2.2.2.2.1 _).2.1 h2))]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    show (r.frameInChart y (cornerPoint (cornerFold p))).comp
      (G (cornerPoint (cornerFold p))) = _
    rw [cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith),
      show endMap 1 p = p by simp [endMap_apply]]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    show (r.frameInChart y (cornerPoint (cornerFold p))).comp
      (G (cornerPoint (cornerFold p))) = _
    rw [cornerFold, foldTime_of_ge one_pos (show (2 : ℝ) * 1 ≤ p.2 by linarith),
      show endMap (-1) p = (p.1, -p.2) by simp [endMap_apply]]

/-- The potential read at the middle corner is that of the gauge read there. -/
theorem gaugePotential_cornerFold (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hτ : q.2 < -2) :
    gaugePotential (reparam (cornerRep r K) cornerFold) (fun u => G (cornerPoint (cornerFold u)))
        q = cornerPotential (gaugePotential r G) q := by
  have hev : ∀ᶠ u in 𝓝 q, cornerFold u = u := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hτ] with u hu
    simp [cornerFold, foldTime_of_le one_pos
      (show u.2 ≤ -(2 * 1) by linarith [show u.2 < -2 from hu])]
  have e := gaugePotential_reparam (cornerRep r K) (fun u => G (cornerPoint u)) hev
  rw [e]
  obtain ⟨hp, -⟩ := cornerPoint_mem hq (show q.2 < 0 by linarith)
  have hd : DifferentiableWithinAt ℝ G strip (cornerPoint q) :=
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hG.contDiffOn _ hp).differentiableWithinAt (by simp))
  set p := cornerPoint q
  set P := fderivWithin ℝ G strip p (1, 0)
  set Q := fderivWithin ℝ G strip p (0, 1)
  set A := frameStructure r p
  set c := cornerDerivative q
  have e1 : fderivWithin ℝ (fun u => G (cornerPoint u)) strip q (1, 0) = c.re • P + c.im • Q := by
    rw [show (fun u => G (cornerPoint u)) = G ∘ cornerPoint from rfl,
      fderivWithin_comp_cornerPoint hq (by linarith) hd]
    simp [P, Q, c, p]
  have e2 : fderivWithin ℝ (fun u => G (cornerPoint u)) strip q (0, 1) =
      -c.im • P + c.re • Q := by
    rw [show (fun u => G (cornerPoint u)) = G ∘ cornerPoint from rfl,
      fderivWithin_comp_cornerPoint hq (by linarith) hd]
    simp [P, Q, c, p]
    module
  ext w : 1
  show Ring.inverse (G p) (fderivWithin ℝ (fun u => G (cornerPoint u)) strip q (1, 0) w +
      A (fderivWithin ℝ (fun u => G (cornerPoint u)) strip q (0, 1) w) +
      scaleBy (starRingEnd ℂ c) (ContactIndependence.frameStructure r K p)
        (r.potential p (G p w))) =
    scaleBy (starRingEnd ℂ c) (FloerAnalysis.Gauge.mulI d) (Ring.inverse (G p)
      (P w + A (Q w) + r.potential p (G p w)))
  have hsq : ∀ u, A (A u) = -u := fun u =>
    DFunLike.congr_fun (triangleStructure_mul_self hr hp) u
  have hcomm : ∀ u, Ring.inverse (G p) (A u) =
      FloerAnalysis.Gauge.mulI d (Ring.inverse (G p) u) := fun u =>
    DFunLike.congr_fun (hG.inverse_mul_frameStructure hr hp) u
  rw [e1, e2, hK.frameStructure_eq hp, show frameStructure r p = A from rfl]
  have hi : ∀ u : Fin d → ℂ, FloerAnalysis.Gauge.mulI d (FloerAnalysis.Gauge.mulI d u) = -u :=
    fun u => by simp [FloerAnalysis.Gauge.mulI_apply, smul_smul]
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    map_neg, neg_smul, hcomm, Complex.conj_re, Complex.conj_im, hi]
  module

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The potential in a gauge** has the angles of the three crossings at the ends. -/
theorem isTrianglePotential (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
      (gaugePotential r G) := by
  obtain ⟨δ, h4, h4', hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ 1 / 4 :=
    ⟨1 / 4, by norm_num, by norm_num, le_rfl⟩
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr h4 h4'
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr h4 h4'
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ G strip) triangleStrip :=
      (hG.contDiffOn.fderivWithin uniqueDiffOn_triangleStrip le_rfl).congr fun p hp =>
        (fderivWithin_triangleStrip G hp).symm
    exact (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
      (((hd.clm_apply contDiffOn_const).add ((contDiffOn_triangleStructure hr).clm_comp
        (hd.clm_apply contDiffOn_const))).add (hr.2.2.2.1.clm_comp hG.contDiffOn))
  · refine convergesAtEnd_of_endMap (ε := 1) (T := 1)
      (by simpa using ((hG.isGauge_leftFold h4 h4').isPotential hφl).left) fun p _ hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    rw [show endMap 1 p = p by simp [endMap_apply], gaugePotential_reparam]
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (show p.2 < -(1 / 2) by linarith)] with q hq
    exact (leftFold_eq h4 h4' q).1 (Or.inl (by linarith [show q.2 < -(1 / 2) from hq]))
  · refine convergesAtEnd_of_endMap (ε := 1) (T := 3)
      (by simpa using ((hG.isGauge_cornerFold hr).isPotential hφc).left) fun p hp hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    rw [show endMap 1 p = p by simp [endMap_apply],
      hG.gaugePotential_cornerFold hr hK hp (by linarith)]
  · refine convergesAtEnd_of_endMap (ε := 1) (T := 1)
      (by simpa [shiftEnd_zero, shiftAngle] using
        ((hG.isGauge_rightFold hr h4 h4').isPotential hφr).right) fun p _ hT => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hT
    rw [show endMap 1 p = p by simp [endMap_apply], gaugePotential_reparam]
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 1 / 2 < p.2 by linarith)] with q hq
    exact (rightFold_eq h4 h4' q).1 (Or.inl (by linarith [show 1 / 2 < q.2 from hq]))

/-- **The limits of a gauge** at the three ends, invertible. -/
theorem exists_endLimit (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    (∀ σ : ℤˣ, ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit G l σ) ∧
      ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit (G ∘ cornerPoint) l (-1) := by
  obtain ⟨δ, h4, h4', hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ 1 / 4 :=
    ⟨1 / 4, by norm_num, by norm_num, le_rfl⟩
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr h4 h4'
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr h4 h4'
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr hK
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  have hu : ∀ {A B : Set X} (H : FramedTori (d := d) A B) {z : X}, z ∈ B →
      IsUnit ((H.frameβ z).restrictScalars ℝ) := fun H z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (H.bijective_β z hz)
  have key : ∀ {A B : Set X} {H : FramedTori (d := d) A B} {r' : StripRep d X} {z : X}
      {φ : WhitneyClass A B z z} {G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ},
      r'.IsOver φ → IsGauge H r' z z 0 G' →
      ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit G' l σ := by
    intro A B H r' z φ G' σ hr' hG'
    obtain ⟨l, hlu, -, -, hl, -⟩ := hG'.exists_endLimit (z := z) (σ := σ) hr'
      (by rcases Int.units_eq_one_or σ with rfl | rfl
          exacts [hr'.2.2.2.2.2.2, hr'.2.2.2.2.2.1])
      (H := fun s => (H.frameβ z).restrictScalars ℝ * FloerAnalysis.TR.endRotation (H.angle z) s)
      (contDiffOn_const.clm_comp (contDiffOn_rotation _))
      (by rcases Int.units_eq_one_or σ with rfl | rfl
          exacts [by have h := hG'.right; rw [shiftEnd_zero] at h; exact h, hG'.left])
    exact ⟨_, fun s hs => (hlu s hs).ringInverse.mul ((hu H (mem_inter_of_isOver hr').1.2).mul
      (isUnit_endRotation _ s)), hl⟩
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨l, hlu, hl⟩ := key (σ := 1) hφr (hG.isGauge_rightFold hr h4 h4')
      refine ⟨l, hlu, hl.congr (T₀ := 1) fun p _ hT => ?_⟩
      simp only [Units.val_one, Int.cast_one, one_mul] at hT
      rw [(rightFold_eq h4 h4' p).1 (Or.inl (by linarith))]
    · obtain ⟨l, hlu, hl⟩ := key (σ := -1) hφl (hG.isGauge_leftFold h4 h4')
      refine ⟨l, hlu, hl.congr (T₀ := 1) fun p _ hT => ?_⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      rw [(leftFold_eq h4 h4' p).1 (Or.inl (by linarith))]
  · obtain ⟨l, hlu, hl⟩ := key (σ := -1) hφc (hG.isGauge_cornerFold hr)
    refine ⟨l, hlu, hl.congr (T₀ := 2) fun p _ hT => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    simp [cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith)]

end IsTriangleGauge

/-- A field with limits at the three ends carries admitted right-hand sides to such. -/
theorem fieldMul_mem_triangleTargets {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A triangleStrip) (he : ∀ σ : ℤˣ, ∃ l, EndLimit A l σ)
    (hc : ∃ l, EndLimit (A ∘ cornerPoint) l (-1)) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ triangleTargets d) : fieldMul A f ∈ triangleTargets d := by
  obtain ⟨h0, hs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf
  have key : ∀ {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g : ℝ × ℝ → Fin d → ℂ}
      {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}, EndLimit B l σ →
      EndLimit g (fun _ => 0) σ → EndLimit (fun p => B p (g p)) (fun _ => 0) σ :=
    fun hB hg => ((hB.prodMk hg).comp_contDiff
      (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => a.1 a.2)
      isBoundedBilinearMap_apply.contDiff).congr_limit fun s _ => by simp
  refine mem_triangleTargets_iff.2 ⟨fun p hp => by simp [h0 p hp], hA.clm_apply hs,
    fun σ => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := he σ
    exact key hl (hfe σ)
  · obtain ⟨l, hl⟩ := hc
    exact key hl hfc

/-- An invertible field with invertible limits at the three ends and its inverse keep the
admitted right-hand sides. -/
theorem mapsTo_fieldMul_triangleTargets {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A triangleStrip) (hu : ∀ p ∈ triangleStrip, IsUnit (A p))
    (he : ∀ σ : ℤˣ, ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit A l σ)
    (hc : ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit (A ∘ cornerPoint) l (-1)) :
    MapsTo (fieldMul A) (triangleTargets d) (triangleTargets d) ∧
      MapsTo (fieldMul fun p => Ring.inverse (A p)) (triangleTargets d) (triangleTargets d) := by
  obtain ⟨l, hlu, hl⟩ := hc
  exact ⟨fun f hf => fieldMul_mem_triangleTargets hA
      (fun σ => let ⟨m, _, hm⟩ := he σ; ⟨m, hm⟩) ⟨l, hl⟩ hf,
    fun f hf => fieldMul_mem_triangleTargets (contDiffOn_inverse hA hu)
      (fun σ => let ⟨m, hmu, hm⟩ := he σ; ⟨_, hm.inverse hmu⟩) ⟨_, hl.inverse hlu⟩ hf⟩

/-- The change of sections by an invertible field that is real on the edges and has invertible
limits at the three ends. -/
@[simps out back]
def triangleFieldChange {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A triangleStrip) (hu : ∀ p ∈ triangleStrip, IsUnit (A p))
    (he : ∀ σ : ℤˣ, ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit A l σ)
    (hc : ∃ l, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit (A ∘ cornerPoint) l (-1))
    (hre : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ realVectors d,
      A p w ∈ realVectors d ∧ Ring.inverse (A p) w ∈ realVectors d) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) where
  out := fieldMul fun p => Ring.inverse (A p)
  back := fieldMul A
  bijOn_out := by
    obtain ⟨h1, h2⟩ := mapsTo_fieldMul_triangleTargets hA hu he hc
    refine InvOn.bijOn (f' := fieldMul A) ⟨fun f hf => funext fun p => ?_,
      fun f hf => funext fun p => ?_⟩ h2 h1 <;> by_cases hp : p ∈ triangleStrip
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) _
    · simp [hf.1 p hp]
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) _
    · simp [hf.1 p hp]
  bijOn_back := by
    obtain ⟨h1, h2⟩ := mapsTo_fieldMul_triangleTargets hA hu he hc
    have hm : ∀ {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        MapsTo (fieldMul B) (triangleTargets d) (triangleTargets d) →
        (∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ realVectors d, B p w ∈ realVectors d) →
        MapsTo (fieldMul B) (triangleSections d) (triangleSections d) := fun hB hb ξ hξ =>
      ⟨hB hξ.1, fun t => ⟨by
          by_cases h0 : ((0, t) : ℝ × ℝ) ∈ triangleStrip
          · exact hb _ h0 (Or.inl rfl) _ (hξ.2 t).1
          · intro j
            simp [hξ.1.1 _ h0],
        hb _ ⟨⟨by simp, mem_univ _⟩, fun h => by
          simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩ (Or.inr rfl) _ (hξ.2 t).2⟩⟩
    refine InvOn.bijOn (f' := fieldMul fun p => Ring.inverse (A p)) ⟨fun f hf => funext fun p => ?_,
      fun f hf => funext fun p => ?_⟩
      (hm h1 fun p hp he w hw => (hre p hp he w hw).1)
      (hm h2 fun p hp he w hw => (hre p hp he w hw).2) <;>
      by_cases hp : p ∈ triangleStrip
    · exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) _
    · simp [hf.1.1 p hp]
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) _
    · simp [hf.1.1 p hp]
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨p, ℓ.comp (A p), hp, rfl⟩
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨p, ℓ.comp (Ring.inverse (A p)), hp, rfl⟩, fun u _ => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, fieldMul_apply]
    rw [← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ (hu p hp)]
    rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

namespace IsTriangleGauge

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge is real on the edges. -/
theorem mem_realVectors (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) {w : Fin d → ℂ}
    (hw : w ∈ realVectors d) :
    G p w ∈ realVectors d ∧ Ring.inverse (G p) w ∈ realVectors d := by
  have key : ∀ {T : Set X} {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)},
      r.frame p '' realVectors d = tangentVectors T (r.map p) →
      f (r.map p) '' realVectors d = tangentVectors T (r.map p) →
      (∀ u, r.frame p (G p u) = f (r.map p) u) →
      G p w ∈ realVectors d ∧ Ring.inverse (G p) w ∈ realVectors d := by
    intro T f hfr hf hGp
    have hinj : Function.Injective (r.frame p) := fun a b hab => by
      have := congrArg (r.coframe p) hab
      rwa [← ContinuousLinearMap.comp_apply, (hr.2.1 p hp).2, ← ContinuousLinearMap.comp_apply,
        (hr.2.1 p hp).2] at this
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hue⟩ : r.frame p (G p w) ∈ r.frame p '' realVectors d := by
        rw [hfr, ← hf, hGp]
        exact mem_image_of_mem _ hw
      rwa [← hinj hue]
    · obtain ⟨u, hu, hue⟩ : r.frame p w ∈ f (r.map p) '' realVectors d := by
        rw [hf, ← hfr]
        exact mem_image_of_mem _ hw
      rw [← hGp] at hue
      rw [← hinj hue, ← mul_apply_eq_comp,
        Ring.inverse_mul_cancel _ (hG.isUnit hp)]
      exact hu
  obtain ⟨s, t⟩ := p
  rcases he with h | h <;> simp only at h <;> subst h
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · have h := (hr.2.2.2.2.1 t).2.1 ht
      exact key h (F.ab.image_β _ (map_mem_of_image_eq h)) (hG.edge_lower t ht)
    · exact absurd (by rw [ht]; rfl) hp.2
    · have h := (hr.2.2.2.2.1 t).2.2 ht
      exact key h (F.ac.image_β _ (map_mem_of_image_eq h)) (hG.edge_upper t ht)
  · have h := (hr.2.2.2.2.1 t).1
    exact key h (F.ab.image_α _ (map_mem_of_image_eq h)) (hG.edge_one t)

/-- A gauge and its inverse keep the admitted right-hand sides. -/
theorem mapsTo_targets (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    MapsTo (fieldMul G) (triangleTargets d) (triangleTargets d) ∧
      MapsTo (fieldMul fun p => Ring.inverse (G p)) (triangleTargets d) (triangleTargets d) :=
  mapsTo_fieldMul_triangleTargets hG.contDiffOn (fun _ hp => hG.isUnit hp)
    (hG.exists_endLimit hr hK).1 (hG.exists_endLimit hr hK).2

/-- The change of sections by a gauge. -/
def change (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) :=
  triangleFieldChange hG.contDiffOn (fun _ hp => hG.isUnit hp) (hG.exists_endLimit hr hK).1
    (hG.exists_endLimit hr hK).2 fun _ hp he _ hw => hG.mem_realVectors hr hp he hw

/-- **The operator in a gauge** is the normal form. -/
theorem triangleModelOperator_eq (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ triangleStrip) :
    triangleModelOperator (gaugePotential r G) ξ =
      (hG.change hr hK).out (triangleOperator r K ((hG.change hr hK).back ξ)) := by
  funext p
  show _ = Ring.inverse (G p) (triangleOperator r K (fieldMul G ξ) p)
  by_cases hp : p ∈ triangleStrip
  · have hu : UniqueDiffWithinAt ℝ strip p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp.1
    have hd := fderivWithin_clm_apply hu
      ((differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hG.contDiffOn p hp).differentiableWithinAt (by simp)))
      (differentiableWithinAt_strip hξ hp)
    have hinv : ∀ w, Ring.inverse (G p) (G p w) = w := fun w =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hp)) w
    have hcomm : ∀ u, Ring.inverse (G p) (frameStructure r p u) =
        FloerAnalysis.Gauge.mulI d (Ring.inverse (G p) u) := fun u =>
      DFunLike.congr_fun (hG.inverse_mul_frameStructure hr hp) u
    simp only [triangleModelOperator, triangleOperator, if_pos hp, hK.frameStructure_eq hp,
      show fieldMul G ξ = fun q => G q (ξ q) from rfl, hd, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, map_smul, hinv,
      hcomm]
    congr 1
    show _ + _ + Ring.inverse (G p) (fderivWithin ℝ G strip p (1, 0) (ξ p) +
      frameStructure r p (fderivWithin ℝ G strip p (0, 1) (ξ p)) +
        r.potential p (G p (ξ p))) = _
    rw [map_add, map_add, hcomm]
    abel
  · simp [triangleModelOperator, triangleOperator, hp]

end IsTriangleGauge

end FarFloer.Signs
