import Canon.Lemmas.CobordismLow.ColumnLift
import Canon.Lemmas.CobordismLow.FramingRotation
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Winding

/-!
# Turning of a framing along vertical lines

Over a band of times a framed surface may have the points of a surface invariant in height and,
outside an interval of heights, its framing as well. Along the vertical line through each point
of the curve the change of frame then turns a number of times. This number is constant on
connected parts of the curve. If it is zero on the whole band, the framing is isotopic, relative
to the outside of a box, to one that is the height-invariant framing on a smaller band.

## Main declarations

* `CobordismLow.FramedSurface.seamWinding`: the turning along a vertical line.
* `CobordismLow.FramedSurface.IsSeamBand.exists_angle`: the angle on a band.
* `CobordismLow.FramedSurface.IsSeamBand.exists_flatten`: removing the change of framing.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The first row of the change of frame from `A` to `U`, as a curve in the plane along the
vertical line through `x`. -/
def seamRow (A U : FramedSurface) (x : ℝ × Ambient) (s : ℝ) : ℂ :=
  ⟨changeMatrix A U (s, x) 0 0, changeMatrix A U (s, x) 0 1⟩

/-- The number of turns from height `a` to height `b` of the framing of `U` against that of `A`
along the vertical line through `x`. -/
def seamWinding (A U : FramedSurface) (a b : ℝ) (x : ℝ × Ambient) : ℝ :=
  winding (seamRow A U x) a b

/-- The turning is additive in the heights. -/
theorem seamWinding_add (A U : FramedSurface) (a b c : ℝ) (x : ℝ × Ambient) :
    seamWinding A U a b x + seamWinding A U b c x = seamWinding A U a c x :=
  winding_add

/-- Where the framings agree along a whole line there is no turning. -/
theorem seamWinding_eq_zero {A U : FramedSurface} {x : ℝ × Ambient}
    (h : ∀ s, U.frame (s, x) = A.frame (s, x)) (a b : ℝ) : seamWinding A U a b x = 0 := by
  have : seamRow A U x = fun _ ↦ (1 : ℂ) := funext fun s ↦ by
    rw [seamRow, changeMatrix_eq_one2 (h s).symm]
    apply Complex.ext <;> simp [one2]
  rw [seamWinding, this, winding_const one_ne_zero]

/-- A framing rotated by an angle along a line turns by the variation of that angle. -/
theorem seamWinding_of_rotation {A U : FramedSurface} {x : ℝ × Ambient} {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hx : ∀ s, (s, x) ∈ A.carrier)
    (h : ∀ s, U.frame (s, x) = recombine (rotation2 (χ s)) (A.frame (s, x))) (a b : ℝ) :
    seamWinding A U a b x = (χ b - χ a) / (2 * π) :=
  winding_polar (r := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos) hχ fun s ↦ by
    rw [seamRow, changeMatrix_eq (hx s) (h s).symm]
    apply Complex.ext <;>
      simp [rotation2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Over the times in `J` the surface `U` has the points of the height-invariant surface `A`,
and outside the heights between `a` and `b` also its framing. -/
structure IsSeamBand (A U : FramedSurface) (J : Set ℝ) (a b : ℝ) : Prop where
  isHeightInvariant : A.IsHeightInvariant
  isOpen : IsOpen J
  mem_iff : ∀ q : SurfaceSpace, q.2.1 ∈ J → (q ∈ U.carrier ↔ q ∈ A.carrier)
  lt : a < b
  frame_eq : ∀ q ∈ A.carrier, q.2.1 ∈ J → q.1 ∉ Ioo a b → U.frame q = A.frame q

namespace IsSeamBand

variable {A U : FramedSurface} {J J' : Set ℝ} {a b a' b' : ℝ}

/-- A band stays one over fewer times and a larger interval of heights. -/
theorem mono (h : IsSeamBand A U J a b) (hJ : J' ⊆ J) (hJ' : IsOpen J') (ha : a' ≤ a)
    (hb : b ≤ b') : IsSeamBand A U J' a' b' :=
  ⟨h.isHeightInvariant, hJ', fun q hq ↦ h.mem_iff q (hJ hq), by linarith [h.lt],
    fun q hq hqJ hqs ↦ h.frame_eq q hq (hJ hqJ) fun hs ↦
      hqs ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩⟩

/-- The band of times is open in space. -/
theorem isOpen_band (h : IsSeamBand A U J a b) : IsOpen {q : SurfaceSpace | q.2.1 ∈ J} :=
  h.isOpen.preimage (continuous_fst.comp continuous_snd)

/-- A line through a point of the curve lies on the surface. -/
theorem mem_line (h : IsSeamBand A U J a b) {x : ℝ × Ambient} (hx : ((0 : ℝ), x) ∈ A.carrier)
    (s : ℝ) : (s, x) ∈ A.carrier :=
  (h.isHeightInvariant.mem_iff s ((0 : ℝ), x)).1 hx

/-- The parts of the two surfaces in the band have the same points. -/
theorem carrier_restrict (h : IsSeamBand A U J a b) :
    (A.restrict h.isOpen_band).carrier = (U.restrict h.isOpen_band).carrier :=
  Set.ext fun q ↦ by
    rw [mem_restrict, mem_restrict]
    exact ⟨fun hq ↦ ⟨(h.mem_iff q hq.2).2 hq.1, hq.2⟩, fun hq ↦ ⟨(h.mem_iff q hq.2).1 hq.1, hq.2⟩⟩

/-- In the band the change of frame is that of the parts in the band. -/
theorem changeMatrix_restrict (h : IsSeamBand A U J a b) {q : SurfaceSpace} (hq : q ∈ A.carrier)
    (hqJ : q.2.1 ∈ J) :
    changeMatrix A U q =
      changeMatrix (A.restrict h.isOpen_band) (U.restrict h.isOpen_band) q :=
  changeMatrix_eq hq (by
    rw [← (agreeOn_restrict (S := A) h.isOpen_band q hqJ).2,
      ← (agreeOn_restrict (S := U) h.isOpen_band q hqJ).2,
      recombine_changeMatrix h.carrier_restrict])

/-- The change of frame carries one framing to the other in the band. -/
theorem recombine_changeMatrix (h : IsSeamBand A U J a b) {q : SurfaceSpace} (hq : q ∈ A.carrier)
    (hqJ : q.2.1 ∈ J) : recombine (changeMatrix A U q) (A.frame q) = U.frame q := by
  rw [h.changeMatrix_restrict hq hqJ, ← (agreeOn_restrict (S := A) h.isOpen_band q hqJ).2,
    ← (agreeOn_restrict (S := U) h.isOpen_band q hqJ).2,
    FramedSurface.recombine_changeMatrix h.carrier_restrict]

/-- The change of frame is smooth in the band. -/
theorem contDiffOn_changeMatrix (h : IsSeamBand A U J a b) :
    ContDiffOn ℝ ∞ (changeMatrix A U) (A.carrier ∩ {q | q.2.1 ∈ J}) :=
  ((FramedSurface.contDiffOn_changeMatrix h.carrier_restrict).mono fun _ hq ↦
    (mem_restrict h.isOpen_band).2 hq).congr fun _ hq ↦ h.changeMatrix_restrict hq.1 hq.2

/-- The change of frame is invertible in the band. -/
theorem det2_changeMatrix_ne_zero (h : IsSeamBand A U J a b) {q : SurfaceSpace}
    (hq : q ∈ A.carrier) (hqJ : q.2.1 ∈ J) : det2 (changeMatrix A U q) ≠ 0 := by
  rw [h.changeMatrix_restrict hq hqJ]
  exact FramedSurface.det2_changeMatrix_ne_zero h.carrier_restrict
    ((mem_restrict h.isOpen_band).2 ⟨hq, hqJ⟩)

/-- The change of frame has positive determinant throughout the band. -/
theorem det2_changeMatrix_pos (h : IsSeamBand A U J a b) {q : SurfaceSpace}
    (hq : q ∈ A.carrier) (hqJ : q.2.1 ∈ J) : 0 < det2 (changeMatrix A U q) := by
  have hline : Continuous fun s : ℝ ↦ det2 (changeMatrix A U (s, q.2)) :=
    (show Continuous det2 by unfold det2; fun_prop).comp
      (h.contDiffOn_changeMatrix.continuousOn.comp_continuous (Continuous.prodMk_left q.2)
        fun s ↦ ⟨(h.isHeightInvariant.mem_iff s q).1 hq, hqJ⟩)
  have ha : det2 (changeMatrix A U (a, q.2)) = 1 := by
    rw [changeMatrix_eq_one2 (h.frame_eq _ ((h.isHeightInvariant.mem_iff a q).1 hq) hqJ
      fun hs ↦ lt_irrefl _ hs.1).symm, det2_one2]
  by_contra hneg
  obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ q.1) (mem_univ a)
    hline.continuousOn ⟨not_lt.1 hneg, ha.symm ▸ zero_le_one⟩
  exact h.det2_changeMatrix_ne_zero ((h.isHeightInvariant.mem_iff s q).1 hq) hqJ hs

/-- On a band the change of frame has a continuous angle, zero below it and equal above it to
`2π` times the turning, and zero on the lines along which the framings agree. -/
theorem exists_angle (h : IsSeamBand A U J a b) :
    ∃ ψ : SurfaceSpace → ℝ, ContinuousOn ψ (A.carrier ∩ {q | q.2.1 ∈ J}) ∧
      ∀ q ∈ A.carrier, q.2.1 ∈ J → IsAngle (changeMatrix A U q) (ψ q) ∧ (q.1 ≤ a → ψ q = 0) ∧
        (b ≤ q.1 → ψ q = 2 * π * seamWinding A U a b q.2) ∧
          ((∀ s, U.frame (s, q.2) = A.frame (s, q.2)) → ψ q = 0) := by
  classical
  let P : ℝ × Ambient → Prop := fun x ↦ ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J
  have hMc : Continuous fun p : ℝ × {x // P x} ↦ changeMatrix A U (p.1, p.2.1) :=
    h.contDiffOn_changeMatrix.continuousOn.comp_continuous (by fun_prop)
      fun p ↦ ⟨h.mem_line p.2.2.1 _, p.2.2.2⟩
  have hpos : ∀ (s : ℝ) (x : {x // P x}), 0 < rowNorm (changeMatrix A U (s, x.1)) := fun s x ↦
    rowNorm_pos_of_det_ne_zero (h.det2_changeMatrix_ne_zero (h.mem_line x.2.1 s) x.2.2)
  let θ : C(ℝ × {x // P x}, Circle) := ⟨fun p ↦ rowDirection (changeMatrix A U (p.1, p.2.1)),
    continuousOn_rowDirection.comp_continuous hMc fun p ↦ hpos _ _⟩
  obtain ⟨φ, hφ, hφa, hφb, hφ0⟩ := exists_circleLift_column θ h.lt fun s x hs ↦ by
    change rowDirection _ = 1
    rw [changeMatrix_eq_one2 (h.frame_eq _ (h.mem_line x.2.1 s) x.2.2 hs).symm, rowDirection_one2]
  let ψ : SurfaceSpace → ℝ := fun q ↦ if hq : P q.2 then φ (q.1, ⟨q.2, hq⟩) else 0
  have hP : ∀ q ∈ A.carrier, q.2.1 ∈ J → P q.2 := fun q hq hqJ ↦
    ⟨(h.isHeightInvariant.mem_iff 0 q).1 hq, hqJ⟩
  have hangle : ∀ (s : ℝ) (x : {x // P x}), IsAngle (changeMatrix A U (s, x.1)) (φ (s, x)) :=
    fun s x ↦ (isAngle_iff_exp_eq (hpos s x)).2 (hφ (s, x))
  refine ⟨ψ, ?_, fun q hq hqJ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let e : (A.carrier ∩ {q | q.2.1 ∈ J} : Set SurfaceSpace) → ℝ × {x // P x} :=
      fun q ↦ (q.1.1, ⟨q.1.2, hP q.1 q.2.1 q.2.2⟩)
    have he : Continuous e := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (φ.continuous.comp he).congr fun q ↦ ?_
    change _ = ψ q.1
    simp only [ψ]
    rw [dif_pos (hP q.1 q.2.1 q.2.2)]
    rfl
  have hψ : ψ q = φ (q.1, ⟨q.2, hP q hq hqJ⟩) := dif_pos (hP q hq hqJ)
  set x : {x // P x} := ⟨q.2, hP q hq hqJ⟩
  refine ⟨hψ ▸ hangle q.1 x, fun hs ↦ hψ ▸ hφa _ _ hs, fun hs ↦ ?_, fun hagree ↦ ?_⟩
  · rw [hψ, hφb _ _ hs, seamWinding,
        winding_polar (r := fun s ↦ rowNorm (changeMatrix A U (s, q.2)))
      (θ := fun s ↦ φ (s, x)) ?_ (fun s ↦ hpos s x) (by fun_prop) fun s ↦ ?_,
      hφa a x le_rfl, sub_zero]
    · field_simp
    · exact (show Continuous rowNorm by unfold rowNorm; fun_prop).comp
        (hMc.comp (Continuous.prodMk_left x))
    · obtain ⟨h0, h1⟩ := (hangle s x).eq_rowNorm
      apply Complex.ext <;>
        simp [seamRow, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← h0, ← h1, x]
  · refine hψ ▸ hφ0 x (fun s ↦ ?_) _
    change rowDirection _ = 1
    rw [changeMatrix_eq_one2 (hagree s).symm, rowDirection_one2]

/-- Enlarging the interval of heights does not change the turning. -/
theorem seamWinding_eq (h : IsSeamBand A U J a b) (ha : a' ≤ a) (hb : b ≤ b') {x : ℝ × Ambient}
    (hx : ((0 : ℝ), x) ∈ A.carrier) (hxJ : x.1 ∈ J) :
    seamWinding A U a' b' x = seamWinding A U a b x := by
  obtain ⟨ψ', hψ'c, hψ'⟩ := (h.mono subset_rfl h.isOpen ha hb).exists_angle
  obtain ⟨ψ, hψc, hψ⟩ := h.exists_angle
  have hl : Continuous fun s : ℝ ↦ ((s, x) : SurfaceSpace) := Continuous.prodMk_left x
  have hm : ∀ s, (s, x) ∈ A.carrier := h.mem_line hx
  have heq := circleLift_eqOn (φ := fun s : ℝ ↦ ψ' (s, x)) (φ' := fun s : ℝ ↦ ψ (s, x))
    isPreconnected_univ (hψ'c.comp_continuous hl fun s ↦ ⟨hm s, hxJ⟩).continuousOn
    (hψc.comp_continuous hl fun s ↦ ⟨hm s, hxJ⟩).continuousOn (fun s _ ↦ by
      have hp := rowNorm_pos_of_det_ne_zero (h.det2_changeMatrix_ne_zero (hm s) hxJ)
      rw [(isAngle_iff_exp_eq hp).1 (hψ' _ (hm s) hxJ).1,
        (isAngle_iff_exp_eq hp).1 (hψ _ (hm s) hxJ).1]) (mem_univ a')
    (show ψ' (a', x) = ψ (a', x) by
      rw [(hψ' _ (hm a') hxJ).2.1 le_rfl, (hψ _ (hm a') hxJ).2.1 ha])
  have hb' : ψ' (b', x) = ψ (b', x) := heq (mem_univ b')
  rw [(hψ' _ (hm b') hxJ).2.2.1 le_rfl, (hψ _ (hm b') hxJ).2.2.1 hb] at hb'
  exact mul_left_cancel₀ (by positivity) hb'

/-- The turning is constant on connected parts of the curve in the band. -/
theorem seamWinding_eq_of_isPreconnected (h : IsSeamBand A U J a b) {t : Set (ℝ × Ambient)}
    (ht : IsPreconnected t) (htA : ∀ x ∈ t, ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J)
    {x y : ℝ × Ambient} (hx : x ∈ t) (hy : y ∈ t) :
    seamWinding A U a b x = seamWinding A U a b y := by
  obtain ⟨ψ, hψc, hψ⟩ := h.exists_angle
  have hm : ∀ z ∈ t, (b, z) ∈ A.carrier := fun z hz ↦ h.mem_line (htA z hz).1 b
  have hexp : ∀ z ∈ t, Circle.exp (ψ (b, z)) = 1 := fun z hz ↦ by
    rw [(isAngle_iff_exp_eq (rowNorm_pos_of_det_ne_zero
      (h.det2_changeMatrix_ne_zero (hm z hz) (htA z hz).2))).1 (hψ _ (hm z hz) (htA z hz).2).1,
      changeMatrix_eq_one2 (h.frame_eq _ (hm z hz) (htA z hz).2 fun hs ↦ lt_irrefl _ hs.2).symm,
      rowDirection_one2]
  have heq : ψ (b, x) = ψ (b, y) := circleLift_eqOn (φ := fun z ↦ ψ (b, z)) ht
    (hψc.comp (Continuous.prodMk_right b).continuousOn fun z hz ↦ ⟨hm z hz, (htA z hz).2⟩)
    continuousOn_const (fun z hz ↦ (hexp z hz).trans (hexp y hy).symm) hy rfl hx
  rw [(hψ _ (hm x hx) (htA x hx).2).2.2.1 le_rfl, (hψ _ (hm y hy) (htA y hy).2).2.2.1 le_rfl]
    at heq
  exact mul_left_cancel₀ (by positivity) heq

/-- Outside the box of heights and times the framings agree and the angle vanishes. -/
theorem frame_eq_and_angle_eq_zero (h : IsSeamBand A U J a b) {q : SurfaceSpace} {ψ : ℝ}
    {c d : ℝ} (hA : q ∈ A.carrier) (hJ : q.2.1 ∈ J) (h1 : q.1 ≤ a → ψ = 0)
    (h2 : b ≤ q.1 → ψ = 2 * π * seamWinding A U a b q.2)
    (h3 : (∀ s, U.frame (s, q.2) = A.frame (s, q.2)) → ψ = 0)
    (hw : seamWinding A U a b q.2 = 0)
    (hside : q.2.1 ∉ Icc c d → ∀ s, U.frame (s, q.2) = A.frame (s, q.2))
    (hK : heightTime q ∉ Icc a b ×ˢ Icc c d) : U.frame q = A.frame q ∧ ψ = 0 := by
  by_cases ht : q.2.1 ∈ Icc c d
  · have hs : q.1 ∉ Icc a b := fun hs ↦ hK ⟨hs, ht⟩
    refine ⟨h.frame_eq q hA hJ fun hs' ↦ hs (Ioo_subset_Icc_self hs'), ?_⟩
    by_cases hqa : q.1 ≤ a
    · exact h1 hqa
    · rw [h2 (le_of_not_ge fun hqb ↦ hs ⟨(lt_of_not_ge hqa).le, hqb⟩), hw, mul_zero]
  · exact ⟨hside ht q.1, h3 (hside ht)⟩

/-- Turning nothing back leaves the framing. -/
theorem recombine_angleHomotopy_one (h : IsSeamBand A U J a b) {q : SurfaceSpace} {ψ : ℝ}
    (hA : q ∈ A.carrier) (hJ : q.2.1 ∈ J) (hψ : IsAngle (changeMatrix A U q) ψ) :
    recombine (angleHomotopy (changeMatrix A U q) ψ 1) (A.frame q) = U.frame q := by
  rw [angleHomotopy_one hψ, h.recombine_changeMatrix hA hJ]

/-- Where the framings agree with angle zero, turning back changes nothing. -/
theorem recombine_angleHomotopy_of_eq {q : SurfaceSpace} {ψ : ℝ} (hq : U.frame q = A.frame q)
    (hψ : ψ = 0) (r : ℝ) :
    recombine (angleHomotopy (changeMatrix A U q) ψ r) (A.frame q) = U.frame q := by
  rw [changeMatrix_eq_one2 hq.symm, hψ, one2, angleHomotopy_self, hq]
  exact recombine_one2 _

/-- On a band, turning the change of frame back by a smooth amount is smooth. -/
theorem contDiffOn_turnBack (h : IsSeamBand A U J a b) {ψ r : SurfaceSpace → ℝ}
    (hψc : ContinuousOn ψ (A.carrier ∩ {q | q.2.1 ∈ J}))
    (hψ : ∀ q ∈ A.carrier, q.2.1 ∈ J → IsAngle (changeMatrix A U q) (ψ q))
    (hr : ContDiff ℝ ∞ r) (h01 : ∀ q, r q ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun q ↦ recombine (angleHomotopy (changeMatrix A U q) (ψ q) (r q)) (A.frame q))
      (A.carrier ∩ {q | q.2.1 ∈ J}) :=
  contDiffOn_recombine
    (contDiffOn_angleHomotopy₂ h.contDiffOn_changeMatrix
      (contDiffOn_of_isAngle h.contDiffOn_changeMatrix hψc fun q hq ↦ hψ q hq.1 hq.2)
      hr.contDiffOn
      (fun _ hq ↦ rowNorm_pos_of_det_ne_zero (h.det2_changeMatrix_ne_zero hq.1 hq.2))
      fun q _ ↦ h01 q)
    (A.contDiffOn_frame.mono inter_subset_left)

/-- On a band, turning the change of frame back by a continuous amount is continuous. -/
theorem continuousOn_turnBack (h : IsSeamBand A U J a b) {ψ : SurfaceSpace → ℝ}
    {r : ℝ × SurfaceSpace → ℝ} (hψc : ContinuousOn ψ (A.carrier ∩ {q | q.2.1 ∈ J}))
    (hr : Continuous r) :
    ContinuousOn (fun x : ℝ × SurfaceSpace ↦
        recombine (angleHomotopy (changeMatrix A U x.2) (ψ x.2) (r x)) (A.frame x.2))
      (univ ×ˢ (A.carrier ∩ {q | q.2.1 ∈ J})) := by
  have hMc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ changeMatrix A U x.2)
      (univ ×ˢ (A.carrier ∩ {q | q.2.1 ∈ J})) :=
    h.contDiffOn_changeMatrix.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2
  have h1 := ContinuousOn.comp
    (f := fun x : ℝ × SurfaceSpace ↦ ((changeMatrix A U x.2, ψ x.2), r x))
    (g := fun x : ((Fin 2 → Fin 2 → ℝ) × ℝ) × ℝ ↦ angleHomotopy x.1.1 x.1.2 x.2)
    continuousOn_angleHomotopy
    ((hMc.prodMk (hψc.comp continuousOn_snd fun _ hx ↦ hx.2)).prodMk hr.continuousOn)
    fun x hx ↦ rowNorm_pos_of_det_ne_zero (h.det2_changeMatrix_ne_zero hx.2.1 hx.2.2)
  exact continuousOn_pi.2 fun i ↦ continuousOn_finsetSum _ fun j _ ↦
    (continuousOn_pi.1 (continuousOn_pi.1 h1 i) j).smul (continuousOn_pi.1
      (A.continuousOn_frame.comp continuousOn_snd fun _ hx ↦ hx.2.1) j)

/-- On a band a framing with an angle of its change of frame is turned back, by `l` at each time,
through framings; away from the support of `l` nothing changes. -/
theorem exists_turnBack (h : IsSeamBand A U J a b) {ψ : SurfaceSpace → ℝ}
    (hψc : ContinuousOn ψ (A.carrier ∩ {q | q.2.1 ∈ J}))
    (hψ : ∀ q ∈ A.carrier, q.2.1 ∈ J → IsAngle (changeMatrix A U q) (ψ q))
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (h01 : ∀ t, l t ∈ Icc (0 : ℝ) 1) (hsupp : tsupport l ⊆ J) :
    ∃ H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace,
      ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ U.carrier) ∧
      (∀ τ, ContDiffOn ℝ ∞ (H τ) U.carrier) ∧
      (∀ τ, ∀ q ∈ U.carrier, IsTangentFrame U.carrier q (H τ q)) ∧
      (∀ τ, ∀ q ∈ U.carrier, q.2.1 ∈ J → H τ q = recombine
        (angleHomotopy (changeMatrix A U q) (ψ q) (1 - unitClamp τ * l q.2.1)) (A.frame q)) ∧
      ∀ τ q, q.2.1 ∉ tsupport l → H τ q = U.frame q := by
  classical
  let H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace := fun τ q ↦
    if q.2.1 ∈ tsupport l then
      recombine (angleHomotopy (changeMatrix A U q) (ψ q) (1 - unitClamp τ * l q.2.1)) (A.frame q)
    else U.frame q
  have hband : ∀ τ, ∀ q ∈ U.carrier, q.2.1 ∈ J → H τ q = recombine
      (angleHomotopy (changeMatrix A U q) (ψ q) (1 - unitClamp τ * l q.2.1)) (A.frame q) := by
    intro τ q hqU hqJ
    by_cases hq : q.2.1 ∈ tsupport l
    · exact if_pos hq
    · have hA := (h.mem_iff q hqJ).1 hqU
      rw [show H τ q = U.frame q from if_neg hq, image_eq_zero_of_notMem_tsupport hq, mul_zero,
        sub_zero, h.recombine_angleHomotopy_one hA hqJ (hψ q hA hqJ)]
  have hWeq : A.carrier ∩ {q | q.2.1 ∈ J} = U.carrier ∩ {q | q.2.1 ∈ J} := Set.ext fun q ↦
    ⟨fun hq ↦ ⟨(h.mem_iff q hq.2).2 hq.1, hq.2⟩, fun hq ↦ ⟨(h.mem_iff q hq.2).1 hq.1, hq.2⟩⟩
  have hHd : ∀ τ, ContDiffOn ℝ ∞ (H τ) U.carrier := by
    intro τ q hq
    by_cases hqJ : q.2.1 ∈ J
    · have h1 := hWeq ▸ h.contDiffOn_turnBack hψc hψ
        (contDiff_const.sub (contDiff_const.mul (hl.comp (contDiff_fst.comp contDiff_snd))))
        (fun r ↦ (⟨sub_nonneg.2
            (mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (h01 _).1 (h01 _).2),
          sub_le_self _ (mul_nonneg (le_max_left _ _) (h01 _).1)⟩ :
            1 - unitClamp τ * l r.2.1 ∈ Icc (0 : ℝ) 1))
      exact ((h1 q ⟨hq, hqJ⟩).congr (fun r hr ↦ hband τ r hr.1 hr.2)
        (hband τ q hq hqJ)).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (h.isOpen_band.mem_nhds hqJ))
    · have hs : q.2.1 ∉ tsupport l := fun hs ↦ hqJ (hsupp hs)
      refine (U.contDiffOn_frame q hq).congr_of_eventuallyEq ?_ (if_neg hs)
      filter_upwards [nhdsWithin_le_nhds (((isClosed_tsupport l).isOpen_compl.preimage
        (continuous_fst.comp continuous_snd)).mem_nhds hs)] with r hr
      exact if_neg hr
  have hHc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ U.carrier) := by
    rintro ⟨τ, q⟩ ⟨-, hq⟩
    by_cases hqJ : q.2.1 ∈ J
    · have h2 := hWeq ▸ h.continuousOn_turnBack hψc
        (r := fun x : ℝ × SurfaceSpace ↦ 1 - unitClamp x.1 * l x.2.2.1)
        (continuous_const.sub (((show Continuous unitClamp by unfold unitClamp; fun_prop).comp
          continuous_fst).mul (hl.continuous.comp (by fun_prop))))
      refine ((h2 (τ, q) ⟨trivial, hq, hqJ⟩).congr
        (fun x hx ↦ hband x.1 x.2 hx.2.1 hx.2.2) (hband τ q hq hqJ)).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨univ ×ˢ {q : SurfaceSpace | q.2.1 ∈ J}, isOpen_univ.prod h.isOpen_band,
        ⟨trivial, hqJ⟩, fun x hx ↦ ⟨trivial, hx.2.2, hx.1.2⟩⟩
    · have hs : q.2.1 ∉ tsupport l := fun hs ↦ hqJ (hsupp hs)
      have h3 : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ U.frame x.2) (univ ×ˢ U.carrier) :=
        U.continuousOn_frame.comp continuousOn_snd fun _ hx ↦ hx.2
      refine (h3 (τ, q) ⟨trivial, hq⟩).congr_of_eventuallyEq ?_ (if_neg hs)
      filter_upwards [nhdsWithin_le_nhds (((isClosed_tsupport l).isOpen_compl.preimage
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).mem_nhds hs)] with x hx
      exact if_neg hx
  have hHt : ∀ τ, ∀ q ∈ U.carrier, IsTangentFrame U.carrier q (H τ q) := by
    intro τ q hq
    by_cases hqJ : q.2.1 ∈ J
    · rw [hband τ q hq hqJ]
      refine (isTangentFrame_congr ?_).2 ((A.isTangentFrame q ((h.mem_iff q hqJ).1 hq)).recombine
        (angleHomotopy_det_pos (h.det2_changeMatrix_pos ((h.mem_iff q hqJ).1 hq) hqJ) _ _).ne')
      exact mem_of_superset (h.isOpen_band.mem_nhds hqJ) fun r hr ↦ h.mem_iff r hr
    · rw [show H τ q = U.frame q from if_neg fun hs ↦ hqJ (hsupp hs)]
      exact U.isTangentFrame q hq
  exact ⟨H, hHc, hHd, hHt, hband, fun _ q hq ↦ if_neg hq⟩

/-- Without turning, the framing of `U` is isotopic, relative to the outside of the box of the
heights from `a` to `b` and the times from `c` to `d`, to one which is that of `A` where the
weight `l` is `1` and that of `U` where it is `0`. Outside the times from `c` to `d` the framings
must agree along the lines on which the weight is not zero. -/
theorem exists_flatten (h : IsSeamBand A U J a b)
    (hw : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J → seamWinding A U a b x = 0)
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (h01 : ∀ t, l t ∈ Icc (0 : ℝ) 1) (hsupp : tsupport l ⊆ J)
    {c d : ℝ} (hside : ∀ q ∈ A.carrier, q.2.1 ∈ J → q.2.1 ∉ Icc c d → l q.2.1 ≠ 0 →
      ∀ s, U.frame (s, q.2) = A.frame (s, q.2)) :
    ∃ U' : FramedSurface, U'.carrier = U.carrier ∧
      U'.FramingsIsotopic (Icc a b ×ˢ Icc c d) U.frame U'.frame ∧
      (∀ q : SurfaceSpace, heightTime q ∉ Icc a b ×ˢ Icc c d → U'.frame q = U.frame q) ∧
      (∀ q : SurfaceSpace, l q.2.1 = 0 → U'.frame q = U.frame q) ∧
      (∀ q ∈ A.carrier, q.2.1 ∈ J → l q.2.1 = 1 → U'.frame q = A.frame q) ∧
      ∀ q : SurfaceSpace, (∀ s, U.frame (s, q.2) = A.frame (s, q.2)) →
        U'.frame q = U.frame q := by
  obtain ⟨ψ, hψc, hψ⟩ := h.exists_angle
  obtain ⟨H, hHc, hHd, hHt, hband, hoff'⟩ :=
    h.exists_turnBack hψc (fun q hA hJ ↦ (hψ q hA hJ).1) hl h01 hsupp
  have hzero : ∀ τ, ∀ q ∈ U.carrier, unitClamp τ * l q.2.1 = 0 → H τ q = U.frame q := by
    intro τ q hqU h0
    by_cases hq : q.2.1 ∈ tsupport l
    · have hA := (h.mem_iff q (hsupp hq)).1 hqU
      rw [hband τ q hqU (hsupp hq), h0, sub_zero,
        h.recombine_angleHomotopy_one hA (hsupp hq) (hψ q hA (hsupp hq)).1]
    · exact hoff' τ q hq
  have hout : ∀ τ, ∀ q ∈ U.carrier, heightTime q ∉ Icc a b ×ˢ Icc c d → H τ q = U.frame q := by
    intro τ q hqU hK
    by_cases h0 : l q.2.1 = 0
    · exact hzero τ q hqU (by rw [h0, mul_zero])
    have hJ : q.2.1 ∈ J := hsupp (subset_tsupport l h0)
    have hA := (h.mem_iff q hJ).1 hqU
    obtain ⟨-, h1, h2, h3⟩ := hψ q hA hJ
    obtain ⟨e, e'⟩ := h.frame_eq_and_angle_eq_zero hA hJ h1 h2 h3
      (hw q.2 ((h.isHeightInvariant.mem_iff 0 q).1 hA) hJ) (fun ht ↦ hside q hA hJ ht h0) hK
    exact (hband τ q hqU hJ).trans (recombine_angleHomotopy_of_eq e e' _)
  have h1 : unitClamp 1 = 1 := by simp [unitClamp]
  have hoff : ∀ q ∉ U.carrier, (U.withFrame (H 1) (hHd 1) (hHt 1)).frame q = U.frame q :=
    fun q hq ↦ ((U.withFrame (H 1) (hHd 1) (hHt 1)).frame_eq_zero q hq).trans
      (U.frame_eq_zero q hq).symm
  have hframe : ∀ q ∈ U.carrier, (U.withFrame (H 1) (hHd 1) (hHt 1)).frame q = H 1 q :=
    fun q hq ↦ frame_withFrame _ _ _ _ hq
  refine ⟨U.withFrame (H 1) (hHd 1) (hHt 1), rfl,
    ⟨H, ⟨hHc, hHd, hHt, fun τ q hq hK ↦ (hout τ q hq hK).trans
        ((hframe q hq).trans (hout 1 q hq hK)).symm⟩,
      fun q hq ↦ hzero 0 q hq (by simp [unitClamp]), fun q hq ↦ (hframe q hq).symm⟩,
    fun q hK ↦ ?_, fun q h0 ↦ ?_, fun q hA hqJ hl1 ↦ ?_, fun q hag ↦ ?_⟩
  · by_cases hq : q ∈ U.carrier
    exacts [(hframe q hq).trans (hout 1 q hq hK), hoff q hq]
  · by_cases hq : q ∈ U.carrier
    exacts [(hframe q hq).trans (hzero 1 q hq (by rw [h0, mul_zero])), hoff q hq]
  · have hq := (h.mem_iff q hqJ).2 hA
    rw [hframe q hq, hband 1 q hq hqJ, h1, hl1, mul_one, sub_self, angleHomotopy_zero]
    exact recombine_one2 _
  · by_cases hq : q ∈ U.carrier
    swap
    · exact hoff q hq
    rw [hframe q hq]
    by_cases hqJ : q.2.1 ∈ tsupport l
    · have hA := (h.mem_iff q (hsupp hqJ)).1 hq
      exact (hband 1 q hq (hsupp hqJ)).trans
        (recombine_angleHomotopy_of_eq (hag q.1) ((hψ q hA (hsupp hqJ)).2.2.2 hag) _)
    · exact hoff' 1 q hqJ

end IsSeamBand

end FramedSurface

end CobordismLow
