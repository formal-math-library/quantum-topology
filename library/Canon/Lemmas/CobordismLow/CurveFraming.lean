import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.AngleHomotopy
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.HeightLevel
import Canon.Lemmas.CobordismLow.Reframe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Framings of the curve underlying a framed 1-bordism

The framing of a framed 1-bordism can be changed by a matrix function of the time and the
position. If the change of frame between two framed 1-bordisms with the same curve has an angle
that vanishes near both ends, the two are joined by mutually inverse framed 2-bordisms, whose
framings interpolate between the two.

## Main definitions

* `CobordismLow.FramedBordism.reframe`: a framed 1-bordism with changed framing.

## Main results

* `CobordismLow.FramedBordism.IsTurningAngle.exists_inverse`: framings with equal windings are
  joined by mutually inverse 2-bordisms.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The path of an angle at a smoothly varying parameter in the unit interval is smooth. -/
theorem contDiffOn_angleHomotopy_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Fin 2 → Fin 2 → ℝ} {φ σ : E → ℝ} (hA : ContDiffOn ℝ ∞ A s)
    (hφ : ContDiffOn ℝ ∞ φ s) (hσ : ContDiffOn ℝ ∞ σ s) (hσ' : ∀ x ∈ s, σ x ∈ Icc (0 : ℝ) 1)
    (hne : ∀ x ∈ s, det2 (A x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ angleHomotopy (A x) (φ x) (σ x)) s := by
  have hcl : ∀ x ∈ s, unitClamp (σ x) = σ x := fun x hx ↦ by
    rw [unitClamp, min_eq_right (hσ' x hx).2, max_eq_right (hσ' x hx).1]
  have h : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s := fun i j ↦
    contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j
  have hr : ContDiffOn ℝ ∞ (fun x ↦ rowNorm (A x)) s :=
    (((h 0 0).pow 2).add ((h 0 1).pow 2)).sqrt fun x hx he ↦
      (rowNorm_pos_of_det_ne_zero (hne x hx)).ne' (by rw [rowNorm, he, Real.sqrt_zero])
  have hr0 : ∀ x ∈ s, rowNorm (A x) ≠ 0 := fun x hx ↦
    (rowNorm_pos_of_det_ne_zero (hne x hx)).ne'
  have ha := (contDiffOn_const (c := (1 : ℝ))).sub hσ |>.add (hσ.mul hr)
  have hb := hσ.mul ((((h 1 0).mul (h 0 0)).add ((h 1 1).mul (h 0 1))).div hr hr0)
  have hc := (contDiffOn_const (c := (1 : ℝ))).sub hσ |>.add
    (hσ.mul ((((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).div hr hr0))
  have hcos := (hσ.mul hφ).cos
  have hsin := (hσ.mul hφ).sin
  refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (ha.mul hcos).congr fun x hx ↦ by simp [angleHomotopy, hcl x hx]
  · exact (ha.mul hsin).congr fun x hx ↦ by simp [angleHomotopy, hcl x hx]
  · exact ((hb.mul hcos).sub (hc.mul hsin)).congr fun x hx ↦ by simp [angleHomotopy, hcl x hx]
  · exact ((hb.mul hsin).add (hc.mul hcos)).congr fun x hx ↦ by simp [angleHomotopy, hcl x hx]

namespace FramedBordism

variable {X Y : FramedPoints}

/-- The curve of a framed 1-bordism: the times and positions of the points of its surface. -/
def curve (M : FramedBordism X Y) : Set (ℝ × Ambient) :=
  {x | ((0 : ℝ), x) ∈ M.toSurface.carrier}

/-- A point is on the surface of a framed 1-bordism when its time and position are on the
curve. -/
theorem mem_curve_iff (M : FramedBordism X Y) (q : SurfaceSpace) :
    q.2 ∈ M.curve ↔ q ∈ M.toSurface.carrier :=
  (M.mem_carrier_iff_zero q).symm

/-- The framed 1-bordism with its framing changed by an invertible smooth matrix function of the
time and the position which is the identity near and beyond both ends. -/
def reframe (M : FramedBordism X Y) (B : ℝ × Ambient → Fin 2 → Fin 2 → ℝ)
    (hB : ContDiffOn ℝ ∞ B M.curve) (hdet : ∀ x ∈ M.curve, det2 (B x) ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : b < M.length)
    (hl : ∀ x ∈ M.curve, x.1 < a → B x = one2) (hr : ∀ x ∈ M.curve, b < x.1 → B x = one2) :
    FramedBordism X Y where
  length := M.length
  toSurface := M.toSurface.reframe (fun q ↦ B q.2)
    (hB.comp contDiff_snd.contDiffOn fun _ hq ↦ (M.mem_curve_iff _).2 hq)
    fun _ hq ↦ hdet _ ((M.mem_curve_iff _).2 hq)
  length_nonneg := M.length_nonneg
  isHeightInvariant c := by
    refine FramedSurface.ext ?_ (funext fun q ↦ ?_)
    · change (M.toSurface.translate c 0).carrier = M.toSurface.carrier
      rw [M.isHeightInvariant c]
    · have h := congrFun (congrArg FramedSurface.frame (M.isHeightInvariant c)) q
      change recombine (B (q - (c, ((0, 0) : ℝ × Ambient))).2) _ = recombine (B q.2) _
      rw [show (q - (c, ((0, 0) : ℝ × Ambient))).2 = q.2 by simp]
      exact congrArg _ h
  isCompact_slab := M.isCompact_slab
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    refine ⟨min δ (min a (M.length - b)), lt_min hδ (lt_min ha (sub_pos.2 hb)), fun q hq ↦ ?_,
      fun q hq ↦ ?_⟩
    · have ht : q.2.1 < min δ (min a (M.length - b)) := hq
      obtain ⟨hm, hf⟩ := hX q (ht.trans_le (min_le_left _ _))
      refine ⟨hm, ?_⟩
      change recombine (B q.2) _ = _
      by_cases hqc : q ∈ M.toSurface.carrier
      · rw [hl _ ((M.mem_curve_iff _).2 hqc)
          (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))), recombine_one2, hf]
      · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero, X.sheet.frame_eq_zero q
          (fun h ↦ hqc (hm.2 h))]
    · have ht : M.length - min δ (min a (M.length - b)) < q.2.1 := hq
      have hd := min_le_left δ (min a (M.length - b))
      have hd' := (min_le_right δ (min a (M.length - b))).trans (min_le_right _ _)
      obtain ⟨hm, hf⟩ := hY q (show M.length - δ < q.2.1 by linarith)
      refine ⟨hm, ?_⟩
      change recombine (B q.2) _ = _
      by_cases hqc : q ∈ M.toSurface.carrier
      · rw [hr _ ((M.mem_curve_iff _).2 hqc) (by linarith), recombine_one2, hf]
      · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero, Y.sheet.frame_eq_zero q
          (fun h ↦ hqc (hm.2 h))]

variable {M N : FramedBordism X Y}

/-- An angle at each point of the curve of the change of frame from `M` to `N`, continuous and
zero near both ends. -/
structure IsTurningAngle (M N : FramedBordism X Y) (ψ : ℝ × Ambient → ℝ) : Prop where
  carrier_eq : M.toSurface.carrier = N.toSurface.carrier
  det_pos : ∀ q ∈ M.toSurface.carrier,
    0 < det2 (FramedSurface.changeMatrix M.toSurface N.toSurface q)
  continuousOn : ContinuousOn ψ M.curve
  isAngle : ∀ q ∈ M.toSurface.carrier,
    IsAngle (FramedSurface.changeMatrix M.toSurface N.toSurface q) (ψ q.2)
  exists_zero : ∃ a b, 0 < a ∧ ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → ψ x = 0

variable {ψ : ℝ × Ambient → ℝ}

/-- The change of frame and its angle, as smooth functions on the surface. -/
theorem IsTurningAngle.contDiffOn (h : IsTurningAngle M N ψ) :
    ContDiffOn ℝ ∞ (fun q : SurfaceSpace ↦ ψ q.2) M.toSurface.carrier :=
  contDiffOn_of_isAngle (n := ⊤) (FramedSurface.contDiffOn_changeMatrix h.carrier_eq)
    (h.continuousOn.comp continuous_snd.continuousOn fun _ hq ↦ (M.mem_curve_iff _).2 hq)
    h.isAngle

/-- The array interpolating at parameter `σ` between the framings of `M` and `N`. -/
def blend (M N : FramedBordism X Y) (ψ : ℝ × Ambient → ℝ) (σ : ℝ) (q : SurfaceSpace) :
    Fin 2 → Fin 2 → ℝ :=
  angleHomotopy (FramedSurface.changeMatrix M.toSurface N.toSurface q) (ψ q.2) σ

/-- The interpolated array has positive determinant. -/
theorem IsTurningAngle.det_blend_pos (h : IsTurningAngle M N ψ) (σ : ℝ) {q : SurfaceSpace}
    (hq : q ∈ M.toSurface.carrier) : 0 < det2 (blend M N ψ σ q) :=
  angleHomotopy_det_pos (h.det_pos q hq) _ _

/-- At parameter zero the interpolated framing is that of `M`. -/
theorem blend_zero (q : SurfaceSpace) :
    recombine (blend M N ψ 0 q) (M.toSurface.frame q) = M.toSurface.frame q := by
  rw [blend, angleHomotopy_zero, ← one2, recombine_one2]

/-- At parameter one the interpolated framing is that of `N`. -/
theorem IsTurningAngle.blend_one (h : IsTurningAngle M N ψ) (q : SurfaceSpace) :
    recombine (blend M N ψ 1 q) (M.toSurface.frame q) = N.toSurface.frame q := by
  by_cases hq : q ∈ M.toSurface.carrier
  · rw [blend, angleHomotopy_one (h.isAngle q hq),
      FramedSurface.recombine_changeMatrix h.carrier_eq]
  · rw [M.toSurface.frame_eq_zero q hq, recombine_zero,
      N.toSurface.frame_eq_zero q (h.carrier_eq ▸ hq)]

/-- Near and beyond both ends every interpolated framing is that of `M`. -/
theorem IsTurningAngle.exists_blend_eq (h : IsTurningAngle M N ψ) :
    ∃ a b, 0 < a ∧ ∀ q : SurfaceSpace, (q.2.1 < a ∨ b < q.2.1) → ∀ σ,
      recombine (blend M N ψ σ q) (M.toSurface.frame q) = M.toSurface.frame q := by
  obtain ⟨a, b, ha, hψ⟩ := h.exists_zero
  obtain ⟨δ, hδ, hXM, hYM⟩ := M.exists_collar
  obtain ⟨δ', hδ', hXN, hYN⟩ := N.exists_collar
  refine ⟨min a (min δ δ'), max b (max M.length N.length), lt_min ha (lt_min hδ hδ'),
    fun q hq σ ↦ ?_⟩
  by_cases hqc : q ∈ M.toSurface.carrier
  · have hψ0 : ψ q.2 = 0 := hψ _ ((M.mem_curve_iff _).2 hqc)
      (hq.imp (fun h ↦ h.trans_le (min_le_left _ _)) fun h ↦ (le_max_left _ _).trans_lt h)
    have hf : M.toSurface.frame q = N.toSurface.frame q := by
      rcases hq with hq | hq
      · exact (hXM q (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2.trans
          (hXN q (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2.symm
      · refine (hYM q (show M.length - δ < q.2.1 from ?_)).2.trans
          (hYN q (show N.length - δ' < q.2.1 from ?_)).2.symm
        · linarith [le_max_left M.length N.length, le_max_right b (max M.length N.length)]
        · linarith [le_max_right M.length N.length, le_max_right b (max M.length N.length)]
    rw [blend, hψ0, FramedSurface.changeMatrix_eq_one2 hf, one2, angleHomotopy_self, ← one2,
      recombine_one2]
  · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero]

/-- The surface of `M` framed at height `s` by the interpolation at parameter `σ s`. -/
def blendSurface (h : IsTurningAngle M N ψ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) : FramedSurface :=
  M.toSurface.reframe (fun q ↦ blend M N ψ (σ q.1) q)
    (contDiffOn_angleHomotopy_comp (FramedSurface.contDiffOn_changeMatrix h.carrier_eq)
      h.contDiffOn (hσ.comp contDiff_fst).contDiffOn (fun q _ ↦ hσ' q.1)
      fun q hq ↦ (h.det_pos q hq).ne')
    fun _ hq ↦ (h.det_blend_pos _ hq).ne'

/-- The interpolated surface as a framed 2-bordism, between the 1-bordisms `P` and `Q` which are
its parts far below and far above. -/
def blendBordism (h : IsTurningAngle M N ψ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) {P Q : FramedBordism X Y}
    (hP : ∃ a, FramedSurface.AgreeOn (FramedSurface.belowHeight a) (blendSurface h σ hσ hσ')
      P.toSurface)
    (hQ : ∃ b, FramedSurface.AgreeOn (FramedSurface.aboveHeight b) (blendSurface h σ hσ hσ')
      Q.toSurface) : FramedTwoBordism P Q where
  toSurface := blendSurface h σ hσ hσ'
  isCompact_inter _ hK := M.isCompact_inter hK
  exists_bottom := hP
  exists_top := hQ
  exists_left := by
    obtain ⟨a, b, ha, hb⟩ := h.exists_blend_eq
    obtain ⟨δ, hδ, hX, -⟩ := M.exists_collar
    exact ⟨min a δ, lt_min ha hδ, fun q (hq : q.2.1 < min a δ) ↦
      ⟨(hX q (hq.trans_le (min_le_right _ _))).1,
        (hb q (Or.inl (hq.trans_le (min_le_left _ _))) _).trans
          (hX q (hq.trans_le (min_le_right _ _))).2⟩⟩
  exists_right := by
    obtain ⟨a, b, -, hb⟩ := h.exists_blend_eq
    obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
    refine ⟨max b M.length, fun q (hq : max b M.length < q.2.1) ↦ ?_⟩
    have hY' := hY q (show M.length - δ < q.2.1 by linarith [le_max_right b M.length])
    exact ⟨hY'.1, (hb q (Or.inr ((le_max_left _ _).trans_lt hq)) _).trans hY'.2⟩

/-- Where the parameter is zero the interpolated surface is `M`. -/
theorem agreeOn_blendSurface_zero (h : IsTurningAngle M N ψ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) {U : Set SurfaceSpace} (hU : ∀ q ∈ U, σ q.1 = 0) :
    FramedSurface.AgreeOn U (blendSurface h σ hσ hσ') M.toSurface := fun q hq ↦
  ⟨Iff.rfl, by
    change recombine (blend M N ψ (σ q.1) q) (M.toSurface.frame q) = _
    rw [hU q hq, blend_zero]⟩

/-- Where the parameter is one the interpolated surface is `N`. -/
theorem agreeOn_blendSurface_one (h : IsTurningAngle M N ψ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) {U : Set SurfaceSpace} (hU : ∀ q ∈ U, σ q.1 = 1) :
    FramedSurface.AgreeOn U (blendSurface h σ hσ hσ') N.toSurface := fun q hq ↦
  ⟨Iff.of_eq (congrArg (q ∈ ·) h.carrier_eq), by
    change recombine (blend M N ψ (σ q.1) q) (M.toSurface.frame q) = _
    rw [hU q hq, h.blend_one]⟩

/-- The interpolated array does not change under translations in height. -/
theorem IsTurningAngle.blend_translate (h : IsTurningAngle M N ψ) (σ c : ℝ) (q : SurfaceSpace) :
    blend M N ψ σ (q - (c, ((0, 0) : ℝ × Ambient))) = blend M N ψ σ q := by
  rw [show q - (c, ((0, 0) : ℝ × Ambient)) = ((q.1 + -c, q.2) : SurfaceSpace) by
      ext <;> simp [sub_eq_add_neg]]
  rw [blend, blend, FramedSurface.changeMatrix_heightInvariant M.isHeightInvariant
    N.isHeightInvariant h.carrier_eq]

/-- Moving the interpolated surface up in height moves the parameter. -/
theorem translate_blendSurface (h : IsTurningAngle M N ψ) {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ s, τ s ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : ∀ s, σ (s - c) = τ s) :
    (blendSurface h σ hσ hσ').translate c 0 = blendSurface h τ hτ hτ' := by
  refine FramedSurface.ext ?_ (funext fun q ↦ ?_)
  · change (M.toSurface.translate c 0).carrier = M.toSurface.carrier
    rw [M.isHeightInvariant c]
  · change recombine (blend M N ψ (σ (q - (c, ((0, 0) : ℝ × Ambient))).1) _) _ = _
    have hf := congrFun (congrArg FramedSurface.frame (M.isHeightInvariant c)) q
    rw [h.blend_translate, show (q - (c, ((0, 0) : ℝ × Ambient))).1 = q.1 - c from rfl, hc]
    exact congrArg (recombine _) hf

/-- Interpolated surfaces with two parameters that agree beyond some heights are equivalent. -/
theorem isEquivalent_blendSurface (h : IsTurningAngle M N ψ) {σ τ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ∀ s, τ s ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : ∀ s, R < |s| → σ s = τ s) :
    (blendSurface h σ hσ hσ').IsEquivalent (blendSurface h τ hτ hτ') := by
  obtain ⟨a, b, ha, hb⟩ := h.exists_blend_eq
  set ρ : ℝ → ℝ → ℝ := fun r s ↦ σ s + unitClamp r * (τ s - σ s)
  have hρ : ∀ r, ContDiff ℝ ∞ (ρ r) := fun r ↦ hσ.add (contDiff_const.mul (hτ.sub hσ))
  have hρ' : ∀ r s, ρ r s ∈ Icc (0 : ℝ) 1 := fun r s ↦
    (convex_Icc 0 1).add_smul_sub_mem (t := unitClamp r) (hσ' s) (hτ' s)
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine FramedSurface.IsEquivalent.of_framingIsotopy (K := Icc (-R) R ×ˢ Icc a b)
    (H := fun r ↦ (blendSurface h (ρ r) (hρ r) (hρ' r)).frame) rfl
    (isCompact_Icc.prod isCompact_Icc)
    ⟨?_, fun r ↦ (blendSurface h (ρ r) (hρ r) (hρ' r)).contDiffOn_frame,
      fun r ↦ (blendSurface h (ρ r) (hρ r) (hρ' r)).isTangentFrame, fun r q hq hqK ↦ ?_⟩
    (fun q _ ↦ ?_) fun q _ ↦ ?_
  · have hA : ContinuousOn (FramedSurface.changeMatrix M.toSurface N.toSurface)
        M.toSurface.carrier :=
      (FramedSurface.contDiffOn_changeMatrix h.carrier_eq).continuousOn
    have hsnd : MapsTo (fun x : ℝ × SurfaceSpace ↦ x.2) (univ ×ˢ M.toSurface.carrier)
        M.toSurface.carrier := fun _ hx ↦ hx.2
    have hs : Continuous fun x : ℝ × SurfaceSpace ↦ ρ x.1 x.2.1 := by
      have hc : Continuous unitClamp := by unfold unitClamp; fun_prop
      have := hσ.continuous
      have := hτ.continuous
      fun_prop
    have hψ : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ ψ x.2.2) (univ ×ˢ M.toSurface.carrier) :=
      h.contDiffOn.continuousOn.comp continuous_snd.continuousOn hsnd
    have hB : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ blend M N ψ (ρ x.1 x.2.1) x.2)
        (univ ×ˢ M.toSurface.carrier) := by
      have hA' : ContinuousOn (fun x : ℝ × SurfaceSpace ↦
          FramedSurface.changeMatrix M.toSurface N.toSurface x.2) (univ ×ˢ M.toSurface.carrier) :=
        hA.comp continuous_snd.continuousOn hsnd
      unfold blend
      exact ContinuousOn.comp' (f := fun x : ℝ × SurfaceSpace ↦
          ((FramedSurface.changeMatrix M.toSurface N.toSurface x.2, ψ x.2.2), ρ x.1 x.2.1))
        continuousOn_angleHomotopy ((hA'.prodMk hψ).prodMk hs.continuousOn)
        fun x hx ↦ rowNorm_pos_of_det_ne_zero (h.det_pos _ hx.2).ne'
    have hF := M.toSurface.contDiffOn_frame.continuousOn.comp continuous_snd.continuousOn hsnd
    refine continuousOn_pi.2 fun i ↦ ?_
    refine (((continuousOn_pi.1 (continuousOn_pi.1 hB i) 0).smul (continuousOn_pi.1 hF 0)).add
      ((continuousOn_pi.1 (continuousOn_pi.1 hB i) 1).smul (continuousOn_pi.1 hF 1))).congr
      fun x _ ↦ ?_
    change recombine (blend M N ψ (ρ x.1 x.2.1) x.2) (M.toSurface.frame x.2) i = _
    simp [recombine, Fin.sum_univ_two]
  · change recombine (blend M N ψ (ρ r q.1) q) _ = recombine (blend M N ψ (τ q.1) q) _
    by_cases hs : q.1 ∈ Icc (-R) R
    · have ht : q.2.1 < a ∨ b < q.2.1 := by
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        exact hqK ⟨hs, hcon⟩
      rw [hb q ht, hb q ht]
    · have : R < |q.1| := not_le.1 fun h' ↦ hs (abs_le.1 h')
      simp [ρ, hR _ this]
  · change recombine (blend M N ψ (ρ 0 q.1) q) _ = _
    simp [ρ, unitClamp]
    rfl
  · change recombine (blend M N ψ (ρ 1 q.1) q) _ = _
    simp [ρ, unitClamp]
    rfl

/-- Two framed 1-bordisms on one curve whose change of frame has an angle vanishing near the ends
are joined by 2-bordisms that are inverse to each other up to equivalence, the first of them an
interpolation of the two framings. -/
theorem IsTurningAngle.exists_inverse (h : IsTurningAngle M N ψ) :
    ∃ (S : FramedTwoBordism M N) (T : FramedTwoBordism N M),
      (∃ U, S.IsVertComp T U ∧ U.IsEquivalent (FramedTwoBordism.id M)) ∧
        (∃ V, T.IsVertComp S V ∧ V.IsEquivalent (FramedTwoBordism.id N)) ∧
        ∃ σ hσ hσ', S.toSurface = blendSurface h σ hσ hσ' := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσ0 : ∀ s, s ≤ 0 → σ s = 0 := fun s ↦ Real.smoothTransition.zero_of_nonpos
  have hσ1 : ∀ s, 1 ≤ s → σ s = 1 := fun s ↦ Real.smoothTransition.one_of_one_le
  have hflip : ∀ {f : ℝ → ℝ}, (∀ s, f s ∈ Icc (0 : ℝ) 1) → ∀ s, 1 - f s ∈ Icc (0 : ℝ) 1 :=
    fun hf s ↦ ⟨sub_nonneg.2 (hf s).2, sub_le_self _ (hf s).1⟩
  have hτ : ContDiff ℝ ∞ fun s ↦ 1 - σ s := contDiff_const.sub hσ
  have hshift : ContDiff ℝ ∞ fun s : ℝ ↦ σ (s - 3) := hσ.comp (contDiff_id.sub contDiff_const)
  have hτ3 : ContDiff ℝ ∞ fun s ↦ 1 - σ (s - 3) := contDiff_const.sub hshift
  have hshiftI : ∀ s, σ (s - 3) ∈ Icc (0 : ℝ) 1 := fun s ↦ hσI (s - 3)
  have hτI : ∀ s, 1 - σ s ∈ Icc (0 : ℝ) 1 := hflip hσI
  have hτ3I : ∀ s, 1 - σ (s - 3) ∈ Icc (0 : ℝ) 1 := hflip hshiftI
  set u : ℝ → ℝ := fun s ↦ σ s * (1 - σ (s - 3))
  have hu : ContDiff ℝ ∞ u := hσ.mul hτ3
  have huI : ∀ s, u s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨mul_nonneg (hσI s).1 (hflip hσI _).1, mul_le_one₀ (hσI s).2 (hflip hσI _).1 (hflip hσI _).2⟩
  have hu0 : ∀ s, (s ≤ 0 ∨ 4 ≤ s) → u s = 0 := fun s hs ↦ by
    rcases hs with hs | hs
    · simp [u, hσ0 s hs]
    · simp [u, hσ1 (s - 3) (by linarith)]
  have hlow : ∀ q : SurfaceSpace, q ∈ FramedSurface.belowHeight 0 → q.1 ≤ 0 :=
    fun _ hq ↦ le_of_lt hq
  have hhigh : ∀ q : SurfaceSpace, q ∈ FramedSurface.aboveHeight 4 → 4 ≤ q.1 :=
    fun _ hq ↦ le_of_lt hq
  let S : FramedTwoBordism M N := blendBordism h hσ hσI
    ⟨0, agreeOn_blendSurface_zero h hσ hσI fun q hq ↦ hσ0 _ (hlow q hq)⟩
    ⟨4, agreeOn_blendSurface_one h hσ hσI fun q hq ↦ hσ1 _ (by linarith [hhigh q hq])⟩
  let T : FramedTwoBordism N M := blendBordism h hτ hτI
    ⟨0, agreeOn_blendSurface_one h hτ hτI fun q hq ↦ by simp [hσ0 _ (hlow q hq)]⟩
    ⟨4, agreeOn_blendSurface_zero h hτ hτI fun q hq ↦ by
      simp [hσ1 q.1 (by linarith [hhigh q hq])]⟩
  let U : FramedTwoBordism M M := blendBordism h hu huI
    ⟨0, agreeOn_blendSurface_zero h hu huI fun q hq ↦ hu0 _ (Or.inl (hlow q hq))⟩
    ⟨4, agreeOn_blendSurface_zero h hu huI fun q hq ↦ hu0 _ (Or.inr (hhigh q hq))⟩
  have hv : ContDiff ℝ ∞ fun s ↦ 1 - u s := contDiff_const.sub hu
  have hvI : ∀ s, 1 - u s ∈ Icc (0 : ℝ) 1 := hflip huI
  let V : FramedTwoBordism N N := blendBordism h hv hvI
    ⟨0, agreeOn_blendSurface_one h hv hvI fun q hq ↦ by simp [hu0 _ (Or.inl (hlow q hq))]⟩
    ⟨4, agreeOn_blendSurface_one h hv hvI fun q hq ↦ by simp [hu0 _ (Or.inr (hhigh q hq))]⟩
  have hmid : ∀ q : SurfaceSpace, q ∈ FramedSurface.aboveHeight 1 → σ q.1 = 1 := fun q hq ↦
    hσ1 _ (le_of_lt hq)
  have hmid' : ∀ q : SurfaceSpace, q ∈ FramedSurface.belowHeight 3 → σ (q.1 - 3) = 0 :=
    fun q hq ↦
    hσ0 _ (by linarith [show q.1 < 3 from hq])
  have hT : T.toSurface.translate 3 0 = blendSurface h _ hτ3 hτ3I :=
    translate_blendSurface h hτ hτI hτ3 hτ3I fun _ ↦ rfl
  have hS : S.toSurface.translate 3 0 = blendSurface h _ hshift hshiftI :=
    translate_blendSurface h hσ hσI hshift hshiftI fun _ ↦ rfl
  refine ⟨S, T, ⟨U, ⟨3, 1, 3, by norm_num, agreeOn_blendSurface_one h hσ hσI hmid, ?_, ?_, ?_⟩,
    ?_⟩, ⟨V, ⟨3, 1, 3, by norm_num, agreeOn_blendSurface_zero h hτ hτI fun q hq ↦ by
      simp [hmid q hq], ?_, ?_, ?_⟩, ?_⟩, σ, hσ, hσI, rfl⟩
  · rw [hT]
    exact agreeOn_blendSurface_one h hτ3 hτ3I fun q hq ↦ by simp [hmid' q hq]
  · exact fun q hq ↦ ⟨Iff.rfl, by
      change recombine (blend M N ψ (u q.1) q) _ = recombine (blend M N ψ (σ q.1) q) _
      simp [u, hmid' q hq]⟩
  · rw [hT]
    exact fun q hq ↦ ⟨Iff.rfl, by
      change recombine (blend M N ψ (u q.1) q) _ = recombine (blend M N ψ (1 - σ (q.1 - 3)) q) _
      simp [u, hmid q hq]⟩
  · have hz : blendSurface h (fun _ ↦ 0) contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩) =
        M.toSurface := FramedSurface.eq_of_agreeOn_univ
          (agreeOn_blendSurface_zero h _ _ fun _ _ ↦ rfl)
    change U.toSurface.IsEquivalent M.toSurface
    rw [← hz]
    exact isEquivalent_blendSurface h hu huI _ _ (R := 4) fun s hs ↦
      hu0 s ((lt_abs.1 hs).symm.imp (fun h ↦ by linarith) le_of_lt)
  · rw [hS]
    exact agreeOn_blendSurface_zero h hshift hshiftI hmid'
  · exact fun q hq ↦ ⟨Iff.rfl, by
      change recombine (blend M N ψ (1 - u q.1) q) _ = recombine (blend M N ψ (1 - σ q.1) q) _
      simp [u, hmid' q hq]⟩
  · rw [hS]
    exact fun q hq ↦ ⟨Iff.rfl, by
      change recombine (blend M N ψ (1 - u q.1) q) _ = recombine (blend M N ψ (σ (q.1 - 3)) q) _
      simp [u, hmid q hq]⟩
  · have hz : blendSurface h (fun _ ↦ 1) contDiff_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) =
        N.toSurface := FramedSurface.eq_of_agreeOn_univ
          (agreeOn_blendSurface_one h _ _ fun _ _ ↦ rfl)
    change V.toSurface.IsEquivalent N.toSurface
    rw [← hz]
    exact isEquivalent_blendSurface h hv hvI _ _ (R := 4) fun s hs ↦ by
      simp [hu0 s ((lt_abs.1 hs).symm.imp (fun h ↦ by linarith) le_of_lt)]

end FramedBordism

end CobordismLow
