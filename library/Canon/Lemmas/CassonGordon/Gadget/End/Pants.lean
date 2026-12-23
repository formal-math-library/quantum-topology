/-
The end of the pants gadget.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Basic
import Canon.Lemmas.CassonGordon.Gadget.End.Tube
import Canon.Lemmas.CassonGordon.Gadget.PantsArmChart

/-!
# The end of the pants gadget

The centre is a cover of the plane without `0` and `1`, times a complex line.  Where the fibre
coordinate `w` is longer than one its height is `log (|w| - 1)`, the shift scales `w`, and the
projection sends the point to the squeezed outer piece over the point of the sphere of `x` and the
direction of `w`.  The plane is identified with the sphere without three points, exactly on the
discs.

## Main definitions and results

* `CassonGordon.IsPantsSphere`.
* `CassonGordon.PantsCentre.endMaps`.
* `CassonGordon.PantsCentre.exists_compact_cover`.
-/

open Set Function Filter Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A picture of the plane without `0` and `1` on the sphere without three points, which is the
disc coordinate near the three ends. -/
structure IsPantsSphere (σ : ℝ) (k : ℂ → ℂ × ℝ) : Prop where
  /-- The picture is continuous. -/
  continuousOn : ContinuousOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1}
  /-- It is faithful. -/
  injOn : InjOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1}
  /-- It is onto the sphere without the centres. -/
  image_eq : k '' {x : ℂ | x ≠ 0 ∧ x ≠ 1} = {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0}
  /-- Near the ends it is the disc coordinate. -/
  point_eq : ∀ (i : Fin 3) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
    k ((PantsCentre.endOf i).point (w / 4)) = disc σ i w

theorem IsPantsSphere.mem {σ : ℝ} {k : ℂ → ℂ × ℝ} (hk : IsPantsSphere σ k) {x : ℂ}
    (hx : x ≠ 0 ∧ x ≠ 1) : k x ∈ sphereTwo ∧ ∀ j, discRadius σ j (k x) ≠ 0 :=
  hk.image_eq.subset (mem_image_of_mem k hx)

namespace PantsCentre

variable {n : ℕ} {a b : ℤ}

/-- The part of the centre where the fibre coordinate is long. -/
def endSet : Set (PantsCentre n a b) := {p | 1 < ‖p.fibre‖}

/-- Its height. -/
def endHeight (p : PantsCentre n a b) : ℝ := Real.log (‖p.fibre‖ - 1)

/-- Its shift to a height. -/
def endShift (p : PantsCentre n a b) (s : ℝ) : PantsCentre n a b :=
  mk p.x (((((1 + Real.exp s) / ‖p.fibre‖ : ℝ)) : ℂ) * p.fibre) p.root p.x_ne_zero p.x_ne_one
    p.root_pow

theorem isOpen_endSet : IsOpen (endSet (n := n) (a := a) (b := b)) :=
  isOpen_lt continuous_const continuous_fibre.norm

theorem fibre_ne_zero_of_mem {p : PantsCentre n a b} (hp : p ∈ endSet) : p.fibre ≠ 0 :=
  norm_pos_iff.1 (zero_lt_one.trans hp)

theorem norm_fibre_endShift {p : PantsCentre n a b} (hp : p ∈ endSet) (s : ℝ) :
    ‖(endShift p s).fibre‖ = 1 + Real.exp s := by
  rw [endShift, fibre_mk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (fibre_ne_zero_of_mem hp))]

theorem axisUnit_fibre_endShift {p : PantsCentre n a b} (hp : p ∈ endSet) (s : ℝ) :
    axisUnit (endShift p s).fibre = axisUnit p.fibre := by
  rw [endShift, fibre_mk, axisUnit_real_mul (div_pos (by positivity)
    (norm_pos_iff.2 (fibre_ne_zero_of_mem hp)))]

section Maps

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ} {k : ℂ → ℂ × ℝ}
  (hk : IsPantsSphere σ k)
include hσ hσ1 hk

/-- The projection of the centre. -/
def endProjection (p : Fin 3 → ℤ) (z : PantsCentre n a b) : space σ p :=
  squeezedOuter hσ hσ1 p (k z.x) (hk.mem ⟨z.x_ne_zero, z.x_ne_one⟩) (axisUnit z.fibre)

theorem continuousAt_endProjection {z : PantsCentre n a b} (hz : z ∈ endSet) :
    ContinuousAt (endProjection hσ hσ1 hk p) z := by
  let S : Set (PantsCentre n a b) := {z | z.fibre ≠ 0}
  have hS : IsOpen S := isOpen_ne.preimage continuous_fibre
  have h : ContinuousOn (endProjection hσ hσ1 hk p) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_squeezedOuter hσ hσ1 p ?_ ?_
      fun z => hk.mem ⟨z.1.x_ne_zero, z.1.x_ne_one⟩
    · exact hk.continuousOn.comp_continuous (continuous_x.comp continuous_subtype_val)
        fun z => ⟨z.1.x_ne_zero, z.1.x_ne_one⟩
    · exact continuous_iff_continuousAt.2 fun z => ContinuousAt.comp'
        (continuousAt_axisUnit z.2) (continuous_fibre.comp continuous_subtype_val).continuousAt
  exact h.continuousAt (hS.mem_nhds (fibre_ne_zero_of_mem hz))

variable [NeZero n] (A : ∀ i, PantsArm n a b (endOf i)) (ε : Fin 3 → ℤˣ)
  (hweight : ∀ i, (A i).weight = (ε i : ℤ)) (hp : ∀ i, p i = -(ε i : ℤ) * (A i).order)
include hweight hp

omit hσ hσ1 hk hp [NeZero n] in
/-- The exponent is inverse to the weight. -/
theorem weight_mul_self (i : Fin 3) :
    (((ε i : ℤ) * (A i).leg.weight : ℤ) : ZMod (A i).leg.order) = 1 := by
  show (((ε i : ℤ) * (A i).weight : ℤ) : ZMod (A i).leg.order) = 1
  rw [hweight i]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- On the region the two projections agree. -/
theorem endProjection_map (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region)
    (hv0 : Leg.snd v ≠ 0) :
    endProjection hσ hσ1 hk p ((A i).map v) =
      (A i).leg.tubeProj σ p i (ε i) (-ε i) (ε i) v := by
  symm
  have hf := Leg.fst_ne_zero hv
  have hunit : Leg.unit v = (axisUnit (Leg.fst v) : ℂ) := (coe_axisUnit hf).symm
  refine (A i).leg.tubeProj_eq_squeezedOuter hσ hσ1 i (ε i) (-ε i) (ε i) hv _ ?_ ?_
  · rw [(A i).fibre_map hv, PantsArm.lineCoord, hunit, mul_comm, ← Circle.coe_zpow,
      axisUnit_circle_mul _ hv0, hweight i]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, mul_comm]
  · have hd : (A i).discCoord v = (((1 - ‖Leg.fst v‖⁻¹ : ℝ) : ℂ) *
        ((axisUnit (Leg.fst v) ^ (A i).order : Circle) : ℂ)) / 4 := by
      rw [PantsArm.discCoord, PantsArm.discRadius, hunit, Circle.coe_pow]
      push_cast
      ring
    have hr1 : ‖((1 - ‖Leg.fst v‖⁻¹ : ℝ) : ℂ) *
        ((axisUnit (Leg.fst v) ^ (A i).order : Circle) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := inv_lt_one_of_one_lt₀ (Leg.mem_region.1 hv)
      have := inv_nonneg.2 (norm_nonneg (Leg.fst v))
      constructor <;> linarith
    have hr0 : ((1 - ‖Leg.fst v‖⁻¹ : ℝ) : ℂ) *
        ((axisUnit (Leg.fst v) ^ (A i).order : Circle) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2
        (sub_ne_zero.2 (inv_lt_one_of_one_lt₀ (Leg.mem_region.1 hv)).ne'))
        (Circle.coe_ne_zero _)
    rw [(A i).x_map hv, hd, hk.point_eq i _ hr0 hr1, (A i).fibre_map hv, PantsArm.lineCoord, hunit,
      mul_comm (Leg.snd v), ← Circle.coe_zpow, axisUnit_circle_mul _ hv0, hweight i, hp i]
    congr 3
    set φ := axisUnit (Leg.fst v)
    set η := axisUnit (Leg.snd v)
    show φ ^ (A i).order =
      (η ^ (A i).order) ^ (ε i : ℤ) * (φ ^ (-(ε i : ℤ)) * η) ^ (-(ε i : ℤ) * (A i).order)
    simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
    rw [← mul_assoc, mul_comm _ (φ ^ _), mul_assoc, ← zpow_add]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- **The maps of the end of the pants gadget.** -/
def endMaps : EndMaps (centre A) (space σ p) where
  centreSet := endSet
  legSet _ := Leg.endSet 1
  centreHeight := endHeight
  legHeight _ := Leg.endHeight 1
  centreShift := endShift
  legShift _ := Leg.endShift 1
  centreProj := endProjection hσ hσ1 hk p
  legProj i := (A i).leg.tubeProj σ p i (ε i) (-ε i) (ε i)
  isOpen_centreSet := isOpen_endSet
  isOpen_legSet _ := Leg.isOpen_endSet
  legSet_subset i := (A i).leg.endSet_subset zero_le_one
  smul_mem g z hz := by
    show 1 < ‖(g • z).fibre‖
    rwa [fibre_smul]
  rot_mem i h _ hv := (A i).leg.rot_mem_endSet h hv
  centreShift_mem z hz s := by
    show 1 < ‖(endShift z s).fibre‖
    rw [norm_fibre_endShift hz]
    linarith [Real.exp_pos s]
  legShift_mem _ _ hv s := Leg.endShift_mem zero_le_one hv s
  contMDiffOn_centreHeight z hz := by
    have h1 : ContDiffAt ℝ ∞ (fun q => Real.log (‖(pairEquiv.symm q).2‖ - 1)) z.proj :=
      (((contDiff_snd.comp pairEquiv.symm.contDiff).contDiffAt.norm ℝ
        (fibre_ne_zero_of_mem hz)).sub contDiffAt_const).log (sub_pos.2 (hz : 1 < ‖z.fibre‖)).ne'
    exact (h1.contMDiffAt.comp z (isLocalDiffeomorph_proj.contMDiff z)).contMDiffWithinAt
  contDiffOn_legHeight _ v hv :=
    (Leg.contDiffAt_endHeight hv (Leg.snd_ne_zero_of_mem_endSet zero_le_one hv)).contDiffWithinAt
  contMDiffOn_centreShift := by
    rintro ⟨z, s⟩ ⟨hz, -⟩
    refine (contMDiffAt_of_comp_proj ?_ ?_).contMDiffWithinAt
    · refine IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.prodMk
        (pairEquiv.continuous.continuousAt.comp (ContinuousAt.prodMk
          (continuous_x.comp continuous_fst).continuousAt
          ((Complex.continuous_ofReal.continuousAt.comp ?_).mul
            (continuous_fibre.comp continuous_fst).continuousAt)))
        (continuous_root.comp continuous_fst).continuousAt)
      exact (continuousAt_const.add (Real.continuous_exp.continuousAt.comp continuousAt_snd)).div
        (continuous_fibre.comp continuous_fst).norm.continuousAt
        (norm_ne_zero_iff.2 (fibre_ne_zero_of_mem hz))
    · let F : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) := fun q =>
        pairEquiv ((pairEquiv.symm q.1).1,
          (((1 + Real.exp q.2) / ‖(pairEquiv.symm q.1).2‖ : ℝ) : ℂ) * (pairEquiv.symm q.1).2)
      have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) × ℝ => (pairEquiv.symm q.1).2)
          (z.proj, s) :=
        (contDiff_snd.comp (pairEquiv.symm.contDiff.comp contDiff_fst)).contDiffAt
      have hF : ContDiffAt ℝ ∞ F (z.proj, s) :=
        pairEquiv.contDiff.contDiffAt.comp _ (ContDiffAt.prodMk
          (contDiff_fst.comp (pairEquiv.symm.contDiff.comp contDiff_fst)).contDiffAt
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
            ((contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp _ contDiffAt_snd)).div
              (h2.norm ℝ (fibre_ne_zero_of_mem hz))
              (norm_ne_zero_iff.2 (fibre_ne_zero_of_mem hz)))).mul h2))
      exact hF.contMDiffAt.comp (g := F) (f := fun q : PantsCentre n a b × ℝ => (q.1.proj, q.2))
        (z, s) (((isLocalDiffeomorph_proj.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
          (z, s))
  contDiffOn_legShift _ := fun a ha =>
    (Leg.contDiffAt_endShift zero_le_one ha.1 a.2).contDiffWithinAt
  continuousOn_centreProj z hz := (continuousAt_endProjection hσ hσ1 hk hz).continuousWithinAt
  continuousOn_legProj i := (A i).leg.continuousOn_tubeProj hσ hσ1 i _ _ _ zero_le_one
  smul_eq g z _ := by
    refine ⟨by simp [endHeight], ?_, fun s => ext (by simp [endShift]) (by simp [endShift])
      (by simp [endShift])⟩
    simp only [endProjection, fibre_smul, x_smul]
  rot_eq i h v hv := ⟨(A i).leg.endHeight_rot 1 h v,
    (A i).leg.tubeProj_rot (weight_mul_self A ε hweight i) i _ _ zero_le_one h hv,
    fun s => (A i).leg.endShift_rot 1 h v s⟩
  centreShift_eq z hz := by
    have h0 := norm_ne_zero_iff.2 (fibre_ne_zero_of_mem hz)
    have h1 : (0 : ℝ) < ‖z.fibre‖ - 1 := sub_pos.2 hz
    refine ⟨ext (by simp [endShift]) ?_ (by simp [endShift]), fun s => ⟨?_, ?_, fun s' => ?_⟩⟩
    · rw [endShift, fibre_mk, endHeight, Real.exp_log h1, add_sub_cancel, div_self h0,
        Complex.ofReal_one, one_mul]
    · rw [endHeight, norm_fibre_endShift hz, add_sub_cancel_left, Real.log_exp]
    · simp only [endProjection, axisUnit_fibre_endShift hz]
      simp [endShift]
    · refine ext (by simp [endShift]) ?_ (by simp [endShift])
      have h2 : (0 : ℝ) < 1 + Real.exp s := by positivity
      rw [show (endShift (endShift z s) s').fibre =
        (((1 + Real.exp s') / ‖(endShift z s).fibre‖ : ℝ) : ℂ) * (endShift z s).fibre from
          fibre_mk ..,
        norm_fibre_endShift hz, endShift, fibre_mk, endShift, fibre_mk, ← mul_assoc,
        ← Complex.ofReal_mul, div_mul_div_cancel₀ h2.ne']
  legShift_eq i v hv := ⟨Leg.endShift_height zero_le_one hv, fun s =>
    ⟨Leg.endHeight_endShift zero_le_one hv s, by
      refine congrArg (tubeChart σ p i) (Subtype.ext ?_)
      have hpos : (0 : ℝ) < (1 + Real.exp s) / ‖Leg.snd v‖ :=
        div_pos (by positivity) (norm_pos_iff.2 (Leg.snd_ne_zero_of_mem_endSet zero_le_one hv))
      simp only [Leg.tubeCoord, Leg.meridian, Leg.endShift, Leg.fst_pairEquiv, Leg.snd_pairEquiv,
        axisUnit_real_mul hpos],
    fun s' => Leg.endShift_endShift zero_le_one hv s s'⟩⟩
  exists_smul_of_eq z hz z' hz' ht he := by
    obtain ⟨hx, hu⟩ := squeezedOuter_inj hσ hσ1 he
    have hx' : z.x = z'.x := hk.injOn ⟨z.x_ne_zero, z.x_ne_one⟩ ⟨z'.x_ne_zero, z'.x_ne_one⟩ hx
    have hn : ‖z.fibre‖ = ‖z'.fibre‖ := by
      have := Real.log_injOn_pos (mem_Ioi.2 (sub_pos.2 (hz : 1 < ‖z.fibre‖)))
        (mem_Ioi.2 (sub_pos.2 (hz' : 1 < ‖z'.fibre‖))) ht
      linarith
    refine ⟨rootsOfUnity.mkOfPowEq (z'.root / z.root) ?_, ext ?_ ?_ ?_⟩
    · rw [div_pow, z'.root_pow, z.root_pow, hx', div_self
        (pantsFunction_ne_zero z'.x_ne_zero z'.x_ne_one)]
    · rw [x_smul, hx']
    · rw [fibre_smul, ← norm_mul_axisUnit z.fibre, ← norm_mul_axisUnit z'.fibre, hu, hn]
    · rw [root_smul, rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ z.root_ne_zero]
  exists_rot_of_eq i j v hv w hw ht he := by
    obtain rfl := (A i).leg.eq_of_tubeProj_eq he
    exact ⟨rfl, (A i).leg.exists_rot_of_tubeProj_eq (weight_mul_self A ε hweight i) hσ hσ1 i _ _
      hv hw ht he⟩
  mem_region_of_eq i z _ v _ _ he :=
    (A i).leg.one_lt_norm_fst_of_tubeProj_eq hσ hσ1 i _ _ _ he.symm
  arm_mem_iff i v hv := by
    show 1 < ‖((A i).map v).fibre‖ ↔ 1 < ‖Leg.snd v‖
    rw [(A i).fibre_map hv, PantsArm.lineCoord, norm_mul, norm_zpow, Leg.norm_unit hv, one_zpow,
      mul_one]
  arm_eq i v hv hve := by
    refine ⟨?_, endProjection_map hσ hσ1 hk A ε hweight hp i hv
      (Leg.snd_ne_zero_of_mem_endSet zero_le_one hve), fun s => ?_⟩
    · show Real.log (‖((A i).map v).fibre‖ - 1) = Real.log (‖Leg.snd v‖ - 1)
      rw [(A i).fibre_map hv, PantsArm.lineCoord, norm_mul, norm_zpow, Leg.norm_unit hv, one_zpow,
        mul_one]
    have hf : Leg.fst (Leg.endShift 1 v s) = Leg.fst v := Leg.fst_pairEquiv _
    have hr : Leg.endShift 1 v s ∈ Leg.region := by
      rw [Leg.mem_region, hf]
      exact hv
    have hu : Leg.unit (Leg.endShift 1 v s) = Leg.unit v := by rw [Leg.unit, Leg.unit, hf]
    have hd : (A i).discCoord (Leg.endShift 1 v s) = (A i).discCoord v := by
      simp only [PantsArm.discCoord, PantsArm.discRadius, hf, hu]
    refine ⟨hr, ext ?_ ?_ ?_⟩
    · show ((A i).map (Leg.endShift 1 v s)).x = (endShift ((A i).map v) s).x
      rw [(A i).x_map hr, hd]
      show _ = (endShift ((A i).map v) s).x
      rw [endShift, x_mk, (A i).x_map hv]
    · show ((A i).map (Leg.endShift 1 v s)).fibre = (endShift ((A i).map v) s).fibre
      rw [(A i).fibre_map hr, PantsArm.lineCoord, hu]
      show _ = (endShift ((A i).map v) s).fibre
      rw [endShift, fibre_mk, (A i).fibre_map hv, PantsArm.lineCoord, norm_mul, norm_zpow,
        Leg.norm_unit hv, one_zpow, mul_one]
      simp only [Leg.endShift, Leg.snd_pairEquiv]
      ring
    · show ((A i).map (Leg.endShift 1 v s)).root = (endShift ((A i).map v) s).root
      rw [(A i).root_map hr]
      show _ = (endShift ((A i).map v) s).root
      rw [endShift, root_mk, (A i).root_map hv]
      simp only [PantsArm.root, PantsArm.discRadius, hf, hu, hd]
  exists_proj_eq e := by
    rcases e.2 with ⟨x, hx, he⟩ | he
    · by_cases hsmall : ∃ i, discRadius σ i x.1 < 1
      · obtain ⟨i, hi⟩ := hsmall
        obtain ⟨y, hy, -, -, hye⟩ := exists_tubeEmb_eq (p := p) hσ hσ1 hx hi
        obtain ⟨v, hv, hve⟩ := (A i).leg.exists_tubeProj_eq (σ := σ) (p := p) i (ε i) (-ε i) (ε i)
          zero_le_one ⟨y, hy⟩
        exact Or.inr ⟨i, v, hv, hve.trans (Subtype.ext (hye.trans he))⟩
      · simp only [not_exists, not_lt] at hsmall
        obtain ⟨x₀, hx₀, hk₀⟩ := hk.image_eq.symm.subset
          (⟨x.1.2, fun j => (zero_lt_one.trans_le (hsmall j)).ne'⟩ :
            (x.1 : ℂ × ℝ) ∈ {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0})
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (pantsFunction a b x₀) (NeZero.pos n)
        refine Or.inl ⟨mk x₀ (((2 : ℝ) : ℂ) * x.2) y hx₀.1 hx₀.2 hy, ?_, Subtype.ext ?_⟩
        · show 1 < ‖(mk x₀ (((2 : ℝ) : ℂ) * x.2) y hx₀.1 hx₀.2 hy).fibre‖
          rw [fibre_mk, norm_mul, Complex.norm_real, Circle.norm_coe]
          norm_num
        · rw [← he]
          refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) (Circle.ext ?_))
          · show squeeze σ (k (mk x₀ (((2 : ℝ) : ℂ) * x.2) y hx₀.1 hx₀.2 hy).x) = _
            rw [x_mk, hk₀, squeeze_of_forall hsmall]
          · show (axisUnit (mk x₀ (((2 : ℝ) : ℂ) * x.2) y hx₀.1 hx₀.2 hy).fibre : ℂ) = _
            rw [fibre_mk, axisUnit_real_mul two_pos, coe_axisUnit (Circle.coe_ne_zero _),
              Circle.norm_coe, Complex.ofReal_one, div_one]
    · obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 he
      obtain ⟨v, hv, hve⟩ := (A i).leg.exists_tubeProj_eq (σ := σ) (p := p) i (ε i) (-ε i) (ε i)
        zero_le_one ⟨y, hy⟩
      exact Or.inr ⟨i, v, hv, hve.trans (Subtype.ext hye)⟩
  isClosed_centre_tail t := by
    convert isClosed_le (continuous_const (y := 1 + Real.exp t))
      (continuous_fibre (n := n) (a := a) (b := b)).norm using 1
    ext z
    refine ⟨fun hh => ?_, fun (h : 1 + Real.exp t ≤ ‖z.fibre‖) => ?_⟩
    · have h1 : 1 < ‖z.fibre‖ := hh.1
      have := (Real.le_log_iff_exp_le (sub_pos.2 h1)).1 hh.2
      show 1 + Real.exp t ≤ ‖z.fibre‖
      linarith
    · have h1 : 1 < ‖z.fibre‖ := by linarith [Real.exp_pos t]
      exact ⟨h1, (Real.le_log_iff_exp_le (sub_pos.2 h1)).2 (by linarith)⟩
  isClosed_leg_tail i t := (A i).leg.isClosed_tail t

end Maps

/-- **Compact sets cover what is below a height**, off balls round the origins of the legs. -/
theorem exists_compact_cover [NeZero n] (A : ∀ i, PantsArm n a b (endOf i)) (t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K₀ : Set (PantsCentre n a b), IsCompact K₀ ∧ ∃ K₁ : ∀ i, Set (A i).leg.Plane,
      (∀ i, IsCompact (K₁ i)) ∧
      (∀ z : PantsCentre n a b, z ∈ K₀ ∨ (z ∈ endSet ∧ t < endHeight z) ∨
        ∃ (i : Fin 3) (g : rootsOfUnity n ℂ), ∃ v : (A i).leg.Plane,
          (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ g • (A i).map v = z ∧ v ∈ K₁ i) ∧
      ∀ i (v : (A i).leg.Plane), v ∈ K₁ i ∨ ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ ∨
        ((v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.endSet 1 ∧
          t < Leg.endHeight 1 (v : EuclideanSpace ℝ (Fin 4))) ∨
        ((v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ (A i).map v ∈ K₀) := by
  set T := 1 + Real.exp t
  let K₀ : Set (PantsCentre n a b) :=
    {z | ‖z.fibre‖ ≤ T ∧ ∀ i, 1 / 8 ≤ ‖(endOf i).coord z.x‖}
  let K₁ : ∀ i, Set (A i).leg.Plane := fun i => {v | ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 ∧
    ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ≤ T ∧ δ ≤ ‖(v : EuclideanSpace ℝ (Fin 4))‖}
  have hhigh : ∀ {r : ℝ}, T < r → 1 < r ∧ t < Real.log (r - 1) := fun {r} hr => by
    have h1 : 1 < r := by linarith [Real.exp_pos t]
    exact ⟨h1, (Real.lt_log_iff_exp_lt (sub_pos.2 h1)).2 (by linarith)⟩
  have hK₀ : IsCompact K₀ := by
    let S : Set (EuclideanSpace ℝ (Fin 4) × ℂ) := {w | ‖(pairEquiv.symm w.1).2‖ ≤ T ∧
      1 / 8 ≤ ‖(pairEquiv.symm w.1).1‖ ∧ 1 / 8 ≤ ‖(pairEquiv.symm w.1).1 - 1‖ ∧
      ‖(pairEquiv.symm w.1).1‖ ≤ 8}
    have hne : ∀ w ∈ S, (pairEquiv.symm w.1).1 ≠ 0 ∧ (pairEquiv.symm w.1).1 - 1 ≠ 0 :=
      fun w hw => ⟨norm_pos_iff.1 (by linarith [hw.2.1]), norm_pos_iff.1 (by linarith [hw.2.2.1])⟩
    have hS : IsClosed S := by
      simp only [S, Set.ofPred_and]
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le continuous_const ?_).inter
        ((isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const))) <;> fun_prop
    have hf : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 4) × ℂ =>
        pantsFunction a b (pairEquiv.symm w.1).1) S := fun w hw => by
      have hx : ContinuousAt
          (fun w : EuclideanSpace ℝ (Fin 4) × ℂ => (pairEquiv.symm w.1).1) w :=
        (continuous_fst.comp (pairEquiv.symm.continuous.comp continuous_fst)).continuousAt
      exact ((hx.zpow₀ a (.inl (hne w hw).1)).mul
        ((hx.sub continuousAt_const).zpow₀ b (.inl (hne w hw).2))).continuousWithinAt
    have hC : IsCompact {x : ℂ | 1 / 8 ≤ ‖x‖ ∧ 1 / 8 ≤ ‖x - 1‖ ∧ ‖x‖ ≤ 8} := by
      refine (isCompact_closedBall (0 : ℂ) 8).of_isClosed_subset ?_
        fun x hx => by simpa using hx.2.2
      simp only [Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm).inter
          (isClosed_le continuous_norm continuous_const))
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := pantsFunction a b) fun x hx => by
      exact ((ContinuousAt.zpow₀ continuousAt_id a
          (.inl (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)))).mul
        (ContinuousAt.zpow₀ (continuousAt_id.sub continuousAt_const) b
          (.inl (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.2.1))))).continuousWithinAt
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    have himg : Subtype.val '' K₀ =
        {w ∈ S | w.2 ^ n = pantsFunction a b (pairEquiv.symm w.1).1} := by
      ext w
      constructor
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨h1, h2 0, h2 1, ?_⟩, z.2.2.2⟩
        have h3 : 1 / 8 ≤ ‖(PantsCentre.x z)⁻¹‖ := h2 2
        rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 (PantsCentre.x_ne_zero z))] at h3
        show ‖PantsCentre.x z‖ ≤ 8
        norm_num at h3
        exact h3
      · rintro ⟨hw, hy⟩
        obtain ⟨h0, h1⟩ := hne w hw
        refine ⟨⟨w, h0, sub_ne_zero.1 h1, hy⟩, ⟨hw.1, fun i => ?_⟩, rfl⟩
        fin_cases i
        · exact hw.2.1
        · exact hw.2.2.1
        · show 1 / 8 ≤ ‖(pairEquiv.symm w.1).1⁻¹‖
          rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]
          simpa using hw.2.2.2
    refine (congrArg IsCompact himg).mpr ?_
    have hb : IsCompact
        ((pairEquiv '' (Metric.closedBall (0 : ℂ) 8 ×ˢ Metric.closedBall (0 : ℂ) T)) ×ˢ
        Metric.closedBall (0 : ℂ) (max 1 M)) :=
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image pairEquiv.continuous).prod
        (isCompact_closedBall _ _)
    refine hb.of_isClosed_subset ?_ ?_
    · exact hS.isClosed_eq (f := fun w : EuclideanSpace ℝ (Fin 4) × ℂ => w.2 ^ n)
        (continuous_snd.pow n).continuousOn hf
    · rintro w ⟨hw, hy⟩
      refine ⟨⟨pairEquiv.symm w.1, ⟨by simpa using hw.2.2.2, by simpa using hw.1⟩,
        pairEquiv.apply_symm_apply _⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases h1 : ‖w.2‖ ≤ 1
      · exact h1.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        refine (le_self_pow₀ (not_le.1 h1).le (NeZero.ne n)).trans ?_
        rw [← norm_pow, hy]
        exact hM _ ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩
  have hK₁ : ∀ i, IsCompact (K₁ i) := fun i => by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    have himg : Subtype.val '' K₁ i =
        {v : EuclideanSpace ℝ (Fin 4) | ‖Leg.fst v‖ ≤ 2 ∧ ‖Leg.snd v‖ ≤ T ∧ δ ≤ ‖v‖} := by
      ext v
      refine ⟨?_, fun hv => ⟨⟨v, Or.inl fun h => ?_⟩, hv, rfl⟩⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · obtain ⟨-, -, h3⟩ := hv
        rw [h, norm_zero] at h3
        linarith
    refine (congrArg IsCompact himg).mpr ?_
    refine (((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) T)).image
      pairEquiv.continuous).of_isClosed_subset ?_ fun v hv =>
        ⟨(Leg.fst v, Leg.snd v), ⟨by simpa using hv.1, by simpa using hv.2.1⟩,
          Leg.pairEquiv_fst_snd v⟩
    simp only [Set.ofPred_and]
    exact (isClosed_le Leg.contDiff_fst.continuous.norm continuous_const).inter
      ((isClosed_le Leg.contDiff_snd.continuous.norm continuous_const).inter
        (isClosed_le continuous_const continuous_norm))
  refine ⟨K₀, hK₀, K₁, hK₁, fun z => ?_, fun i v => ?_⟩
  · rcases le_or_gt ‖z.fibre‖ T with hT | hT
    · by_cases hall : ∀ i, 1 / 8 ≤ ‖(endOf i).coord z.x‖
      · exact Or.inl ⟨hT, hall⟩
      · simp only [not_forall, not_le] at hall
        obtain ⟨i, hi⟩ := hall
        have hz : z ∈ ⋃ g : rootsOfUnity n ℂ, (fun v => g • (A i).map v) ''
            (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2 ∧ ‖Leg.snd v‖ ≤ T}) := by
          rw [(A i).iUnion_smul_map_image 2 T]
          refine ⟨by norm_num, ?_, hT⟩
          norm_num
          linarith
        obtain ⟨g, v, ⟨hv, h1, h2⟩, rfl⟩ := mem_iUnion.1 hz
        refine Or.inr (Or.inr ⟨i, g, ⟨v, Leg.mem_points_of_mem_region _ hv⟩, hv, rfl, h1, h2, ?_⟩)
        have hv1 : 1 < ‖Leg.fst v‖ := hv
        have hle : ‖Leg.fst v‖ ≤ ‖v‖ := Leg.norm_fst_le v
        exact hδ1.trans (hv1.le.trans hle)
    · exact Or.inr (Or.inl (hhigh hT))
  · rcases le_or_gt ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ T with hT | hT
    · rcases le_or_gt ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ 2 with h2 | h2
      · rcases le_or_gt δ ‖(v : EuclideanSpace ℝ (Fin 4))‖ with hd | hd
        · exact Or.inl ⟨h2, hT, hd⟩
        · exact Or.inr (Or.inl hd)
      · have hr : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region := by
          rw [Leg.mem_region]; linarith
        refine Or.inr (Or.inr (Or.inr ⟨hr, ?_, fun j => ?_⟩))
        · rw [(A i).fibre_map hr, PantsArm.lineCoord, norm_mul, norm_zpow, Leg.norm_unit hr,
            one_zpow, mul_one]
          exact hT
        · rw [(A i).x_map hr]
          rcases eq_or_ne j i with rfl | hji
          · rw [PantsEnd.coord_point, (A j).norm_discCoord hr, PantsArm.discRadius]
            have := (inv_le_comm₀ (by linarith : (0 : ℝ) < ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖)
              (by norm_num : (0 : ℝ) < 1 / 2)).2 (by norm_num; linarith)
            linarith
          · by_contra hlt
            rw [not_le] at hlt
            set x := (endOf i).point ((A i).discCoord v) with hx
            have hne := (endOf i).point_ne ((A i).discCoord_ne_zero hr) ((A i).norm_discCoord_lt hr)
            refine hji (injective_endOf (PantsEnd.eq_of_point_eq
              (PantsEnd.coord_ne_zero (e := endOf j) hne.1 hne.2) (by linarith)
              ((A i).discCoord_ne_zero hr) ((A i).norm_discCoord_lt hr) ?_))
            rw [PantsEnd.point_coord]
    · exact Or.inr (Or.inr (Or.inl (hhigh hT)))

end PantsCentre

end CassonGordon

end
