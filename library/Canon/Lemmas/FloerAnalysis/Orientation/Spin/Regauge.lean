/-
Strips in another complex frame, with their signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.NormalRatio
import Canon.Lemmas.Links5.ClassOrientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Strips in another frame

A gauge of a strip changes its frame into a complex linear one in which the operator for the
complex structure `i` is a normal form.  The sign of a framing is that of the framing read in the
new frame.

## Main results

* `FloerAnalysis.Orientation.isNormalStrip_of_gauge`: the strip in a changed frame.
* `FloerAnalysis.Orientation.isNormalStrip_regauge`: the strip with the potential of the new frame.
* `FloerAnalysis.Orientation.exists_intertwines`: the change of sections.
* `FloerAnalysis.Orientation.sign_changeBorder`: the signs agree.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton
open SeidelSmith.StripIndex (IsStripGauge IsEndBasis exists_hasEndFrame endLimit_gauge)
open Links5 (regauge)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

section Rep

variable {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
  {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A map that carries exactly the real vectors to real vectors carries them onto themselves. -/
theorem image_realVectors_of_iff {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (h : ∀ v, A v ∈ realVectors d ↔ v ∈ realVectors d) : A '' realVectors d = realVectors d := by
  refine Subset.antisymm (image_subset_iff.2 fun v hv => (h v).2 hv) fun v hv => ?_
  obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).2 v
  exact ⟨w, (h w).1 hv, rfl⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An end at which the frame tends to a rotated one. -/
theorem hasEnd_of_rotation {q : StripRep d X} {z : X} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsUnit B) {θ : Fin d → ℝ}
    (hR : ∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      q.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hm : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (q.map p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hf : EndLimit (q.frameInChart z) (fun s => B * TR.endRotation θ s) σ)
    (hS : EndLimit q.potential (fun _ => diagI θ) σ) : q.HasEnd z σ := by
  have hu (s : ℝ) : IsUnit (B * TR.endRotation θ s) := hB.mul (isUnit_endRotation θ s)
  refine hasEnd_of_endLimits hR.choose_spec (fun s _ => hu s) hm hf (hS.congr_limit fun s hs => ?_)
  have hd : HasDerivAt (fun s => B * TR.endRotation θ s) (B * (TR.endRotation θ s * diagI θ)) s :=
    (TR.hasDerivAt_endRotation θ s).const_mul B
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), ← mul_assoc B,
    Ring.inverse_mul_cancel_left _ _ (hu s)]

/-- **A strip in a changed frame** with a potential that has the ends of the frame has a normal
form. -/
theorem isNormalStrip_of_gauge (hr : r.IsOver φ) (hG : IsStripGauge r x y Bm Bp θm θp G)
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp) {q : StripRep d X}
    (hq : ∀ p ∈ strip, q.map p = r.map p ∧ q.frame p = r.frame p * G p ∧
      q.coframe p = Ring.inverse (G p) * r.coframe p)
    (hS : IsPotential θm θp q.potential) : IsNormalStrip φ θm θp q := by
  have hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      q.frame p '' realVectors d = r.frame p '' realVectors d := fun p hp he => by
    rw [(hq p hp).2.1]
    show (r.frame p ∘ G p) '' _ = _
    rw [image_comp, image_realVectors_of_iff (hG.isUnit _ hp) (hG.edge _ hp he)]
  have hend : ∀ {z : X} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}, IsUnit B →
      r.HasEnd z σ →
      EndLimit (fun p => r.frameInChart z p * G p) (fun s => B * TR.endRotation θ s) σ →
      EndLimit q.potential (fun _ => diagI θ) σ → q.HasEnd z σ := fun {z σ B θ} hB he hf hS => by
    obtain ⟨R, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
    refine hasEnd_of_rotation hB ⟨R, fun p hp hpR => ?_⟩ (hm.congr (T₀ := R) fun p hp _ => ?_)
      (hf.congr (T₀ := R) fun p hp _ => ?_) hS
    · rw [(hq p hp).1]
      exact hR p hp hpR
    · rw [(hq p hp).1]
    · rw [frameInChart_eq, frameInChart_eq, (hq p hp).1, (hq p hp).2.1]
      rfl
  obtain ⟨⟨u, hu, huφ, hur⟩, h2, h3, -, h5, h6, h7⟩ := hr
  have h0 (t : ℝ) : ((0, t) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have h1 (t : ℝ) : ((1, t) : ℝ × ℝ) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  refine ⟨⟨⟨u, hu, huφ, fun p hp => (hq p hp).1.trans (hur p hp)⟩, fun p hp => ⟨?_, ?_⟩, ?_,
    hS.contDiffOn, fun t => ⟨?_, ?_⟩, hend hx.isUnit h6 hG.left hS.endLimit_left,
    hend hy.isUnit h7 hG.right hS.endLimit_right⟩, fun p hp v => ?_, hS, hx.isGeneric, hy.isGeneric⟩
  · rw [(hq p hp).2.1, (hq p hp).2.2]
    show r.frame p * G p * (Ring.inverse (G p) * r.coframe p) = 1
    rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (hG.isUnit p hp)]
    exact (h2 p hp).1
  · rw [(hq p hp).2.1, (hq p hp).2.2]
    show Ring.inverse (G p) * r.coframe p * (r.frame p * G p) = 1
    rw [mul_assoc, ← mul_assoc (r.coframe p), show r.coframe p * r.frame p = 1 from (h2 p hp).2,
      one_mul, Ring.inverse_mul_cancel _ (hG.isUnit p hp)]
  · refine (h3.comp (t := strip ×ˢ univ) (g := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, G a.1 a.2)) (contMDiffOn_iff_contDiffOn.2 ?_)
      fun a ha => ⟨ha.1, mem_univ _⟩).congr fun a ha => ?_
    · exact contDiffOn_fst.prodMk ((hG.contDiffOn.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)
    · rw [(hq a.1 ha.1).1, (hq a.1 ha.1).2.1]
      rfl
  · rw [hedge _ (h1 t) (Or.inr rfl), (hq _ (h1 t)).1]
    exact (h5 t).1
  · rw [hedge _ (h0 t) (Or.inl rfl), (hq _ (h0 t)).1]
    exact (h5 t).2
  · rw [(hq p hp).2.1]
    exact DFunLike.congr_fun (hG.commute p hp).eq v

/-- **The strip in the new frame** has a normal form. -/
theorem isNormalStrip_regauge
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hr : r.IsOver φ)
    (hG : IsStripGauge r x y Bm Bp θm θp G) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) : IsNormalStrip φ θm θp (regauge r G) := by
  obtain ⟨lm, hm, hlm, -, hsrcm⟩ := exists_hasEndFrame hI hI hr hr.2.2.2.2.2.1
  obtain ⟨lp, hp, hlp, -, hsrcp⟩ := exists_hasEndFrame hI hI hr hr.2.2.2.2.2.2
  obtain ⟨hA, hP⟩ := hasUniformDerivBounds_coefficients hr hI
  have hd := hG.contDiffOn.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  exact isNormalStrip_of_gauge hr hG hx hy (fun _ _ => ⟨rfl, rfl, rfl⟩) <| isPotential_of_endLimits
    ((contDiffOn_inverse hG.contDiffOn hG.isUnit).mul (((hd.clm_apply contDiffOn_const).add
      (((hA.1 ()).of_le le_rfl).mul (hd.clm_apply contDiffOn_const))).add
        (((hP.1 ()).of_le le_rfl).mul hG.contDiffOn)))
    (hm.endLimit_potential hx.isUnit (endLimit_gauge hr hsrcm hlm hm.isUnit hG.left))
    (hp.endLimit_potential hy.isUnit (endLimit_gauge hr hsrcp hlp hp.isUnit hG.right))

end Rep

variable {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : StripBorder d}

section Changed

variable {q : StripRep d X} (hJ : J ∈ 𝒥)
  (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
  (hr : r.IsOver φ) (hq : q.IsOver φ) (hG : ContDiffOn ℝ ∞ G strip) (hu : ∀ p ∈ strip, IsUnit (G p))
  (hqr : ∀ p ∈ strip, q.map p = r.map p ∧ q.frame p = r.frame p * G p ∧
    q.potential p = gaugePotential r G p)
include hr hq hu hqr

/-- The inverse of the new frame. -/
theorem coframe_changedFrame {p : ℝ × ℝ} (hp : p ∈ strip) :
    q.coframe p = Ring.inverse (G p) * r.coframe p := by
  refine left_inv_eq_right_inv (a := q.frame p) (hq.2.1 p hp).2 ?_
  rw [(hqr p hp).2.1, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hu p hp)]
  exact (hr.2.1 p hp).1

/-- The field is the change of frame, and its inverse the change back. -/
theorem eqOn_frameChange : EqOn G (frameChange q r 0) strip ∧
    EqOn (fun p => Ring.inverse (G p)) (frameChange r q 0) strip := by
  have h (p) (hp : p ∈ strip) : r.coframe p * r.frame p = 1 := (hr.2.1 p hp).2
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · show _ = r.coframe p * q.frame (p.1, p.2 - 0)
    rw [sub_zero, (hqr p hp).2.1, ← mul_assoc, h p hp, one_mul]
  · show _ = q.coframe p * r.frame (p.1, p.2 - 0)
    rw [sub_zero, coframe_changedFrame hr hq hu hqr hp, mul_assoc, h p hp, mul_one]

include hi hG

/-- The field carries the operator in the new frame to the old one. -/
theorem operator_fieldMul {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η strip) :
    r.operator J (fieldMul G η) = fieldMul G (q.operator J η) := by
  have hGG : ∀ p ∈ strip, ∀ v, G p (Ring.inverse (G p) v) = v := fun p hp v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) v
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
  refine fieldOperator_fieldMul hG hη (fun p hp v => ?_) fun p hp v => ?_
  · rw [show lead q J p = Ring.inverse (G p) * (lead r J p * G p) by
      simp only [lead, (hqr p hp).1, (hqr p hp).2.1, coframe_changedFrame hr hq hu hqr hp]
      rfl]
    exact (hGG p hp _).symm
  · rw [(hqr p hp).2.2]
    refine Eq.trans ?_ (hGG p hp _).symm
    have h := hi p.1 hp.1 (r.map p) (r.frame p (fderivWithin ℝ G strip p (0, 1) v))
    exact congrArg (fun w => fderivWithin ℝ G strip p (1, 0) v + r.coframe p w +
      r.potential p (G p v)) h

/-- **The change of frame** carries the operator in the old frame to the one in the new frame. -/
theorem exists_intertwines (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ∃ C : SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d), C.out = fieldMul (fun p => Ring.inverse (G p)) ∧
        C.back = fieldMul G ∧ C.Intertwines (r.operator J) (q.operator J) := by
  have hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - 0) := fun p hp => by simpa using (hqr p hp).1
  have hm' : ∀ p ∈ strip, r.map p = q.map (p.1, p.2 - 0) := fun p hp => by
    simpa using (hqr p hp).1.symm
  obtain ⟨hA, hP⟩ := hasUniformDerivBounds_coefficients hr hac
  have hs := isSmoothlyOver_of_isOver hr
  have hs' := isSmoothlyOver_of_isOver hq
  obtain ⟨e1, e2⟩ := eqOn_frameChange hr hq hu hqr
  refine ⟨fieldChange ((hasBoundedDeriv_frameChange hs' hs hm').congr e1)
    ((hasBoundedDeriv_frameChange hs hs' hm).congr e2)
    (fun p hp v => ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) v⟩) fun p hp he v hv => by
        have h1 := frameChange_mem_realVectors hr hq (fun p hp => (hqr p hp).1.symm) hp he hv
        have h2 := frameChange_mem_realVectors hq hr (fun p hp => (hqr p hp).1) hp he hv
        rw [← e1 hp] at h1
        rw [← e2 hp] at h2
        exact ⟨h1, h2⟩, rfl, rfl, ?_, fun u hu => ?_, fun u hu' => ?_⟩
  · rw [operator_eq_fieldOperator]
    exact isLinearMap_fieldOperator _ _
  · rw [operator_eq_fieldOperator]
    exact fieldOperator_mem_targets hA hP ⟨u, hu⟩
  · refine Eq.trans ?_ (congrArg (fieldMul fun p => Ring.inverse (G p))
      (operator_fieldMul hi hr hq hG hu hqr hu'.1.2.1).symm)
    funext p
    by_cases hp : p ∈ strip
    · exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) _).symm
    · simp [StripRep.operator, hp]

variable (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
include hb

/-- **A framing read in the new frame** frames the operator there. -/
theorem isFraming_changeBorder (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    (changeBorder G (fun p => Ring.inverse (G p)) b).IsFraming (q.operator J) (stripSections d)
      (stripTargets d) (stripForms d) := by
  obtain ⟨C, h1, h2, h⟩ := exists_intertwines hi hr hq hG hu hqr hac
  have h' := C.isFraming h hb
  rwa [h1, h2] at h'

/-- **Relative signs** are the same in the new frame. -/
theorem relSign_changeBorder (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {b' : StripBorder d}
    (hb' : b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    relSign (q.operator J) (stripSections d) (stripTargets d) (stripForms d)
        (changeBorder G (fun p => Ring.inverse (G p)) b)
        (changeBorder G (fun p => Ring.inverse (G p)) b') =
      relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b' := by
  obtain ⟨C, h1, h2, h⟩ := exists_intertwines hi hr hq hG hu hqr hac
  have h' := C.relSign_transport h hb hb'
  rwa [h1, h2] at h'

include hJ in
/-- **The sign of a framing** is that of the framing read in the new frame. -/
theorem sign_changeBorder :
    o.sign φ J q (changeBorder G (fun p => Ring.inverse (G p)) b) = o.sign φ J r b := by
  obtain ⟨e1, e2⟩ := eqOn_frameChange hr hq hu hqr
  have hre : ∀ r q : StripRep d X, r.reframe q 0 = fieldMul (frameChange r q 0) := fun r q =>
    funext fun ξ => funext fun p => by simp [StripRep.reframe, frameChange]
  have hkey := o.sign_reframe φ J r (q, 0) b hJ hr hq
    (fun p hp => (hqr p hp).1.trans (congrArg r.map (Prod.ext rfl (sub_zero _).symm)))
    (fun ξ hξ p hp => ?_) hb
  · rw [← hkey, changeBorder_congr hb.1 hb.2.1 e1 e2]
    simp only [neg_zero, hre]
  · have h0 : ∀ p ∉ strip, ξ p = 0 := hξ.1.1
    have h1 : fieldMul G (fieldMul (frameChange r q 0) ξ) = ξ := funext fun p => by
      by_cases hp : p ∈ strip
      · rw [fieldMul_apply, fieldMul_apply, ← e2 hp]
        exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu p hp)) _
      · simp [h0 p hp]
    have h2 := operator_fieldMul hi hr hq hG hu hqr (η := fieldMul (frameChange r q 0) ξ)
      (((contDiffOn_inverse hG hu).congr fun p hp => (e2 hp).symm).clm_apply hξ.1.2.1)
    rw [h1] at h2
    rw [hre, h2, fieldMul_apply, fieldMul_apply, ← e2 hp]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu p hp)) _).symm

end Changed

end FloerAnalysis.Orientation
