import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedIntervals
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Part
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Zooming at the centre of an extremum

For a family with an extremum form and a rate in `(0, 1]` at each parameter, the last time is
pulled back along `t ↦ v + δ (t - v)`, with `v` the last time of the centre: the part of each
member within `δ` times the intervals about `v` is kept and spread over the same intervals.  The
centres, their slots and parts stay, the Hessians are divided by the rates.  The zoom commutes with
pullbacks and is the identity at rate one, so it deforms the extremum families naturally in the
simplices.

## Main definitions

* `CobordismLow.Sites.IsExtremum.zoom`: the zoomed family.
* `CobordismLow.Sites.zoomMap`: zooming the simplices of a map by natural rates.

## Main results

* `CobordismLow.Sites.IsExtremum.isExtremum_zoom`: the centres stay.
* `CobordismLow.Sites.IsExtremumAt.zoom`: so do the slot and the class of labels.
* `CobordismLow.Sites.IsExtremum.pullField_zoom`, `zoom_eq_self`.
* `CobordismLow.Sites.isHomotopic_zoomMap`: the zoomed map is homotopic to the map.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionOne (pullField)
open CobordismLow.DimensionTwo.Framed (labelType HasCriticalPointsIn IsFrameChart criticalData)
open CobordismLow.Opens (fieldBord value)
open HigherBord (timeScale timeScale_apply)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.Sites

section Time

variable {l : ℕ} (v c : C(Canon.TopologicalSimplex l, ℝ))

/-- The last time scaled about a height, the first one kept. -/
def zoomTime (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) : Fin 2 → ℝ :=
  ![x.1 0, v x.2 + c x.2 * (x.1 1 - v x.2)]

/-- The factors of the two times. -/
def zoomFactor (s : Canon.TopologicalSimplex l) : Fin 2 → ℝ := ![1, c s]

/-- The derivative of the scaled times. -/
def zoomDiag (s : Canon.TopologicalSimplex l) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi fun i ↦ zoomFactor c s i • ContinuousLinearMap.proj i

theorem zoomDiag_apply (s : Canon.TopologicalSimplex l) (w : Fin 2 → ℝ) (i : Fin 2) :
    zoomDiag c s w i = zoomFactor c s i * w i :=
  rfl

theorem zoomFactor_ne_zero {s : Canon.TopologicalSimplex l} (h : c s ≠ 0) :
    ∀ i, zoomFactor c s i ≠ 0 :=
  Fin.forall_fin_two.2 ⟨one_ne_zero, h⟩

/-- The scaled times are affine. -/
theorem hasFDerivAt_zoomTime (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) :
    HasFDerivAt (fun t ↦ zoomTime v c (t, x.2)) (zoomDiag c x.2) x.1 := by
  have e : (fun t ↦ zoomTime v c (t, x.2)) =
      fun t ↦ zoomDiag c x.2 t + ![0, v x.2 - c x.2 * v x.2] := by
    funext t
    ext i
    fin_cases i <;> simp [zoomTime, zoomDiag_apply, zoomFactor]
    ring
  rw [e]
  exact (zoomDiag c x.2).hasFDerivAt.add_const _

/-- The scaled times are smooth along fibres. -/
theorem isSmoothAlongFibres_zoomTime : IsSmoothAlongFibres (zoomTime v c) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : (Fin 2 → ℝ) × ℝ × ℝ ↦
      ![z.1 0, z.2.1 + z.2.2 * (z.1 1 - z.2.1)])
    (contDiff_pi.2 fun i ↦ by fin_cases i <;> simp <;> fun_prop)
    (φ := fun s ↦ (v s, c s)) (v.continuous.prodMk c.continuous) univ

/-- Scaling by factors with product one undoes scaling. -/
theorem zoomTime_zoomTime {c' : C(Canon.TopologicalSimplex l, ℝ)}
    {s : Canon.TopologicalSimplex l} (h : c s * c' s = 1) (t : Fin 2 → ℝ) :
    zoomTime v c (zoomTime v c' (t, s), s) = t := by
  ext i
  fin_cases i
  · simp [zoomTime]
  · simp [zoomTime, ← mul_assoc, h]

end Time

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace IsExtremum

variable (hσ : IsExtremum σ ε)

/-- The last time of the centre. -/
def height : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ (centre σ s).2 1, (continuous_apply 1).comp hσ.continuous_centre.snd⟩

include hσ

/-- The height lies between the ends of the box. -/
theorem height_mem (s : Canon.TopologicalSimplex a.len) :
    hσ.height s ∈ Ioo ((σ.family.intervals 1).lo 0 s)
      ((σ.family.intervals 1).hi (Fin.last _) s) :=
  σ.family.isBordismFamily_total.mem_box _ (hσ.isCentre_centre s).1 1

/-- The height lies in no interval. -/
theorem isBetween_height (s : Canon.TopologicalSimplex a.len) :
    IsBetween (σ.family.intervals 1) (hσ.height s) s :=
  isBetween_of_not_surjects (hσ.isCentre_centre s).1 le_rfl (hσ.isCentre_centre s).2

/-- At a point off the centre the member submerses onto the last time. -/
theorem surjects_of_ne {e : Ambient 2} {s : Canon.TopologicalSimplex a.len}
    (he : (e, s) ∈ σ.family.total) (hne : e ≠ centre σ s) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) 1 :=
  by_contra fun h ↦ hne (hσ.eq_centre ⟨he, h⟩)

variable {δ : C(Canon.TopologicalSimplex a.len, ℝ)} (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1)
include hδ

/-- The scaled times pull the family back over its own intervals. -/
theorem isTimeChange_zoom :
    IsTimeChange (zoomTime hσ.height δ) σ.family.intervals σ.family.intervals σ.family.total where
  smooth := isSmoothAlongFibres_zoomTime _ _
  mapsTo x hx := by
    obtain ⟨h₀, h₁⟩ := hδ x.2
    obtain ⟨hv₀, hv₁⟩ := hσ.height_mem x.2
    refine Fin.forall_fin_two.2 ⟨by simpa [zoomTime] using hx 0, ?_⟩
    have hb : x.1 1 ∈ Ioo ((σ.family.intervals 1).lo 0 x.2)
        ((σ.family.intervals 1).hi (Fin.last _) x.2) := hx 1
    show zoomTime hσ.height δ x 1 ∈ Ioo _ _
    simp only [zoomTime, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> nlinarith [hb.1, hb.2, mul_pos h₀ (sub_pos.2 hb.1),
      mul_pos h₀ (sub_pos.2 hb.2)]
  transverse p _ w := by
    refine ⟨0, Submodule.zero_mem _, ![w 0, (δ p.2)⁻¹ * w 1], ?_⟩
    rw [show fibreDeriv (zoomTime hσ.height δ) (timeParam p) = zoomDiag δ p.2 from
      (hasFDerivAt_zoomTime _ _ _).fderiv]
    ext i
    have : δ p.2 ≠ 0 := (hδ p.2).1.ne'
    fin_cases i <;> simp [zoomDiag_apply, zoomFactor, this]
  submersive p hp i j hj := by
    have hpt : timePoint (zoomTime hσ.height δ) p ∈ σ.family.total := hp.2
    have hsurj : SurjectsOntoTimesFrom
        (verticalTangent σ.family.total (timePoint (zoomTime hσ.height δ) p)) i := by
      fin_cases i
      · refine σ.family.isBordismFamily_total.submersive _ hpt 0 j ?_
        simpa [timePoint, timeParam, zoomTime] using hj
      · refine hσ.surjects_of_ne hpt fun h ↦ ?_
        have ht : zoomTime hσ.height δ (timeParam p) 1 = hσ.height p.2 :=
          congrArg (fun e : Ambient 2 ↦ e.2 1) h
        have hp₁ : p.1.2 1 = hσ.height p.2 := by
          simp only [zoomTime, timeParam, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            add_eq_left, mul_eq_zero] at ht
          exact sub_eq_zero.1 (ht.resolve_left (hδ p.2).1.ne')
        exact hσ.isBetween_height p.2 j (hp₁ ▸ hj)
    intro w
    obtain ⟨e, he, hew⟩ := hsurj (fun r ↦ zoomFactor δ p.2 r * w r)
    have hd := zoomFactor_ne_zero δ (hδ p.2).1.ne'
    refine ⟨(e.1, fun r ↦ (zoomFactor δ p.2 r)⁻¹ * e.2 r), ?_, fun r hr ↦ ?_⟩
    · show (e.1, fibreDeriv (zoomTime hσ.height δ) (timeParam p) _) ∈ verticalTangent _ _
      rw [show fibreDeriv (zoomTime hσ.height δ) (timeParam p) = zoomDiag δ p.2 from
        (hasFDerivAt_zoomTime _ _ _).fderiv]
      show (e.1, zoomDiag δ p.2 fun r ↦ (zoomFactor δ p.2 r)⁻¹ * e.2 r) ∈ _
      rwa [show zoomDiag δ p.2 (fun r ↦ (zoomFactor δ p.2 r)⁻¹ * e.2 r) = e.2 from
        funext fun r ↦ mul_inv_cancel_left₀ (hd r) _]
    · show (zoomFactor δ p.2 r)⁻¹ * e.2 r = w r
      rw [hew r hr, inv_mul_cancel_left₀ (hd r)]

/-- The zoomed bordisms. -/
def zoomFamily : BordismFamily 2 m k a.len :=
  σ.family.timePullback (zoomTime hσ.height δ) σ.family.intervals (hσ.isTimeChange_zoom hδ)

/-- The points of the zoomed bordisms. -/
theorem mem_zoomFamily_iff {p : Point 2 a.len} :
    p ∈ (hσ.zoomFamily hδ).total ↔
      timeParam p ∈ σ.family.intervals.box ∧
        timePoint (zoomTime hσ.height δ) p ∈ σ.family.total := by
  rw [zoomFamily, BordismFamily.total_timePullback]
  rfl

/-- The tangent spaces of the zoomed bordisms. -/
theorem map_verticalTangent_zoom {p : Point 2 a.len} (hp : p ∈ (hσ.zoomFamily hδ).total) :
    (verticalTangent σ.family.total (timePoint (zoomTime hσ.height δ) p)).map
        (timeScale (zoomFactor δ p.2)⁻¹).toLinearMap =
      verticalTangent (hσ.zoomFamily hδ).total p := by
  have hd := zoomFactor_ne_zero δ (hδ p.2).1.ne'
  rw [zoomFamily, BordismFamily.total_timePullback,
    σ.family.isBordismFamily_total.verticalTangent_timePullback (hσ.isTimeChange_zoom hδ)
      ((hσ.mem_zoomFamily_iff hδ).1 hp), pullTangent,
    show fibreDeriv (zoomTime hσ.height δ) (timeParam p) = zoomDiag δ p.2 from
      (hasFDerivAt_zoomTime _ _ _).fderiv]
  ext e
  constructor
  · rintro ⟨w, hw, rfl⟩
    show (w.1, zoomDiag δ p.2 fun r ↦ (zoomFactor δ p.2 r)⁻¹ * w.2 r) ∈
      verticalTangent σ.family.total (timePoint (zoomTime hσ.height δ) p)
    rwa [show zoomDiag δ p.2 (fun r ↦ (zoomFactor δ p.2 r)⁻¹ * w.2 r) = w.2 from
      funext fun r ↦ mul_inv_cancel_left₀ (hd r) _]
  · intro he
    exact ⟨_, he, Prod.ext rfl (funext fun r ↦ inv_mul_cancel_left₀ (hd r) _)⟩

/-- The point of the family under a point of the zoomed one. -/
def oldPoint (p : (hσ.zoomFamily hδ).total) : σ.family.total :=
  ⟨timePoint (zoomTime hσ.height δ) p.1, ((hσ.mem_zoomFamily_iff hδ).1 p.2).2⟩

/-- The zoomed values: moved by the derivative. -/
def zoomField : TangentField labelType (hσ.zoomFamily hδ).total where
  value p := labelType.map (timeScale (zoomFactor δ p.1.2)⁻¹).toLinearMap
    ((σ.str : TangentField labelType σ.family.total).value (hσ.oldPoint hδ p))
  continuous_value := by
    have hc : Continuous (hσ.oldPoint hδ) :=
      ((continuous_timePoint (isSmoothAlongFibres_zoomTime _ _)).comp
        continuous_subtype_val).subtype_mk _
    refine labelType.continuous_map ?_
      ((σ.str : TangentField labelType σ.family.total).continuous_value.comp hc)
    refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun i ↦ ?_)
    refine Continuous.mul ?_ ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have hs : Continuous fun q : (hσ.zoomFamily hδ).total × Ambient 2 ↦ q.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    fin_cases i
    · simpa [zoomFactor] using continuous_const
    · exact (δ.continuous.comp hs).inv₀ fun q ↦ (hδ _).1.ne'
  isAdmissible p := by
    have h := labelType.isAdmissible_map
      (L := (timeScale (zoomFactor δ p.1.2)⁻¹).toLinearMap)
      ((σ.str : TangentField labelType σ.family.total).isAdmissible (hσ.oldPoint hδ p))
      fun x _ y _ e ↦ Prod.ext (congrArg Prod.fst e :) (funext fun r ↦ mul_left_cancel₀
        (inv_ne_zero (zoomFactor_ne_zero δ (hδ p.1.2).1.ne' r))
        (congrFun (congrArg Prod.snd e) r))
    rwa [show (hσ.oldPoint hδ p).1 = timePoint (zoomTime hσ.height δ) p.1 from rfl,
      hσ.map_verticalTangent_zoom hδ p.2] at h

/-- **The zoomed family.** -/
def zoom : StructuredFamily (fieldStructure labelType) m k a :=
  ⟨hσ.zoomFamily hδ, hσ.zoomField hδ⟩

/-- The value at a point of the zoomed family. -/
theorem value_zoom (p : (hσ.zoom hδ).family.total) :
    value (hσ.zoom hδ) p =
      ((fun j ↦ timeScale (zoomFactor δ p.1.2)⁻¹ ((value σ (hσ.oldPoint hδ p)).1 j)),
        (value σ (hσ.oldPoint hδ p)).2) :=
  rfl

omit hδ in
/-- The derivative of coordinates with scaled times. -/
theorem fibreDeriv_zoomCoordinates {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ) (c : C(Canon.TopologicalSimplex a.len, ℝ))
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    fibreDeriv (fun q ↦ ((φ q).1, zoomTime hσ.height c ((φ q).2, q.2))) q =
      ((ContinuousLinearMap.fst ℝ _ _).prod ((zoomDiag c q.2).comp
        (ContinuousLinearMap.snd ℝ _ _))).comp (fibreDeriv φ q) := by
  have h₁ := h.smooth.hasFDerivAt hq
  have hin : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin 2 → ℝ) ↦
      (y.1, zoomTime hσ.height c (y.2, q.2)))
      ((ContinuousLinearMap.fst ℝ _ _).prod ((zoomDiag c q.2).comp
        (ContinuousLinearMap.snd ℝ _ _))) (φ (q.1, q.2)) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun t ↦ zoomTime hσ.height c (t, q.2))
      (φ (q.1, q.2)) (hasFDerivAt_zoomTime hσ.height c ((φ (q.1, q.2)).2, q.2))
      hasFDerivAt_snd)
  exact (hin.comp q.1 h₁).fderiv

/-- The coordinates of the family, with the times scaled back, are coordinates of the zoomed
family. -/
theorem isPatchOf_zoomFamily {N : ℕ} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ) {δ' : C(Canon.TopologicalSimplex a.len, ℝ)}
    (hcancel : ∀ s, δ s * δ' s = 1) :
    IsPatchOf (hσ.zoomFamily hδ).total univ
      (dom ∩ (fun q ↦ (zoomTime hσ.height δ' ((φ q).2, q.2), q.2)) ⁻¹' σ.family.intervals.box)
      (fun q ↦ ((φ q).1, zoomTime hσ.height δ' ((φ q).2, q.2))) := by
  let times : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → Fin 2 → ℝ :=
    fun q ↦ zoomTime hσ.height δ' ((φ q).2, q.2)
  let dom' := dom ∩ (fun q ↦ (times q, q.2)) ⁻¹' σ.family.intervals.box
  let φ' : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun q ↦ ((φ q).1, times q)
  have htimes : IsSmoothAlongFibres times dom :=
    (isSmoothAlongFibres_zoomTime hσ.height δ').comp
      (h.smooth.comp_left (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))) h.isOpen
      isOpen_univ (mapsTo_univ _ _)
  have hopen : IsOpen dom' :=
    (htimes.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage h.isOpen
      σ.family.intervals.isOpen_box
  have hsm : IsSmoothAlongFibres φ' dom' :=
    ((h.smooth.comp_left (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin 2 → ℝ))).prodMk
      htimes).mono inter_subset_left
  have hpt : ∀ q, timePoint (zoomTime hσ.height δ) (inclPoint N (φ' q, q.2)) =
      inclPoint N (φ q, q.2) := fun q ↦ by
    show inclPoint N (((φ q).1, zoomTime hσ.height δ (times q, q.2)), q.2) = _
    rw [zoomTime_zoomTime _ _ (hcancel q.2)]
  refine ⟨hopen, hsm, fun q hq q' hq' e ↦ h.injOn hq.1 hq'.1 ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₁
    refine Prod.ext (Prod.ext e₃ ?_) e₂
    have := congrArg (fun t ↦ zoomTime hσ.height δ (t, q.2)) e₄
    have e₂' : q.2 = q'.2 := e₂
    rw [zoomTime_zoomTime _ _ (hcancel q.2), e₂', zoomTime_zoomTime _ _ (hcancel q'.2)] at this
    exact this
  · rw [hσ.fibreDeriv_zoomCoordinates h δ' hq.1]
    intro v w e
    refine h.injective_fibreDeriv q hq.1 ?_
    have e₁ := Prod.ext_iff.1 e
    refine Prod.ext e₁.1 (funext fun r ↦ mul_left_cancel₀ ?_ (congrFun e₁.2 r))
    fin_cases r
    · exact one_ne_zero
    · exact right_ne_zero_of_mul_eq_one (hcancel q.2)
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨trivial, (hσ.mem_zoomFamily_iff hδ).2 ⟨?_, ?_⟩⟩
      · exact hq.2
      · rw [hpt]
        exact (h.mem_inter hq.1).2
    · rintro ⟨-, hp⟩
      obtain ⟨hbox, hold⟩ := (hσ.mem_zoomFamily_iff hδ).1 hp
      obtain ⟨q, hq, hqe⟩ : timePoint (zoomTime hσ.height δ) p ∈
          (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
        rw [h.image_eq]
        exact ⟨trivial, hold⟩
      have hs : q.2 = p.2 := congrArg Prod.snd hqe
      have ht₂ : (φ q).2 = zoomTime hσ.height δ (timeParam p) :=
        congrArg (fun z : Point 2 a.len ↦ z.1.2) hqe
      have htq : times q = p.1.2 := by
        show zoomTime hσ.height δ' ((φ q).2, q.2) = p.1.2
        rw [ht₂, hs]
        exact zoomTime_zoomTime _ _ (by rw [mul_comm]; exact hcancel p.2) _
      refine ⟨q, ⟨hq, ?_⟩, Prod.ext (Prod.ext ?_ htq) hs⟩
      · show (times q, q.2) ∈ σ.family.intervals.box
        rw [htq, hs]
        exact hbox
      · exact (congrArg (fun z : Point 2 a.len ↦ z.1.1) hqe :)

/-- The zoomed family has an extremum form, and the same centres. -/
theorem isExtremum_zoom :
    IsExtremum (hσ.zoom hδ) ε ∧ ∀ s, centre (hσ.zoom hδ) s = centre σ s := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  let δ' : C(Canon.TopologicalSimplex a.len, ℝ) :=
    ⟨fun s ↦ (δ s)⁻¹, δ.continuous.inv₀ fun s ↦ (hδ s).1.ne'⟩
  have hcancel : ∀ s, δ s * δ' s = 1 := fun s ↦ mul_inv_cancel₀ (hδ s).1.ne'
  let times : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → Fin 2 → ℝ :=
    fun q ↦ zoomTime hσ.height δ' ((φ q).2, q.2)
  let dom' := dom ∩ (fun q ↦ (times q, q.2)) ⁻¹' σ.family.intervals.box
  let φ' : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun q ↦ ((φ q).1, times q)
  let F' : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ :=
    fun q ↦ hσ.height q.2 + δ' q.2 * (F q - hσ.height q.2)
  have hpatch := hσ.isPatchOf_zoomFamily hδ h (δ' := δ') hcancel
  have hF' : IsSmoothAlongFibres F' univ :=
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ × ℝ ↦
      z.2.1 + z.2.2 * (z.1 - z.2.1)) (by fun_prop)
      (φ := fun s ↦ (hσ.height s, δ' s)) (hσ.height.continuous.prodMk δ'.continuous) univ).comp
      hF isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have hd₁ : fibreDeriv F' = fun q ↦ δ' q.2 • fibreDeriv F q := funext fun q ↦
    ((((hF.hasFDerivAt (q := q) trivial).sub_const (hσ.height q.2)).const_mul
      (δ' q.2)).const_add (hσ.height q.2)).fderiv
  have hsign' : ∀ q w, w ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F') q w w := fun q w hw ↦ by
    have h₂ : fibreDeriv (fibreDeriv F') q = δ' q.2 • fibreDeriv (fibreDeriv F) q := by
      rw [hd₁]
      exact (((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := q) trivial).const_smul
        (δ' q.2)).fderiv
    rw [h₂]
    show 0 < ε * (δ' q.2 * fibreDeriv (fibreDeriv F) q w w)
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 (hδ q.2).1) (hsign q w hw)
  have ht' : ∀ q ∈ dom', (φ' q).2 1 = F' q := fun q hq ↦ by
    show zoomTime hσ.height δ' ((φ q).2, q.2) 1 = _
    simp [zoomTime, F', ht q hq.1]
  have hform : IsExtremumForm ε (hσ.zoom hδ).family.total univ :=
    ⟨N, dom', φ', F', hpatch, hF', hsign', ht'⟩
  have key : ∀ s, IsCentre (hσ.zoom hδ) (centre σ s) s := fun s ↦ by
    obtain ⟨x, hx⟩ := hσ.exists_coords h hF hsign ht
    obtain ⟨hxd, hxc, hxe⟩ := hx s
    have hv : F (x s, s) = hσ.height s := by
      rw [← ht _ hxd]
      exact congrArg (fun e : Ambient 2 ↦ e.2 1) hxe
    have htm : times (x s, s) = (φ (x s, s)).2 := by
      ext i
      fin_cases i
      · simp [times, zoomTime]
      · simp [times, zoomTime, ht _ hxd, hv]
    have hxd' : (x s, s) ∈ dom' := ⟨hxd, by
      show (times (x s, s), s) ∈ σ.family.intervals.box
      rw [htm]
      exact fun i ↦ h.mem_box hxd i⟩
    have hc : fibreDeriv F' (x s, s) = 0 := by simp [hd₁, hxc]
    have := (isCentre_iff (σ := hσ.zoom hδ) hpatch hF' ht' hxd').2 hc
    change IsCentre (hσ.zoom hδ) (inclLinear 2 N (φ' (x s, s))) s at this
    rwa [show φ' (x s, s) = φ (x s, s) from Prod.ext rfl htm, hxe] at this
  have hex : IsExtremum (hσ.zoom hδ) ε := ⟨hform, fun s ↦ ⟨_, key s⟩⟩
  exact ⟨hex, fun s ↦ (hex.eq_centre (key s)).symm⟩

/-- At rate one nothing changes. -/
theorem zoom_eq_self (h₁ : ∀ s, δ s = 1) : hσ.zoom hδ = σ := by
  have hf : ∀ x, zoomTime hσ.height δ x = x.1 := fun x ↦ by
    ext i
    fin_cases i <;> simp [zoomTime, h₁]
  refine StructuredFamily.eq_of_value_eq
    (σ.family.timePullback_eq_self (hσ.isTimeChange_zoom hδ) rfl hf) fun p hp hp' ↦ ?_
  have e : hσ.oldPoint hδ ⟨p, hp⟩ = ⟨p, hp'⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hf _)) rfl)
  show labelType.map (timeScale (zoomFactor δ p.2)⁻¹).toLinearMap
    ((σ.str : TangentField labelType σ.family.total).value (hσ.oldPoint hδ ⟨p, hp⟩)) = _
  rw [e, show (timeScale (zoomFactor δ p.2)⁻¹).toLinearMap = LinearMap.id from
    LinearMap.ext fun x ↦ Prod.ext rfl (funext fun i ↦ by
      fin_cases i <;> simp [timeScale_apply, zoomFactor, h₁])]
  exact labelType.map_id _

end IsExtremum

/-- Zooming depends only on the family and the rates. -/
theorem IsExtremum.zoom_congr {σ' : StructuredFamily (fieldStructure labelType) m k a}
    {δ δ' : C(Canon.TopologicalSimplex a.len, ℝ)} (hσ : IsExtremum σ ε)
    (hσ' : IsExtremum σ' ε) (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1) (hδ' : ∀ s, δ' s ∈ Ioc (0 : ℝ) 1)
    (e : σ = σ') (e' : δ = δ') : hσ.zoom hδ = hσ'.zoom hδ' := by
  subst e e'
  rfl

/-- The centres of a pullback are those of the family. -/
theorem IsExtremum.pullField (hσ : IsExtremum σ ε)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    IsExtremum (DimensionOne.pullField u σ) ε ∧
      ∀ s, centre (DimensionOne.pullField u σ) s = centre σ (u s) :=
  hσ.piece (Stage.isPiece_pullField 0 σ u) fun s ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hσ.isCentre_centre (u s)).1
    exact mem_iUnion.2 ⟨β, hβ⟩

/-- **Zooming commutes with pullbacks.** -/
theorem IsExtremum.pullField_zoom (hσ : IsExtremum σ ε)
    {δ : C(Canon.TopologicalSimplex a.len, ℝ)} (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    DimensionOne.pullField u (hσ.zoom hδ) =
      (hσ.pullField u).1.zoom (δ := δ.comp u) fun s ↦ hδ (u s) := by
  have hf : ∀ x : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len,
      zoomTime (hσ.pullField u).1.height (δ.comp u) x =
        zoomTime hσ.height δ (x.1, u x.2) := fun x ↦ by
    have e : (hσ.pullField u).1.height x.2 = hσ.height (u x.2) :=
      congrArg (fun c : Ambient 2 ↦ c.2 1) ((hσ.pullField u).2 x.2)
    simp only [zoomTime, ContinuousMap.comp_apply, e]
  have hp₀ : ∀ p : Point 2 b.len, timePoint (zoomTime (hσ.pullField u).1.height (δ.comp u)) p =
      ((p.1.1, zoomTime hσ.height δ (p.1.2, u p.2)), p.2) := fun p ↦
    Prod.ext (Prod.ext rfl (hf _)) rfl
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · show (timeParam ((p.1, u p.2) : Point 2 a.len) ∈ σ.family.intervals.box ∧
        timePoint (zoomTime hσ.height δ) (p.1, u p.2) ∈ σ.family.part β) ↔
      (timeParam p ∈ (DimensionOne.pullField u σ).family.intervals.box ∧
        timePoint (zoomTime (hσ.pullField u).1.height (δ.comp u)) p ∈
          (DimensionOne.pullField u σ).family.part β)
    rw [hp₀]
    exact Iff.rfl
  · have e : DimensionOne.pullPoint u σ.1
        ((hσ.pullField u).1.oldPoint (fun s ↦ hδ (u s)) ⟨p, hp'⟩) =
        hσ.oldPoint hδ (DimensionOne.pullPoint u (hσ.zoomFamily hδ) ⟨p, hp⟩) :=
      Subtype.ext (Prod.ext (Prod.ext rfl (hf (timeParam p))) rfl)
    exact (congrArg (fun q ↦ labelType.map (timeScale (zoomFactor δ (u p.2))⁻¹).toLinearMap
      ((σ.str : TangentField labelType σ.family.total).value q)) e).symm

variable {C : Set (ℝ × ℝ)} {β : Fin m} {θ : ∀ i, Fin (k i + 1) →o Fin 2}

/-- Pullbacks keep the slot and the class of labels. -/
theorem IsExtremumAt.pullField (h : IsExtremumAt ε C β θ σ)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    IsExtremumAt ε C β θ (DimensionOne.pullField u σ) where
  isExtremum := (h.isExtremum.pullField u).1
  label_mem := h.label_mem.piece (Stage.isPiece_pullField 0 σ u)
  mem_part s := by
    rw [(h.isExtremum.pullField u).2]
    exact h.mem_part (u s)
  slot_eq s i := by
    rw [(h.isExtremum.pullField u).2]
    exact h.slot_eq (u s) i

/-- **Zooming keeps the slot and the class of labels**, when the class is closed under scaling up
the normal value. -/
theorem IsExtremumAt.zoom (h : IsExtremumAt ε C β θ σ)
    (hC : ∀ r : ℝ, 1 ≤ r → ∀ z ∈ C, (r * z.1, z.2) ∈ C)
    {δ : C(Canon.TopologicalSimplex a.len, ℝ)} (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1) :
    IsExtremumAt ε C β θ (h.isExtremum.zoom hδ) := by
  obtain ⟨hex, hcentre⟩ := h.isExtremum.isExtremum_zoom hδ
  refine ⟨hex, fun p c hc hcrit ↦ ?_, fun s ↦ ?_, fun s i ↦ ?_⟩
  · set v := h.isExtremum.height p.1.2
    set r := δ p.1.2
    have hr : r ≠ 0 := (hδ p.1.2).1.ne'
    set q := h.isExtremum.oldPoint hδ p
    let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun t ↦ zoomTime h.isExtremum.height δ (t, p.1.2)
    have hT : ∀ t, HasFDerivAt T (zoomDiag δ p.1.2) t := fun t ↦
      hasFDerivAt_zoomTime _ _ (t, p.1.2)
    have hTs : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.2 fun t ↦
      (isSmoothAlongFibres_zoomTime h.isExtremum.height δ).1 (t, p.1.2) trivial
    let c₀ : ℝ × ℝ → Ambient 2 := fun ξ ↦ ((c ξ).1, T (c ξ).2)
    have hc₀ : IsFrameChart (fibre σ.family.total p.1.2) q.1.1 (value σ q).1 c₀ := by
      refine
        { apply_zero := ?_
          eventually_mem := hc.eventually_mem.mono fun ξ hξ ↦
            ((h.isExtremum.mem_zoomFamily_iff hδ).1 hξ).2
          contDiffAt_fst := hc.contDiffAt_fst
          contDiffAt_snd := hTs.contDiffAt.comp 0 hc.contDiffAt_snd
          fderiv_fst := fun j w ↦ hc.fderiv_fst j w
          fderiv_snd := fun w ↦ ?_ }
      · show ((c 0).1, T (c 0).2) = _
        rw [hc.apply_zero]
        rfl
      · have hd := (hT (c 0).2).comp (0 : ℝ × ℝ)
          (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt
        rw [show fderiv ℝ (fun ξ ↦ (c₀ ξ).2) 0 = _ from hd.fderiv,
          ContinuousLinearMap.comp_apply, hc.fderiv_snd, h.isExtremum.value_zoom hδ p]
        ext i
        have hi := zoomFactor_ne_zero δ (hδ p.1.2).1.ne' i
        simp [zoomDiag_apply, timeScale_apply, mul_add, mul_left_comm (zoomFactor δ p.1.2 i), hi,
          q]
    have hlast : (fun η ↦ (c₀ η).2 1) = fun η ↦ v + r * ((c η).2 1 - v) := funext fun η ↦ by
      simp [c₀, T, zoomTime, v, r]
    have hd₁ : ∀ ξ, fderiv ℝ (fun η ↦ (c₀ η).2 1) ξ =
        r • fderiv ℝ (fun η ↦ (c η).2 1) ξ := fun ξ ↦ by
      rw [hlast, fderiv_const_add, show (fun η ↦ r * ((c η).2 1 - v)) =
        r • fun η ↦ (c η).2 1 - v from rfl, fderiv_const_smul_field]
      simp [fderiv_sub_const]
    have hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0 := by rw [hd₁, hcrit, smul_zero]
    have hh : ∀ x y : ℝ × ℝ, (criticalData c₀ (value σ q).2).hessian x y =
        r * (criticalData c (value σ q).2).hessian x y := fun x y ↦ by
      show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c₀ η).2 1) ξ y) 0 x = _
      simp only [hd₁, smul_apply]
      rw [show (fun ξ ↦ r • fderiv ℝ (fun η ↦ (c η).2 1) ξ y) =
        r • fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 1) ξ y from rfl, fderiv_const_smul_field]
      rfl
    have hmem := h.label_mem q c₀ hc₀ hcrit₀
    have := hC r⁻¹ ((one_le_inv₀ (hδ p.1.2).1).2 (hδ p.1.2).2) _ hmem
    show (DimensionTwo.Framed.CriticalData.normalLabel (criticalData c (value σ q).2),
      (value σ q).2.2) ∈ C
    convert this using 2
    simp only [DimensionTwo.Framed.CriticalData.normalLabel,
      DimensionTwo.Framed.CriticalData.hessVV, DimensionTwo.Framed.CriticalData.hessXV, hh]
    show _ = r⁻¹ * (r * _ * (value σ q).2.1 - r * _ * (value σ q).2.2)
    field_simp
    rfl
    rfl
  · rw [hcentre]
    refine ⟨(σ.family.isBordismFamily β).mem_box _ (h.mem_part s), ?_⟩
    convert h.mem_part s using 1
    refine Prod.ext (Prod.ext rfl ?_) rfl
    ext i
    fin_cases i
    · simp [timePoint, timeParam, zoomTime]
    · simp [timePoint, timeParam, zoomTime, IsExtremum.height]
  · rw [hcentre]
    exact h.slot_eq s i

section Map

variable {d : Local.Index 2} {K : SSet.{0}} {γ : Fin (Bridge.toCanonGamma.obj d.1).card}
  {η : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}
  (π : K ⟶ (extremumPart ε C d γ η : SSet.{0}))
  (hC : ∀ r : ℝ, 1 ≤ r → ∀ z ∈ C, (r * z.1, z.2) ∈ C)
  (δ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (hδ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, δ x s ∈ Ioc (0 : ℝ) 1)

/-- The family of a simplex. -/
abbrev extremumFamily {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    StructuredFamily (fieldStructure labelType) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  (π.app L x).1

/-- The family of a face is the pullback. -/
theorem extremumFamily_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L) :
    extremumFamily π (K.map f x) =
      DimensionOne.pullField (Canon.TopologicalSimplex.map f.unop) (extremumFamily π x) :=
  (congrArg Subtype.val (NatTrans.naturality_apply π f x)).trans
    (DimensionOne.pullField_map f.unop _).symm

/-- The simplices of a map zoomed by natural rates. -/
def zoomMap (hnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      δ (K.map f x) = (δ x).comp (Canon.TopologicalSimplex.map f.unop)) :
    K ⟶ (extremumPart ε C d γ η : SSet.{0}) where
  app L := ↾fun x ↦ ⟨_, (π.app L x).2.zoom hC (hδ x)⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    refine (IsExtremum.zoom_congr (π.app L' (K.map f x)).2.isExtremum
      ((π.app L x).2.isExtremum.pullField (Canon.TopologicalSimplex.map f.unop)).1 (hδ _)
      (fun s ↦ hδ x (Canon.TopologicalSimplex.map f.unop s))
      (extremumFamily_map π f x) (hnat f x)).trans ?_
    exact ((π.app L x).2.isExtremum.pullField_zoom (hδ x) _).symm.trans
      (DimensionOne.pullField_map f.unop _)

/-- The rates along a deformation from one to the given ones. -/
def zoomRate {L : SimplexCategoryᵒᵖ} (x : K.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    C(Canon.TopologicalSimplex b, ℝ) :=
  ⟨fun t ↦ 1 + ((w t).2 : ℝ) * (δ x (w t).1 - 1), by fun_prop⟩

include hδ in
/-- They lie in `(0, 1]`. -/
theorem zoomRate_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval))
    (t : Canon.TopologicalSimplex b) : zoomRate δ x w t ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hδ x (w t).1
  obtain ⟨r₀, r₁⟩ := (w t).2.2
  constructor <;> show _ <;> simp only [zoomRate, ContinuousMap.coe_mk] <;> nlinarith

/-- The deformation of a map into its zoom. -/
def zoomSweep (hnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      δ (K.map f x) = (δ x).comp (Canon.TopologicalSimplex.map f.unop)) :
    Sweep K (extremumPart ε C d γ η : SSet.{0}) where
  value L x b w := ⟨_, ((π.app L x).2.pullField (b := ⦋b⦌) (ContinuousMap.fst.comp w)).zoom hC
    (zoomRate_mem δ hδ x w)⟩
  map_value L x b c α w := Subtype.ext <| by
    refine (DimensionOne.pullField_map (a := ⦋c⦌) (b := ⦋b⦌) α _).symm.trans ?_
    exact (IsExtremum.pullField_zoom _ _ _).trans (IsExtremum.zoom_congr _ _ _ _ rfl rfl)
  value_map L L' f x b w := Subtype.ext <| by
    refine IsExtremum.zoom_congr _ _ _ _ ?_ (ContinuousMap.ext fun t ↦ ?_)
    · exact congrArg (DimensionOne.pullField (a := ⦋b⦌) (ContinuousMap.fst.comp w))
        (extremumFamily_map π f x)
    · simp [zoomRate, hnat f x]

/-- **The zoomed map is homotopic to the map.** -/
theorem isHomotopic_zoomMap (hnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      δ (K.map f x) = (δ x).comp (Canon.TopologicalSimplex.map f.unop)) :
    Canon.IsHomotopic π (zoomMap π hC δ hδ hnat) :=
  (zoomSweep π hC δ hδ hnat).isHomotopic
    (fun L x ↦ Subtype.ext <| IsExtremum.zoom_eq_self _ _ fun t ↦ by simp [zoomRate])
    fun L x ↦ Subtype.ext <| IsExtremum.zoom_congr _ _ _ _ rfl
      (ContinuousMap.ext fun t ↦ by simp [zoomRate])

end Map

end CobordismLow.Sites
