import Canon.HigherFusion.Ribbon.Proofs.BeadSections
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.LocalEquations
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Families with beads are those avoiding the intervals

As beads move continuously, the circles over them form families of curves, on which the times
are constant.  So a family of tangles is one with beads exactly when its heights pass the middles
upwards and no bead has a time in an interval.

## Main definitions

* `HigherFusion.Bead.AvoidsIntervals c μ`: no bead has a time in an interval.

## Main results

* `HigherFusion.Bead.isFibrewiseSubmanifold_circleOver`: circles over moving points.
* `HigherFusion.Bead.isBeadFamily_iff`: the criterion.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace union_eq_part)
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- No bead has a time in one of the intervals. -/
def AvoidsIntervals {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} (c : ℕ)
    (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → IsMiddle c z.1.1.2 →
    ∀ i j, e.2 i ∉ Icc (μ.base.lo i j) (μ.base.hi i j)

section Circles

variable {P : Type} [TopologicalSpace P] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map constant along the fibres and continuous in the parameter is smooth along fibres. -/
theorem isSmoothAlongFibres_of_snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F}
    {U : Set (E × P)} (hf : ContinuousOn (fun q : E × P ↦ f q.2) U) :
    IsSmoothAlongFibres (fun q : E × P ↦ f q.2) U := by
  refine ⟨fun q _ ↦ ?_, fun i ↦ ?_⟩
  · change ContDiffAt ℝ ∞ (fun _ : E ↦ f q.2) q.1
    exact contDiffAt_const
  rcases i with _ | i
  · exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hf).congr
      fun q _ ↦ rfl
  · refine (continuousOn_const (c := (0 : E [×(i + 1)]→L[ℝ] F))).congr fun q _ ↦ ?_
    change iteratedFDeriv ℝ (i + 1) (fun _ : E ↦ f q.2) q.1 = 0
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    rfl

variable {d : ℕ}

/-- The unit circle round the point two of the first height, over time zero. -/
theorem isSubmanifold_circle (d : ℕ) : HigherBord.IsSubmanifold 1
    ({x | x.2 = 0 ∧ (x.1 0 - 2) ^ 2 + x.1 1 ^ 2 = 1} :
      Set ((Fin 2 → ℝ) × (Fin d → ℝ))) := by
  rintro x ⟨hx₂, hx₁⟩
  let F : (Fin 2 → ℝ) × (Fin d → ℝ) → Fin (d + 1) → ℝ :=
    fun v ↦ Fin.cons ((v.1 0 - 2) ^ 2 + v.1 1 ^ 2 - 1) v.2
  have hF : ContDiff ℝ ∞ F := contDiff_pi.2 fun i ↦ by
    induction i using Fin.cases with
    | zero => simp only [F, Fin.cons_zero]; fun_prop
    | succ i => simp only [F, Fin.cons_succ]; fun_prop
  refine ⟨d + 1, F, by simp; omega, hF,
    fun y ↦ ⟨((y 0 / 2) • ![x.1 0 - 2, x.1 1], fun i ↦ y i.succ), ?_⟩,
    univ, isOpen_univ, mem_univ _, ?_⟩
  · funext i
    have hd := fun i ↦ DFunLike.congr_fun
      ((hasFDerivAt_pi'.1 ((hF.differentiable (by simp) x).hasFDerivAt) i).fderiv.symm)
      ((y 0 / 2) • ![x.1 0 - 2, x.1 1], fun i ↦ y i.succ)
    refine (hd i).trans ?_
    induction i using Fin.cases with
    | zero =>
      simp only [F, Fin.cons_zero]
      have h : HasFDerivAt
          (fun v : (Fin 2 → ℝ) × (Fin d → ℝ) ↦ (v.1 0 - 2) ^ 2 + v.1 1 ^ 2 - 1)
          ((2 * (x.1 0 - 2)) • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
              (ContinuousLinearMap.fst ℝ _ _) +
            (2 * x.1 1) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
              (ContinuousLinearMap.fst ℝ _ _)) x := by
        have h₀ := ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin d → ℝ))).hasFDerivAt (x := x)
        have h₁ := ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin d → ℝ))).hasFDerivAt (x := x)
        simpa [pow_one] using (((h₀.sub_const 2).pow 2).add (h₁.pow 2)).sub_const 1
      rw [h.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination y 0 * hx₁
    | succ i =>
      simp only [F, Fin.cons_succ]
      have h : HasFDerivAt (fun v : (Fin 2 → ℝ) × (Fin d → ℝ) ↦ v.2 i)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin d → ℝ))).hasFDerivAt
      rw [h.fderiv]
      rfl
  · ext v
    simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₂, h₁⟩
      funext i
      induction i using Fin.cases with
      | zero => simp [F, h₁]
      | succ i => simp [F, h₂]
    · intro h
      exact ⟨funext fun i ↦ by simpa [F] using congrFun h i.succ,
        by simpa [F, sub_eq_zero] using congrFun h 0⟩

/-- **Circles over moving points.** -/
theorem isFibrewiseSubmanifold_circleOver {U : Set P} (hU : IsOpen U) {b : P → Fin d → ℝ}
    (hb : ContinuousOn b U) :
    IsFibrewiseSubmanifold 1
      ({q | q.2 ∈ U ∧ q.1.2 = b q.2 ∧ (q.1.1 0 - 2) ^ 2 + q.1.1 1 ^ 2 = 1} :
        Set (((Fin 2 → ℝ) × (Fin d → ℝ)) × P)) := by
  let E₀ := (Fin 2 → ℝ) × (Fin d → ℝ)
  let C : Set E₀ := {x | x.2 = 0 ∧ (x.1 0 - 2) ^ 2 + x.1 1 ^ 2 = 1}
  have hC : IsFibrewiseSubmanifold 1 ((C ×ˢ (univ : Set P)) ∩ Prod.snd ⁻¹' U) := by
    have h := (HigherBord.isFibrewiseSubmanifold_of_isSubmanifold (isSubmanifold_circle d)).preimage
      (P' := P) (f := fun _ ↦ PUnit.unit) continuous_const
    refine IsFibrewiseSubmanifold.of_local fun p hp ↦ ⟨_, Prod.snd ⁻¹' U, h, ⟨hp.1.1, trivial⟩,
      hU.preimage continuous_snd, hp.2, fun q hq ↦
        ⟨fun hq' ↦ ⟨hq'.1.1, trivial⟩, fun hq' ↦ ⟨⟨hq'.1, trivial⟩, hq⟩⟩⟩
  have hbq : ContinuousOn (fun q : E₀ × P ↦ ((0, b q.2) : E₀)) (Prod.snd ⁻¹' U) :=
    continuousOn_const.prodMk (hb.comp continuous_snd.continuousOn fun q hq ↦ hq)
  let G : OpenPartialHomeomorph (E₀ × P) (E₀ × P) :=
    { toFun := fun q ↦ (q.1 + (0, b q.2), q.2)
      invFun := fun q ↦ (q.1 - (0, b q.2), q.2)
      source := Prod.snd ⁻¹' U
      target := Prod.snd ⁻¹' U
      map_source' := fun q hq ↦ hq
      map_target' := fun q hq ↦ hq
      left_inv' := fun q _ ↦ by simp
      right_inv' := fun q _ ↦ by simp
      open_source := hU.preimage continuous_snd
      open_target := hU.preimage continuous_snd
      continuousOn_toFun := (continuous_fst.continuousOn.add hbq).prodMk continuous_snd.continuousOn
      continuousOn_invFun :=
        (continuous_fst.continuousOn.sub hbq).prodMk continuous_snd.continuousOn }
  have hs := IsSmoothAlongFibres.of_contDiff (P := P) (U := Prod.snd ⁻¹' U)
    (g := fun e : E₀ ↦ e) contDiff_id
  have h := hC.image_openPartialHomeomorph G inter_subset_right (fun _ _ ↦ rfl)
    (hs.add (isSmoothAlongFibres_of_snd (f := fun s ↦ ((0, b s) : E₀)) hbq))
    (by
      refine (hs.add (isSmoothAlongFibres_of_snd (f := fun s ↦ -((0, b s) : E₀)) hbq.neg)).congr
        (hU.preimage continuous_snd) fun q _ ↦ ?_
      exact sub_eq_add_neg _ _)
  convert h using 1
  ext ⟨⟨x, t⟩, s⟩
  constructor
  · rintro ⟨hs', ht, hx⟩
    exact ⟨((x, 0), s), ⟨⟨⟨rfl, hx⟩, trivial⟩, hs'⟩,
      Prod.ext (Prod.ext (add_zero x) ((zero_add (b s)).trans ht.symm)) rfl⟩
  · rintro ⟨⟨⟨x', t'⟩, s'⟩, ⟨⟨⟨ht', hx'⟩, -⟩, hs'⟩, he⟩
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁
    replace ht' : t' = 0 := ht'
    refine ⟨hs', ?_, ?_⟩
    · change t' + b s' = b s'
      rw [ht', zero_add]
    · change ((x' + 0 : Fin 2 → ℝ) 0 - 2) ^ 2 + (x' + 0 : Fin 2 → ℝ) 1 ^ 2 = 1
      rw [add_zero]
      exact hx'

end Circles

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- The square of the distance in the first two heights to the centre of the circles. -/
def centreDistSq (e : Canon.Bordism.Ambient (2 + 1)) : ℝ :=
  (e.1 0 - 2) ^ 2 + e.1 1 ^ 2

/-- It is continuous. -/
theorem continuous_centreDistSq : Continuous centreDistSq :=
  ((((continuous_apply 0).comp continuous_fst).sub continuous_const).pow 2).add
    (((continuous_apply 1).comp continuous_fst).pow 2)

/-- On a tangle it is four. -/
theorem centreDistSq_of_fst_eq_zero {e : Canon.Bordism.Ambient (2 + 1)} (h : e.1 = 0) :
    centreDistSq e = 4 := by
  simp [centreDistSq, h]
  norm_num

/-- Near a point of the circles the members consist of circles over one moving point. -/
theorem exists_ringSection (hv : IsTangFamily v) (hp : ∀ s, IsPassingUp c (v s)) {s₀ : P}
    {e₀ : Canon.Bordism.Ambient (2 + 1)} (he₀ : e₀ ∈ beadRings c (v s₀)) :
    ∃ (U : Set P) (V : Set (Canon.Bordism.Ambient (2 + 1))) (b : P → Fin (2 + 1) → ℝ),
      IsOpen U ∧ s₀ ∈ U ∧ IsOpen V ∧ e₀ ∈ V ∧ ContinuousOn b U ∧
      ∀ s ∈ U, ∀ e ∈ V, (e ∈ (v s).base.union ∪ beadRings c (v s) ↔
        (∀ j, 2 ≤ j → e.1 j = 0) ∧ centreDistSq e = 1 ∧ e.2 = b s) := by
  obtain ⟨⟨hr₀, -⟩, z₀, hz₀, hm⟩ := he₀
  obtain ⟨w₀, hw₀⟩ := exists_isUpwardVector z₀
  obtain ⟨U, W, b, hU, hsU, hW, heW, -, hbc, hbead, huniq⟩ := exists_beadSection hv hp hz₀ hm hw₀
    (innerSL ℝ w₀) (by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hw₀.ne_zero.1) 2)
  have hc : Continuous fun e : Canon.Bordism.Ambient (2 + 1) ↦ (((0 : ℕ → ℝ), e.2) :
      Canon.Bordism.Ambient (2 + 1)) := continuous_const.prodMk continuous_snd
  refine ⟨U, centreDistSq ⁻¹' Iio 2 ∩ (fun e ↦ ((0 : ℕ → ℝ), e.2)) ⁻¹' W, fun s ↦ (b s).2, hU,
    hsU, (isOpen_Iio.preimage continuous_centreDistSq).inter (hW.preimage hc),
    ⟨show centreDistSq e₀ < 2 by rw [show centreDistSq e₀ = 1 from hr₀]; norm_num, heW⟩,
    continuous_snd.comp_continuousOn hbc, fun s hs e ⟨her, heW'⟩ ↦ ?_⟩
  constructor
  · rintro (he | ⟨⟨hr, hj⟩, z, hz, hzm⟩)
    · have h2 : centreDistSq e < 2 := her
      rw [centreDistSq_of_fst_eq_zero (hv.fst_eq_zero s e he)] at h2
      norm_num at h2
    · exact ⟨hj, hr, (congrArg Prod.snd ((huniq s hs _ heW' z hz).1 hzm) :)⟩
  · rintro ⟨hj, hr, ht⟩
    obtain ⟨-, z, hz, hzy⟩ := hbead s hs
    refine Or.inr ⟨⟨hr, hj⟩, z, ?_, hzy ▸ hm⟩
    rw [ht, show (((0 : ℕ → ℝ), (b s).2) : Canon.Bordism.Ambient (2 + 1)) = b s from
      Prod.ext (hv.fst_eq_zero s _ (hv.mem_union hz)).symm rfl]
    exact hz

/-- The circles of a bead family stand over times outside the intervals. -/
theorem IsBeadFamily.avoidsIntervals (h : IsBeadFamily c v) (s : P) :
    AvoidsIntervals c (v s) := by
  intro e z hz hm i j hij
  have hv := h.isTangFamily
  have he0 : e.1 = 0 := hv.fst_eq_zero s e (hv.mem_union hz)
  let e' : Canon.Bordism.Ambient (2 + 1) := (fun j ↦ if j = 0 then 3 else 0, e.2)
  have he' : e' ∈ beadRings c (v s) := by
    refine ⟨⟨by simp [e']; norm_num, fun j hj ↦ if_neg (by omega)⟩, z, ?_, hm⟩
    rw [show (((0 : ℕ → ℝ), e'.2) : Canon.Bordism.Ambient (2 + 1)) = e from
      Prod.ext he0.symm rfl]
    exact hz
  obtain ⟨U, V, b, -, hsU, hV, heV, -, hiff⟩ := exists_ringSection hv h.passingUp he'
  obtain ⟨F, hF⟩ := h.isMemberFamily
  obtain ⟨N, hN⟩ := F.isFamily 0
  have hg := congrFun hF s
  have hmem : ({x | (x, s) ∈ F.part 0} : Set (Canon.Bordism.Ambient (2 + 1))) =
      (v s).base.union ∪ beadRings c (v s) := by
    refine (congrFun (congrArg FamilyMember.part hg) 0).trans ?_
    change (v s).base.part 0 ∪ beadRings c (v s) = _
    rw [union_eq_part]
  have hlo : F.grid.lo i j s = (v s).base.lo i j :=
    congrFun (congrFun (congrArg (·.lo) hg) i) j
  have hhi : F.grid.hi i j s = (v s).base.hi i j :=
    congrFun (congrFun (congrArg (·.hi) hg) i) j
  have hin : (e', s) ∈ F.part 0 := (Set.ext_iff.1 hmem e').2 (Or.inr he')
  have hsurj := hN.submersive (e', s) hin i j (by rw [hlo, hhi]; exact hij)
  rw [paramTangent, hmem] at hsurj
  obtain ⟨u, hu, hu'⟩ := hsurj fun _ ↦ 1
  have hflat : ∀ u ∈ tangentConeAt ℝ ((v s).base.union ∪ beadRings c (v s)) e', u.2 = 0 := by
    intro u hu
    rw [← tangentConeAt_inter_nhds (hV.mem_nhds heV)] at hu
    have hb' : b s = e.2 := ((hiff s hsU e' heV).1 (Or.inr he')).2.2.symm
    have hmaps : MapsTo (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (2 + 1) → ℝ))
        (((v s).base.union ∪ beadRings c (v s)) ∩ V) {e.2} :=
      fun x hx ↦ ((hiff s hsU x hx.2).1 hx.1).2.2.trans hb'
    have h1 := mapsTo_tangentConeAt (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (2 + 1) → ℝ))
      hmaps e' hu
    refine tangentConeAt_subset_zero (fun hacc ↦ ?_) h1
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 hacc univ Filter.univ_mem
    exact hne hy.2
  have hu0 : u.2 = 0 :=
    Submodule.span_le (p := LinearMap.ker
      (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (2 + 1) → ℝ)).toLinearMap).2 hflat hu
  simpa [hu0] using hu' i le_rfl

/-- Near a circle a family with circles is the family of circles over a moving point. -/
private theorem ringPart {G : ParamFamily 1 (2 + 1) 1 K P} (hv : IsTangFamily v)
    (hp : ∀ s, IsPassingUp c (v s))
    (hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union)
    {Ph : Set (Canon.Bordism.Ambient (2 + 1) × P)} (hPh : ∀ q, q ∈ Ph ↔ q.1 ∈ beadRings c (v q.2))
    {x : ((Fin 2 → ℝ) × (Fin (2 + 1) → ℝ)) × P} (hx : paramIncl 2 x ∈ Ph) :
    ∃ (T W : Set (((Fin 2 → ℝ) × (Fin (2 + 1) → ℝ)) × P)), IsFibrewiseSubmanifold 1 T ∧ x ∈ T ∧
      IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, (y ∈ paramIncl 2 ⁻¹' (G.part 0 ∪ Ph) ↔ y ∈ T) := by
  obtain ⟨U, V, b, hU, hxU, hV, hxV, hbc, hiff⟩ := exists_ringSection hv hp ((hPh _).1 hx)
  have h0 : ∀ y : ((Fin 2 → ℝ) × (Fin (2 + 1) → ℝ)) × P,
      centreDistSq (paramIncl 2 y).1 = (y.1.1 0 - 2) ^ 2 + y.1.1 1 ^ 2 ∧
        ∀ j, 2 ≤ j → (paramIncl 2 y).1.1 j = 0 := fun y ↦
    ⟨by simp [centreDistSq, paramIncl],
      fun j hj ↦ by simp only [paramIncl, dif_neg (not_lt.2 hj)]⟩
  obtain ⟨-, hr, ht⟩ := (hiff _ hxU _ hxV).1 (Or.inr ((hPh _).1 hx))
  rw [(h0 x).1] at hr
  refine ⟨_, paramIncl 2 ⁻¹' (V ×ˢ U), isFibrewiseSubmanifold_circleOver hU hbc,
    ⟨hxU, ht, hr⟩, (hV.prod hU).preimage (continuous_paramIncl 2), ⟨hxV, hxU⟩,
    fun y ⟨hyV, hyU⟩ ↦ ?_⟩
  refine Iff.trans ?_ ((hiff _ hyU _ hyV).trans ?_)
  · exact or_congr (hpart _ _) (hPh _)
  · rw [(h0 y).1]
    exact ⟨fun h ↦ ⟨hyU, h.2.2, h.2.1⟩, fun h ↦ ⟨(h0 y).2, h.2.2, h.2.1⟩⟩

/-- **Tangles passing upwards outside the intervals form families with beads.** -/
theorem isBeadFamily_of_avoidsIntervals (hv : IsTangFamily v) (hp : ∀ s, IsPassingUp c (v s))
    (ha : ∀ s, AvoidsIntervals c (v s)) : IsBeadFamily c v := by
  refine ⟨hv, hp, ?_⟩
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  let Ph : Set (Canon.Bordism.Ambient (2 + 1) × P) := {q | q.1 ∈ beadRings c (v q.2)}
  have hfam : IsParamFamilyIn 1 2 G.grid (G.part 0 ∪ Ph) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro p (hp' | ⟨-, z, hz, -⟩)
      · exact hM.mem_box p hp'
      · exact hM.mem_box (((0 : ℕ → ℝ), p.1.2), p.2) ((hpart _ _).2 (hv.mem_union hz))
    · rintro p (hp' | hp') j hj
      · exact hM.eq_zero p hp' j (Nat.zero_le _)
      · exact hp'.1.2 j hj
    · refine IsFibrewiseSubmanifold.of_local fun x hx ↦ hx.elim (fun hx ↦ ?_)
        (ringPart hv hp hpart fun q ↦ Iff.rfl)
      refine ⟨_, paramIncl 2 ⁻¹' ((centreDistSq ∘ Prod.fst) ⁻¹' Ioi 2),
        (hM.mono (Nat.zero_le 2)).isFibrewiseSubmanifold, hx,
        (isOpen_Ioi.preimage (continuous_centreDistSq.comp continuous_fst)).preimage
          (continuous_paramIncl 2), ?_, fun y hy ↦ ⟨?_, Or.inl⟩⟩
      · change 2 < centreDistSq (paramIncl 2 x).1
        exact lt_of_lt_of_eq (by norm_num)
          (centreDistSq_of_fst_eq_zero (hv.fst_eq_zero _ _ ((hpart _ _).1 hx))).symm
      · rintro (h | h)
        · exact h
        · exact absurd h.1.1 (ne_of_gt (lt_trans (by norm_num) (mem_Ioi.1 hy)))
    · intro p hp' hbox
      rw [closure_union] at hp'
      rcases hp' with hp' | hp'
      · exact Or.inl (hM.isClosed p hp' hbox)
      have hc : Continuous fun q : Canon.Bordism.Ambient (2 + 1) × P ↦
          ((((0 : ℕ → ℝ), q.1.2) : Canon.Bordism.Ambient (2 + 1)), q.2) :=
        (continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd
      have hcls : IsClosed (Prod.fst ⁻¹' beadCircle :
          Set (Canon.Bordism.Ambient (2 + 1) × P)) := by
        refine IsClosed.preimage continuous_fst ?_
        simp only [beadCircle, Set.ofPred_and, Set.ofPred_forall]
        exact (isClosed_eq continuous_centreDistSq continuous_const).inter
          (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
            isClosed_eq ((continuous_apply j).comp continuous_fst) continuous_const)
      have hr : p.1 ∈ beadCircle := closure_minimal (fun q (hq : q ∈ Ph) ↦ hq.1) hcls hp'
      let Bd : Set (Canon.Bordism.Ambient (2 + 1) × P) :=
        {q | ∃ z, (v q.2).label q.1 = some z ∧ IsMiddle c z.1.1.2}
      have hcl : ((((0 : ℕ → ℝ), p.1.2) : Canon.Bordism.Ambient (2 + 1)), p.2) ∈ closure Bd :=
        map_mem_closure (f := fun q : Canon.Bordism.Ambient (2 + 1) × P ↦
          ((((0 : ℕ → ℝ), q.1.2) : Canon.Bordism.Ambient (2 + 1)), q.2)) hc hp'
          fun q (hq : q ∈ Ph) ↦ hq.2
      have hp'' : ((((0 : ℕ → ℝ), p.1.2) : Canon.Bordism.Ambient (2 + 1)), p.2) ∈ G.part 0 :=
        hM.isClosed _ (closure_mono (fun q hq ↦ (hpart _ _).2 (hv.mem_union hq.choose_spec.1))
          hcl) hbox
      refine Or.inr ⟨hr, ?_⟩
      obtain ⟨w, hw, hwv⟩ := hv.exists_label
      let T := totalSet fun s ↦ (v s).base
      let B : Set T := (fun x : T ↦ (w x).1.1.2) ⁻¹' {y | IsMiddle c y}
      have hm := isClosed_setOf_isMiddle c
      have hclosed : IsClosed B := hm.preimage
        (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw)))
      obtain ⟨C, hC, hCeq⟩ := isClosed_induced_iff.1 hclosed
      have hsub : Bd ⊆ C := fun q ⟨z, hz, hzm⟩ ↦ by
        have hx : (⟨q, hv.mem_union hz⟩ : T) ∈ B := by
          change IsMiddle c (w _).1.1.2
          rw [← Option.some_injective _ (hz.symm.trans (hwv ⟨q, hv.mem_union hz⟩).1)]
          exact hzm
        rwa [← hCeq] at hx
      have hx : (⟨_, (hpart _ _).1 hp''⟩ : T) ∈ Subtype.val ⁻¹' C :=
        closure_minimal hsub hC hcl
      rw [hCeq] at hx
      exact ⟨_, (hwv ⟨((((0 : ℕ → ℝ), p.1.2) : Canon.Bordism.Ambient (2 + 1)), p.2),
        (hpart _ _).1 hp''⟩).1, hx⟩
    · rw [image_union]
      refine hM.bounded.union ?_
      refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
        (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 3)).subset ?_
      rintro _ ⟨_, ⟨q, ⟨⟨hr, hj⟩, -⟩, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      rcases lt_or_ge j 2 with hj' | hj'
      · interval_cases j
        · exact abs_le.2 ⟨by nlinarith [sq_nonneg (q.1.1 1)], by nlinarith [sq_nonneg (q.1.1 1)]⟩
        · exact abs_le.2 ⟨by nlinarith [sq_nonneg (q.1.1 0 - 2)],
            by nlinarith [sq_nonneg (q.1.1 0 - 2)]⟩
      · simp [hj j hj']
    · rintro p (hp' | ⟨-, z, hz, hzm⟩) i j hij
      · intro w
        obtain ⟨u, hu, huw⟩ := hM.submersive p hp' i j hij w
        exact ⟨u, Submodule.span_mono (tangentConeAt_mono fun e he ↦ Or.inl he) hu, huw⟩
      · have hno := ha p.2 _ z hz hzm
        have hlohi : G.member p.2 = (v p.2).base := congrFun hG p.2
        rw [← hlohi] at hno
        exact absurd hij (hno i j)
  refine ⟨⟨G.grid, fun _ ↦ G.part 0 ∪ Ph, fun _ ↦ ⟨2, hfam⟩,
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩, funext fun s ↦ ?_⟩
  have hlohi : G.member s = (v s).base := congrFun hG s
  refine FamilyMember.ext (congrArg (·.lo) hlohi :) (congrArg (·.hi) hlohi :) (funext fun β ↦ ?_)
  ext e
  change e ∈ ({x | (x, s) ∈ G.part 0 ∪ Ph} : Set _) ↔ e ∈ (v s).base.part β ∪ beadRings c (v s)
  rw [Subsingleton.elim β 0, ← union_eq_part]
  exact or_congr (hpart e s) Iff.rfl

/-- **The criterion**: a family of tangles has beads exactly when its heights pass upwards and no
bead has a time in an interval. -/
theorem isBeadFamily_iff :
    IsBeadFamily c v ↔ IsTangFamily v ∧ (∀ s, IsPassingUp c (v s)) ∧
      ∀ s, AvoidsIntervals c (v s) :=
  ⟨fun h ↦ ⟨h.isTangFamily, h.passingUp, h.avoidsIntervals⟩,
    fun h ↦ isBeadFamily_of_avoidsIntervals h.1 h.2.1 h.2.2⟩

end HigherFusion.Bead

end
