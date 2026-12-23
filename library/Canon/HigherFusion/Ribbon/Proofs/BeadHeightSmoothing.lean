import Canon.HigherFusion.Ribbon.Proofs.BeadStraightHeight
import Canon.HigherFusion.Ribbon.Proofs.SmoothRetraction
import Canon.TangleGeneral.Continuous.Proofs.Transport

/-!
# Smoothing the height on smooth tangles

A function of times and parameters giving the height of a smooth family is first replaced by its
values at smooth retractions onto the family, which is jointly smooth over the faces where the
height is, and then approximated by a jointly smooth function equal to it there, so closely that
on the segment the height rises at the beads and meets no interval where it takes a middle.

## Main results

* `HigherFusion.Bead.exists_smoothHeight`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c l : ℕ}
  {v : ExtSimplex l → TangMember (beadPlane S) K}

/-- The times of a smooth family form a smooth family in the chart. -/
theorem isSmoothFamilyOn_timesTotal (hv : IsTangFamily v) {p : StablePBordTuple 1 (2 + 1) 1 K l}
    (hp : p.toFamily.member = fun s ↦ (v s).base) :
    IsSmoothFamilyOn 1 (timesTotal (chartFamily v)) univ := by
  obtain ⟨r, hr⟩ := p.exists_isSmoothFamilyOn_comp (l := l)
  have heq : {x : ((Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) × (Fin l → ℝ) |
      paramIncl 0 (x.1, (ExtSimplex.chart l).symm x.2) ∈ p.toFamily.total} =
        timesTotal (chartFamily v) := by
    ext x
    change paramIncl 0 (x.1, _) ∈ p.toFamily.total ↔
      inclLinear (2 + 1) 0 x.1 ∈ (v ((ExtSimplex.chart l).symm x.2)).base.union
    rw [paramIncl_eq, ← ParamFamily.mem_union_member, congrFun hp]
  have hS : IsFibrewiseSubmanifold 1 (timesTotal (chartFamily v)) :=
    isFibrewiseSubmanifold_timesTotal
      (hv.comp ⟨(ExtSimplex.chart l).symm, (ExtSimplex.chart l).symm.continuous⟩)
  rw [← heq] at hS
  have h := isSmoothFamilyOn_of_le (Nat.zero_le r) hS
    (hr r le_rfl (ExtSimplex.chart l).symm ExtSimplex.contDiff_chart_symm)
  rwa [heq] at h

/-- The point of the chart of a point of the times total, seen in the family. -/
theorem chartFamily_label {q : Times × (Fin l → ℝ)} {z : PathSpace (beadPlane S)}
    (hz : (chartFamily v q.2).label (inclLinear (2 + 1) 0 q.1) = some z) :
    chartPoint (inclLinear (2 + 1) 0 q.1) ((ExtSimplex.chart l).symm q.2) = q ∧
      (v ((ExtSimplex.chart l).symm q.2)).label (inclLinear (2 + 1) 0 q.1) = some z :=
  ⟨by rw [chartPoint, projLinear_inclLinear, Homeomorph.apply_symm_apply], hz⟩

variable {F : Finset (Fin (l + 1))}

/-- **A retracted height**: on a smooth family a height function may be chosen jointly smooth over
the faces where the height is smooth. -/
theorem exists_relSmoothHeight (hv : IsTangFamily v) {p : StablePBordTuple 1 (2 + 1) 1 K l}
    (hp : p.toFamily.member = fun s ↦ (v s).base)
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothHeight c (v ∘ ExtSimplex.map f))
    {H : Times × (Fin l → ℝ) → ℝ} (hH : HasHeightFunction c v H) :
    ∃ g, HasHeightFunction c v g ∧ IsRelSmooth g (timesBox v) (faceUnion F) := by
  let T := timesTotal (chartFamily v)
  let B := timesBox v
  have hB : IsOpen B := isOpen_timesBox hv
  have hTB : T ⊆ B := timesTotal_chartFamily_subset hv
  choose W R hW hpW hR hRT hRfix using fun q : T ↦
    (isSmoothFamilyOn_timesTotal hv hp).exists_retraction q.2 (mem_univ _)
  let Wb : T → Set (Times × (Fin l → ℝ)) := fun i ↦ W i ∩ B
  have hWb : ∀ i, IsOpen (Wb i) := fun i ↦ (hW i).inter hB
  let g₀ : T → Times × (Fin l → ℝ) → ℝ := fun i q ↦ H (R i q, q.2)
  have hg₀ : ∀ i, IsSmoothAlongFibres (g₀ i) (Wb i) := fun i ↦
    hH.isSmooth.comp ((isSmoothAlongFibres_of_contDiffOn (hW i) (hR i)).mono inter_subset_left)
      (hWb i) hB fun q hq ↦ hTB (hRT i q hq.1)
  let U : Option T → Set (Times × (Fin l → ℝ)) := fun i ↦ i.elim (B \ T) Wb
  let gs : Option T → Times × (Fin l → ℝ) → ℝ := fun i ↦ i.elim (fun _ ↦ 0) g₀
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hB U
    (fun i ↦ by cases i; exacts [isOpen_timesBox_diff hv, hWb _]) fun q hq ↦ by
      by_cases hqT : q ∈ T
      · exact mem_iUnion.2 ⟨some ⟨q, hqT⟩, hpW _, hq⟩
      · exact mem_iUnion.2 ⟨none, hq, hqT⟩
  let g : Times × (Fin l → ℝ) → ℝ := fun q ↦ ∑ᶠ i, ρ i q • gs i q
  have hg : IsSmoothAlongFibres g B := hρ.isSmoothAlongFibres_glue fun i ↦ by
    cases i
    exacts [isSmoothAlongFibres_const 0, hg₀ _]
  -- on the family nothing changes
  have hgT : ∀ q ∈ T, g q = H q := fun q hq ↦
    hρ.glue_mem_convex gs (hTB hq) (convex_singleton (H q)) fun i hi ↦ by
      cases i with
      | none => exact absurd hq hi.2
      | some j => exact congrArg H (Prod.ext (hRfix j q hi.1 hq) rfl)
  have hgd : ∀ q ∈ T, ∀ x ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ T} q.1),
      fibreDeriv g q x = fibreDeriv H q x := fun q hq x hx ↦ by
    have h : EqOn (fibreDeriv g q) (fibreDeriv H q) (tangentConeAt ℝ {e | (e, q.2) ∈ T} q.1) :=
      (hg.hasFDerivAt (hTB hq)).hasFDerivWithinAt.unique_on
        ((hH.isSmooth.hasFDerivAt (hTB hq)).hasFDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun e he ↦ hgT _ he) (hgT q hq))
    exact LinearMap.eqOn_span' (f := (fibreDeriv g q).toLinearMap)
      (g := (fibreDeriv H q).toLinearMap) (fun y hy ↦ h hy) hx
  have hincl : ∀ {s e z}, (v s).label e = some z →
      inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e := fun {s e z} hz ↦
    Prod.ext (funext fun j ↦ by simp [inclLinear, hv.fst_eq_zero s e (hv.mem_union hz)]) rfl
  have hlabel : ∀ {s e z}, (v s).label e = some z →
      (chartFamily v (chartPoint e s).2).label (inclLinear (2 + 1) 0 (chartPoint e s).1) =
        some z := fun {s e z} hz ↦ by
    change (v ((ExtSimplex.chart l).symm (ExtSimplex.chart l s))).label
      (inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e)) = _
    rw [Homeomorph.symm_apply_apply, hincl hz]
    exact hz
  have hvc : IsTangFamily (chartFamily v) :=
    hv.comp ⟨(ExtSimplex.chart l).symm, (ExtSimplex.chart l).symm.continuous⟩
  refine ⟨g, ⟨hg, fun s e z hz ↦ ?_, fun s e z hz hm w hw ↦ ?_⟩, ?_⟩
  · exact (hH.eq s e z hz).trans (hgT _ (hvc.mem_union (hlabel hz))).symm
  · rw [hgd _ (hvc.mem_union (hlabel hz)) _ (timesDirection_mem_span hvc (hlabel hz) hw)]
    exact hH.pos s e z hz hm w hw
  refine isRelSmooth_faceUnion F fun j hj γ hγ hγj x hx ↦ ?_
  let ψ : Times × (Fin l → ℝ) → Times × (Fin l → ℝ) :=
    fun x ↦ (x.1, ExtSimplex.chart l (γ x.2))
  have hψ : ContDiff ℝ ∞ ψ := contDiff_fst.prodMk
    ((contDiff_pi.2 fun (i : Fin l) ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ).comp contDiff_snd)
  obtain ⟨t, N, hN, hxN, hNB, hNU, -, heq⟩ := hρ.exists_eqOn_sum gs (show ψ x ∈ B from hx)
  refine ((ContDiffAt.congr_of_eventuallyEq (f := fun y ↦ ∑ i ∈ t, ρ i (ψ y) • gs i (ψ y)) ?_
    (eventually_of_mem ((hN.preimage hψ.continuous).mem_nhds hxN)
      fun y hy ↦ heq hy))).contDiffWithinAt
  refine ContDiffAt.sum fun i hi ↦ ?_
  refine ((((hρ.contDiffOn i).mono hNB).contDiffAt (hN.mem_nhds hxN)).comp x hψ.contDiffAt).smul ?_
  cases i with
  | none => exact contDiffAt_const
  | some q =>
    have hWx : ψ x ∈ W q := (hNU _ hi hxN).1
    obtain ⟨m, f, γ', hf, hγ', hlift⟩ := exists_face_lift hγ hγj
    have hval : ∀ y : Times × (Fin l → ℝ), ψ y ∈ W q → ∃ z,
        ((v ∘ ExtSimplex.map f) (γ' y.2)).label (inclLinear (2 + 1) 0 (R q (ψ y))) = some z ∧
          z.1.1.2 = H (R q (ψ y), (ψ y).2) := fun y hy ↦ by
      have hmem : inclLinear (2 + 1) 0 (R q (ψ y)) ∈
          (v ((ExtSimplex.chart l).symm (ψ y).2)).base.union := hRT q _ hy
      obtain ⟨lab, -, hlab⟩ := hv.exists_label
      refine ⟨lab ⟨(_, _), hmem⟩, ?_, ?_⟩
      · rw [Function.comp_apply, hlift, ← show (ExtSimplex.chart l).symm (ψ y).2 = γ y.2 from
          Homeomorph.symm_apply_apply _ _]
        exact (hlab ⟨(_, _), hmem⟩).1
      · refine (hH.eq _ _ _ (hlab ⟨(_, _), hmem⟩).1).trans ?_
        rw [chartPoint, projLinear_inclLinear, Homeomorph.apply_symm_apply]
    obtain ⟨z, hz, -⟩ := hval x hWx
    have hmem : (R q (ψ x), γ' x.2) ∈ timesTotal (v ∘ ExtSimplex.map f) := by
      change inclLinear (2 + 1) 0 (R q (ψ x)) ∈ (v (ExtSimplex.map f (γ' x.2))).base.union
      exact hv.mem_union hz
    obtain ⟨O, Hj, hO, hxO, hHj, hHjv⟩ := hF j hj m f hf _ hmem
    have hRψ : ContDiffAt ℝ ∞ (fun y ↦ R q (ψ y)) x :=
      ((hR q).contDiffAt ((hW q).mem_nhds hWx)).comp x hψ.contDiffAt
    have hout : ContDiffAt ℝ ∞ (fun y : Times × (Fin l → ℝ) ↦ (R q (ψ y), (γ' y.2).1)) x :=
      hRψ.prodMk (hγ'.comp contDiff_snd).contDiffAt
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun y ↦ Hj (R q (ψ y), (γ' y.2).1)) ?_ ?_
    · exact ContDiffAt.comp (g := Hj) x (hHj.contDiffAt (hO.mem_nhds hxO)) hout
    · filter_upwards [((hW q).preimage hψ.continuous).mem_nhds hWx,
        hout.continuousAt.eventually (hO.mem_nhds hxO)] with y hyW hyO
      obtain ⟨z, hz, hzh⟩ := hval y hyW
      change H (R q (ψ y), (ψ y).2) = _
      exact hzh.symm.trans ((hHjv (R q (ψ y), γ' y.2) hyO z hz).1)

/-- The jets of the functions along fibres of times. -/
abbrev TimesJet : Type :=
  ℝ × (Times →L[ℝ] ℝ) × (Times →L[ℝ] Times →L[ℝ] ℝ)

/-- The jets that are good at the points of a family form an open set: off the family, or the
value is no middle, or no interval is met and the derivative rises along the upward vectors. -/
theorem exists_openGoodJets (hv : IsTangFamily v) :
    ∃ Ω : Set ((Times × (Fin l → ℝ)) × TimesJet), IsOpen Ω ∧
      (∀ q j, q ∈ timesBox v → (∀ z,
        (chartFamily v q.2).label (inclLinear (2 + 1) 0 q.1) = some z → IsMiddle c j.1 →
          (∀ i k, q.1.2 i ∉ Icc ((chartFamily v q.2).base.lo i k)
            ((chartFamily v q.2).base.hi i k)) ∧
          ∀ w, IsUpwardVector z.1.2 w → 0 < j.2.1 (timesDirection w)) → (q, j) ∈ Ω) ∧
      ∀ q j, (q, j) ∈ Ω → ∀ z,
        (chartFamily v q.2).label (inclLinear (2 + 1) 0 q.1) = some z → IsMiddle c j.1 →
          (∀ i k, q.1.2 i ∉ Icc ((chartFamily v q.2).base.lo i k)
            ((chartFamily v q.2).base.hi i k)) ∧
          ∀ w, IsUpwardVector z.1.2 w → 0 < j.2.1 (timesDirection w) := by
  have hvc : IsTangFamily (chartFamily v) :=
    hv.comp ⟨(ExtSimplex.chart l).symm, (ExtSimplex.chart l).symm.continuous⟩
  obtain ⟨G, hG⟩ := hvc.isMemberFamily
  have hgrid : ∀ x i k, (chartFamily v x).base.lo i k = G.grid.lo i k x ∧
      (chartFamily v x).base.hi i k = G.grid.hi i k x := fun x i k ↦ by
    rw [← congrFun hG]
    exact ⟨rfl, rfl⟩
  obtain ⟨lab, hlab, hlabv⟩ := hvc.exists_label
  obtain ⟨up, hup⟩ := exists_continuous_upward S
  let T := timesTotal (chartFamily v)
  let x : T × TimesJet → totalSet (fun s ↦ (chartFamily v s).base) := fun q ↦
    ⟨(inclLinear (2 + 1) 0 q.1.1.1, q.1.1.2), q.1.2⟩
  have hx : Continuous x := ((((inclLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk
    continuous_snd).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  let bad : Set (T × TimesJet) := {q | IsMiddle c q.2.1 ∧
    ((∃ i k, q.1.1.1.2 i ∈ Icc (G.grid.lo i k q.1.1.2) (G.grid.hi i k q.1.1.2)) ∨
      q.2.2.1 (timesDirection (up (lab (x q)))) ≤ 0)}
  have hbad : IsClosed bad := by
    refine ((isClosed_setOf_isMiddle c).preimage
      (continuous_fst.comp continuous_snd)).inter (IsClosed.union ?_ ?_)
    · have ht : ∀ i, Continuous fun q : T × TimesJet ↦ q.1.1.1.2 i := fun i ↦
        (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst)))
      have hs : Continuous fun q : T × TimesJet ↦ q.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      change IsClosed {q : T × TimesJet | ∃ i k,
        q.1.1.1.2 i ∈ Icc (G.grid.lo i k q.1.1.2) (G.grid.hi i k q.1.1.2)}
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun k ↦
        (isClosed_le ((G.grid.lo i k).continuous.comp hs) (ht i)).inter
          (isClosed_le (ht i) ((G.grid.hi i k).continuous.comp hs))
    · exact isClosed_le ((continuous_fst.comp (continuous_snd.comp continuous_snd)).clm_apply
        (timesDirection.continuous.comp (up.continuous.comp (hlab.comp hx)))) continuous_const
  let val : T × TimesJet → (Times × (Fin l → ℝ)) × TimesJet := Prod.map Subtype.val id
  have hval : Topology.IsInducing val := Topology.IsInducing.subtypeVal.prodMap .id
  obtain ⟨C, hC, hCbad⟩ := hval.isClosed_iff.1 hbad
  refine ⟨(timesBox v \ T) ×ˢ univ ∪ (timesBox v ×ˢ univ ∩ Cᶜ),
    ((isOpen_timesBox_diff hv).prod isOpen_univ).union
      (((isOpen_timesBox hv).prod isOpen_univ).inter hC.isOpen_compl),
    fun q j hq h ↦ ?_, fun q j hqj z hz hm ↦ ?_⟩
  · by_cases hqT : q ∈ T
    · refine Or.inr ⟨⟨hq, trivial⟩, fun hqC ↦ ?_⟩
      obtain ⟨hm, hb⟩ := (Set.ext_iff.1 hCbad (⟨q, hqT⟩, j)).1 hqC
      obtain ⟨hav, hpos⟩ := h (lab (x (⟨q, hqT⟩, j))) (hlabv (x (⟨q, hqT⟩, j))).1 hm
      rcases hb with ⟨i, k, hik⟩ | hle
      · exact hav i k (by rw [(hgrid q.2 i k).1, (hgrid q.2 i k).2]; exact hik)
      · exact (hpos _ (hup _).1).not_ge hle
    · exact Or.inl ⟨⟨hq, hqT⟩, trivial⟩
  · have hqT : q ∈ T := hvc.mem_union hz
    obtain ⟨-, hqC⟩ := hqj.resolve_left fun h ↦ h.1.2 hqT
    have hnb : ¬ (_ ∧ _) := fun hb ↦ hqC ((Set.ext_iff.1 hCbad (⟨q, hqT⟩, j)).2 hb)
    have hzl : lab (x (⟨q, hqT⟩, j)) = z :=
      Option.some_injective _ ((hlabv _).1.symm.trans hz)
    refine ⟨fun i k hik ↦ hnb ⟨hm, Or.inl ⟨i, k, ?_⟩⟩, fun w hw ↦ ?_⟩
    · rwa [(hgrid q.2 i k).1, (hgrid q.2 i k).2] at hik
    · obtain ⟨r, hr, rfl⟩ := (hup z).1.exists_pos_smul hw
      rw [map_smul, map_smul, smul_eq_mul]
      refine mul_pos hr (not_le.1 fun hle ↦ hnb ⟨hm, Or.inr ?_⟩)
      simpa only [hzl] using hle

/-- **Smooth heights.** A smooth family whose height is given by a function deforms, keeping
faces where the height is smooth, to one with smooth height. -/
theorem exists_smoothHeight (hv : IsBeadFamily c v) {p : StablePBordTuple 1 (2 + 1) 1 K l}
    (hp : p.toFamily.member = fun s ↦ (v s).base)
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothHeight c (v ∘ ExtSimplex.map f))
    {H : Times × (Fin l → ℝ) → ℝ} (hH : HasHeightFunction c v H) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _), IsKeptMove c F v w W ∧
      (∀ s, (w s).base = (v s).base) ∧ IsSmoothHeight c w := by
  have hvt := hv.isTangFamily
  let ch := ExtSimplex.chart l
  let B := timesBox v
  have hB : IsOpen B := isOpen_timesBox hvt
  obtain ⟨g, hg, hrel⟩ := exists_relSmoothHeight hvt hp hF hH
  obtain ⟨Ω, hΩ, hΩin, hΩout⟩ := exists_openGoodJets (c := c) hvt
  obtain ⟨g', hg', hgg', hseg⟩ := exists_smoothApproximation hB hg.isSmooth
    (isClosed_faceUnion F) hrel hΩ fun q hq ↦ hΩin q _ hq fun z hz hm ↦ by
      obtain ⟨hq', hz'⟩ := chartFamily_label hz
      have hm' : IsMiddle c z.1.1.2 := by
        rw [hg.eq _ _ z hz', hq']
        exact hm
      refine ⟨hv.avoidsIntervals _ _ z hz' hm', fun w hw ↦ ?_⟩
      have h := hg.pos _ _ z hz' hm' w hw
      rwa [hq'] at h
  have hg's : IsSmoothAlongFibres g' B := isSmoothAlongFibres_of_contDiffOn hB hg'
  let Ht : ExtSimplex l × I → Times → ℝ := fun q e ↦
    g (e, ch q.1) + (q.2 : ℝ) * (g' (e, ch q.1) - g (e, ch q.1))
  let W : ExtSimplex l × I → TangMember (beadPlane S) K := fun q ↦
    withHeight (fun e ↦ Ht q (projLinear (2 + 1) 0 e)) (v q.1)
  have hcont : ∀ {f : Times × (Fin l → ℝ) → ℝ}, ContinuousOn f B →
      Continuous fun x : totalSet (fun q : ExtSimplex l × I ↦ (v q.1).base) ↦
        f (chartPoint x.1.1 x.1.2.1) := fun hf ↦
    hf.comp_continuous (continuous_chartPoint.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
      fun x ↦ chartPoint_mem_timesBox hvt x.2
  have hWt : IsTangFamily W := by
    refine isTangFamily_withHeight (hvt.comp ⟨Prod.fst, continuous_fst⟩)
      ((hcont hg.isSmooth.continuousOn).add ((Continuous.mul ?_ ((hcont hg's.continuousOn).sub
        (hcont hg.isSmooth.continuousOn)))))
    exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
      continuous_subtype_val))
  have hkey : ∀ q e z, (W q).label e = some z → z.1.1.2 = Ht q (projLinear (2 + 1) 0 e) ∧
      (IsMiddle c z.1.1.2 → (∀ i k, e.2 i ∉ Icc ((v q.1).base.lo i k) ((v q.1).base.hi i k)) ∧
        ∀ w, IsUpwardVector z.1.2 w → 0 < fderiv ℝ (Ht q) (projLinear (2 + 1) 0 e)
          (timesDirection w)) := fun q e z hz ↦ by
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    refine ⟨rfl, fun hm ↦ ?_⟩
    have hmem : chartPoint e q.1 ∈ B := chartPoint_mem_timesBox hvt (hvt.mem_union hz₀)
    have hlab : (chartFamily v (chartPoint e q.1).2).label
        (inclLinear (2 + 1) 0 (chartPoint e q.1).1) = some z₀ := by
      change (v (ch.symm (ch q.1))).label (inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e)) = _
      rw [Homeomorph.symm_apply_apply, show inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e from
        Prod.ext (funext fun j ↦ by
          simp [inclLinear, hvt.fst_eq_zero q.1 e (hvt.mem_union hz₀)]) rfl]
      exact hz₀
    obtain ⟨hav, hpos⟩ := hΩout _ _ (hseg _ hmem (q.2 : ℝ) q.2.2) z₀ hlab hm
    refine ⟨fun i k ↦ ?_, fun w hw ↦ ?_⟩
    · have h := hav i k
      change e.2 i ∉ Icc ((v (ch.symm (ch q.1))).base.lo i k)
        ((v (ch.symm (ch q.1))).base.hi i k) at h
      rwa [Homeomorph.symm_apply_apply] at h
    · have hd : HasFDerivAt (Ht q) (fibreDeriv g (chartPoint e q.1) +
          (q.2 : ℝ) • (fibreDeriv g' (chartPoint e q.1) - fibreDeriv g (chartPoint e q.1)))
          (projLinear (2 + 1) 0 e) :=
        (hg.isSmooth.hasFDerivAt hmem).add
          (((hg's.hasFDerivAt hmem).sub (hg.isSmooth.hasFDerivAt hmem)).const_mul (q.2 : ℝ))
      rw [hd.fderiv]
      exact hpos w hw
  have hkept : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → W (s, t) = v s := fun s t hst ↦ by
    refine withHeight_eq_self fun e z hz ↦ ?_
    rw [hg.eq s e z hz]
    change g (chartPoint e s) = g (chartPoint e s) + (t : ℝ) * (_ - _)
    rcases hst with rfl | ⟨j, hj, hs⟩
    · simp
    · have hmemF : (chartPoint e s).2 ∈ faceUnion F := ⟨j, hj, by
        change (ch.symm (ch s)).1 j = 0
        rw [Homeomorph.symm_apply_apply]
        exact hs⟩
      rw [show g' (projLinear (2 + 1) 0 e, ch s) = g (chartPoint e s) from
        hgg' ⟨chartPoint_mem_timesBox hvt (hvt.mem_union hz), hmemF⟩]
      simp [chartPoint, ch]
  let M : Set (Times × (ExtSimplex l × I)) := {x | (x.1, ch x.2.1) ∈ B}
  have hM : IsOpen M := hB.preimage (continuous_fst.prodMk
    (ch.continuous.comp (continuous_fst.comp continuous_snd)))
  have hcoef : IsSmoothAlongFibres (fun x : Times × (ExtSimplex l × I) ↦ (x.2.2 : ℝ)) M :=
    isSmoothAlongFibres_of_snd (f := fun q : ExtSimplex l × I ↦ (q.2 : ℝ))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hpull : ∀ {f : Times × (Fin l → ℝ) → ℝ}, IsSmoothAlongFibres f B →
      IsSmoothAlongFibres (fun x : Times × (ExtSimplex l × I) ↦ f (x.1, ch x.2.1)) M :=
    fun hf ↦ hf.pullback (g := fun q : ExtSimplex l × I ↦ ch q.1)
      (ch.continuous.comp continuous_fst)
  have hHt : IsSmoothAlongFibres (fun x : Times × (ExtSimplex l × I) ↦ Ht x.2 x.1) M :=
    (hpull hg.isSmooth).add ((isSmoothAlongFibres_smul hM hcoef ((hpull hg's).add
      ((hpull hg.isSmooth).comp_left (-ContinuousLinearMap.id ℝ ℝ)))).congr hM fun x _ ↦ by
        simp [sub_eq_add_neg])
  have hb : IsBeadFamily c W := by
    refine isBeadFamily_of_isHeight hWt (M := M) (fun x hx ↦ ?_) hHt (fun x _ z hz ↦ ?_)
      fun q e z hz hm ↦ ((hkey q e z hz).2 hm).1
    · have h := chartPoint_mem_timesBox hvt (s := x.2.1) hx
      rwa [chartPoint, projLinear_inclLinear] at h
    · obtain ⟨h₁, h₂⟩ := hkey x.2 _ z hz
      rw [projLinear_inclLinear] at h₁ h₂
      exact ⟨h₁, fun hm w hw ↦ (h₂ hm).2 w hw⟩
  refine ⟨fun s ↦ W (s, 1), W, ⟨hb, fun s ↦ hkept s 0 (Or.inl rfl), fun s ↦ rfl,
    fun j hj s t hs ↦ hkept s t (Or.inr ⟨j, hj, hs⟩)⟩, fun s ↦ rfl, fun x hx ↦ ?_⟩
  -- the height at the end is the approximation
  let tail : Times × (Fin (l + 1) → ℝ) → Times × (Fin l → ℝ) :=
    fun y ↦ (y.1, fun i ↦ y.2 i.succ)
  have htail : ContDiff ℝ ∞ tail :=
    contDiff_fst.prodMk (contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp contDiff_snd)
  refine ⟨tail ⁻¹' B, fun y ↦ g' (tail y), hB.preimage htail.continuous, ?_,
    hg'.comp htail.contDiffOn fun y hy ↦ hy, fun q _ z hz ↦ ?_⟩
  · have h := chartPoint_mem_timesBox hvt (s := x.2) hx
    rwa [chartPoint, projLinear_inclLinear] at h
  · obtain ⟨h₁, h₂⟩ := hkey (q.2, 1) _ z hz
    rw [projLinear_inclLinear] at h₁ h₂
    have hone : Ht (q.2, 1) = fun e ↦ g' (e, ch q.2) := funext fun e ↦ by simp [Ht]
    rw [hone] at h₁ h₂
    exact ⟨h₁, fun hm w hw ↦ (h₂ hm).2 w hw⟩

end HigherFusion.Bead

end
