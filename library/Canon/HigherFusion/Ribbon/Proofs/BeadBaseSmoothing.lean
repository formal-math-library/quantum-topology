import Canon.HigherFusion.Ribbon.Proofs.BeadPositive
import Canon.HigherFusion.Ribbon.Proofs.BeadStraightHeight
import Canon.HigherFusion.Ribbon.Proofs.TangentOpen

/-!
# Smoothing the tangles under a height

A family with smooth intervals whose height is a function of times and parameters deforms to one
with smooth tangles: the smoothing keeps the open conditions that the function does not vanish
to first order where it takes a middle and that no interval is met there, and with the function as
new height the beads keep rising.

## Main results

* `HigherFusion.Bead.exists_smoothBase`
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

/-- The direction of times of a non-zero vector is not zero. -/
theorem timesDirection_ne_zero {w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))} (hw : w ≠ 0) :
    timesDirection w ≠ 0 := fun h ↦ hw <| by
  ext (i | i)
  · exact i.elim0
  · exact (congrFun (congrArg Prod.snd h) i :)

/-- A form that does not vanish on the tangents at a labelled point does not vanish on its upward
vectors. -/
theorem apply_timesDirection_ne_zero {P : Type} [TopologicalSpace P]
    {u : P → TangMember (beadPlane S) K} (hu : IsTangFamily u) {q : Times × P}
    {z : PathSpace (beadPlane S)} (hz : (u q.2).label (inclLinear (2 + 1) 0 q.1) = some z)
    {w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))} (hw : IsUpwardVector z.1.2 w)
    {L : Times →L[ℝ] ℝ}
    (hL : ∃ x ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ timesTotal u} q.1), L x ≠ 0) :
    L (timesDirection w) ≠ 0 := by
  obtain ⟨x, hx, hLx⟩ := hL
  have hrank := (isFibrewiseSubmanifold_timesTotal hu).finrank_span_tangentConeAt
    (p := q) (hu.mem_union hz)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hrank
    (x := ⟨_, timesDirection_mem_span hu hz hw⟩)
    (fun h ↦ timesDirection_ne_zero hw.ne_zero.1 (congrArg Subtype.val h)) ⟨x, hx⟩
  intro h
  refine hLx ?_
  rw [← show a • timesDirection w = x from congrArg Subtype.val ha, map_smul, h, smul_zero]

/-- The condition kept by the smoothing: in the box, and where the function takes a middle
outside the intervals and not stationary along the tangle. -/
def IsGoodPoint (c : ℕ) (v : ExtSimplex l → TangMember (beadPlane S) K)
    (H : Times × (Fin l → ℝ) → ℝ) (s : ExtSimplex l) (M : Set (Canon.Bordism.Ambient (2 + 1)))
    (e : Canon.Bordism.Ambient (2 + 1)) : Prop :=
  e.1 = 0 ∧ chartPoint e s ∈ timesBox v ∧ (IsMiddle c (H (chartPoint e s)) →
    (∀ i j, e.2 i ∉ Icc ((v s).base.lo i j) ((v s).base.hi i j)) ∧
      ∃ x ∈ Submodule.span ℝ (tangentConeAt ℝ (inclLinear (2 + 1) 0 ⁻¹' M)
        (projLinear (2 + 1) 0 e)), fibreDeriv H (chartPoint e s) x ≠ 0)

/-- The condition is open in families of curves. -/
theorem isOpen_setOf_isGoodPoint (hv : IsTangFamily v) {H : Times × (Fin l → ℝ) → ℝ}
    (hH : IsSmoothAlongFibres H (timesBox v)) {P : Type} [TopologicalSpace P]
    {T : Set (Times × P)} (hT : IsFibrewiseSubmanifold 1 T) {θ : T → ExtSimplex l}
    (hθ : Continuous θ) :
    IsOpen {p : T | IsGoodPoint c v H (θ p) (inclLinear (2 + 1) 0 '' {e | (e, p.1.2) ∈ T})
      (inclLinear (2 + 1) 0 p.1.1)} := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  let pt : T → Times × (Fin l → ℝ) := fun p ↦ (p.1.1, ExtSimplex.chart l (θ p))
  have hpt : Continuous pt := (continuous_fst.comp continuous_subtype_val).prodMk
    ((ExtSimplex.chart l).continuous.comp hθ)
  have hproj : ∀ x : Times, projLinear (2 + 1) 0 (inclLinear (2 + 1) 0 x) = x :=
    fun x ↦ projLinear_inclLinear x
  let B : Set T := pt ⁻¹' timesBox v
  have hB : IsOpen B := (isOpen_timesBox hv).preimage hpt
  let Av : Set T := {p | ∀ i j, p.1.1.2 i ∉
    Icc (G.grid.lo i j (θ p)) (G.grid.hi i j (θ p))}
  have hAv : IsOpen Av := by
    simp only [Av, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have ht : Continuous fun p : T ↦ p.1.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    exact ((isClosed_le ((G.grid.lo i j).continuous.comp hθ) ht).inter
      (isClosed_le ht ((G.grid.hi i j).continuous.comp hθ))).isOpen_compl
  -- the derivative of the function along the times
  have hd : ContinuousOn (fun p : T ↦ fibreDeriv H (pt p)) B :=
    (hH.fibreDeriv (isOpen_timesBox hv)).continuousOn.comp hpt.continuousOn fun p hp ↦ hp
  have hT' : IsOpen {p : B | ∃ x ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, p.1.1.2) ∈ T} p.1.1.1), fibreDeriv H (pt p.1) x ≠ 0} := by
    let T' : Set (Times × P) := Subtype.val '' B
    obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hB
    have hT'eq : T' = T ∩ O := by
      ext q
      exact ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ ⟨p.2, (Set.ext_iff.1 hOB p).2 hp⟩,
        fun hq ↦ ⟨⟨q, hq.1⟩, (Set.ext_iff.1 hOB ⟨q, hq.1⟩).1 hq.2, rfl⟩⟩
    have hsub : IsFibrewiseSubmanifold 1 T' := by
      rw [hT'eq]
      exact IsFibrewiseSubmanifold.of_local fun q hq ↦
        ⟨T, O, hT, hq.1, hO, hq.2, fun r hr ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr⟩⟩⟩
    let j : B → T' := fun p ↦ ⟨p.1.1, p.1, p.2, rfl⟩
    let k : T' → B := fun q ↦
      ⟨⟨q.1, (hT'eq.subset q.2).1⟩, (Set.ext_iff.1 hOB _).1 (hT'eq.subset q.2).2⟩
    have hk : Continuous k := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have h := (hsub.isOpen_setOf_exists_tangent_ne_zero (L := fun q ↦ fibreDeriv H (pt (k q).1))
      ((continuousOn_iff_continuous_domRestrict.1 hd).comp hk)).preimage hj
    convert h using 1
    ext p
    have htan : tangentConeAt ℝ {e | (e, p.1.1.2) ∈ T} p.1.1.1 =
        tangentConeAt ℝ {e | (e, p.1.1.2) ∈ T'} p.1.1.1 := by
      rw [show {e | (e, p.1.1.2) ∈ T'} = {e | (e, p.1.1.2) ∈ T} ∩ {e | (e, p.1.1.2) ∈ O} by
        rw [hT'eq]; rfl]
      exact (tangentConeAt_inter_nhds ((hO.preimage (Continuous.prodMk_left p.1.1.2)).mem_nhds
        ((Set.ext_iff.1 hOB p.1).2 p.2))).symm
    change (∃ x ∈ _, _) ↔ ∃ x ∈ _, _
    rw [htan]
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hT'
  have hmid : IsOpen (B ∩ (fun p ↦ H (pt p)) ⁻¹' {y | IsMiddle c y}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (hH.continuousOn.comp hpt.continuousOn fun p hp ↦ hp) hB
      (isClosed_setOf_isMiddle c).isOpen_compl
  convert hmid.union ((hB.inter hAv).inter hO) using 1
  ext p
  have hcp : chartPoint (inclLinear (2 + 1) 0 p.1.1) (θ p) = pt p := by
    rw [chartPoint, hproj]
  have hpre : inclLinear (2 + 1) 0 ⁻¹' (inclLinear (2 + 1) 0 '' {e | (e, p.1.2) ∈ T}) =
      {e : Times | (e, p.1.2) ∈ T} :=
    preimage_image_eq _ (Function.LeftInverse.injective (g := projLinear (2 + 1) 0) hproj)
  have hgrid : ∀ i j, (v (θ p)).base.lo i j = G.grid.lo i j (θ p) ∧
      (v (θ p)).base.hi i j = G.grid.hi i j (θ p) := fun i j ↦ by
    rw [← congrFun hG]
    exact ⟨rfl, rfl⟩
  change IsGoodPoint c v H _ _ _ ↔ _
  rw [IsGoodPoint, hcp, hproj, hpre]
  simp only [fun i j ↦ (hgrid i j).1, fun i j ↦ (hgrid i j).2]
  constructor
  · rintro ⟨-, hpB, h⟩
    by_cases hm : IsMiddle c (H (pt p))
    · exact Or.inr ⟨⟨hpB, (h hm).1⟩, (Set.ext_iff.1 hOeq ⟨p, hpB⟩).2 (h hm).2⟩
    · exact Or.inl ⟨hpB, hm⟩
  · rintro (⟨hpB, hm⟩ | ⟨⟨hpB, hav⟩, hpO⟩)
    · exact ⟨funext fun i ↦ by simp [inclLinear], hpB, fun h ↦ absurd h hm⟩
    · exact ⟨funext fun i ↦ by simp [inclLinear], hpB,
        fun _ ↦ ⟨hav, (Set.ext_iff.1 hOeq ⟨p, hpB⟩).1 hpO⟩⟩

/-- The box only depends on the intervals. -/
theorem timesBox_congr {u : ExtSimplex l → TangMember (beadPlane S) K}
    (h : ∀ s, (u s).base.lo = (v s).base.lo ∧ (u s).base.hi = (v s).base.hi) :
    timesBox u = timesBox v := by
  simp only [timesBox, fun s ↦ (h s).1, fun s ↦ (h s).2]

/-- **Smooth tangles under a height.** A family with smooth intervals and a height given by a
function deforms, keeping faces on which it is smooth, to one with smooth tangles. -/
theorem exists_smoothBase {F : Finset (Fin (l + 1))} (hv : IsBeadFamily c v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces 1 F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j)
    {H : Times × (Fin l → ℝ) → ℝ} (hH : HasHeightFunction c v H) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _), IsKeptMove c F v w W ∧
      IsRoomyFamily (fun s ↦ (w s).base) ∧
      (∃ p : StablePBordTuple 1 (2 + 1) 1 K l, p.toFamily.member = fun s ↦ (w s).base) ∧
      HasHeightFunction c w H := by
  have hvt := hv.isTangFamily
  let ch := ExtSimplex.chart l
  obtain ⟨W₀, hW₀, h0, hp, hWr, hgood, hMC, hkeep⟩ :=
    exists_tangSmoothing_of_smoothIntervals_member F v hvt hr hF hI
      (fun s M e _ ↦ IsGoodPoint c v H s M e)
      (fun s M U e _ hU heU ↦ and_congr_right fun he0 ↦ and_congr_right fun _ ↦
        imp_congr_right fun _ ↦ and_congr_right fun _ ↦ by
          rw [preimage_inter, tangentConeAt_inter_nhds]
          refine (hU.preimage (inclLinear (2 + 1) 0).continuous).mem_nhds ?_
          rwa [mem_preimage, show inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e from
            Prod.ext (funext fun j ↦ by simp [inclLinear, he0]) rfl])
      (fun P _ T hT u _ θ hθ ↦ isOpen_setOf_isGoodPoint hvt hH.isSmooth hT hθ)
      (fun s e z hz ↦ by
        refine ⟨hvt.fst_eq_zero s e (hvt.mem_union hz),
          chartPoint_mem_timesBox hvt (hvt.mem_union hz), fun hm ↦ ?_⟩
        have hm' : IsMiddle c z.1.1.2 := by rwa [hH.eq s e z hz]
        obtain ⟨w, hw⟩ := exists_isUpwardVector z
        refine ⟨hv.avoidsIntervals s e z hz hm', timesDirection w, ?_,
          (hH.pos s e z hz hm' w hw).ne'⟩
        refine timesDirection_mem_span hvt (q := (projLinear (2 + 1) 0 e, s)) ?_ hw
        rwa [show inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e from Prod.ext (funext fun j ↦
          by simp [inclLinear, hvt.fst_eq_zero s e (hvt.mem_union hz)]) rfl])
      (fun s μ _ ↦ μ.lo = (v s).base.lo ∧ μ.hi = (v s).base.hi)
      (fun P _ _ _ _ φ μ _ hgrid _ ↦ by
        convert isOpen_univ (X := P)
        exact eq_univ_of_forall hgrid)
      fun s ↦ ⟨rfl, rfl⟩
  -- the function as the new height
  have hmem : ∀ q, ∀ e ∈ (W₀ q).base.union, IsGoodPoint c v H q.1 (W₀ q).base.union e :=
    fun q e he ↦ by
      obtain ⟨lab, -, hlab⟩ := hW₀.exists_label
      exact hgood q e _ (hlab ⟨(e, q), he⟩).1
  let W : ExtSimplex l × I → TangMember (beadPlane S) K := fun q ↦
    withHeight (fun e ↦ H (chartPoint e q.1)) (W₀ q)
  have hWt : IsTangFamily W := isTangFamily_withHeight hW₀ (h := fun q e ↦ H (chartPoint e q.1))
    (hH.isSmooth.continuousOn.comp_continuous (continuous_chartPoint.comp
      (((continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
      fun x ↦ (hmem _ _ x.2).2.1)
  have hWlab : ∀ q e z, (W q).label e = some z → ∃ z₀, (W₀ q).label e = some z₀ ∧
      z = setHeight (H (chartPoint e q.1)) z₀ := fun q e z hz ↦ by
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact ⟨z₀, hz₀, rfl⟩
  have hav : ∀ q, AvoidsIntervals c (W q) := fun q e z hz hm i j ↦ by
    obtain ⟨z₀, hz₀, rfl⟩ := hWlab q e z hz
    have h := ((hgood q e z₀ hz₀).2.2 hm).1 i j
    change e.2 i ∉ Icc ((W₀ q).base.lo i j) ((W₀ q).base.hi i j)
    rwa [(hMC q).1, (hMC q).2]
  have hincl : ∀ q, ∀ e ∈ (W₀ q).base.union,
      inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e :=
    fun q e he ↦ Prod.ext (funext fun j ↦ by simp [inclLinear, hW₀.fst_eq_zero q e he]) rfl
  have hkept : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → W (s, t) = v s := fun s t hst ↦ by
    have he : W₀ (s, t) = v s := by
      rcases hst with rfl | ⟨j, hj, hs⟩
      exacts [h0 s, hkeep j hj s t hs]
    change withHeight _ (W₀ (s, t)) = v s
    rw [he]
    exact withHeight_eq_self fun e z hz ↦ hH.eq s e z hz
  -- the height keeps rising
  have hpos : ∀ q e z, (W q).label e = some z → IsMiddle c z.1.1.2 → ∀ w,
      IsUpwardVector z.1.2 w → 0 < fibreDeriv H (chartPoint e q.1) (timesDirection w) := by
    rintro ⟨s, t⟩
    let u : I → TangMember (beadPlane S) K := fun τ ↦ W (s, τ)
    let M : Set (Times × I) := {x | (x.1, ch s) ∈ timesBox v}
    let H' : Times × I → ℝ := fun x ↦ H (x.1, ch s)
    have hu : IsTangFamily u := hWt.comp ⟨fun τ ↦ (s, τ), by fun_prop⟩
    refine fun e z hz hm w hw ↦ forall_pos_upward_of_path (v := u) hu
      (M := M) ((isOpen_timesBox hvt).preimage (continuous_fst.prodMk continuous_const))
      (H := H') (hH.isSmooth.pullback (g := fun _ : I ↦ ch s) continuous_const)
      (fun τ e he ↦ (hmem (s, τ) e he).2.1) (fun τ e z hz ↦ ?_) (fun τ ↦ hav (s, τ))
      (fun τ e z hz hm w hw ↦ ?_) (fun e z hz hm w hw ↦ ?_) t e z hz hm w hw
    · obtain ⟨z₀, -, rfl⟩ := hWlab (s, τ) e z hz
      rfl
    · obtain ⟨z₀, hz₀, rfl⟩ := hWlab (s, τ) e z hz
      refine apply_timesDirection_ne_zero hu (q := (projLinear (2 + 1) 0 e, τ))
        (z := setHeight (H (chartPoint e s)) z₀) ?_ hw ((hgood (s, τ) e z₀ hz₀).2.2 hm).2
      rw [hincl (s, τ) e (hW₀.mem_union hz₀)]
      exact hz
    · have hz' : (v s).label e = some z := by rw [← hkept s 0 (Or.inl rfl)]; exact hz
      exact hH.pos s e z hz' hm w hw
  let M : Set (Times × (ExtSimplex l × I)) := {x | (x.1, ch x.2.1) ∈ timesBox v}
  have hb : IsBeadFamily c W := by
    refine isBeadFamily_of_isHeight hWt (M := M) (fun x hx ↦ ?_)
      (H := fun x ↦ H (x.1, ch x.2.1))
      (hH.isSmooth.pullback (g := fun q : ExtSimplex l × I ↦ ch q.1)
        (ch.continuous.comp continuous_fst)) (fun x hx z hz ↦ ?_) hav
    · have h := (hmem x.2 _ hx).2.1
      rwa [chartPoint, projLinear_inclLinear] at h
    · obtain ⟨z₀, -, hzz⟩ := hWlab _ _ z hz
      refine ⟨?_, fun hm w hw ↦ ?_⟩
      · rw [hzz]
        change H (chartPoint _ _) = _
        rw [chartPoint, projLinear_inclLinear]
      · have h := hpos x.2 _ z hz hm w hw
        rwa [chartPoint, projLinear_inclLinear] at h
  refine ⟨fun s ↦ W (s, 1), W, ⟨hb, fun s ↦ hkept s 0 (Or.inl rfl), fun s ↦ rfl,
    fun j hj s t hs ↦ hkept s t (Or.inr ⟨j, hj, hs⟩)⟩,
    hWr.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hp, ?_⟩
  exact ⟨(timesBox_congr fun s ↦ hMC (s, 1)).symm ▸ hH.isSmooth,
    fun s e z hz ↦ by obtain ⟨z₀, -, rfl⟩ := hWlab (s, 1) e z hz; rfl,
    fun s ↦ hpos (s, 1)⟩

end HigherFusion.Bead

end
