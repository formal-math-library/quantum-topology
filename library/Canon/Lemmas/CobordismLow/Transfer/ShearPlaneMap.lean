import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.ShearedSlide
import Canon.Lemmas.CobordismLow.TimeImage
import Canon.Lemmas.CobordismLow.Transfer.PlaneMapGlue

/-!
# Isomorphisms over the plane between slid products

Right whiskering slides the product of the line with a 1-bordism in time by a profile and
corrects the frame along the time axis. An isomorphism over the plane between the products, which
does not see the height, slides along: where the correction is not zero the time axis is tangent
on both sides, and there the isomorphism keeps it.

## Main results

* `CobordismLow.FramedSurface.isFramedMap_shear`: the slid map is framed.
* `CobordismLow.FramedSurface.exists_planeMap_shear`: the slid isomorphism over the plane.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedSurface

variable {S T N N' U U' : FramedSurface} {p : SurfaceSpace}

/-- The differential of a map that keeps height and time keeps their differentials on tangent
vectors. -/
theorem heightTime_fderivWithin {f : SurfaceSpace → SurfaceSpace}
    (hf : DifferentiableWithinAt ℝ f S.carrier p)
    (hht : ∀ q ∈ S.carrier, heightTime (f q) = heightTime q) (hp : p ∈ S.carrier)
    {w : SurfaceSpace} (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    heightTime (fderivWithin ℝ f S.carrier p w) = heightTime w := by
  set L : SurfaceSpace →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))
  have hL : ∀ q, L q = heightTime q := fun _ ↦ rfl
  have h1 : HasFDerivWithinAt (L ∘ f) (L.comp (fderivWithin ℝ f S.carrier p)) S.carrier p :=
    L.hasFDerivAt.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (L ∘ f) L S.carrier p :=
    L.hasFDerivAt.hasFDerivWithinAt.congr (fun q hq ↦ by simp [hL, hht q hq])
      (by simp [hL, hht p hp])
  exact eqOn_span_tangentConeAt h1 h2 hw

/-- The unit vector of height is tangent to a surface invariant in height. -/
theorem IsHeightInvariant.heightVec_mem_span (h : N.IsHeightInvariant) (hp : p ∈ N.carrier) :
    ((1, 0) : SurfaceSpace) ∈ Submodule.span ℝ (tangentConeAt ℝ N.carrier p) := by
  refine Submodule.subset_span ?_
  have hseg : segment ℝ p (p + ((1, 0) : SurfaceSpace)) ⊆ N.carrier := by
    rw [segment_eq_image']
    rintro _ ⟨r, -, rfl⟩
    refine (h.mem_iff p.1 _).2 ?_
    simpa using hp
  simpa using mem_tangentConeAt_of_segment_subset hseg

/-- Where the time axis is tangent to a surface invariant in height, a tangent vector without
height and time is zero. -/
theorem IsHeightInvariant.eq_zero_of_heightTime_eq_zero (h : N.IsHeightInvariant)
    (hp : p ∈ N.carrier) (ht : timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ N.carrier p))
    {d : SurfaceSpace} (hd : d ∈ Submodule.span ℝ (tangentConeAt ℝ N.carrier p))
    (h0 : heightTime d = 0) : d = 0 := by
  have hv : IsTangentFrame N.carrier p ![((1, 0) : SurfaceSpace), timeVec] := by
    refine ⟨hp, ?_, fun i ↦ ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      simpa [timeVec, Prod.ext_iff] using hab
    · fin_cases i
      exacts [h.heightVec_mem_span hp, ht]
  obtain ⟨a, rfl⟩ := hv.exists_sum_smul_eq N.isSubmanifold hd
  simp only [heightTime, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, timeVec,
    Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, smul_eq_mul, Prod.ext_iff,
    Prod.smul_fst] at h0
  simp only [mul_zero, mul_one, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h0
  simp [Fin.sum_univ_two, h0.1, h0.2]

/-- Sliding is a smooth map with differential of the shape of a change of time. -/
theorem hasFDerivAt_timeMap_add {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (q : SurfaceSpace) :
    HasFDerivAt (timeMap fun x ↦ x.2 + c x.1) (timeLinear (deriv c q.1) 1) q := by
  have h : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 + c x.1) (ContinuousLinearMap.snd ℝ ℝ ℝ +
      (fderiv ℝ c q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (heightTime q) :=
    hasFDerivAt_snd.add
      ((hc.differentiable (by simp) q.1).hasFDerivAt.comp (heightTime q) hasFDerivAt_fst)
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ x.2 + c x.1 :=
    contDiff_snd.add (hc.comp contDiff_fst)
  have := hasFDerivAt_timeMap hs q
  rw [h.fderiv] at this
  simpa using this

/-- A framed map of height-invariant products over the plane, whose positions do not see the
height, slides to a framed map between the slid products over an open part of the plane. -/
theorem isFramedMap_shear (hN' : N'.IsHeightInvariant)
    {W : Set (ℝ × ℝ)} (hW : IsOpen (heightTime ⁻¹' W)) {c μ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {P : ℝ × Ambient → Ambient} (hP : IsFramedMap (overPlane fun q ↦ P q.2) N N')
    (hU : ∀ q ∈ heightTime ⁻¹' W,
      (q ∈ U.carrier ↔ unshear c q ∈ N.carrier) ∧ U.frame q = N.shearFrame c μ q)
    (hU' : ∀ q ∈ heightTime ⁻¹' W,
      (q ∈ U'.carrier ↔ unshear c q ∈ N'.carrier) ∧ U'.frame q = N'.shearFrame c μ q) :
    IsFramedMap (overPlane fun q ↦ P (unshear c q).2) (U.restrict hW) (U'.restrict hW) := by
  set f := overPlane fun q ↦ P q.2
  set F := overPlane fun q ↦ P (unshear c q).2
  set φ := timeMap fun x : ℝ × ℝ ↦ x.2 + c x.1
  have hF : F = φ ∘ f ∘ unshear c := by
    funext q
    simp [F, f, φ, overPlane, timeMap, unshear, heightTime]
  have hback : ∀ q, unshear c (F q) = f (unshear c q) := fun _ ↦ rfl
  have hin : MapsTo (unshear c) (U.restrict hW).carrier N.carrier := fun q hq ↦
    (hU q ((mem_restrict hW).1 hq).2).1.1 ((mem_restrict hW).1 hq).1
  have hin' : MapsTo (unshear c) (U'.restrict hW).carrier N'.carrier := fun q hq ↦
    (hU' q ((mem_restrict hW).1 hq).2).1.1 ((mem_restrict hW).1 hq).1
  have hmaps : MapsTo F (U.restrict hW).carrier (U'.restrict hW).carrier := fun q hq ↦
    (mem_restrict hW).2 ⟨(hU' (F q) ((mem_restrict hW).1 hq).2).1.2
      (hback q ▸ hP.mapsTo (hin hq)), ((mem_restrict hW).1 hq).2⟩
  have hus : ContDiff ℝ ∞ (unshear c) := contDiff_unshear hc
  have hud : ∀ r, HasFDerivAt (unshear c) (timeLinear (-deriv c r.1) 1) r :=
    hasFDerivAt_unshear hc
  refine ⟨hmaps, ?_, fun q hq i ↦ ?_⟩
  · rw [hF]
    exact (contDiff_timeMap (contDiff_snd.add (hc.comp contDiff_fst))).comp_contDiffOn
      (hP.contDiffOn.comp hus.contDiffOn hin)
  set p := unshear c q
  have hp : p ∈ N.carrier := hin hq
  have hfp : f p ∈ N'.carrier := hP.mapsTo hp
  set D := fderivWithin ℝ f N.carrier p
  have hd : HasFDerivWithinAt F ((timeLinear (deriv c q.1) 1).comp
      (D.comp (timeLinear (-deriv c q.1) 1))) (U.restrict hW).carrier q := by
    rw [hF]
    exact (hasFDerivAt_timeMap_add hc (f p)).comp_hasFDerivWithinAt q
      ((hP.differentiableWithinAt hp).hasFDerivWithinAt.comp q
        (hud q).hasFDerivWithinAt hin)
  have hw := ((U.restrict hW).isTangentFrame q hq).2.2 i
  rw [fderivWithin_apply_of_mem_span hd hw]
  have hqW := ((mem_restrict hW).1 hq).2
  have hw1 : (U.restrict hW).frame q i = N.frame p i +
      (0, (μ (q.2.1 - c q.1) * (N.frame p i).1 * deriv c q.1, 0)) := by
    rw [(agreeOn_restrict hW q hqW).2, (hU q hqW).2]
    rfl
  have hw2 : (U'.restrict hW).frame (F q) i = N'.frame (f p) i +
      (0, (μ (q.2.1 - c q.1) * (N'.frame (f p) i).1 * deriv c q.1, 0)) := by
    rw [(agreeOn_restrict hW (F q) hqW).2, (hU' (F q) hqW).2]
    rfl
  set v := N.frame p i with hv
  set v' := N'.frame (f p) i with hv'
  have hvt := (N.isTangentFrame p hp).2.2 i
  have hvt' := (N'.isTangentFrame (f p) hfp).2.2 i
  have hDv : D v = v' := hP.fderivWithin_frame hp i
  have ha : v'.1 = v.1 := by
    have h := heightTime_fderivWithin (hP.differentiableWithinAt hp) (fun _ _ ↦ rfl) hp hvt
    rw [← hDv]
    exact (Prod.ext_iff.1 h).1
  set k : ℝ := (μ (q.2.1 - c q.1) - 1) * v.1 * deriv c q.1
  have hk : timeLinear (-deriv c q.1) 1 ((U.restrict hW).frame q i) = v + k • timeVec := by
    rw [hw1]
    simp only [timeLinear_apply, timeVec, k, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simp
    ring
  have hk' : timeLinear (-deriv c q.1) 1 ((U'.restrict hW).frame (F q) i) = v' + k • timeVec := by
    rw [hw2, ha]
    simp only [timeLinear_apply, timeVec, k, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ha]
    simp
    ring
  have hmem : k • timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ N.carrier p) := by
    have := mapsTo_span_tangentConeAt (hud q).hasFDerivWithinAt hin hw
    rw [hk] at this
    exact (Submodule.add_mem_iff_right _ hvt).1 this
  have hmem' : k • timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ N'.carrier (f p)) := by
    have := mapsTo_span_tangentConeAt (hud (F q)).hasFDerivWithinAt hin'
      (((U'.restrict hW).isTangentFrame (F q) (hmaps hq)).2.2 i)
    rw [show (F q).1 = q.1 from rfl, hk', hback] at this
    exact (Submodule.add_mem_iff_right _ hvt').1 this
  have hDk : D (k • timeVec) = k • timeVec := by
    by_cases hk0 : k = 0
    · simp [hk0]
    have ht' := (Submodule.smul_mem_iff _ hk0).1 hmem'
    refine sub_eq_zero.1 (hN'.eq_zero_of_heightTime_eq_zero hfp ht'
      (Submodule.sub_mem _ (mapsTo_span_tangentConeAt
        (hP.differentiableWithinAt hp).hasFDerivWithinAt hP.mapsTo hmem) hmem') ?_)
    have h := heightTime_fderivWithin (hP.differentiableWithinAt hp) (fun _ _ ↦ rfl) hp hmem
    exact Prod.ext (sub_eq_zero.2 (Prod.ext_iff.1 h).1) (sub_eq_zero.2 (Prod.ext_iff.1 h).2)
  simp only [ContinuousLinearMap.comp_apply]
  rw [hk, map_add, hDv, hDk, hw2]
  simp only [timeLinear_apply, timeVec, k, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ha]
  simp
  ring

/-- An isomorphism over the plane of height-invariant products, whose positions do not see the
height, slides to one between the slid products over an open part of the plane. -/
theorem exists_planeMap_shear (hN : N.IsHeightInvariant) (hN' : N'.IsHeightInvariant)
    {W : Set (ℝ × ℝ)} (hW : IsOpen (heightTime ⁻¹' W)) {c μ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {P Q : ℝ × Ambient → Ambient} (hP : IsFramedMap (overPlane fun q ↦ P q.2) N N')
    (hQ : IsFramedMap (overPlane fun q ↦ Q q.2) N' N)
    (hl : LeftInvOn (overPlane fun q ↦ Q q.2) (overPlane fun q ↦ P q.2) N.carrier)
    (hr : LeftInvOn (overPlane fun q ↦ P q.2) (overPlane fun q ↦ Q q.2) N'.carrier)
    (hU : ∀ q ∈ heightTime ⁻¹' W,
      (q ∈ U.carrier ↔ unshear c q ∈ N.carrier) ∧ U.frame q = N.shearFrame c μ q)
    (hU' : ∀ q ∈ heightTime ⁻¹' W,
      (q ∈ U'.carrier ↔ unshear c q ∈ N'.carrier) ∧ U'.frame q = N'.shearFrame c μ q) :
    ∃ R : PlaneMap (U.restrict hW) (U'.restrict hW), ∀ q, R.pos q = P (unshear c q).2 := by
  refine ⟨⟨_, _, isFramedMap_shear hN' hW hc hP hU hU', isFramedMap_shear hN hW hc hQ hU' hU,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩, fun _ ↦ rfl⟩
  · have hq' := (mem_restrict hW).1 hq
    exact Prod.ext rfl (Prod.ext rfl
      (congrArg (fun r : SurfaceSpace ↦ r.2.2) (hl ((hU q hq'.2).1.1 hq'.1)) :))
  · have hq' := (mem_restrict hW).1 hq
    exact Prod.ext rfl (Prod.ext rfl
      (congrArg (fun r : SurfaceSpace ↦ r.2.2) (hr ((hU' q hq'.2).1.1 hq'.1)) :))

end CobordismLow.FramedSurface
