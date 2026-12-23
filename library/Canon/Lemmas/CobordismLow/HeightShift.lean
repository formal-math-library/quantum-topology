import Canon.CobordismLow.Framed.TwoBordism
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.TangentSpan

/-!
# Moving framed surfaces in height

A compactly supported smooth displacement of the height whose slope stays above `-1` is a
diffeomorphism of the plane of heights and times. If it carries the points of a framed surface to
those of another, with the same two vectors at corresponding points, then the two surfaces are
equivalent relative to the outside of the support: the differential of the displacement is joined
to the identity through linear automorphisms of the tangent planes.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A compactly supported displacement of the height with slope above `-1` has a smooth inverse
and is the identity outside the support. -/
theorem exists_inverse_heightShift {σ : ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hs : HasCompactSupport σ) (hd : ∀ x, -1 < fderiv ℝ σ x (1, 0)) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      ∀ x, θ x = (x.1 + σ x, x.2) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hσ.continuous
  have hsw : ContDiff ℝ ∞ (Homeomorph.prodComm ℝ ℝ) := contDiff_snd.prodMk contDiff_fst
  obtain ⟨θ, hθ, hθ', -, hθp⟩ := exists_homeomorph_shear (g := fun p ↦ σ (p.2, p.1))
    (hσ.comp (contDiff_snd.prodMk contDiff_fst)) (fun p ↦ hC (p.2, p.1)) fun p ↦ by
      have h := (HasFDerivAt.comp (g := σ) (f := fun q : ℝ × ℝ ↦ (q.2, q.1)) p
        (hσ.differentiable (by simp) (p.2, p.1)).hasFDerivAt
        (hasFDerivAt_snd.prodMk hasFDerivAt_fst)).fderiv
      exact (hd (p.2, p.1)).trans_eq (DFunLike.congr_fun h (0, 1)).symm
  refine ⟨(Homeomorph.prodComm ℝ ℝ).trans (θ.trans (Homeomorph.prodComm ℝ ℝ)),
    hsw.comp (hθ.comp hsw), hsw.comp (hθ'.comp hsw), fun x ↦ ?_⟩
  simp [hθp, Prod.swap]

/-- The inverse of a displacement of the height keeps the time and fixes the points outside the
support. -/
theorem heightShift_symm_apply {σ : ℝ × ℝ → ℝ} {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hθ : ∀ x, θ x = (x.1 + σ x, x.2)) (x : ℝ × ℝ) :
    (θ.symm x).2 = x.2 ∧ (x ∉ tsupport σ → θ.symm x = x) := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · have h := congrArg Prod.snd (θ.apply_symm_apply x)
    rwa [hθ] at h
  · rw [θ.symm_apply_eq, hθ]
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Adding to the height a multiple in `[0, 1]` of a form on heights and times with value above
`-1` on the height keeps vectors independent. -/
theorem linearIndependent_add_height {ι : Type*} {w : ι → SurfaceSpace}
    (hw : LinearIndependent ℝ w) {φ : ℝ × ℝ →L[ℝ] ℝ} (hφ : -1 < φ (1, 0)) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    LinearIndependent ℝ fun i ↦ w i + ((l * φ (heightTime (w i)), 0) : SurfaceSpace) := by
  set D : SurfaceSpace →L[ℝ] ℝ := φ.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
  have hker : LinearMap.ker (LinearMap.id + ((l • D).prod
      (0 : SurfaceSpace →L[ℝ] ℝ × Ambient) : SurfaceSpace →ₗ[ℝ] SurfaceSpace)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    have h2 : v.2 = 0 := by simpa using congrArg Prod.snd hv
    have h1 : v.1 + l * D v = 0 := by simpa using congrArg Prod.fst hv
    have hG : D v = v.1 * φ (1, 0) := by
      rw [← smul_eq_mul, ← map_smul]
      simp [D, h2]
    have hpos : 0 < 1 + l * φ (1, 0) := by
      rcases le_or_gt 0 (φ (1, 0)) with h | h <;> nlinarith
    have : v.1 * (1 + l * φ (1, 0)) = 0 := by rw [hG] at h1; linear_combination h1
    exact Prod.ext ((mul_eq_zero.1 this).resolve_right hpos.ne') h2
  exact hw.map' _ hker

namespace FramedSurface

/-- The frames of a surface moved in height by a field of forms, faded out as the parameter goes
from zero to one, depend continuously on parameter and point, and smoothly on the point. -/
theorem continuousOn_and_contDiffOn_add_height (T : FramedSurface)
    {φ : SurfaceSpace → ℝ × ℝ →L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (fun x : ℝ × SurfaceSpace ↦ fun i ↦ T.frame x.2 i +
      ((max 0 (min 1 (1 - x.1)) * φ x.2 (heightTime (T.frame x.2 i)), 0) : SurfaceSpace))
        ((univ : Set ℝ) ×ˢ T.carrier) ∧
    ∀ τ : ℝ, ContDiffOn ℝ ∞ (fun p ↦ fun i ↦ T.frame p i +
      ((max 0 (min 1 (1 - τ)) * φ p (heightTime (T.frame p i)), 0) : SurfaceSpace)) T.carrier := by
  refine ⟨continuousOn_pi.2 fun i ↦ ?_, fun τ ↦ contDiffOn_pi.2 fun i ↦ ?_⟩
  · have hw := ((continuousOn_pi.1 T.contDiffOn_frame.continuousOn) i).comp
      continuous_snd.continuousOn fun x (hx : x ∈ (univ : Set ℝ) ×ˢ T.carrier) ↦ hx.2
    exact hw.add (((continuous_const.max (continuous_const.min
      (continuous_const.sub continuous_fst))).continuousOn.mul
        ((hφ.continuous.comp continuous_snd).continuousOn.clm_apply
          (continuous_heightTime.comp_continuousOn hw))).prodMk continuousOn_const)
  · have hw := contDiffOn_pi.1 T.contDiffOn_frame i
    have hht : ContDiff ℝ ∞ heightTime := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact hw.add ((contDiffOn_const.mul
      (hφ.contDiffOn.clm_apply (hht.comp_contDiffOn hw))).prodMk contDiffOn_const)

/-- Framed surfaces which correspond, points and vectors, under a compactly supported displacement
of the height with slope above `-1` are equivalent. -/
theorem isEquivalent_of_heightShift {S T : FramedSurface} {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hs : HasCompactSupport σ) (hd : ∀ x, -1 < fderiv ℝ σ x (1, 0))
    (hmem : ∀ q : SurfaceSpace, (q.1 + σ (heightTime q), q.2) ∈ T.carrier ↔ q ∈ S.carrier)
    (hframe : ∀ q ∈ S.carrier, T.frame (q.1 + σ (heightTime q), q.2) = S.frame q) :
    IsEquivalent S T := by
  obtain ⟨θ, -, hθ', hθ⟩ := exists_inverse_heightShift hσ hs hd
  have hθsnd : ∀ x, (θ.symm x).2 = x.2 := fun x ↦ (heightShift_symm_apply hθ x).1
  have hθout : ∀ x ∉ tsupport σ, θ.symm x = x := fun x ↦ (heightShift_symm_apply hθ x).2
  set f : SurfaceSpace → SurfaceSpace := fun q ↦ (q.1 + σ (heightTime q), q.2)
  set g : SurfaceSpace → SurfaceSpace := fun p ↦ ((θ.symm (heightTime p)).1, p.2)
  have hg : ∀ p, heightTime (g p) = θ.symm (heightTime p) := fun p ↦
    Prod.ext rfl (hθsnd (heightTime p)).symm
  have hfg : ∀ p, f (g p) = p := fun p ↦ by
    have h := θ.apply_symm_apply (heightTime p)
    rw [hθ] at h
    refine Prod.ext ?_ rfl
    change (θ.symm (heightTime p)).1 + σ (heightTime (g p)) = p.1
    rw [hg]
    exact congrArg Prod.fst h
  have hgf : ∀ q, g (f q) = q := fun q ↦ by
    have h : θ.symm (heightTime (f q)) = heightTime q := by
      rw [θ.symm_apply_eq, hθ]
      rfl
    exact Prod.ext (congrArg Prod.fst h :) rfl
  have hht : ContDiff ℝ ∞ heightTime :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hf' : ContDiff ℝ ∞ f := (contDiff_fst.add (hσ.comp hht)).prodMk contDiff_snd
  have hg' : ContDiff ℝ ∞ g := (hθ'.comp hht).fst.prodMk contDiff_snd
  have hgmem : ∀ p, g p ∈ S.carrier ↔ p ∈ T.carrier := fun p ↦ by
    rw [← hmem]
    exact Iff.of_eq (congrArg (· ∈ T.carrier) (hfg p))
  -- the differential of the displacement, and the path to the identity
  set D : SurfaceSpace → (SurfaceSpace →L[ℝ] ℝ) := fun p ↦
    (fderiv ℝ σ (θ.symm (heightTime p))).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
      ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
  set H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace := fun τ p i ↦
    T.frame p i + ((max 0 (min 1 (1 - τ)) * D p (T.frame p i), 0) : SurfaceSpace)
  have hfd : ∀ p, HasFDerivAt f (ContinuousLinearMap.id ℝ SurfaceSpace +
      (D p).prod (0 : SurfaceSpace →L[ℝ] ℝ × Ambient)) (g p) := fun p ↦ by
    have h1 := ((hσ.differentiable (by simp) _).hasFDerivAt.comp (g p)
      ((hasFDerivAt_fst (p := g p)).prodMk ((hasFDerivAt_fst (p := (g p).2)).comp (g p)
        hasFDerivAt_snd))).prodMk (hasFDerivAt_const (0 : ℝ × Ambient) (g p))
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) (g p)).add h1
    rw [show ((g p).1, (Prod.fst ∘ Prod.snd) (g p)) = θ.symm (heightTime p) from hg p] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [f, heightTime, Prod.ext_iff])
  have hspan : ∀ p ∈ T.carrier, ∀ i, T.frame p i + ((D p (T.frame p i), 0) : SurfaceSpace) ∈
      Submodule.span ℝ (tangentConeAt ℝ T.carrier p) := by
    intro p hp i
    have hq := (hgmem p).2 hp
    have hw : T.frame p i ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier (g p)) := by
      have := (S.isTangentFrame _ hq).2.2 i
      rwa [← hframe _ hq, show ((g p).1 + σ (heightTime (g p)), (g p).2) = p from hfg p] at this
    have := mapsTo_span_tangentConeAt (hfd p).hasFDerivWithinAt
      (fun q hq ↦ (hmem q).2 hq : MapsTo f S.carrier T.carrier) hw
    rw [hfg] at this
    simpa using this
  have hH := T.continuousOn_and_contDiffOn_add_height
    (φ := fun p ↦ fderiv ℝ σ (θ.symm (heightTime p)))
    ((hσ.fderiv_right le_rfl).comp (hθ'.comp hht))
  refine ⟨tsupport σ, hs, f, g, ⟨fun q hq ↦ (hmem q).2 hq, fun p hp ↦ (hgmem p).2 hp,
    fun q _ ↦ hgf q, fun p _ ↦ hfg p⟩, ⟨hf'.contDiffOn, hg'.contDiffOn⟩,
    ⟨fun q _ hq ↦ ?_, fun p _ hp ↦ ?_⟩, H, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [f, image_eq_zero_of_notMem_tsupport hq]
  · have h := hθout _ hp
    exact Prod.ext (congrArg Prod.fst h :) rfl
  · exact hH.1
  · exact hH.2
  · intro τ p hp
    set l := max 0 (min 1 (1 - τ))
    have hl0 : 0 ≤ l := le_max_left _ _
    have hl1 : l ≤ 1 := max_le zero_le_one (min_le_left _ _)
    refine ⟨hp, ?_, fun i ↦ ?_⟩
    · exact linearIndependent_add_height (T.isTangentFrame p hp).2.1 (hd _) hl0 hl1
    · have h1 := (T.isTangentFrame p hp).2.2 i
      have := Submodule.add_mem _ h1 (Submodule.smul_mem _ l
        (Submodule.sub_mem _ (hspan p hp i) h1))
      simpa [H, l] using this
  · intro τ p _ hp
    have h := hθout _ hp
    have hz : fderiv ℝ σ (θ.symm (heightTime p)) = 0 := by
      rw [h, (notMem_tsupport_iff_eventuallyEq.1 hp).fderiv_eq]
      simp
    funext i
    simp [H, D, hz]
  · intro p hp
    funext i
    have hq := (hgmem p).2 hp
    have he : S.frame (g p) = T.frame p := by
      rw [← hframe _ hq]
      exact congrArg T.frame (hfg p)
    have := fderivWithin_apply_of_mem_span ((hfd p).hasFDerivWithinAt (s := S.carrier))
      ((S.isTangentFrame _ hq).2.2 i)
    simp only [pushFrame]
    rw [this, he]
    simp [H]
  · intro p _
    funext i
    simp [H]

/-- Framed surfaces which correspond, points and vectors, under a diffeomorphism of the plane that
keeps the time, increases in the height and is the identity outside a compact set are
equivalent. -/
theorem isEquivalent_of_heightHomeomorph {S T : FramedSurface} (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm) (hsnd : ∀ x, (θ x).2 = x.2)
    (hpos : ∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hfix : ∀ x ∉ K, θ x = x)
    (hmem : ∀ q : SurfaceSpace, ((θ (heightTime q)).1, q.2) ∈ T.carrier ↔ q ∈ S.carrier)
    (hframe : ∀ q ∈ S.carrier, T.frame ((θ (heightTime q)).1, q.2) = S.frame q) :
    IsEquivalent S T := by
  refine isEquivalent_of_heightShift (σ := fun x ↦ (θ x).1 - x.1) (hθ.fst.sub contDiff_fst)
    (HasCompactSupport.intro hK fun x hx ↦ by simp [hfix x hx]) (fun x ↦ ?_)
    (fun q ↦ ?_) fun q hq ↦ ?_
  · set v := fderiv ℝ θ x (1, 0)
    have hθd := (hθ.differentiable (by simp) x).hasFDerivAt
    have hv2 : v.2 = 0 := by
      have h : HasFDerivAt (fun z ↦ (θ z).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simp only [hsnd]
        exact hasFDerivAt_snd
      exact DFunLike.congr_fun (hθd.snd.unique h) (1, 0)
    have hid : (fderiv ℝ θ.symm (θ x)).comp (fderiv ℝ θ x) = ContinuousLinearMap.id ℝ _ :=
      ((hθ'.differentiable (by simp) (θ x)).hasFDerivAt.comp x hθd).unique
        ((hasFDerivAt_id x).congr_of_eventuallyEq
          (Eventually.of_forall θ.symm_apply_apply))
    have h1 : fderiv ℝ θ.symm (θ x) v = (1, 0) := DFunLike.congr_fun hid (1, 0)
    rw [show v = v.1 • (1, 0) by ext <;> simp [hv2], map_smul] at h1
    have h2 : v.1 * (fderiv ℝ θ.symm (θ x) (1, 0)).1 = 1 := congrArg Prod.fst h1
    have h3 : 0 < v.1 := (mul_pos_iff_of_pos_right (hpos _)).1 (h2 ▸ one_pos)
    change -1 < fderiv ℝ (fun z ↦ (θ z).1 - z.1) x (1, 0)
    rw [(hθd.fst.fun_sub hasFDerivAt_fst).fderiv]
    change -1 < v.1 - 1
    linarith
  · simpa [heightTime] using hmem q
  · simpa [heightTime] using hframe q hq

end FramedSurface

end CobordismLow
