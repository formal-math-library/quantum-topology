/-
Regular arcs parametrised with unit speed, and curves that run on such arcs.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-speed arcs of sets of smooth curves

Let `ρ` be an immersion of the manifold in an inner product space.  Speed is measured after `ρ`.
Near each of its points a set of smooth curves is an arc of unit speed, embedded, and a curve of
unit speed on this piece of the set is the arc after a translation or a reflection of time.

## Main definitions and results

* `BranchedCover.IsTrack`: a smooth curve of unit speed in the set, on a set of times.
* `BranchedCover.IsUnitArc`: an embedded unit-speed arc filling an open piece of the set.
* `BranchedCover.IsSmoothCurves.exists_isUnitArc`: every point has one.
* `BranchedCover.IsUnitArc.exists_eq_affine`: tracks on the piece of an arc.
* `BranchedCover.IsTrack.eqOn`: tracks with the same initial position and velocity agree.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace BranchedCover

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ρ : X → F} {K : Set X}

variable (I ρ K) in
/-- A smooth curve in `K` that has unit speed at the times in `s`. -/
def IsTrack (g : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, g t ∈ K ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ g t ∧ ‖deriv (ρ ∘ g) t‖ = 1

variable (I ρ K) in
/-- A track on `(a, b)` that is injective and fills the part of `K` in the open set `O`, open
subintervals going to relatively open sets. -/
structure IsUnitArc (Γ : ℝ → X) (a b : ℝ) (O : Set X) : Prop where
  isOpen : IsOpen O
  track : IsTrack I ρ K Γ (Ioo a b)
  injOn : InjOn Γ (Ioo a b)
  image_eq : Γ '' Ioo a b = K ∩ O
  image_open : ∀ S ⊆ Ioo a b, IsOpen S → ∃ W, IsOpen W ∧ Γ '' S = K ∩ W

section Basic

variable (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ)

include hρ in
/-- The composite of a track with the immersion is smooth. -/
theorem IsTrack.contDiffAt {g : ℝ → X} {s : Set ℝ} (hg : IsTrack I ρ K g s) {t : ℝ} (ht : t ∈ s) :
    ContDiffAt ℝ ∞ (ρ ∘ g) t :=
  contMDiffAt_iff_contDiffAt.1 ((hρ _).comp t (hg t ht).2.1)

/-- A track stays one on a smaller set of times. -/
theorem IsTrack.mono {g : ℝ → X} {s s' : Set ℝ} (hg : IsTrack I ρ K g s) (h : s' ⊆ s) :
    IsTrack I ρ K g s' := fun t ht => hg t (h ht)

/-- A track is continuous at its times. -/
theorem IsTrack.continuousAt {g : ℝ → X} {s : Set ℝ} (hg : IsTrack I ρ K g s) {t : ℝ}
    (ht : t ∈ s) : ContinuousAt g t :=
  (hg t ht).2.1.continuousAt

/-- A curve that agrees with tracks near each time is a track. -/
theorem IsTrack.of_eventuallyEq {g : ℝ → X} {s : Set ℝ}
    (h : ∀ t ∈ s, ∃ (g' : ℝ → X) (s' : Set ℝ), IsTrack I ρ K g' s' ∧ t ∈ s' ∧ g =ᶠ[𝓝 t] g') :
    IsTrack I ρ K g s := fun t ht => by
  obtain ⟨g', s', hg', ht', he⟩ := h t ht
  obtain ⟨h1, h2, h3⟩ := hg' t ht'
  exact ⟨he.eq_of_nhds ▸ h1, h2.congr_of_eventuallyEq he,
    (EventuallyEq.deriv_eq (he.fun_comp ρ)) ▸ h3⟩

include hρ in
/-- The velocity of a curve run in either direction at unit rate. -/
theorem IsTrack.deriv_comp_affine {g : ℝ → X} {s : Set ℝ} (hg : IsTrack I ρ K g s) {e c t : ℝ}
    (ht : e * t + c ∈ s) :
    deriv (ρ ∘ fun u => g (e * u + c)) t = e • deriv (ρ ∘ g) (e * t + c) := by
  have h1 : HasDerivAt (fun u => e * u + c) e t := by
    simpa using HasDerivAt.add_const c (HasDerivAt.const_mul e (hasDerivAt_id t))
  exact (((hg.contDiffAt hρ ht).differentiableAt (by simp)).hasDerivAt.scomp t h1).deriv

include hρ in
/-- A track run in either direction from another time is a track. -/
theorem IsTrack.comp_affine {g : ℝ → X} {s : Set ℝ} (hg : IsTrack I ρ K g s) {e : ℝ}
    (he : e = 1 ∨ e = -1) (c : ℝ) :
    IsTrack I ρ K (fun u => g (e * u + c)) ((fun u => e * u + c) ⁻¹' s) := fun t ht => by
  refine ⟨(hg _ ht).1, ContMDiffAt.comp t (hg _ ht).2.1 ?_, ?_⟩
  · exact contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  · rw [hg.deriv_comp_affine hρ ht, norm_smul, (hg _ ht).2.2]
    rcases he with rfl | rfl <;> simp

end Basic

/-- Every point of a set of smooth curves lies on a unit-speed arc, at time `0`. -/
theorem IsSmoothCurves.exists_isUnitArc [T2Space X] (h : IsSmoothCurves I K)
    (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ) (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) ρ x))
    {y : X} (hy : y ∈ K) :
    ∃ Γ a b O, IsUnitArc I ρ K Γ a b O ∧ y ∈ O ∧ a < 0 ∧ 0 < b ∧ Γ 0 = y := by
  obtain ⟨U, γ, hU, hyU, hγ, hne, hinj, him⟩ := h.exists_arc y hy
  have hyγ : y ∈ γ '' Ioo (-1 : ℝ) 1 := by rw [him]; exact ⟨hy, hyU⟩
  obtain ⟨t₀, ht₀, hγt⟩ := hyγ
  set c : ℝ → F := ρ ∘ γ with hc
  have hcs : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.1 (hρ.comp hγ)
  have hdne : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv c t ≠ 0 := by
    intro t ht h0
    refine hne t ht (ContinuousLinearMap.ext_ring ?_)
    apply himm (γ t)
    refine Eq.trans ?_ (map_zero _).symm
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t (1 : ℝ) = deriv c t := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (f := c)
    have h2 := mfderiv_comp_apply (I' := I) t ((hρ (γ t)).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp)) (1 : ℝ)
    exact h2.symm.trans (h1.trans h0)
  set σ : ℝ → ℝ := fun t => ‖deriv c t‖ with hσ
  have hσc : Continuous σ := (hcs.continuous_deriv (by simp)).norm
  have hσs : ∀ t ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ σ t := fun t ht =>
    ((contDiff_infty_iff_deriv.1 hcs).2.contDiffAt).norm ℝ (hdne t ht)
  set Λ : ℝ → ℝ := fun t => ∫ x in t₀..t, σ x with hΛ
  have hΛd : ∀ t, HasDerivAt Λ (σ t) t := fun t => (hσc.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hΛc : Continuous Λ := continuous_iff_continuousAt.2 fun t => (hΛd t).continuousAt
  have hmono : StrictMonoOn Λ (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hΛc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hΛd t).deriv]
    exact norm_pos_iff.2 (hdne t ht)
  set a := Λ (-1) with ha
  set b := Λ 1 with hb
  have hmaps : ∀ t ∈ Ioo (-1 : ℝ) 1, Λ t ∈ Ioo a b := fun t ht =>
    ⟨hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ht) ht.1,
      hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by norm_num)) ht.2⟩
  have hsurj : ∀ v ∈ Ioo a b, ∃ t ∈ Ioo (-1 : ℝ) 1, Λ t = v := fun v hv =>
    intermediate_value_Ioo (by norm_num) hΛc.continuousOn hv
  set P : ℝ → ℝ := invFunOn Λ (Ioo (-1) 1) with hP
  have hPm : ∀ v ∈ Ioo a b, P v ∈ Ioo (-1 : ℝ) 1 ∧ Λ (P v) = v := fun v hv =>
    ⟨invFunOn_mem (hsurj v hv), invFunOn_eq (hsurj v hv)⟩
  have hPΛ : ∀ t ∈ Ioo (-1 : ℝ) 1, P (Λ t) = t := fun t ht =>
    (hmono.injOn.mono Ioo_subset_Icc_self).leftInvOn_invFunOn ht
  let e : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofContinuousOpenRestrict
    { toFun := Λ
      invFun := P
      source := Ioo (-1) 1
      target := Ioo a b
      map_source' := hmaps
      map_target' := fun v hv => (hPm v hv).1
      left_inv' := hPΛ
      right_inv' := fun v hv => (hPm v hv).2 } hΛc.continuousOn
    (IsOpenMap.of_nhds_le fun x => by
      show 𝓝 (Λ x) ≤ map (Λ ∘ Subtype.val) (𝓝 x)
      rw [← Filter.map_map, map_nhds_subtype_coe_eq_nhds x.2 (isOpen_Ioo.mem_nhds x.2),
        (hσc.integral_hasStrictDerivAt t₀ (x : ℝ)).map_nhds_eq (norm_pos_iff.2 (hdne _ x.2)).ne'])
    isOpen_Ioo
  have hPs : ∀ v ∈ Ioo a b, ContDiffAt ℝ ∞ P v ∧ HasDerivAt P (σ (P v))⁻¹ v := by
    intro v hv
    obtain ⟨ht, -⟩ := hPm v hv
    have hpos : σ (P v) ≠ 0 := (norm_pos_iff.2 (hdne _ ht)).ne'
    have hΛs : ContDiffAt ℝ ∞ Λ (P v) := by
      refine (contDiffAt_infty.2 fun k => ?_)
      have : ContDiffOn ℝ (k + 1) Λ (Ioo (-1 : ℝ) 1) := by
        rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun t _ => (hΛd t).differentiableAt.differentiableWithinAt, by simp, fun t ht => ?_⟩
        exact (((hσs t ht).of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => (hΛd x).deriv)).contDiffWithinAt
      exact (this.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_self_add
    exact ⟨e.contDiffAt_symm_deriv hpos hv (hΛd _) hΛs, e.hasDerivAt_symm hv hpos (hΛd _)⟩
  have hΓd : ∀ v ∈ Ioo a b, HasDerivAt (ρ ∘ γ ∘ P) ((σ (P v))⁻¹ • deriv c (P v)) v := fun v hv =>
    ((hcs.differentiable (by simp) (P v)).hasDerivAt).scomp v (hPs v hv).2
  have himP : ∀ S ⊆ Ioo a b, γ ∘ P '' S = γ '' (Ioo (-1) 1 ∩ Λ ⁻¹' S) := by
    intro S hS
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨P v, ⟨(hPm v (hS hv)).1, by rw [mem_preimage, (hPm v (hS hv)).2]; exact hv⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hts⟩, rfl⟩
      exact ⟨Λ t, hts, by simp [hPΛ t ht]⟩
  refine ⟨γ ∘ P, a, b, U, ⟨hU, fun v hv => ⟨?_, ?_, ?_⟩, ?_, ?_, fun S hS hSo => ?_⟩, hyU, ?_⟩
  · have : γ (P v) ∈ K ∩ U := him ▸ mem_image_of_mem γ (hPm v hv).1
    exact this.1
  · exact ContMDiffAt.comp v (hγ (P v)) (contMDiffAt_iff_contDiffAt.2 (hPs v hv).1)
  · rw [(hΓd v hv).deriv, norm_smul, norm_inv, hσ, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hdne _ (hPm v hv).1))]
  · intro v hv w hw he
    have := hinj (Ioo_subset_Icc_self (hPm v hv).1) (Ioo_subset_Icc_self (hPm w hw).1) he
    rw [← (hPm v hv).2, ← (hPm w hw).2, this]
  · rw [himP _ subset_rfl, ← him]
    exact congrArg (γ '' ·) (inter_eq_left.2 hmaps)
  · set T := Ioo (-1 : ℝ) 1 ∩ Λ ⁻¹' S
    have hTo : IsOpen T := isOpen_Ioo.inter (hSo.preimage hΛc)
    refine ⟨U \ γ '' (Icc (-1) 1 \ T), hU.sdiff
      ((isCompact_Icc.diff hTo).image hγ.continuous).isClosed, ?_⟩
    rw [himP S hS, ← inter_sdiff_assoc, ← him]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_image_of_mem γ ht.1, ?_⟩
      rintro ⟨u, ⟨hu, hun⟩, he⟩
      exact hun (hinj hu (Ioo_subset_Icc_self ht.1) he ▸ ht)
    · rintro ⟨⟨t, ht, rfl⟩, hn⟩
      exact ⟨t, by_contra fun htn => hn ⟨t, ⟨Ioo_subset_Icc_self ht, htn⟩, rfl⟩, rfl⟩
  · have h0 : Λ t₀ = 0 := by simp [hΛ]
    exact ⟨h0 ▸ (hmaps t₀ ht₀).1, h0 ▸ (hmaps t₀ ht₀).2, by
      rw [← h0, Function.comp_apply, hPΛ t₀ ht₀, hγt]⟩

/-- **A track on the piece of an arc is the arc** after a translation or reflection of time. -/
theorem IsUnitArc.exists_eq_affine {Γ : ℝ → X} {a b : ℝ} {O : Set X}
    (hΓ : IsUnitArc I ρ K Γ a b O) (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ) {g : ℝ → X} {J : Set ℝ}
    (hJo : IsOpen J) (hJ : IsPreconnected J) (hg : IsTrack I ρ K g J) (hgO : MapsTo g J O) :
    ∃ e c : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t ∈ J, e * t + c ∈ Ioo a b ∧ g t = Γ (e * t + c) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · exact ⟨1, 0, Or.inl rfl, by simp⟩
  have hpre : ∀ t ∈ J, ∃ p ∈ Ioo a b, Γ p = g t := fun t ht => by
    have : g t ∈ Γ '' Ioo a b := by rw [hΓ.image_eq]; exact ⟨(hg t ht).1, hgO ht⟩
    exact this
  set φ : ℝ → ℝ := fun t => invFunOn Γ (Ioo a b) (g t) with hφ
  have hφm : ∀ t ∈ J, φ t ∈ Ioo a b ∧ Γ (φ t) = g t := fun t ht =>
    ⟨invFunOn_mem (hpre t ht), invFunOn_eq (hpre t ht)⟩
  have hφc : ∀ t ∈ J, ContinuousAt φ t := by
    intro t ht
    refine continuousAt_def.2 fun A hA => ?_
    obtain ⟨S, hSA, hSo, hS⟩ := mem_nhds_iff.1
      (inter_mem hA (isOpen_Ioo.mem_nhds (hφm t ht).1))
    obtain ⟨W, hW, hWim⟩ := hΓ.image_open S (fun x hx => (hSA hx).2) hSo
    have hgW : g t ∈ W := by
      have : Γ (φ t) ∈ K ∩ W := hWim ▸ mem_image_of_mem Γ hS
      exact (hφm t ht).2 ▸ this.2
    filter_upwards [(hg.continuousAt ht).preimage_mem_nhds (hW.mem_nhds hgW), hJo.mem_nhds ht]
      with u hu hu'
    obtain ⟨p, hp, hpe⟩ : g u ∈ Γ '' S := by rw [hWim]; exact ⟨(hg u hu').1, hu⟩
    show φ u ∈ A
    rw [hΓ.injOn (hφm u hu').1 (hSA hp).2 ((hφm u hu').2.trans hpe.symm)]
    exact (hSA hp).1
  have hφd : ∀ t ∈ J, ContDiffAt ℝ ∞ φ t ∧ (deriv φ t = 1 ∨ deriv φ t = -1) := by
    intro t ht
    obtain ⟨hp, -⟩ := hφm t ht
    set w := deriv (ρ ∘ Γ) (φ t) with hw
    have hwn : ‖w‖ = 1 := (hΓ.track _ hp).2.2
    set f : ℝ → ℝ := fun s => inner ℝ w ((ρ ∘ Γ) s) with hf
    have hcd := hΓ.track.contDiffAt hρ hp
    have hfd : HasDerivAt f 1 (φ t) := by
      have := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt (φ t)
        (hcd.differentiableAt (by simp)).hasDerivAt
      rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq, hwn, one_pow] at this
    have hfc : ContDiffAt ℝ ∞ f (φ t) := contDiffAt_const.inner ℝ hcd
    have hfd' : HasFDerivAt f
        ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ)) (φ t) := by
      refine hfd.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    have hinv := hfc.to_localInverse hfd' (by simp)
    have hev : φ =ᶠ[𝓝 t] fun u => hfc.localInverse hfd' (by simp) (inner ℝ w ((ρ ∘ g) u)) := by
      filter_upwards [(hφc t ht).eventually
        (hfc.hasStrictFDerivAt' hfd' (by simp)).eventually_left_inverse, hJo.mem_nhds ht]
        with u hu hu'
      rw [Function.comp_apply, ← (hφm u hu').2]
      exact hu.symm
    have hcφ : ContDiffAt ℝ ∞ φ t := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      refine ContDiffAt.comp t ?_ (contDiffAt_const.inner ℝ (hg.contDiffAt hρ ht))
      rw [Function.comp_apply, ← (hφm t ht).2]
      exact hinv
    refine ⟨hcφ, ?_⟩
    have heq : (ρ ∘ g) =ᶠ[𝓝 t] (ρ ∘ Γ) ∘ φ := by
      filter_upwards [hJo.mem_nhds ht] with u hu
      simp [(hφm u hu).2]
    have h1 := (hg t ht).2.2
    rw [heq.deriv_eq, ((hcd.differentiableAt (by simp)).hasDerivAt.scomp t
      (hcφ.differentiableAt (by simp)).hasDerivAt).deriv, norm_smul, ← hw, hwn, mul_one,
      Real.norm_eq_abs, abs_eq one_pos.le] at h1
    exact h1
  have hdc : ContinuousOn (deriv φ) J := ContDiffOn.continuousOn_deriv_of_isOpen
    (fun t ht => ((hφd t ht).1).contDiffWithinAt) hJo (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hconst : ∀ t ∈ J, deriv φ t = deriv φ t₁ := by
    intro t ht
    by_contra hne
    have him := (hJ.image _ hdc).ordConnected
    have h01 : deriv φ t ≤ 0 ∧ 0 ≤ deriv φ t₁ ∨ deriv φ t₁ ≤ 0 ∧ 0 ≤ deriv φ t := by
      rcases (hφd t ht).2 with h | h <;> rcases (hφd t₁ ht₁).2 with h' | h' <;>
        first
          | exact absurd (h.trans h'.symm) hne
          | (refine Or.inl ⟨?_, ?_⟩ <;> linarith)
          | (refine Or.inr ⟨?_, ?_⟩ <;> linarith)
    obtain ⟨u, hu, h0⟩ : (0 : ℝ) ∈ deriv φ '' J := by
      rcases h01 with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact him.out (mem_image_of_mem _ ht) (mem_image_of_mem _ ht₁) ⟨h, h'⟩
      · exact him.out (mem_image_of_mem _ ht₁) (mem_image_of_mem _ ht) ⟨h, h'⟩
    rcases (hφd u hu).2 with h | h <;> rw [h] at h0 <;> norm_num at h0
  refine ⟨deriv φ t₁, φ t₁ - deriv φ t₁ * t₁, (hφd t₁ ht₁).2, fun t ht => ?_⟩
  have hd : ∀ u ∈ J, HasDerivAt (fun v => φ v - deriv φ t₁ * v) 0 u := fun u hu => by
    have h1 := ((hφd u hu).1.differentiableAt (by simp)).hasDerivAt
    rw [hconst u hu] at h1
    simpa using h1.fun_sub (HasDerivAt.const_mul (deriv φ t₁) (hasDerivAt_id u))
  have he := IsOpen.is_const_of_deriv_eq_zero hJo hJ
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht ht₁
  have hφt : deriv φ t₁ * t + (φ t₁ - deriv φ t₁ * t₁) = φ t := by linarith
  rw [hφt]
  exact ⟨(hφm t ht).1, (hφm t ht).2.symm⟩

/-- **Tracks with one initial position and velocity agree.** -/
theorem IsTrack.eqOn [T2Space X] (h : IsSmoothCurves I K) (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) ρ x)) {g g' : ℝ → X} {J : Set ℝ} (hJo : IsOpen J)
    (hJ : IsPreconnected J) (hg : IsTrack I ρ K g J) (hg' : IsTrack I ρ K g' J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (h0 : g t₀ = g' t₀) (hd0 : deriv (ρ ∘ g) t₀ = deriv (ρ ∘ g') t₀) :
    EqOn g g' J := by
  set A : Set ℝ := {t | t ∈ J ∧ g t = g' t ∧ deriv (ρ ∘ g) t = deriv (ρ ∘ g') t}
  have hdc : ∀ {k : ℝ → X}, IsTrack I ρ K k J → ContinuousOn (deriv (ρ ∘ k)) J := fun hk =>
    ContDiffOn.continuousOn_deriv_of_isOpen
      (fun t ht => (hk.contDiffAt hρ ht).contDiffWithinAt) hJo (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun t ⟨ht, he, hde⟩ => ?_
    obtain ⟨Γ, a, b, O, hΓ, htO, -, -, -⟩ := h.exists_isUnitArc hρ himm (hg t ht).1
    have hev : ∀ᶠ u in 𝓝 t, u ∈ J ∧ g u ∈ O ∧ g' u ∈ O :=
      Filter.Eventually.and (hJo.mem_nhds ht) (Filter.Eventually.and
        ((hg.continuousAt ht).preimage_mem_nhds (hΓ.isOpen.mem_nhds htO))
        ((hg'.continuousAt ht).preimage_mem_nhds (hΓ.isOpen.mem_nhds (he ▸ htO))))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hsub : Metric.ball t r ⊆ J := fun u hu => (hball u hu).1
    have hconn : IsPreconnected (Metric.ball t r) := (convex_ball t r).isPreconnected
    obtain ⟨e, c, -, hgc⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball hconn (hg.mono hsub)
      fun u hu => (hball u hu).2.1
    obtain ⟨e', c', -, hgc'⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball hconn (hg'.mono hsub)
      fun u hu => (hball u hu).2.2
    have htb : t ∈ Metric.ball t r := Metric.mem_ball_self hr
    obtain ⟨m1, v1⟩ := hgc t htb
    obtain ⟨m2, v2⟩ := hgc' t htb
    have hp := hΓ.injOn m1 m2 (v1.symm.trans (he.trans v2))
    have hnb := Metric.ball_mem_nhds t hr
    have hde1 : deriv (ρ ∘ g) t = e • deriv (ρ ∘ Γ) (e * t + c) := by
      rw [← hΓ.track.deriv_comp_affine hρ m1]
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [hnb] with u hu
      simp [(hgc u hu).2]
    have hde2 : deriv (ρ ∘ g') t = e' • deriv (ρ ∘ Γ) (e * t + c) := by
      rw [hp, ← hΓ.track.deriv_comp_affine hρ m2]
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [hnb] with u hu
      simp [(hgc' u hu).2]
    have hΓ0 : deriv (ρ ∘ Γ) (e * t + c) ≠ 0 := fun h0 => by
      have := (hΓ.track _ m1).2.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    obtain rfl : e = e' := smul_left_injective ℝ hΓ0 (hde1.symm.trans (hde.trans hde2))
    obtain rfl : c = c' := by linarith
    have hEq : EqOn g g' (Metric.ball t r) := fun u hu => (hgc u hu).2.trans (hgc' u hu).2.symm
    filter_upwards [hnb] with u hu
    refine ⟨hsub hu, hEq hu, EventuallyEq.deriv_eq ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    simp [hEq hv]
  have hρc : Continuous ρ := hρ.continuous
  suffices J ⊆ A from fun t ht => (this ht).2.1
  refine hJ.subset_of_closure_inter_subset hAo ⟨t₀, ht₀, ht₀, h0, hd0⟩ ?_
  rintro t ⟨htc, ht⟩
  have hne : (𝓝[A] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htc
  refine ⟨ht, ?_, ?_⟩
  · refine tendsto_nhds_unique (l := 𝓝[A] t)
      ((hg.continuousAt ht).tendsto.mono_left nhdsWithin_le_nhds)
      (((hg'.continuousAt ht).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using hu.2.1.symm
  · refine tendsto_nhds_unique (l := 𝓝[A] t)
      (((hdc hg).continuousAt (hJo.mem_nhds ht)).tendsto.mono_left
      nhdsWithin_le_nhds) ((((hdc hg').continuousAt (hJo.mem_nhds ht)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using hu.2.2.symm

end BranchedCover
