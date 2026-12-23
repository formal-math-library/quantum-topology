import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Bands crossing the rims of a system transversely

Pushed along its annulus by almost every small amount, a band of a surface crosses the rims of a
disc system transversely: where a rim runs in the annulus the square of the radius along it has a
null set of critical values.

## Main results

* `WaldhausenSphere.Band.exists_pushed_transverse`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- A functional that kills a vector with a radial part and the tangent of the circle vanishes. -/
theorem eq_zero_of_apply_eq_zero {L : ℂ →L[ℝ] ℝ} {v w : ℂ} (hw : inner ℝ v w ≠ 0)
    (h₁ : L w = 0) (h₂ : L (Complex.I * v) = 0) : L = 0 := by
  have hv : v ≠ 0 := by rintro rfl; simp at hw
  have key : ∀ u : ℂ, u = (u / v).re • v + (u / v).im • (Complex.I * v) := fun u => by
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← div_mul_cancel₀ u hv, ← Complex.re_add_im (u / v)]
    ring
  have hre : (w / v).re ≠ 0 := fun h0 => hw (by
    rw [key w, h0, zero_smul, zero_add, inner_smul_right, Complex.inner,
      show Complex.I * v * (starRingEnd ℂ) v = Complex.I * (v * (starRingEnd ℂ) v) by ring,
      Complex.mul_conj, Complex.I_mul_re, Complex.ofReal_im, neg_zero, mul_zero])
  have hLv : L v = 0 := by
    rw [key w, map_add, map_smul, map_smul, h₂, smul_zero, add_zero, smul_eq_mul] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left hre
  refine ContinuousLinearMap.ext fun u => ?_
  rw [key u, map_add, map_smul, map_smul, hLv, h₂]
  simp

/-- The squared radius has regular values as near to `1` as we like. -/
theorem exists_sq_notMem_critical {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ) {S : Set ℝ}
    (hS : S ∈ 𝓝 (1 : ℝ)) :
    ∃ r ∈ S, 0 < r ∧ ∀ i θ, HasDerivAt (f i) 0 θ → f i θ ≠ r ^ 2 := by
  have hnull : volume (⋃ i, f i '' {θ | HasDerivAt (f i) 0 θ}) = 0 :=
    measure_iUnion_null fun i => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => 0)
      (fun θ hθ => by simpa using (show HasDerivAt (f i) 0 θ from hθ).hasFDerivAt.hasFDerivWithinAt)
      fun θ _ => by simp
  have hT : Real.sqrt ⁻¹' S ∩ Ioi 0 ∈ 𝓝 (1 : ℝ) :=
    inter_mem (Real.continuous_sqrt.continuousAt.preimage_mem_nhds (by simpa using hS))
      (Ioi_mem_nhds one_pos)
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨s, hs, hsb⟩ : ∃ s ∈ ball (1 : ℝ) ε, s ∉ ⋃ i, f i '' {θ | HasDerivAt (f i) 0 θ} := by
    by_contra! hall
    exact (measure_ball_pos volume (1 : ℝ) hε).ne' (measure_mono_null hall hnull)
  obtain ⟨hsS, hs0⟩ := hεT hs
  refine ⟨√s, hsS, Real.sqrt_pos.2 hs0, fun i θ hθ h => hsb (mem_iUnion.2 ⟨i, θ, hθ, ?_⟩)⟩
  rw [h, Real.sq_sqrt (le_of_lt hs0)]

namespace DiscSystem

/-- A rim as a curve. -/
theorem contMDiffAt_rimCurve (D : DiscSystem h) (j : Fin D.card) (θ : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun s : ℝ => D.chart j (Complex.exp (s * Complex.I), 0)) θ := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => (Complex.exp (s * Complex.I), (0 : ℝ)) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).prodMk contDiff_const
  exact ((D.isMeridianChart j).contMDiffOn.contMDiffAt ((D.chart j).open_source.mem_nhds
    (D.disc_subset_source (by simp [Complex.norm_exp_ofReal_mul_I])))).comp θ
      h1.contMDiff.contMDiffAt

end DiscSystem

namespace Band

/-- A point of the annulus on a rim is a regular zero of the height of that rim's chart. -/
theorem exists_hasFDerivAt_height (a : Band k) (D : DiscSystem h) {j : Fin D.card} {v : ℂ}
    (hv : ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2) (hvj : a.toFun v ∈ D.rim j)
    (hkh : ∀ᶠ y in 𝓝 (a.toFun v), k y = 0 ↔ h y = 0) :
    ∃ L : ℂ →L[ℝ] ℝ, L ≠ 0 ∧
      HasFDerivAt (fun u => ((D.chart j).symm (a.toFun u)).2) L v := by
  obtain ⟨z, hz, hzv⟩ := hvj
  set e := D.chart j
  have hzs : (z, (0 : ℝ)) ∈ e.source := D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le
  have hvt : a.toFun v ∈ e.target := hzv ▸ e.map_source hzs
  have hsv : e.symm (a.toFun v) = (z, 0) := by rw [← hzv]; exact e.left_inv hzs
  set κ : ℂ → ℂ × ℝ := fun u => e.symm (a.toFun u)
  have hκ : ContDiffAt ℝ ∞ κ v := contMDiffAt_iff_contDiffAt.1
    (((D.isMeridianChart j).contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hvt)).comp v
      (a.contMDiffAt hv))
  have hκd := (hκ.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ κ v
  obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse v hv
  have hev : ∀ᶠ u in 𝓝 v, a.toFun u ∈ e.target :=
    (a.contMDiffAt hv).continuousAt.eventually_mem (e.open_target.mem_nhds hvt)
  have hinj : Injective L := by
    have h1 : ContDiffAt ℝ ∞ (fun p => P (e p)) (κ v) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (κ v) ?_
        ((D.isMeridianChart j).contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hvt))))
      show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (e (e.symm (a.toFun v)))
      rwa [e.right_inv hvt]
    have h2 : (fderiv ℝ (fun p => P (e p)) (κ v)).comp L = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp v (h1.differentiableAt (by simp)) (hκ.differentiableAt (by simp))]
      refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
      filter_upwards [hev, hPa] with u hu hu'
      show P (e (e.symm (a.toFun u))) = u
      rw [e.right_inv hu, hu']
    exact LeftInverse.injective (g := fderiv ℝ (fun p => P (e p)) (κ v))
      fun u => DFunLike.congr_fun h2 u
  refine ⟨(ContinuousLinearMap.snd ℝ ℂ ℝ).comp L, fun h0 => ?_,
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp v hκd⟩
  -- the annulus runs on the cylinder, so its image is normal to `(z, 0)`
  have hcyl : (fun u => ‖(κ u).1‖ ^ 2) =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [hev, (a.contMDiffAt hv).continuousAt.eventually hkh,
      (isOpen_Ioo.preimage continuous_norm).mem_nhds hv] with u hu hu' huA
    have h1 := hu'.1 (a.map_eq_zero u huA)
    rw [← e.right_inv hu] at h1
    rw [((D.isMeridianChart j).eq_zero_iff _ (e.map_target hu)).1 h1, one_pow]
  have hperp : ∀ u, inner ℝ z (L u).1 = 0 := fun u => by
    have h1 := ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp v hκd).norm_sq
    have h2 := DFunLike.congr_fun (h1.unique
      ((hasFDerivAt_const (1 : ℝ) v).congr_of_eventuallyEq hcyl)) u
    simp [κ, hsv] at h2
    simp [Complex.inner]
    linarith
  have hfst : Injective ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp L).toLinearMap := fun u u' he =>
    hinj (Prod.ext he ((DFunLike.congr_fun h0 u).trans (DFunLike.congr_fun h0 u').symm))
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hfst z
  have := hperp u
  rw [show (L u).1 = z from hu, inner_self_eq_zero] at this
  simp [this] at hz

/-- A band pushed by a suitable small amount crosses the rims of a system transversely, in
finitely many points. -/
theorem exists_pushed_transverse [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hS : IsCompact {x | k x = 0})
    (a : Band k) (D : DiscSystem h) (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0)
    {W : Set N} (hW : IsOpen W) (haW : a.core ⊆ W) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 2, ∃ b : Band k, (∀ z : ℂ, ‖z‖ = 1 → b.toFun z = a.toFun (r • z)) ∧
      MapsTo b.toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
        (a.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}) ∧
      b.core ⊆ W ∧ a.loop.Homotopic b.loop ∧
      {t : ℝ | t ∈ Icc 0 (2 * Real.pi) ∧
        b.toFun (Complex.exp (t * Complex.I)) ∈ D.rims}.Finite ∧
      ∀ t : ℝ, ∀ j, b.toFun (Complex.exp (t * Complex.I)) ∈ D.rim j → ∃ d ≠ 0, HasDerivAt
        (fun s : ℝ => ((D.chart j).symm (b.toFun (Complex.exp (s * Complex.I)))).2) d t := by
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  set c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc1 : ∀ t, ‖c t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  set J : Fin D.card → ℝ → N := fun j θ => D.chart j (c θ, 0)
  -- the preimage of a rim in the annulus, and its squared radius
  set g : Fin D.card → ℝ → ℂ := fun j θ => invFunOn a.toFun A (J j θ)
  set f : Fin D.card → ℝ → ℝ := fun j θ => ‖g j θ‖ ^ 2
  -- radii that keep the core in `W`
  have hSW : ∀ᶠ r : ℝ in 𝓝 1, r ∈ Ioo (1 / 2 : ℝ) 2 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, a.toFun (r • z) ∈ W := by
    refine Filter.Eventually.and (p := fun r : ℝ => r ∈ Ioo (1 / 2 : ℝ) 2)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      ((isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_)
    have h1 : ContinuousAt a.toFun ((1 : ℝ) • z) :=
      (a.contMDiffAt (by
        rw [one_smul]; exact norm_mem (mem_sphere_zero_iff_norm.1 hz))).continuousAt
    exact (h1.comp (f := fun p : ℝ × ℂ => p.1 • p.2) (x := ((1 : ℝ), z))
      continuous_smul.continuousAt).eventually_mem (hW.mem_nhds (by
        simpa using haW (mem_image_of_mem _ hz)))
  obtain ⟨r, ⟨hr, hrW⟩, hr0, hrf⟩ := exists_sq_notMem_critical f hSW
  obtain ⟨b, hb, hbA, -, hab⟩ := a.exists_pushed hr
  have hcA : ∀ t, r • c t ∈ A := fun t => by
    simp only [A, mem_ofPred_eq]
    rwa [norm_smul, hc1, mul_one, Real.norm_of_nonneg hr0.le]
  have hbc : ∀ t : ℝ, b.toFun (c t) = a.toFun (r • c t) := fun t => hb _ (hc1 t)
  have hder : ∀ t : ℝ, ∀ j, b.toFun (c t) ∈ D.rim j → ∃ d ≠ 0,
      HasDerivAt (fun s : ℝ => ((D.chart j).symm (b.toFun (c s))).2) d t := by
    intro t j htj
    set v := r • c t
    have hvA : v ∈ A := hcA t
    have hvj : a.toFun v ∈ D.rim j := hbc t ▸ htj
    obtain ⟨L, hL0, hL⟩ := a.exists_hasFDerivAt_height D hvA hvj
      (hkh _ (mem_iUnion.2 ⟨j, hvj⟩))
    have hcd : HasDerivAt (fun s : ℝ => r • c s) (Complex.I * v) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I
      refine (h1.cexp.const_smul r).congr_deriv ?_
      simp only [v, c, Complex.real_smul]
      ring
    refine ⟨L (Complex.I * v), fun hd => ?_, ?_⟩
    swap
    · simp only [hbc]
      exact hL.comp_hasDerivAt t hcd
    obtain ⟨z, hz, hzv⟩ := hvj
    set θ := Complex.arg z
    have hcθ : c θ = z := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h1
    have hJ : J j θ = a.toFun v := by simp only [J, hcθ]; exact hzv
    have hJc : ContinuousAt (J j) θ := (D.contMDiffAt_rimCurve j θ).continuousAt
    -- the preimage of the rim follows it
    have hlift : ∀ U ∈ 𝓝 v, ∀ᶠ s in 𝓝 θ, g j s ∈ U ∧ a.toFun (g j s) = J j s := fun U hU => by
      obtain ⟨U', hUU, hU', hvU⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (hA.mem_nhds hvA))
      have hop := (a.isOpenEmbedding_restrict hk hreg hS).isOpenMap _
        (hU'.preimage continuous_subtype_val : IsOpen ((↑) ⁻¹' U' : Set A))
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hop
      have hvO : a.toFun v ∈ O := by
        have : (⟨a.toFun v, a.map_eq_zero v hvA⟩ : {x // k x = 0}) ∈ (Subtype.val ⁻¹' O : Set _) :=
          hOeq ▸ ⟨⟨v, hvA⟩, hvU, rfl⟩
        exact this
      have hk0 : ∀ᶠ s in 𝓝 θ, k (J j s) = 0 := by
        refine (hJc.eventually (hJ ▸ hkh _ (mem_iUnion.2 ⟨j, z, hz, hzv⟩))).mono fun s hs => ?_
        exact hs.2 (D.rim_subset_zeros j ⟨c s, mem_sphere_zero_iff_norm.2 (hc1 s), rfl⟩)
      filter_upwards [hJc.eventually_mem (hO.mem_nhds (hJ ▸ hvO)), hk0] with s hs hs0
      have hmem : (⟨J j s, hs0⟩ : {x // k x = 0}) ∈ (Subtype.val ⁻¹' O : Set _) := hs
      rw [hOeq] at hmem
      obtain ⟨⟨u, huA⟩, huU, hu⟩ := hmem
      have hu' : a.toFun u = J j s := congrArg Subtype.val hu
      have hg : g j s = u := a.injOn (invFunOn_mem ⟨u, huA, hu'⟩) huA
        ((invFunOn_eq ⟨u, huA, hu'⟩).trans hu'.symm)
      exact ⟨hg ▸ (hUU huU).1, hg ▸ hu'⟩
    have hgv : g j θ = v := a.injOn (invFunOn_mem ⟨v, hvA, hJ.symm⟩) hvA
      ((invFunOn_eq ⟨v, hvA, hJ.symm⟩).trans hJ)
    obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse v hvA
    have hgd : DifferentiableAt ℝ (g j) θ := by
      have h1 : ContDiffAt ℝ ∞ (fun s => P (J j s)) θ := contMDiffAt_iff_contDiffAt.1
        ((hJ ▸ hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (J j θ)).comp θ (D.contMDiffAt_rimCurve j θ))
      refine (h1.differentiableAt (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hlift _ hPa] with s hs
      rw [← hs.2, hs.1]
    have hw := hgd.hasDerivAt
    have hfd := hw.norm_sq
    rw [hgv] at hfd
    have hne : inner ℝ v (deriv (g j) θ) ≠ 0 := fun h0 => hrf j θ (by simpa [h0] using hfd) (by
      show ‖g j θ‖ ^ 2 = r ^ 2
      rw [hgv, norm_smul, hc1, mul_one, Real.norm_of_nonneg hr0.le])
    refine hL0 (eq_zero_of_apply_eq_zero hne ?_ hd)
    have h3 := (hgv.symm ▸ hL).comp_hasDerivAt θ hw
    refine h3.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hlift univ univ_mem] with s hs
    show ((D.chart j).symm (a.toFun (g j s))).2 = 0
    rw [hs.2, (D.chart j).left_inv (D.disc_subset_source (hc1 s).le)]
  refine ⟨r, hr, b, hb, hbA, ?_, hab, ?_, hder⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hb z (mem_sphere_zero_iff_norm.1 hz)]
    exact hrW z hz
  have hbt : Continuous fun t => b.toFun (c t) := by
    simp only [hbc]
    exact a.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hcA
  have hrim : ∀ j, IsClosed (D.rim j) := fun j =>
    ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
    ((D.chart j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
  refine ((finite_iUnion fun j : Fin D.card => ?_).subset
    (s := ⋃ j, Icc 0 (2 * Real.pi) ∩ (fun t => b.toFun (c t)) ⁻¹' D.rim j) ?_)
  · refine (isCompact_Icc.inter_right ((hrim j).preimage hbt)).finite ⟨?_⟩
    rw [discreteTopology_subtype_iff]
    intro t ht
    obtain ⟨d, hd, hdd⟩ := hder t j ht.2
    rw [inf_principal_eq_bot]
    filter_upwards [hdd.eventually_ne hd (c := 0)] with s hs hs'
    obtain ⟨z, hz, hzs⟩ := hs'.2
    refine hs ?_
    show ((D.chart j).symm (b.toFun (c s))).2 = 0
    rw [show b.toFun (c s) = _ from hzs.symm, (D.chart j).left_inv
      (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)]
  · rintro t ⟨ht, hm⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨j, ht, hj⟩

end Band

end WaldhausenSphere
