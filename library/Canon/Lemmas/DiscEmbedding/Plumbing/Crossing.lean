import Canon.Lemmas.DiscEmbedding.Plumbing.Straighten
import Canon.Lemmas.Manifold.ImmersionInjOn
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Double points of thickened discs and changes of their fibres

A transverse double point of two thickened discs is isolated, and if the thickenings induce one
orientation there, they can be changed near it to exchange their factors. Changes over finitely
many disjoint balls combine into one change of fibres.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.Plumbing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {h h' : ℂ × ℂ → M} {S : Set (ℂ × ℂ)} {a b : ℂ}

/-- A thickened disc read in a chart, with a point of the disc moved to the origin. -/
theorem exists_reading (hS : IsOpen S) (hh : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h S)
    (ha : (a, (0 : ℂ)) ∈ S) (hb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0))) {y : M}
    (hy : h (a, 0) ∈ (extChartAt J y).source) :
    ∃ (U : Set (ℂ × ℂ)) (e : (ℂ × ℂ) ≃L[ℝ] EM), IsOpen U ∧ (0 : ℂ × ℂ) ∈ U ∧
      (∀ z ∈ U, h ((a, 0) + z) ∈ (extChartAt J y).source) ∧
      ContDiffOn ℝ ∞ (fun z => extChartAt J y (h ((a, 0) + z))) U ∧
      HasFDerivAt (fun z => extChartAt J y (h ((a, 0) + z))) (e : ℂ × ℂ →L[ℝ] EM) 0 ∧
      ∀ v, e v = mfderiv J 𝓘(ℝ, EM) (extChartAt J y) (h (a, 0))
        (mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0) v) := by
  set τ : ℂ × ℂ → ℂ × ℂ := fun z => (a, 0) + z
  have hτ : Continuous τ := continuous_const.add continuous_id
  set U : Set (ℂ × ℂ) := τ ⁻¹' (S ∩ h ⁻¹' (extChartAt J y).source)
  have hU : IsOpen U :=
    (hh.continuousOn.isOpen_inter_preimage hS (isOpen_extChartAt_source y)).preimage hτ
  have h0 : (0 : ℂ × ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp only [τ, add_zero]
    · exact ha
    · exact hy
  have hat : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun q => extChartAt J y (h q)) (τ z) := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rw [← extChartAt_source (I := J)]; exact hz.2)).comp (τ z)
      (hh.contMDiffAt (hS.mem_nhds hz.1)))
  obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hy
  have hya : h (a, 0) ∈ (chartAt HM y).source := by rwa [extChartAt_source] at hy
  have hchain := mfderiv_comp (a, (0 : ℂ)) (mdifferentiableAt_extChartAt (I := J) hya)
    ((hh.contMDiffAt (hS.mem_nhds ha)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  set L : ℂ × ℂ →L[ℝ] EM := fderiv ℝ (extChartAt J y ∘ h) (a, 0)
  have hLv : ∀ v, L v = Φ (mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0) v) := fun v => by
    rw [hchain, ← hΦ]
    rfl
  have hLb : Bijective L := by
    refine ⟨fun u w huw => ?_, fun w => ?_⟩
    · rw [hLv, hLv] at huw
      exact hb.1 (Φ.injective huw)
    · obtain ⟨v, hv⟩ := hb.2 (Φ.symm w)
      exact ⟨v, (hLv v).trans ((congrArg Φ hv).trans (Φ.apply_symm_apply w))⟩
  have hd : HasFDerivAt (fun z => extChartAt J y (h (τ z))) L 0 := by
    have h1 := ((hat 0 h0).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℂ × ℂ)
      ((hasFDerivAt_id (0 : ℂ × ℂ)).const_add (a, (0 : ℂ)))
    have hτ0 : τ 0 = (a, 0) := add_zero _
    rw [ContinuousLinearMap.comp_id, hτ0] at h1
    exact h1
  let eL : (ℂ × ℂ) ≃ₗ[ℝ] EM := LinearEquiv.ofBijective (L : ℂ × ℂ →ₗ[ℝ] EM) hLb
  have hfin : FiniteDimensional ℝ EM := eL.finiteDimensional
  refine ⟨U, eL.toContinuousLinearEquiv, hU, h0, fun z hz => hz.2, fun z hz => ?_,
    ?_, fun v => ?_⟩
  · exact ((hat z hz).comp z (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  · exact hd
  · rw [← hΦ]
    exact hLv v

/-- A transverse double point of two thickened discs is isolated among the pairs with equal
images on the discs. -/
theorem eventually_eq_of_crossing (hS : IsOpen S) (hh : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h S)
    (hh' : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h' S) (ha : (a, (0 : ℂ)) ∈ S) (hb : (b, (0 : ℂ)) ∈ S)
    (hba : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0)))
    (hbb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h' (b, 0))) (hab : h (a, 0) = h' (b, 0))
    (htr : ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J h' (b, 0) (w, 0) → u = 0 ∧ w = 0) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (a, b), h (z.1, 0) = h' (z.2, 0) → z = (a, b) := by
  have hy := mem_extChartAt_source (I := J) (h (a, 0))
  obtain ⟨U, e, hU, h0U, -, hg, he, hev⟩ := exists_reading hS hh ha hba hy
  obtain ⟨U', e', hU', h0U', -, hg', he', hev'⟩ :=
    exists_reading (y := h (a, 0)) hS hh' hb hbb (hab ▸ hy)
  obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hy
  set g := fun z => extChartAt J (h (a, 0)) (h ((a, 0) + z))
  set g' := fun z => extChartAt J (h (a, 0)) (h' ((b, 0) + z))
  set G : ℂ × ℂ → EM := fun z => g (z.1, 0) - g' (z.2, 0)
  have hι : HasFDerivAt (fun z : ℂ × ℂ => (z.1, (0 : ℂ)))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0) 0 :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const 0 0)
  have hι' : HasFDerivAt (fun z : ℂ × ℂ => (z.2, (0 : ℂ)))
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0) 0 :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_const 0 0)
  have hd : HasFDerivAt G ((e : ℂ × ℂ →L[ℝ] EM).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0) -
      (e' : ℂ × ℂ →L[ℝ] EM).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0)) 0 :=
    (he.comp (0 : ℂ × ℂ) (f := fun z : ℂ × ℂ => (z.1, (0 : ℂ))) hι).sub
      (he'.comp (0 : ℂ × ℂ) (f := fun z : ℂ × ℂ => (z.2, (0 : ℂ))) hι')
  have hGs : ContDiffAt ℝ ∞ G 0 :=
    ((hg.contDiffAt (hU.mem_nhds h0U)).comp (0 : ℂ × ℂ) (f := fun z : ℂ × ℂ => (z.1, (0 : ℂ)))
      (contDiffAt_fst.prodMk contDiffAt_const)).sub
      ((hg'.contDiffAt (hU'.mem_nhds h0U')).comp (0 : ℂ × ℂ)
        (f := fun z : ℂ × ℂ => (z.2, (0 : ℂ))) (contDiffAt_snd.prodMk contDiffAt_const))
  have hinj : Injective (fderivWithin ℝ G univ 0) := by
    rw [fderivWithin_univ, hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun ⟨u, w⟩ huw => ?_
    change e (u, 0) - e' (w, 0) = 0 at huw
    rw [sub_eq_zero, hev, hev', ← hab, ← hΦ] at huw
    obtain ⟨rfl, rfl⟩ := htr u w (Φ.injective huw)
    rfl
  obtain ⟨t, ht, htinj⟩ := Manifold.exists_mem_nhdsWithin_injOn_of_injective_fderivWithin
    convex_univ uniqueDiffOn_univ (mem_univ _) (hGs.contDiffWithinAt.of_le (by simp)) hinj
  rw [nhdsWithin_univ] at ht
  have hsub : Tendsto (fun z : ℂ × ℂ => z - (a, b)) (𝓝 (a, b)) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
  filter_upwards [hsub ht] with z hz heq
  refine sub_eq_zero.1 (htinj hz (mem_of_mem_nhds ht) ?_)
  show g ((z - (a, b)).1, 0) - g' ((z - (a, b)).2, 0) = g (0, 0) - g' (0, 0)
  simp [g, g', heq, hab]

/-- **The crossing of two thickened discs.** Over balls of any radius about the two preimages of
a transverse double point the thickenings can be changed so that they exchange their factors,
conjugating both or neither. -/
theorem exists_crossing (hS : IsOpen S) (hh : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h S)
    (hh' : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h' S) (ha : (a, (0 : ℂ)) ∈ S) (hb : (b, (0 : ℂ)) ∈ S)
    (hba : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0)))
    (hbb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h' (b, 0))) (hab : h (a, 0) = h' (b, 0))
    (htr : ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J h' (b, 0) (w, 0) → u = 0 ∧ w = 0)
    (hor : ∀ A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ, (∀ v, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J h' (b, 0) v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J h (a, 0) (A v)) → 0 < LinearMap.det A) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, (R = LinearIsometryEquiv.refl ℝ ℂ ∨ R = Complex.conjLIE) ∧
      ∀ r > (0 : ℝ), ∃ Ψ₁ Ψ₂ : ℂ × ℂ → ℂ × ℂ,
      (ContDiff ℝ ∞ Ψ₁ ∧ ContDiff ℝ ∞ Ψ₂) ∧
      (∀ x : ℂ, Ψ₁ (x, 0) = (x, 0) ∧ Ψ₂ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Ψ₁ (x, 0)) ∧ Bijective (fderiv ℝ Ψ₂ (x, 0))) ∧
      (∀ p, r ≤ ‖p.1‖ → Ψ₁ p = p ∧ Ψ₂ p = p) ∧
      ∀ᶠ p in 𝓝 0, h ((a, 0) + Ψ₁ p) = h' ((b, 0) + Ψ₂ (R p.2, R p.1)) := by
  have hy := mem_extChartAt_source (I := J) (h (a, 0))
  obtain ⟨U, e, hU, h0U, hsrc, hg, he, hev⟩ := exists_reading hS hh ha hba hy
  obtain ⟨U', e', hU', h0U', hsrc', hg', he', hev'⟩ :=
    exists_reading (y := h (a, 0)) hS hh' hb hbb (hab ▸ hy)
  obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hy
  obtain ⟨R, hR, hRS⟩ := exists_straightening (hU.inter hU') ⟨h0U, h0U'⟩
    (hg.mono inter_subset_left) (hg'.mono inter_subset_right) e e' he he' (by simp [hab])
    (hor _ fun v => Φ.injective (by
      have h1 := hev' v
      have h2 := hev (e.symm (e' v))
      rw [e.apply_symm_apply] at h2
      rw [← hab, ← hΦ] at h1
      rw [← hΦ] at h2
      exact h1.symm.trans h2))
    fun u w huw => (htr u w (Φ.injective (by
      rw [hev, hev', ← hab, ← hΦ] at huw
      exact huw))).2
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨Ψ₁, Ψ₂, hs, hc, hbij, hid, hev₀⟩ := hRS r hr
  refine ⟨Ψ₁, Ψ₂, hs, hc, hbij, hid, ?_⟩
  have hz1 : Ψ₁ 0 = 0 := (hc 0).1
  have hz2 : Ψ₂ 0 = 0 := (hc 0).2
  have hsw : Tendsto (fun p : ℂ × ℂ => (R p.2, R p.1)) (𝓝 0) (𝓝 0) :=
    ((R.continuous.comp continuous_snd).prodMk (R.continuous.comp continuous_fst)).tendsto' 0 0
      (by simp)
  have hP1 : Ψ₁ ⁻¹' U ∈ 𝓝 0 :=
    hs.1.continuous.continuousAt.preimage_mem_nhds (hz1.symm ▸ hU.mem_nhds h0U)
  have hP2 : Ψ₂ ⁻¹' U' ∈ 𝓝 0 :=
    hs.2.continuous.continuousAt.preimage_mem_nhds (hz2.symm ▸ hU'.mem_nhds h0U')
  filter_upwards [hev₀, hP1, hsw hP2] with p hp hp1 hp2
  exact (extChartAt J (h (a, 0))).injOn (hsrc _ hp1) (hsrc' _ hp2) hp

/-- Changes of fibres supported over disjoint balls about finitely many points combine. -/
theorem exists_combination {κ : Type*} [Finite κ] (c : κ → ℂ)
    (Ψ : κ → ℂ × ℂ → ℂ × ℂ) {r : ℝ}
    (hsep : Pairwise fun s t => 4 * r < dist (c s) (c t)) (hr : 0 < r)
    (hΨ : ∀ s, ContDiff ℝ ∞ (Ψ s)) (hcore : ∀ s (x : ℂ), Ψ s (x, 0) = (x, 0))
    (hbij : ∀ s (x : ℂ), Bijective (fderiv ℝ (Ψ s) (x, 0)))
    (hid : ∀ s p, r ≤ ‖p.1‖ → Ψ s p = p) :
    ∃ Φ : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ Φ ∧ (∀ x : ℂ, Φ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Φ (x, 0))) ∧
      (∀ s p, dist p.1 (c s) < 2 * r → Φ p = (c s, 0) + Ψ s (p - (c s, 0))) ∧
      ∀ p, (∀ s, r ≤ dist p.1 (c s)) → Φ p = p := by
  have := Fintype.ofFinite κ
  set Φ : ℂ × ℂ → ℂ × ℂ :=
    fun p => p + ∑ s, (Ψ s (p - (c s, 0)) - (p - (c s, 0))) with hΦ
  have hfar : ∀ s p, r ≤ dist p.1 (c s) → Ψ s (p - (c s, 0)) - (p - (c s, 0)) = 0 := fun s p hp =>
    sub_eq_zero.2 (hid s _ (by rwa [Prod.fst_sub, ← dist_eq_norm]))
  have hnear : ∀ s p, dist p.1 (c s) < 2 * r → Φ p = (c s, 0) + Ψ s (p - (c s, 0)) := by
    intro s p hp
    simp only [hΦ]
    rw [Finset.sum_eq_single s (fun t _ hts => hfar t p ?_) (by simp)]
    · abel
    · have := hsep hts
      linarith [dist_triangle_left (c t) (c s) p.1]
  have hout : ∀ p, (∀ s, r ≤ dist p.1 (c s)) → Φ p = p := fun p hp => by
    show p + _ = p
    rw [Finset.sum_eq_zero fun s _ => hfar s p (hp s), add_zero]
  refine ⟨Φ, contDiff_id.add (ContDiff.sum fun s _ =>
    ((hΨ s).comp (contDiff_id.sub contDiff_const)).sub (contDiff_id.sub contDiff_const)),
    fun x => ?_, fun x => ?_, hnear, hout⟩
  · by_cases h : ∃ s, dist x (c s) < 2 * r
    · obtain ⟨s, hs⟩ := h
      rw [hnear s _ hs, show ((x, (0 : ℂ)) - (c s, 0)) = (x - c s, 0) by simp, hcore]
      simp
    · push Not at h
      exact hout _ fun s => by linarith [h s]
  · by_cases h : ∃ s, dist x (c s) < 2 * r
    · obtain ⟨s, hs⟩ := h
      have hopen : IsOpen {p : ℂ × ℂ | dist p.1 (c s) < 2 * r} :=
        isOpen_lt (continuous_fst.dist continuous_const) continuous_const
      have hev : Φ =ᶠ[𝓝 (x, (0 : ℂ))] fun p => (c s, (0 : ℂ)) + Ψ s (p - (c s, 0)) :=
        eventuallyEq_of_mem (hopen.mem_nhds hs) fun p hp => hnear s p hp
      rw [hev.fderiv_eq, fderiv_const_add, fderiv_comp_sub,
        show ((x, (0 : ℂ)) - (c s, 0)) = (x - c s, 0) by simp]
      exact hbij s _
    · push Not at h
      have hopen : IsOpen {p : ℂ × ℂ | ∀ s, r < dist p.1 (c s)} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun s =>
          isOpen_lt continuous_const (continuous_fst.dist continuous_const)
      have hev : Φ =ᶠ[𝓝 (x, (0 : ℂ))] id :=
        eventuallyEq_of_mem (hopen.mem_nhds fun s => show r < dist x (c s) by linarith [h s])
          fun p hp => hout p fun s => (hp s).le
      rw [hev.fderiv_eq, fderiv_id]
      exact bijective_id

end DiscEmbedding.Plumbing
