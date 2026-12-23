/-
Smooth maps to a real blow-up.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Hausdorff

/-!
# Smooth maps to a real blow-up

A map to a manifold lifts to a smooth map to its real blow-up along a submanifold if it does so near
each point, and its values are dense off the submanifold.  It lifts near a point off the submanifold
if it is smooth there, and near a point over the submanifold if it approaches it in a direction that
depends smoothly on the point.

## Main results

* `Manifold.RealBlowUp.exists_contMDiff_of_local`: the lift of a map that lifts locally.
* `Manifold.RealBlowUp.exists_contMDiffAt_of_notMem_range`: the lift off the submanifold.
* `Manifold.RealBlowUp.exists_contMDiffAt_of_approachesAt`: the lift over the submanifold.
-/

open Set Filter ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold K ∞ Y] {ι : Y → X} {k : ℕ}
  (B : RealBlowUp I I' K ι)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*} [TopologicalSpace L]
  {J : ModelWithCorners ℝ D L} {N : Type*} [TopologicalSpace N] [ChartedSpace L N]

/-- **Lifts off the submanifold.** -/
theorem exists_contMDiffAt_of_notMem_range {f : N → X} {n : N} (hf : ContMDiffAt J I ∞ f n)
    (hn : f n ∉ range ι) :
    ∃ g : N → B.carrier, ContMDiffAt J I' ∞ g n ∧ ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a := by
  obtain ⟨b, hb, hbn⟩ := B.bijOn_blowDown.surjOn hn
  have hd := B.isLocalDiffeomorphAt b hb
  let τ := hd.localInverse
  have hτ : τ.source ∈ 𝓝 (f n) := τ.open_source.mem_nhds (hbn ▸ hd.localInverse_mem_source)
  refine ⟨τ ∘ f, (τ.contMDiffOn.contMDiffAt hτ).comp n hf, ?_⟩
  filter_upwards [hf.continuousAt.eventually_mem hτ] with a ha using hd.localInverse_right_inv ha

variable (K J) in
/-- Near `n` the map `f` approaches the zero section of the coordinates `Φ` at the point `y` in the
direction of the vectors `v`: its second component is `s • v` for a function `s ≥ 0`. -/
structure ApproachesAt (Φ : Y × 𝔼 (k + 1) → X) (f : N → X) (y : Y) (v : N → 𝔼 (k + 1)) (n : N) :
    Prop where
  ne_zero : v n ≠ 0
  contMDiffAt : ContMDiffAt J 𝓘(ℝ, 𝔼 (k + 1)) ∞ v n
  exists_eq : ∃ (p : N → Y) (s : N → ℝ), ContMDiffAt J K ∞ p n ∧ ContMDiffAt J 𝓘(ℝ) ∞ s n ∧
    p n = y ∧ s n = 0 ∧ ∀ᶠ a in 𝓝 n, 0 ≤ s a ∧ f a = Φ (p a, s a • v a)

variable [FiniteDimensional ℝ F] [K.Boundaryless] {Φ : Y × 𝔼 (k + 1) → X} {y : Y} {f : N → X}
  {v : N → 𝔼 (k + 1)} {n : N}

/-- **Lifts over the submanifold**, with their value. -/
theorem exists_contMDiffAt_of_approachesAt (h : IsNormalAt I K ι Φ y)
    (hf : ApproachesAt K J Φ f y v n) :
    ∃ g : N → B.carrier, ContMDiffAt J I' ∞ g n ∧
      g n = B.sphereEquiv.symm (normalRay h (Schoenflies.sphereRetraction k (v n))) ∧
        ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a := by
  obtain ⟨hvn, hv, p, s, hp, hs, hpn, hsn, hfa⟩ := hf
  obtain ⟨g, hg0, hg, hgb⟩ := B.exists_lift h (Schoenflies.sphereRetraction k (v n))
  let ψ : N → Y × EuclideanHalfSpace 1 × 𝕊 k := fun a =>
    (p a, halfLineMk (s a * ‖v a‖), Schoenflies.sphereRetraction k (v a))
  have hψn : ψ n = (y, (0 : EuclideanHalfSpace 1), Schoenflies.sphereRetraction k (v n)) := by
    refine Prod.ext hpn (Prod.ext ?_ rfl)
    show halfLineMk (s n * ‖v n‖) = 0
    rw [hsn, zero_mul]
    exact halfLineMk_coord 0
  have hψ : ContMDiffAt J (polarModel K k) ∞ ψ n := by
    refine hp.prodMk (ContMDiffAt.prodMk ?_ ((contMDiffAt_sphereRetraction hvn).comp n hv))
    refine contMDiffAt_iff_halfLineCoord_comp.2 (ContMDiffAt.congr_of_eventuallyEq
      (hs.mul ((contDiffAt_norm ℝ hvn).contMDiffAt.comp n hv)) ?_)
    filter_upwards [hfa] with a ha
    exact halfLineCoord_mk_of_nonneg (mul_nonneg ha.1 (norm_nonneg _))
  rw [← hψn] at hg hg0 hgb
  refine ⟨g ∘ ψ, hg.comp n hψ, hg0, ?_⟩
  filter_upwards [hψ.continuousAt.eventually hgb, hfa, hv.continuousAt.eventually_ne hvn]
    with a ha hs hva
  refine (ha.trans (congrArg Φ ?_)).trans hs.2.symm
  refine Prod.ext rfl ?_
  show halfLineCoord (halfLineMk (s a * ‖v a‖)) •
    (Schoenflies.sphereRetraction k (v a) : 𝔼 (k + 1)) = s a • v a
  rw [halfLineCoord_mk_of_nonneg (mul_nonneg hs.1 (norm_nonneg _)),
    Schoenflies.coe_sphereRetraction hva, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hva), mul_one]

/-- **Polar coordinates of the blow-up** exist for all coordinates around the submanifold. -/
theorem exists_polar (h : IsNormalAt I K ι Φ y) (u : 𝕊 k) :
    ∃ θ : B.carrier → Y × EuclideanHalfSpace 1 × 𝕊 k,
      θ (B.sphereEquiv.symm (normalRay h u)) = (y, 0, u) ∧
      ContMDiffAt I' (polarModel K k) ∞ θ (B.sphereEquiv.symm (normalRay h u)) ∧
      ∀ᶠ b in 𝓝 (B.sphereEquiv.symm (normalRay h u)).1, Φ (polar (θ b)) = B.blowDown b := by
  have h₁ : IsPolarAt I (polarModel K k) K ι (Φ ∘ polar) Φ id
      (y, (0 : EuclideanHalfSpace 1), u) :=
    ⟨h, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, rfl, .of_forall fun _ => rfl⟩
  obtain ⟨n, Φ', θ, h₂, h₃⟩ := B.exists_isPolarAt (B.sphereEquiv.symm (normalRay h u)).2
  obtain ⟨hy, hr⟩ := (normalRay_eq_iff _ _).1 (h₃.symm.trans (B.sphereEquiv.apply_symm_apply _))
  obtain ⟨f, hf, hfs, hfb⟩ := h₂.exists_transition h₁ hy hr
  exact ⟨f, hf, hfs, hfb.mono fun b hb => hb.1⟩

variable [T2Space X] [IsManifold J ∞ N] (hd : Dense (f ⁻¹' (range ι)ᶜ)) {g g' : N → B.carrier}

include hd

/-- Two lifts of a map with dense values off the submanifold agree near a point where both are
differentiable. -/
theorem eventuallyEq_of_blowDown_eq (hg : ContMDiffAt J I' 1 g n) (hg' : ContMDiffAt J I' 1 g' n)
    (h : ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a) (h' : ∀ᶠ a in 𝓝 n, B.blowDown (g' a) = f a) :
    g =ᶠ[𝓝 n] g' := by
  have ht := B.t2Space
  have hJ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hI : IsManifold I' 1 B.carrier := .of_le (n := ∞) (by simp)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg', h.eventually_nhds, h'.eventually_nhds]
    with a hga hga' ha ha'
  have hn : (𝓝[f ⁻¹' (range ι)ᶜ] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd a)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[f ⁻¹' (range ι)ᶜ] a)
    (hga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hga'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha, mem_nhdsWithin_of_mem_nhds ha',
    self_mem_nhdsWithin] with c hc hc' hcf
  exact B.bijOn_blowDown.injOn (show B.blowDown (g c) ∉ range ι from hc ▸ hcf)
    (show B.blowDown (g' c) ∉ range ι from hc' ▸ hcf) (hc.trans hc'.symm)

/-- **A map that lifts locally lifts**, if its values are dense off the submanifold. -/
theorem exists_contMDiff_of_local
    (h : ∀ n, ∃ g : N → B.carrier, ContMDiffAt J I' ∞ g n ∧ ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a) :
    ∃ g : N → B.carrier, ContMDiff J I' ∞ g ∧ ∀ n, B.blowDown (g n) = f n := by
  have hJ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hI : IsManifold I' 1 B.carrier := .of_le (n := ∞) (by simp)
  choose g hg hb using h
  have hg1 := fun n => (hg n).of_le (m := 1) (by simp)
  refine ⟨fun n => g n n, fun n => (hg n).congr_of_eventuallyEq ?_, fun n => (hb n).self_of_nhds⟩
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hg1 n), (hb n).eventually_nhds]
    with a ha hba
  exact (B.eventuallyEq_of_blowDown_eq hd (hg1 a) ha (hb a) hba).self_of_nhds

/-- The value of the lift of a map that approaches the submanifold in a direction. -/
theorem eq_normalRay_of_approachesAt (h : IsNormalAt I K ι Φ y) (hf : ApproachesAt K J Φ f y v n)
    (hg : ContMDiffAt J I' ∞ g n) (hgf : ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a) :
    g n = B.sphereEquiv.symm (normalRay h (Schoenflies.sphereRetraction k (v n))) := by
  obtain ⟨g', hg', hgn', hgb'⟩ := B.exists_contMDiffAt_of_approachesAt h hf
  rw [← hgn']
  exact (B.eventuallyEq_of_blowDown_eq hd (hg.of_le (by simp)) (hg'.of_le (by simp)) hgf
    hgb').self_of_nhds

/-- **The direction is a smooth function on the blow-up**: where a map to the manifold approaches
the submanifold in the direction of a vector, the lift of the map determines this direction. -/
theorem exists_direction (h : IsNormalAt I K ι Φ y) (hf : ApproachesAt K J Φ f y v n)
    (hg : ContMDiffAt J I' ∞ g n) (hgf : ∀ᶠ a in 𝓝 n, B.blowDown (g a) = f a) :
    ∃ δ : B.carrier → 𝔼 (k + 1), ContMDiffAt I' 𝓘(ℝ, 𝔼 (k + 1)) ∞ δ (g n) ∧
      ∀ᶠ a in 𝓝 n, δ (g a) = ‖v a‖⁻¹ • v a := by
  have hgn := B.eq_normalRay_of_approachesAt hd h hf hg hgf
  obtain ⟨hvn, hv, p, s, hp, hs, hpn, hsn, hfa⟩ := hf
  have hJ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : Fact (Module.finrank ℝ (𝔼 (k + 1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨θ, hθ, hθs, hθb⟩ := B.exists_polar h (Schoenflies.sphereRetraction k (v n))
  rw [← hgn] at hθ hθs hθb
  have hI : IsManifold I' 1 B.carrier := .of_le (n := ∞) (by simp)
  have hδ : ContMDiffAt I' 𝓘(ℝ, 𝔼 (k + 1)) ∞ (fun b => ((θ b).2.2 : 𝔼 (k + 1))) (g n) :=
    contMDiff_coe_sphere.contMDiffAt.comp (g n) hθs.snd.snd
  refine ⟨fun b => (θ b).2.2, hδ, ?_⟩
  -- near the point both sides are continuous, and off the submanifold they agree
  have h1 := hδ.comp n hg
  have h2 : ContMDiffAt J 𝓘(ℝ, 𝔼 (k + 1)) ∞ (fun a => ‖v a‖⁻¹ • v a) n :=
    (((contDiffAt_norm ℝ hvn).inv
      (norm_ne_zero_iff.2 hvn)).smul contDiffAt_id).contMDiffAt.comp n hv
  have h3 : ∀ᶠ a in 𝓝 n, f a ∉ range ι → ((θ (g a)).2.2 : 𝔼 (k + 1)) = ‖v a‖⁻¹ • v a := by
    let σ := h.isLocalDiffeomorphAt.localInverse
    have hσ : σ.target ∈ 𝓝 (y, (0 : 𝔼 (k + 1))) :=
      σ.open_target.mem_nhds h.isLocalDiffeomorphAt.localInverse_mem_target
    have h4 : Tendsto (fun a => polar (θ (g a))) (𝓝 n) (𝓝 (y, (0 : 𝔼 (k + 1)))) := by
      have h5 := ((contMDiff_polar (Y := Y) (k := k) K).continuous.tendsto _).comp
        (hθs.continuousAt.tendsto.comp hg.continuousAt.tendsto)
      rwa [hθ, show polar (y, (0 : EuclideanHalfSpace 1), Schoenflies.sphereRetraction k (v n)) =
        (y, (0 : 𝔼 (k + 1))) from Prod.ext rfl (polar_snd_eq_zero_iff.2 rfl)] at h5
    have h5 : Tendsto (fun a => (p a, s a • v a)) (𝓝 n) (𝓝 (y, (0 : 𝔼 (k + 1)))) := by
      have h6 := hp.continuousAt.tendsto.prodMk_nhds
        (hs.continuousAt.tendsto.smul hv.continuousAt.tendsto)
      rwa [hpn, hsn, zero_smul] at h6
    filter_upwards [h4.eventually_mem hσ, h5.eventually_mem hσ, hg.continuousAt.eventually hθb, hgf,
      hfa, (hpn ▸ hp.continuousAt.tendsto : Tendsto p (𝓝 n) (𝓝 y)).eventually h.eventually_eq,
      hv.continuousAt.eventually_ne hvn] with a ha₁ ha₂ ha₃ ha₄ ⟨ha₅, ha₆⟩ ha₇ ha₈ har
    have h6 : polar (θ (g a)) = (p a, s a • v a) := by
      refine (h.isLocalDiffeomorphAt.localInverse_left_inv ha₁).symm.trans
        (Eq.trans (congrArg _ ?_) (h.isLocalDiffeomorphAt.localInverse_left_inv ha₂))
      exact ha₃.trans (ha₄.trans ha₆)
    have h7 : s a ≠ 0 := fun h0 => har ⟨p a, by rw [ha₆, h0, zero_smul, ha₇]⟩
    have h8 : (polar (θ (g a))).2 ≠ 0 := by
      rw [h6]
      exact smul_ne_zero h7 ha₈
    rw [← polarInv_polar (mt polar_snd_eq_zero_iff.2 h8), h6]
    show (Schoenflies.sphereRetraction k (s a • v a) : 𝔼 (k + 1)) = _
    rw [Schoenflies.sphereRetraction_smul (ha₅.lt_of_ne' h7), Schoenflies.coe_sphereRetraction ha₈]
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (h1.of_le (m := 1) (by simp)),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (h2.of_le (m := 1) (by simp)),
    h3.eventually_nhds] with a ha ha' ha''
  have hn : (𝓝[f ⁻¹' (range ι)ᶜ] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd a)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[f ⁻¹' (range ι)ᶜ] a)
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (ha'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha'', self_mem_nhdsWithin] with c hc hcf using hc hcf

end Manifold.RealBlowUp

end
