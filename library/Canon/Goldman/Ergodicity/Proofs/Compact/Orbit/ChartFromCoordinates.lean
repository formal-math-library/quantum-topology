/-
Charts of representations from analytic coordinates on tuples in an algebra.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.AnalyticVelocity
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FamilyVelocity

/-!
# Charts from coordinates

Let a family of representations be analytic in a faithful representation, cover a neighbourhood
and have each cocycle as exactly one velocity.  Analytic coordinates on the tuples in the algebra
whose composition with the family has bijective derivative at the base point are then a chart:
they invert a family over a ball with the same properties, and every representation with values in
an open set of tuples is in it.

## Main results

* `Goldman.CompactErgodicity.exists_chart_of_coordinates`: the chart.
-/

open Filter Function Set Metric Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {ρ : G →* A}
  (hρ : Continuous ρ) (hinj : Injective ρ)
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

include hρ hinj in
/-- **Charts from coordinates.** -/
theorem exists_chart_of_coordinates {n : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}
    {τ₀ : EuclideanSpace ℝ (Fin n) → (π →* G)} {S U : Set (π →* G)} {φ : π →* G} (hNo : IsOpen N)
    (h0N : 0 ∈ N) (hτ₀0 : τ₀ 0 = φ) (hτ₀S : ∀ z ∈ N, τ₀ z ∈ S)
    (hτ₀sm : ∀ γ, ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      (fun q => τ₀ q γ) z)
    (hτ₀an : ∀ γ, AnalyticOnNhd ℝ (fun z => ρ (τ₀ z γ)) N)
    (hτ₀nhds : @nhds _ (homTopology π G) φ ≤ map τ₀ (𝓝 0))
    (hτ₀vel : ∀ z ∈ N, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ₀ z a) (u b)) →
        ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ₀ q γ) z w = u γ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {χ : (Fin g ⊕ Fin g → A) → X}
    (hχ : ∀ v, (∀ s, IsUnit (v s)) → AnalyticAt ℝ χ v)
    (hχ0 : χ (fun s => ρ (genValues e φ s)) = 0)
    (hbij : Bijective (fderiv ℝ (fun z => χ fun s => ρ (genValues e (τ₀ z) s)) 0))
    (hUo : IsOpen[homTopology π G] U) (hφU : φ ∈ U) :
    ∃ (δ : ℝ) (τ : X → (π →* G)) (W : Set (Fin g ⊕ Fin g → A)), 0 < δ ∧ τ 0 = φ ∧
      (∀ z ∈ ball 0 δ, τ z ∈ U ∧ τ z ∈ S) ∧
      (∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => τ q γ) z) ∧
      (∀ γ, AnalyticOnNhd ℝ (fun z => ρ (τ z γ)) (ball 0 δ)) ∧
      (∀ z ∈ ball 0 δ, ∀ u : π → E,
        (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
          ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ) ∧
      IsOpen W ∧ AnalyticOnNhd ℝ χ W ∧
      (∀ z ∈ ball 0 δ, (fun s => ρ (genValues e (τ z) s)) ∈ W ∧
        χ (fun s => ρ (genValues e (τ z) s)) = z) ∧
      ∀ ψ : π →* G, (fun s => ρ (genValues e ψ s)) ∈ W →
        χ (fun s => ρ (genValues e ψ s)) ∈ ball 0 δ ∧
          τ (χ (fun s => ρ (genValues e ψ s))) = ψ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let _ := homTopology π G
  let val : (π →* G) → (Fin g ⊕ Fin g → A) := fun ψ s => ρ (genValues e ψ s)
  have hunit : ∀ ψ s, IsUnit (val ψ s) := fun ψ s => (ρ.toHomUnits (genValues e ψ s)).isUnit
  let κ : EuclideanSpace ℝ (Fin n) → X := fun z => χ (val (τ₀ z))
  have hκan : ∀ z ∈ N, AnalyticAt ℝ κ z := fun z hz =>
    AnalyticAt.comp (g := χ) (hχ _ (hunit _)) (AnalyticAt.pi fun s => hτ₀an _ z hz)
  have hκ0 : κ 0 = 0 := by
    show χ (val (τ₀ 0)) = 0
    rw [hτ₀0]
    exact hχ0
  let Φ := (LinearEquiv.ofBijective (fderiv ℝ κ 0).toLinearMap hbij).toContinuousLinearEquiv
  have hκd : HasFDerivAt κ (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] X) 0 :=
    (hκan 0 h0N).differentiableAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ X := Φ.toLinearEquiv.finrank_eq
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hκω : ContDiffAt ℝ ω κ 0 := (hκan 0 h0N).contDiffAt
  set Ki := hκω.localInverse hκd (by simp)
  have hKi0 : Ki 0 = 0 := by
    rw [← hκ0]
    exact hκω.localInverse_apply_image hκd (by simp)
  have hKian : AnalyticAt ℝ Ki 0 := hκ0 ▸ (hκω.to_localInverse hκd (by simp)).analyticAt
  have hleft : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), Ki (κ z) = z :=
    (hκω.hasStrictFDerivAt' hκd (by simp)).eventually_left_inverse
  have hrinv : ∀ᶠ z in 𝓝 (0 : X), κ (Ki z) = z :=
    hκ0 ▸ (hκω.hasStrictFDerivAt' hκd (by simp)).eventually_right_inverse
  -- the representations read by `χ`
  have hind : Topology.IsInducing val :=
    ((Topology.IsInducing.piMap fun _ : Fin g ⊕ Fin g =>
      (hρ.isClosedEmbedding hinj).isInducing).comp (isInducing_genValues e))
  have hev : ∀ᶠ ψ in 𝓝 φ, τ₀ (Ki (χ (val ψ))) = ψ :=
    hτ₀nhds (show ∀ᶠ z in 𝓝 0, τ₀ (Ki (χ (val (τ₀ z)))) = τ₀ z from
      hleft.mono fun z hz => congrArg τ₀ hz)
  rw [hind.nhds_eq_comap, eventually_comap, _root_.eventually_nhds_iff] at hev
  obtain ⟨W₀, hW₀, hW₀o, hφW₀⟩ := hev
  let W₁ := W₀ ∩ ⋂ s, (fun v : Fin g ⊕ Fin g → A => v s) ⁻¹' {a : A | IsUnit a}
  have hW₁ : IsOpen W₁ :=
    hW₀o.inter (isOpen_iInter_of_finite fun s => Units.isOpen.preimage (continuous_apply s))
  have hW₁u : ∀ v ∈ W₁, ∀ s, IsUnit (v s) := fun v hv s => mem_iInter.1 hv.2 s
  have hcont : ContinuousAt (fun z => τ₀ (Ki z)) 0 := by
    rw [(isInducing_genValues e).continuousAt_iff, continuousAt_pi]
    intro s
    exact ((hτ₀sm _ _ (hKi0 ▸ h0N)).continuousAt).comp hKian.continuousAt
  have hev0 : ∀ᶠ z in 𝓝 (0 : X), Ki z ∈ N ∧ AnalyticAt ℝ Ki z ∧ (∀ᶠ q in 𝓝 z, κ (Ki q) = q) ∧
      τ₀ (Ki z) ∈ U ∧ val (τ₀ (Ki z)) ∈ W₁ := by
    refine (hKian.continuousAt.eventually (hNo.eventually_mem (hKi0 ▸ h0N))).and
      (hKian.eventually_analyticAt.and (hrinv.eventually_nhds.and ?_))
    refine (hcont.eventually
      (hUo.eventually_mem (show τ₀ (Ki 0) ∈ U by rw [hKi0, hτ₀0]; exact hφU))).and
      ((hind.continuous.continuousAt.comp hcont).eventually (hW₁.eventually_mem ?_))
    show val (τ₀ (Ki 0)) ∈ W₁
    rw [hKi0, hτ₀0]
    exact ⟨hφW₀, mem_iInter.2 fun s => hunit _ _⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev0
  have hveld : ∀ γ, ∀ z ∈ ball 0 δ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ₀ (Ki q) γ) z =
      rightLogDeriv 𝓘(ℝ, E) (fun q => τ₀ q γ) (Ki z) ∘L fderiv ℝ Ki z := fun γ z hz =>
    rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => τ₀ q γ) (hτ₀sm γ _ (hball z hz).1)
      (hball z hz).2.1.differentiableAt
  have hdKi : ∀ z ∈ ball 0 δ, Bijective (fderiv ℝ Ki z).toLinearMap := by
    intro z hz
    have h := ((hκan _ (hball z hz).1).differentiableAt.hasFDerivAt.comp z
      (hball z hz).2.1.differentiableAt.hasFDerivAt)
    have hid := h.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (hball z hz).2.2.1)
    have hi : Injective (fderiv ℝ Ki z).toLinearMap := fun a b hab => by
      simpa using (DFunLike.congr_fun hid a).symm.trans ((congrArg (fderiv ℝ κ (Ki z)) hab).trans
        (DFunLike.congr_fun hid b))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).1 hi⟩
  have hinv : ∀ z ∈ ball 0 δ, χ (val (τ₀ (Ki z))) = z := fun z hz =>
    (hball z hz).2.2.1.self_of_nhds
  refine ⟨δ, fun z => τ₀ (Ki z), W₁ ∩ χ ⁻¹' ball 0 δ, hδ,
    show τ₀ (Ki 0) = φ by rw [hKi0, hτ₀0],
    fun z hz => ⟨(hball z hz).2.2.2.1, hτ₀S _ (hball z hz).1⟩,
    fun γ z hz => (hτ₀sm γ _ (hball z hz).1).comp z (hball z hz).2.1.contDiffAt.contMDiffAt,
    fun γ z hz => AnalyticAt.comp (g := fun y => ρ (τ₀ y γ)) (hτ₀an γ _ (hball z hz).1)
      (hball z hz).2.1, fun z hz u hu => ?_,
    ContinuousOn.isOpen_inter_preimage
      (fun v hv => (hχ v (hW₁u v hv)).continuousAt.continuousWithinAt) hW₁ isOpen_ball,
    fun v hv => hχ v (hW₁u v hv.1),
    fun z hz => ⟨⟨(hball z hz).2.2.2.2, by
      show χ (val (τ₀ (Ki z))) ∈ ball 0 δ
      rw [hinv z hz]; exact hz⟩, hinv z hz⟩,
    fun ψ hψ => ⟨hψ.2, hW₀ _ hψ.1.1 ψ rfl⟩⟩
  obtain ⟨w₀, hw₀, huniq⟩ := hτ₀vel _ (hball z hz).1 u hu
  obtain ⟨w, hw⟩ := (hdKi z hz).2 w₀
  have hw' : fderiv ℝ Ki z w = w₀ := hw
  refine ⟨w, fun γ => ?_, fun w' hw'' => (hdKi z hz).1 ?_⟩
  · rw [hveld γ z hz, ContinuousLinearMap.comp_apply, hw', hw₀]
  · show fderiv ℝ Ki z w' = fderiv ℝ Ki z w
    rw [hw']
    exact huniq _ fun γ => by rw [← hw'' γ, hveld γ z hz]; rfl

end Goldman.CompactErgodicity
