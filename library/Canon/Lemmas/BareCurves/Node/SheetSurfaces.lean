/-
Lemmas only: surfaces given by formulas over the sheets of a curve.
-/
import Canon.Lemmas.BareCurves.Node.SheetPatches

/-!
# Surfaces given over the sheets

A surface near the sheets of a curve is given by its values at the points `κ k a`.  It is smooth if
these are smooth functions of `a`, and it has complex tangent planes and holomorphic patches if in
flat coordinates they are holomorphic functions of an oriented coordinate `τ a`.

## Main results

* `BareCurves.HasSheets.contMDiffAt_of_eq`: smooth families.
* `BareCurves.HasSheets.hasComplexPlaneAt_of_eq`: tangent planes.
* `BareCurves.HasSheets.exists_isPatch_of_eq`: patches.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.HasSheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {a : ℂ}

/-- **Smooth families of surfaces** over a sheet. -/
theorem contMDiffAt_of_eq (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) (ha : a ∈ Ω) {path : ℝ → S → X} {r : ℝ} {F : ℝ × ℂ → X} {N : Set (ℝ × ℂ)}
    (hN : N ∈ 𝓝 (r, a)) (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ F (N ∩ univ ×ˢ Ω))
    (hp : ∀ q ∈ N, q.2 ∈ Ω → path q.1 (κ k q.2) = F q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => path q.1 q.2) (r, κ k a) := by
  let T : ℝ × S → ℝ × ℂ := fun q => (q.1, φ t₀ (u q.2) 0)
  have hT : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × ℂ) ∞ T (r, κ k a) :=
    contMDiffAt_fst.prodMk_space
      ((h.contMDiffAt_apply_zero hu k ha).comp (r, κ k a) contMDiffAt_snd)
  have hTa : T (r, κ k a) = (r, a) := Prod.ext rfl (h.apply_zero k a ha)
  have h1 : ∀ᶠ q : ℝ × S in 𝓝 (r, κ k a), T q ∈ N ∩ univ ×ˢ Ω ∧ κ k (T q).2 = q.2 := by
    have h2 : ∀ᶠ q : ℝ × S in 𝓝 (r, κ k a), φ t₀ (u q.2) 0 ∈ Ω ∧ κ k (φ t₀ (u q.2) 0) = q.2 :=
      (continuous_snd.tendsto (r, κ k a)).eventually (h.eventually_eq k ha)
    filter_upwards [hT.continuousAt.eventually_mem (hTa ▸ hN), h2] with q hq hq'
      using ⟨⟨hq, mem_univ _, hq'.1⟩, hq'.2⟩
  have h2 := (hF _ h1.self_of_nhds.1).comp (r, κ k a)
    (hT.contMDiffWithinAt (s := {q | T q ∈ N ∩ univ ×ˢ Ω})) fun q hq => hq
  refine (h2.contMDiffAt (h1.mono fun q hq => hq.1)).congr_of_eventuallyEq (h1.mono fun q hq => ?_)
  rw [Function.comp_apply, ← hp _ hq.1.1 hq.1.2.2, hq.2]

/-- **Complex tangent planes** of a surface over a sheet. -/
theorem hasComplexPlaneAt_of_eq (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (k : Fin n) (ha : a ∈ Ω)
    (hu' : HasComplexPlaneAt (J' t₀) u (κ k a)) {J'' : ℝ → EndoField E X} {φ' : ℝ → X → Fin 3 → ℂ}
    {U' : Set (ℝ × X)} (h' : IsFlatChart J'' i φ' U') {r : ℝ} {f : S → X}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f (κ k a)) (hfU : (r, f (κ k a)) ∈ U') {τ : ℂ → ℂ}
    (hτ : DifferentiableAt ℝ τ a) (hd : 0 < (fderiv ℝ τ a).det) {D : Set ℂ}
    (hτD : ∀ᶠ b in 𝓝[Ω] a, τ b ∈ D) {H : ℂ → Fin 3 → ℂ} {c : Fin 3 → ℂ} (hc : c ≠ 0)
    (hH : HasFDerivWithinAt H
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) D (τ a))
    (he : ∀ᶠ b in 𝓝[Ω] a, φ' r (f (κ k b)) = H (τ b)) : HasComplexPlaneAt (J'' r) f (κ k a) := by
  obtain ⟨A, hA, hA'⟩ := h.exists_det_pos hu k ha hu'
  have h0 : φ t₀ (u (κ k a)) 0 = a := h.apply_zero k a ha
  have h1 : ∀ᶠ p in 𝓝 (κ k a), τ (φ t₀ (u p) 0) ∈ D ∧ φ' r (f p) = H (τ (φ t₀ (u p) 0)) := by
    rw [← h.map_nhdsWithin k ha, eventually_map]
    filter_upwards [self_mem_nhdsWithin, hτD, he] with b hb hb' hb''
    rw [h.apply_zero k b hb]
    exact ⟨hb', hb''⟩
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => τ (φ t₀ (u p) 0)) (κ k a)
      ((fderiv ℝ τ a).comp (A.comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) := by
    refine HasMFDerivAt.comp (g := τ) (κ k a) ?_ hA'
    rw [h0]
    exact hτ.hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => φ' r (f p)) (κ k a)
      (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp
        ((fderiv ℝ τ a).comp (A.comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)))) := by
    rw [← h0] at hH
    have h4 := hH.hasMFDerivWithinAt.comp (κ k a)
      (h2.hasMFDerivWithinAt (s := {p | τ (φ t₀ (u p) 0) ∈ D})) fun p hp => hp
    exact (h4.hasMFDerivAt (h1.mono fun p hp => hp.1)).congr_of_eventuallyEq
      (h1.mono fun p hp => hp.2)
  have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ' r) (f (κ k a)) :=
    ((h'.contMDiffOn.contMDiffAt (h'.isOpen.mem_nhds hfU)).comp (f (κ k a))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h5 := hasMFDerivAt_unique (h4.hasMFDerivAt.comp (κ k a) hf.hasMFDerivAt) h3
  refine h'.hasComplexPlaneAt hfU (A := (fderiv ℝ τ a).comp A) ?_ hc fun v =>
    DFunLike.congr_fun h5 v
  have h6 : ((fderiv ℝ τ a).comp A).det = (fderiv ℝ τ a).det * A.det := LinearMap.det_comp _ _
  rw [h6]
  exact mul_pos hd hA

/-- **Holomorphic patches** of a surface over a sheet at the boundary. -/
theorem exists_isPatch_of_eq (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) (ha : a ∈ Ω) (hb : κ k a ∈ (𝓡∂ 2).boundary S) {J'' : ℝ → EndoField E X}
    {φ' : ℝ → X → Fin 3 → ℂ} {U' : Set (ℝ × X)} (h' : IsFlatChart J'' i φ' U') {r : ℝ} {f : S → X}
    {V : Set S} (hV : V ∈ 𝓝 (κ k a)) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ f V) {τ : ℂ → ℂ}
    (hτ : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ τ b) (hd : (fderiv ℝ τ a).det ≠ 0)
    (him : ∀ᶠ b in 𝓝 a, ∃ c > 0, (τ b).im = c * b.im) {H : ℂ → Fin 3 → ℂ}
    (he : ∀ᶠ b in 𝓝[Ω] a, (r, f (κ k b)) ∈ U' ∧ φ' r (f (κ k b)) = H (τ b))
    (hH : ∀ᶠ s in 𝓝 (τ a), 0 < s.im → ∃ c ≠ 0, HasDerivAt H c s) :
    ∃ δ θ, IsPatch (J'' r) f ((𝓡∂ 2).boundary S) 0 δ θ ∧ θ 0 = κ k a ∧ MapsTo θ (halfBall 0 δ) V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ θ (halfBall 0 δ) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) θ (halfBall 0 δ) 0) := by
  have h1 : ∀ᶠ b in 𝓝[Ω] a, κ k b ∈ V := by
    rwa [← eventually_mem_set, ← h.map_nhdsWithin k ha, eventually_map] at hV
  obtain ⟨hτa, δ, hδ, θ, hθa, hθo, hθs, hθi, hθ⟩ := h.exists_patch hu k ha hb hτ hd him
    ((eventually_nhdsWithin_iff.1 (h1.and he)).and
      (hτ.self_of_nhds.continuousAt.eventually hH))
  have hθV : MapsTo θ (halfBall 0 δ) V := fun ζ hζ => by
    obtain ⟨-, b, hbΩ, hbN, h2, -⟩ := hθ ζ hζ
    rw [h2]
    exact (hbN.1 hbΩ).1
  refine ⟨δ, θ, h'.isPatch hδ Complex.zero_im.ge hθo (fun ζ hζ => (hθ ζ hζ).1) (hf.comp hθs hθV)
    (H := fun ζ => H (τ a + ζ)) (fun ζ hζ => ?_) (fun ζ hζ h0 => ?_), hθa, hθV, hθs, hθi⟩
  · obtain ⟨-, b, hbΩ, hbN, h2, h3⟩ := hθ ζ hζ
    rw [h2, ← h3]
    exact (hbN.1 hbΩ).2
  · obtain ⟨-, b, hbΩ, hbN, h2, h3⟩ := hθ ζ hζ
    obtain ⟨c, hc, h4⟩ := hbN.2 (by rwa [h3, Complex.add_im, hτa, zero_add])
    rw [h3] at h4
    exact ⟨c, hc, h4.comp_const_add (τ a) ζ⟩

end BareCurves.HasSheets
