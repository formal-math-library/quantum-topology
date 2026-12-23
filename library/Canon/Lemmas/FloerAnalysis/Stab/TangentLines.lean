/-
Derivatives in products of surfaces and renumbering of the curves.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# Tangent lines, products and renumbering

The derivatives of maps out of and into a power of a surface, the images of tangent vectors of a
set under a holomorphic map, and the independence of the Maslov index of the numbering of the two
families of sets.

## Main results

* `FloerAnalysis.Stab.hasMFDerivAt_comp_apply`, `FloerAnalysis.Stab.hasMFDerivAt_pi`.
* `FloerAnalysis.Stab.isTangentVector_image`: tangent vectors of an image.
* `FloerAnalysis.Stab.continuousWithinAt_comp_mfderiv`: frames read through a holomorphic map.
* `FloerAnalysis.isBoundaryAngle_comp_perm`, `FloerAnalysis.isCornerAngle_comp_perm`,
  `FloerAnalysis.Stab.hasMaslovIndex_comp_perm`: renumbering.
-/

open Set Filter Topology HeegaardFloer

open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] {m d : ℕ}

/-- The derivative of a map of one entry of a tuple. -/
theorem hasMFDerivAt_comp_apply {h : S → S'} {P : Fin m → S} (i : Fin m) {h' : ℂ →L[ℂ] ℂ}
    (hh : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) h (P i) h') :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℂ)) 𝓘(ℂ) (fun p => h (p i)) P
      (h'.comp (ContinuousLinearMap.proj i)) := by
  refine ⟨hh.1.comp (f := fun p : Fin m → S => p i) (continuous_apply i).continuousAt, ?_⟩
  have h2 : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (P i) h) h' (extChartAt 𝓘(ℂ) (P i) (P i)) :=
    hasFDerivWithinAt_univ.1 (ModelWithCorners.range_eq_univ 𝓘(ℂ) ▸ hh.2)
  exact (HasFDerivAt.comp (f := fun v : Fin m → ℂ => v i)
    (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℂ)) P P) h2
    (hasFDerivAt_apply i _)).hasFDerivWithinAt

/-- The derivative of a map into a power of a surface with given derivatives of the entries. -/
theorem hasMFDerivAt_pi {g : (Fin m → S) → Fin d → S'} {P : Fin m → S}
    {g' : Fin d → ((Fin m → ℂ) →L[ℂ] ℂ)}
    (hg : ∀ k, HasMFDerivAt (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℂ)) 𝓘(ℂ) (fun p => g p k) P
      (g' k)) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) g P (ContinuousLinearMap.pi g') :=
  ⟨continuousAt_pi.2 fun k => (hg k).1, hasFDerivWithinAt_pi.2 fun k => (hg k).2⟩

/-- The image of a tangent vector of a set under a map differentiable at the point is a tangent
vector of every set that contains the image of the first. -/
theorem isTangentVector_image {f : S → S'} {A : Set S} {A' : Set S'} (hA : MapsTo f A A')
    {p : S} {τ : ℂ} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) (hτ : IsTangentVector A p τ) :
    IsTangentVector A' (f p) (mfderiv 𝓘(ℂ) 𝓘(ℂ) f p τ) := by
  obtain ⟨γ, rfl, hγ, hc, hd⟩ := hτ
  refine ⟨f ∘ γ, rfl, fun t => hA (hγ t), hf.continuousAt.comp hc, ?_⟩
  have h2 : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (γ 0) f)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) :=
    hasFDerivWithinAt_univ.1 (ModelWithCorners.range_eq_univ 𝓘(ℂ) ▸ hf.hasMFDerivAt.2)
  have h3 := (h2.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hd rfl
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_mem ((chartAt ℂ (γ 0)).open_source.mem_nhds
    (mem_chart_source ℂ (γ 0)))] with t ht
  simp [writtenInExtChartAt, (chartAt ℂ (γ 0)).left_inv ht]

section Read

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]

/-- A frame along `g ∘ f`, continuous in a chart, gives after the derivative of `g` a frame along
`f`, continuous in a chart. -/
theorem continuousWithinAt_comp_mfderiv {g : M → N} {f : ℂ → M} {K : Set ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ K) (hf : ContinuousWithinAt f K z₀)
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 g (f z₀)) {A : ℂ → F →L[ℂ] G}
    (hA : ContinuousWithinAt (fun z => (A z).comp (show F →L[ℂ] F from mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F)
      (chartAt F (g (f z₀))).symm (chartAt F (g (f z₀)) (g (f z))))) K z₀) :
    ContinuousWithinAt (fun z => ((A z).comp (show E →L[ℂ] F from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g (f z))).comp (show E →L[ℂ] E from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (f z₀)).symm (chartAt E (f z₀) (f z)))) K z₀ := by
  set c := chartAt F (g (f z₀)) with hc
  set c' := chartAt E (f z₀) with hc'
  have hT : ContDiffAt ℂ 1 (fun v => c (g (c'.symm v))) (c' (f z₀)) := by
    have := (contMDiffAt_iff.1 hg).2
    simpa [extChartAt, Function.comp_def, hc, hc', contDiffWithinAt_univ] using this
  have hgf : ContinuousWithinAt (fun z => g (f z)) K z₀ :=
    hg.continuousAt.comp_continuousWithinAt hf
  have hev : ∀ᶠ z in 𝓝[K] z₀, f z ∈ c'.source ∧ g (f z) ∈ c.source ∧
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) g (f z) := by
    refine (hf.eventually_mem (c'.open_source.mem_nhds (mem_chart_source E _))).and
      ((hgf.eventually_mem (c.open_source.mem_nhds (mem_chart_source F _))).and ?_)
    exact (hf.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg)).mono
      fun z hz => hz.mdifferentiableAt (by simp)
  have heq : ∀ᶠ z in 𝓝[K] z₀,
      ((A z).comp (show E →L[ℂ] F from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g (f z))).comp
          (show E →L[ℂ] E from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) c'.symm (c' (f z))) =
        ((A z).comp (show F →L[ℂ] F from
          mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) c.symm (c (g (f z))))).comp
          (fderiv ℂ (fun v => c (g (c'.symm v))) (c' (f z))) := by
    filter_upwards [hev] with z ⟨h1, h2, h3⟩
    have hp : c'.symm (c' (f z)) = f z := c'.left_inv h1
    have hd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c'.symm (c' (f z)) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas E _) (c'.map_source h1)
    have hd' : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) c (g (f z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas F _) h2
    have hd'' : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) c.symm (c (g (f z))) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas F _) (c.map_source h2)
    have e1 := HasMFDerivAt.comp (c' (f z)) (g := g) (hp.symm ▸ h3).hasMFDerivAt hd.hasMFDerivAt
    have hcomp : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) (fun v => c (g (c'.symm v))) (c' (f z)) :=
      MDifferentiableAt.comp (g := c) (f := g ∘ c'.symm) (c' (f z))
        (by rw [Function.comp_apply, hp]; exact hd') e1.mdifferentiableAt
    have e2 := mfderiv_comp_of_eq (g := c.symm) (f := fun v => c (g (c'.symm v))) hd'' hcomp
      (by simp only [hp])
    have e3 : (g ∘ c'.symm) =ᶠ[𝓝 (c' (f z))] (c.symm ∘ fun v => c (g (c'.symm v))) := by
      have hmem : (g ∘ c'.symm) ⁻¹' c.source ∈ 𝓝 (c' (f z)) :=
        e1.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (by simpa [hp] using h2))
      filter_upwards [hmem] with v hv using (c.left_inv hv).symm
    have e4 := (e1.mfderiv.symm.trans e3.mfderiv_eq).trans e2
    rw [mfderiv_eq_fderiv, hp] at e4
    exact congrArg (fun L : E →L[ℂ] F => (A z).comp L) e4
  refine (hA.clm_comp ?_).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hz₀)
  exact ContinuousAt.comp_continuousWithinAt (f := fun z => c' (f z)) (x := z₀)
    (hT.continuousAt_fderiv one_ne_zero)
    ((c'.continuousAt (mem_chart_source E _)).comp_continuousWithinAt hf)

end Read

variable [RiemannSurface S] [Nonempty S]

/-- The derivative of the quotient map at a renumbered tuple, at a renumbered vector. -/
theorem mfderiv_mk_comp_perm (σ : Equiv.Perm (Fin d)) (P : Fin d → S) (v : Fin d → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) (P ∘ σ) (v ∘ σ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) P v := by
  have hg := hasMFDerivAt_pi (g := fun p : Fin d → S => p ∘ σ) (P := P) fun k =>
    hasMFDerivAt_comp_apply (h := id) (σ k) (hasMFDerivAt_id (I := 𝓘(ℂ)) (P (σ k)))
  have h := HasMFDerivAt.comp P (SymmetricProductSpace.mdifferentiable_mk (P ∘ σ)).hasMFDerivAt hg
  have hfun : (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) ∘
      (fun p : Fin d → S => p ∘ σ) = SymmetricProductSpace.mk :=
    funext fun p => (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, funext fun i => by simp⟩
  rw [hfun] at h
  rw [h.mfderiv]
  rfl

/-- Renumbering a family keeps the rotation of the tangent spaces of its torus. -/
theorem _root_.FloerAnalysis.isBoundaryAngle_comp_perm {c : Fin d → Set S} (σ : Equiv.Perm (Fin d))
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle SymmetricProductSpace.mk c u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle SymmetricProductSpace.mk (c ∘ σ) u Ψ t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc, fun t => P t ∘ σ, fun t => τ t ∘ σ,
    fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) * D t, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hne : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := fun h0 => by simp [h0] at hsq
  have hnorm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine ⟨Eq.trans ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, funext fun i => by simp⟩)
    h1, fun k => h2 (σ k), ?_, mul_ne_zero hne h4, by rw [mul_pow, hsq, one_mul, norm_mul, hnorm,
      one_mul, h5]⟩
  show _ * D t = _
  rw [h3, ← Matrix.det_permute']
  refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Function.comp_apply]
  rw [← mfderiv_mk_comp_perm σ (P t) (Pi.single (σ k) (τ t (σ k)))]
  refine congrArg (fun v => Ψ _ (mfderiv _ _ _ _ v) i) (funext fun j => ?_)
  simp [Pi.single_apply]

omit [RiemannSurface S] [Nonempty S] in
/-- Renumbering two families by one permutation keeps the corner angles. -/
theorem _root_.FloerAnalysis.isCornerAngle_comp_perm {a b : Fin d → Set S}
    (σ : Equiv.Perm (Fin d)) {z : SymmetricProductSpace S d} {Θ : ℝ}
    (h : IsCornerAngle SymmetricProductSpace.mk a b z Θ) :
    IsCornerAngle SymmetricProductSpace.mk (a ∘ σ) (b ∘ σ) z Θ := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := h
  refine ⟨p ∘ σ, ta ∘ σ, tb ∘ σ,
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, funext fun i => by simp⟩).trans hp,
    fun k => ?_, hΘ.trans (Equiv.sum_comp σ fun k => lineAngle (ta k) (tb k)).symm⟩
  simp only [Function.comp_apply]
  rw [σ.surjective.iUnion_comp b]
  exact hk (σ k)

/-- Renumbering the two families of sets by one permutation does not change the Maslov index. -/
theorem hasMaslovIndex_comp_perm {a b : Fin d → Set S} (σ : Equiv.Perm (Fin d))
    {x y : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasMaslovIndex SymmetricProductSpace.mk a b x y u μ) :
    HasMaslovIndex SymmetricProductSpace.mk (a ∘ σ) (b ∘ σ) x y u μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, isBoundaryAngle_comp_perm σ hα, isBoundaryAngle_comp_perm σ hβ,
    isCornerAngle_comp_perm σ hx, isCornerAngle_comp_perm σ hy, hμ⟩

end FloerAnalysis.Stab
