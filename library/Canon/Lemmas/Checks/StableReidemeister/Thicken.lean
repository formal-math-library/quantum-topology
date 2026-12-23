/-
Fibre charts, cores and marked shadows in thickened surfaces, under an embedding of the surface.
-/
import Canon.Lemmas.Checks.StableReidemeister.Embedding
import Canon.Lemmas.Diagram.MarkedShadow.Existence
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Links over a surface embedded in a larger surface

An orientation preserving embedding `f` of a surface into another one gives the embedding
`f × id` of the thickened surfaces.  It carries fibre charts to fibre charts, smooth families of
core systems to such families, and a marked shadow of a core system to a marked shadow of its
image.
-/

open Set Filter Topology Function Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

open Skein.Fibred

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [TopologicalSpace F₂]
  [ChartedSpace H₁ F₁] [ChartedSpace H₂ F₂]
  [IsManifold I₁ ∞ F₁] [IsManifold I₂ ∞ F₂]
  {o₁ : Manifold.Orientation I₁ F₁} {o₂ : Manifold.Orientation I₂ F₂} {f : F₁ → F₂} {n : ℕ}

/-- The orientation of the thickened surface `F × [0, 1]`: the orientation of the surface first,
then that of the interval. -/
abbrev thick (o₁ : Manifold.Orientation I₁ F₁) :
    Manifold.Orientation (I₁.prod (𝓡∂ 1)) (F₁ × unitInterval) :=
  o₁.prod (Manifold.Orientation.icc 0 1)

omit [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ F₁] in
/-- The interior points of the thickened surface. -/
theorem isInteriorPoint_thick_iff {x : F₁ × unitInterval} :
    (I₁.prod (𝓡∂ 1)).IsInteriorPoint x ↔
      I₁.IsInteriorPoint x.1 ∧ (x.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h : (I₁.prod (𝓡∂ 1)).IsInteriorPoint x ↔
      x ∈ (I₁.interior F₁) ×ˢ ((𝓡∂ 1).interior unitInterval) := by
    rw [← ModelWithCorners.interior_prod]
    rfl
  rw [h, mem_prod]
  exact and_congr Iff.rfl isInteriorPoint_unitInterval_iff

omit [FiniteDimensional ℝ E₁] in
/-- The thickened surface is an `I`-bundle over the surface. -/
theorem isIBundle (I₁ : ModelWithCorners ℝ E₁ H₁) (F₁ : Type*) [TopologicalSpace F₁]
    [ChartedSpace H₁ F₁] : Manifold.IsIBundleWithZeroSection (I₁.prod (𝓡∂ 1)) I₁
      (Prod.fst : F₁ × unitInterval → F₁) fun y => (y, unitInterval.half) := fun b =>
  ⟨Bundle.Trivialization.prodFst F₁ unitInterval, mem_univ b, contMDiffOn_id, contMDiffOn_id,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- The dimension of the thickened surface. -/
theorem finrank_thick (hE : Module.finrank ℝ E₁ = 2) :
    Module.finrank ℝ (E₁ × EuclideanSpace ℝ (Fin 1)) = 3 := by
  rw [Module.finrank_prod, hE, finrank_euclideanSpace_fin]

/-- The thickened surface is fibred over the surface. -/
theorem isFibred_thick (hE : Module.finrank ℝ E₁ = 2) (o₁ : Manifold.Orientation I₁ F₁) :
    IsFibred (thick o₁) (Prod.fst : F₁ × unitInterval → F₁) :=
  isFibred_of_isIBundleWithZeroSection (finrank_thick hE) hE (isIBundle I₁ F₁) (thick o₁)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- The embedding of the thickened surfaces is smooth. -/
theorem IsOrientedEmbedding.contMDiff_thick (hf : IsOrientedEmbedding o₁ o₂ f) :
    ContMDiff (I₁.prod (𝓡∂ 1)) (I₂.prod (𝓡∂ 1)) ∞
      (Prod.map f id : F₁ × unitInterval → F₂ × unitInterval) :=
  hf.contMDiff.prodMap contMDiff_id

/-- The embedding of the thickened surfaces is an orientation preserving embedding. -/
theorem IsOrientedEmbedding.thicken (hf : IsOrientedEmbedding o₁ o₂ f) :
    IsOrientedEmbedding (thick o₁) (thick o₂)
      (Prod.map f id : F₁ × unitInterval → F₂ × unitInterval) :=
  ⟨hf.contMDiff_thick, hf.injective.prodMap injective_id, fun x =>
    (hf.preserves x.1).prodMap (Manifold.Orientation.preservesAt_id _ x.2)
      (hf.mdifferentiableAt _) mdifferentiableAt_id⟩

/-- **Fibre charts under an embedding.**  A fibre chart of the first thickened surface followed
by the embedding is a fibre chart of the second one, over a chart which reads the embedded
surface as before. -/
theorem IsOrientedEmbedding.exists_isFibreChart (hf : IsOrientedEmbedding o₁ o₂ f)
    {e : OpenPartialHomeomorph F₁ (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → F₁ × unitInterval}
    (hψ : IsFibreChart (thick o₁) Prod.fst e ψ) :
    ∃ e' : OpenPartialHomeomorph F₂ (EuclideanSpace ℝ (Fin 2)),
      IsFibreChart (thick o₂) Prod.fst e' (Prod.map f id ∘ ψ) ∧
        (∀ y ∈ e.source, f y ∈ e'.source ∧ e' (f y) = e y) := by
  have := FiniteDimensional.complete ℝ E₁
  have := FiniteDimensional.complete ℝ E₂
  have hsrc : ∀ v, e.symm v ∈ e.source := fun v =>
    e.map_target (by rw [hψ.target_eq]; exact mem_univ v)
  have hint : ∀ v, I₁.IsInteriorPoint (e.symm v) := fun v =>
    hψ.isInteriorPoint_of_mem_source (isIBundle I₁ F₁).isSectioned (hsrc v)
  have hcont : Continuous e.symm := by
    rw [← continuousOn_univ, ← hψ.target_eq]
    exact e.continuousOn_symm
  have hopen : IsOpenEmbedding (f ∘ e.symm) := by
    refine .of_continuous_injective_isOpenMap (hf.contMDiff.continuous.comp hcont)
      (fun v w h => ?_) (isOpenMap_iff_nhds_le.2 fun v => ?_)
    · exact e.symm.injOn (by simp [hψ.target_eq]) (by simp [hψ.target_eq]) (hf.injective h)
    · rw [← map_map, e.symm.map_nhds_eq (by simp [hψ.target_eq]), comp_apply,
        (hf.isLocalDiffeomorphAt (hint v)).map_nhds_eq']
  let e' := (hopen.toOpenPartialHomeomorph (f ∘ e.symm)).symm
  have he' : ∀ y ∈ e.source, f y ∈ e'.source ∧ e' (f y) = e y := fun y hy => by
    have h1 : f y = (f ∘ e.symm) (e y) := congrArg f (e.left_inv hy).symm
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact ⟨e y, mem_univ _, rfl⟩
    · rw [h1]
      exact (hopen.toOpenPartialHomeomorph (f ∘ e.symm)).left_inv (mem_univ (e y))
  refine ⟨e', ⟨rfl, hf.contMDiff_thick.comp hψ.contMDiff, fun q => ?_, ?_, fun q => ?_, fun q => ?_,
    fun x hx hxe => ?_⟩, he'⟩
  · exact (hf.thicken.preserves (ψ q)).comp (hψ.preserves q) (hf.thicken.mdifferentiableAt _)
      ((hψ.contMDiff q).mdifferentiableAt (by simp))
  · exact hf.thicken.injective.comp hψ.injective
  · exact hf.thicken.isInteriorPoint (hψ.isInteriorPoint q)
  · exact congrArg f (hψ.proj q)
  · obtain ⟨v, -, hv⟩ := hxe
    obtain ⟨q, hq⟩ := hψ.mem_range (e.symm v, x.2)
      (isInteriorPoint_thick_iff.2 ⟨hint v, (isInteriorPoint_thick_iff.1 hx).2⟩) (hsrc v)
    exact ⟨q, (congrArg (Prod.map f id) hq).trans (Prod.ext hv rfl)⟩

/-- A core system of the first thickened surface is carried to a core system of the second. -/
theorem IsOrientedEmbedding.isCoreSystem (hf : IsOrientedEmbedding o₁ o₂ f)
    {c : Fin n → ℝ → F₁ × unitInterval} (hc : IsCoreSystem (I₁.prod (𝓡∂ 1)) c) :
    IsCoreSystem (I₂.prod (𝓡∂ 1)) fun i s => (Prod.map f id (c i s) : F₂ × unitInterval) := by
  refine ⟨fun i => hf.contMDiff_thick.comp (hc.1 i), fun i s => congrArg _ (hc.2.1 i s),
    fun i s => ?_, fun i j s s' h => hc.2.2.2.1 i j s s' (hf.thicken.injective h),
    fun i s => hf.thicken.isInteriorPoint (hc.2.2.2.2 i s)⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) (I₂.prod (𝓡∂ 1))
      (fun s => (Prod.map f id (c i s) : F₂ × unitInterval)) s =
      (mfderiv (I₁.prod (𝓡∂ 1)) (I₂.prod (𝓡∂ 1)) (Prod.map f id) (c i s)).comp
        (mfderiv 𝓘(ℝ, ℝ) (I₁.prod (𝓡∂ 1)) (c i) s) :=
    mfderiv_comp s (hf.thicken.mdifferentiableAt _) ((hc.1 i s).mdifferentiableAt (by simp))
  rw [h1]
  exact (hf.thicken.bijective_mfderiv (c i s)).1.comp (hc.2.2.1 i s)

/-- **Core systems in the image of an embedding.**  A core system whose points are images of
interior points under an embedding is the image of a core system. -/
theorem IsOrientedEmbedding.exists_isCoreSystem (hf : IsOrientedEmbedding o₁ o₂ f)
    {c : Fin n → ℝ → F₂} (hc : IsCoreSystem I₂ c)
    (h : ∀ i s, ∃ x, I₁.IsInteriorPoint x ∧ f x = c i s) :
    ∃ c₁ : Fin n → ℝ → F₁, IsCoreSystem I₁ c₁ ∧ ∀ i s, f (c₁ i s) = c i s := by
  have := FiniteDimensional.complete ℝ E₁
  have := FiniteDimensional.complete ℝ E₂
  choose c₁ hint heq using h
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I₁ ∞ (c₁ i) := fun i s => by
    have hloc := hf.isLocalDiffeomorphAt (hint i s)
    have hmem : c i s ∈ hloc.localInverse.source := heq i s ▸ hloc.localInverse_mem_source
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I₁ ∞ (fun s => hloc.localInverse (c i s)) s :=
      (hloc.localInverse_contMDiffOn.contMDiffAt
        (hloc.localInverse.open_source.mem_nhds hmem)).comp s (hc.1 i s)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hc.1 i).continuous.continuousAt.eventually
      (hloc.localInverse.open_source.mem_nhds hmem)] with t ht
    exact hf.injective ((heq i t).trans (hloc.localInverse_right_inv ht).symm)
  refine ⟨c₁, ⟨hsm, fun i s => hf.injective ?_, fun i s => ?_, fun i j s s' h =>
    hc.2.2.2.1 i j s s' (by rw [← heq, ← heq, h]), hint⟩, heq⟩
  · rw [heq, heq, hc.2.1]
  · have h1 : c i = f ∘ c₁ i := funext fun s => (heq i s).symm
    have h2 := hc.2.2.1 i s
    have h3 : mfderiv 𝓘(ℝ, ℝ) I₂ (f ∘ c₁ i) s =
        (mfderiv I₁ I₂ f (c₁ i s)).comp (mfderiv 𝓘(ℝ, ℝ) I₁ (c₁ i) s) :=
      mfderiv_comp s (hf.mdifferentiableAt _) ((hsm i s).mdifferentiableAt (by simp))
    rw [h1, h3] at h2
    exact Injective.of_comp h2

/-- A smooth family of core systems of the first thickened surface is carried to such a family
of the second. -/
theorem IsOrientedEmbedding.isCoreFamily (hf : IsOrientedEmbedding o₁ o₂ f)
    {C : ℝ → Fin n → ℝ → F₁ × unitInterval} (hC : IsCoreFamily (I₁.prod (𝓡∂ 1)) C) :
    IsCoreFamily (I₂.prod (𝓡∂ 1))
      fun u i s => (Prod.map f id (C u i s) : F₂ × unitInterval) :=
  ⟨fun i => hf.contMDiff_thick.comp (hC.1 i), fun u hu => hf.isCoreSystem (hC.2 u hu)⟩

/-- **Marked shadows under an embedding.**  The image of a marked shadow of a core system of the
first thickened surface is a marked shadow of its image in the second one: which branch passes
over is seen in a fibre chart, and the embedding carries fibre charts to fibre charts. -/
theorem IsOrientedEmbedding.isMarkedShadow [T2Space F₂] (hE₁ : Module.finrank ℝ E₁ = 2)
    (hE₂ : Module.finrank ℝ E₂ = 2) (hf : IsOrientedEmbedding o₁ o₂ f)
    {c : Fin n → ℝ → F₁ × unitInterval}
    (hc : IsCoreSystem (I₁.prod (𝓡∂ 1)) fun i s => c i (2 * Real.pi * s))
    {D : MarkedDiagram I₁ F₁ n} (hD : D.IsMarkedShadow (thick o₁) Prod.fst c) :
    (imageDiagram hE₂ hf D).IsMarkedShadow (thick o₂) Prod.fst
      fun i s => (Prod.map f id (c i s) : F₂ × unitInterval) := by
  have hc' := hf.isCoreSystem hc
  refine MarkedDiagram.isMarkedShadow_of_isAhead_iff (isIBundle I₂ F₂).isSectioned
    (fun i s => congrArg f (hD.1 i s)) fun e₂ ψ₂ hψ₂ i j s t hst hne hsrc => ?_
  have hst₁ : D i s = D j t := hf.injective hst
  obtain ⟨e, ψ, hψ, hes⟩ := isFibred_thick hE₁ o₁ (c i s) (hc.isInteriorPoint_of_two_pi i s)
  rw [hD.1] at hes
  obtain ⟨e', hψ', he'⟩ := hf.exists_isFibreChart hψ
  have hr : ∀ k u, D k u ∈ e.source → c k u ∈ range ψ := fun k u hk =>
    hψ.mem_range _ (hc.isInteriorPoint_of_two_pi k u) (by rw [hD.1]; exact hk)
  have hheight : ∀ k u, D k u ∈ e.source →
      chartHeight (Prod.map f id ∘ ψ) (Prod.map f id (c k u)) = chartHeight ψ (c k u) := by
    intro k u hk
    obtain ⟨q, hq⟩ := hr k u hk
    rw [← hq, chartHeight, chartHeight, leftInverse_invFun hψ.injective q]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2)
      (leftInverse_invFun (hf.thicken.injective.comp hψ.injective) q)
  have hderiv : ∀ k u, D k u ∈ e.source →
      deriv (fun u => e' (f (D k u))) u = deriv (fun u => e (D k u)) u := by
    intro k u hk
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(D.contMDiff k).continuous.continuousAt.eventually
      (e.open_source.mem_nhds hk)] with v hv
    exact (he' _ hv).2
  have h1 := hD.isAhead_iff_isAhead_iff hc hψ hst₁ hne hes
  have hesj : D j t ∈ e.source := hst₁ ▸ hes
  rw [← hheight i s hes, ← hheight j t hesj, ← hderiv i s hes, ← hderiv j t hesj] at h1
  refine h1.trans ?_
  have hsm : ∀ k u, ContMDiffAt 𝓘(ℝ, ℝ) (I₂.prod (𝓡∂ 1)) ∞
      (fun s => (Prod.map f id (c k s) : F₂ × unitInterval)) u := fun k u =>
    (hf.contMDiff_thick.comp (hc.contMDiff_of_two_pi k)).contMDiffAt
  have hint : ∀ k u, (I₂.prod (𝓡∂ 1)).IsInteriorPoint (Prod.map f id (c k u)) := fun k u =>
    hf.thicken.isInteriorPoint (hc.isInteriorPoint_of_two_pi k u)
  have hpp : (Prod.map f id (c i s) : F₂ × unitInterval).1 = (Prod.map f id (c j t)).1 :=
    congrArg f (by rw [hD.1, hD.1, hst₁])
  have hcne : (Prod.map f id (c i s) : F₂ × unitInterval) ≠ Prod.map f id (c j t) := fun h =>
    hne (hc.sameParam_of_eq (hf.thicken.injective h))
  have hcurve : ∀ (a : OpenPartialHomeomorph F₂ (EuclideanSpace ℝ (Fin 2))) (k : Fin n),
      (fun u => a (Prod.map f id (c k u) : F₂ × unitInterval).1) = fun u => a (f (D k u)) :=
    fun a k => funext fun u => congrArg (fun x => a (f x)) (hD.1 k u)
  have hs' : (Prod.map f id (c i s) : F₂ × unitInterval).1 ∈ e'.source := by
    rw [Prod.map_fst, hD.1]
    exact (he' _ hes).1
  have hs₂ : (Prod.map f id (c i s) : F₂ × unitInterval).1 ∈ e₂.source := by
    rw [Prod.map_fst, hD.1]
    exact hsrc
  have h2 := hψ'.planeDet_mul_chartHeight_sub_pos_of_chart hψ₂ (hsm i s) (hsm j t) (hint i s)
    (hint j t) hpp hcne hs' hs₂
  have h3 := hψ₂.planeDet_mul_chartHeight_sub_pos_of_chart hψ' (hsm i s) (hsm j t) (hint i s)
    (hint j t) hpp hcne hs₂ hs'
  simp only [hcurve] at h2 h3
  exact ⟨h2, h3⟩

end Checks.StableReidemeister
