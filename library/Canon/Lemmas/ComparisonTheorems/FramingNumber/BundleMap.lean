/-
Maps of vector bundles that are isomorphisms on the fibres.
-/
import Canon.FurtherNotions.Complexification
import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.VectorBundle.Hom

/-!
# Maps of vector bundles and their functionals

A map of vector bundles of finite rank that is an isomorphism on every fibre is a homeomorphism of
the total spaces as soon as it is one of the bases.  It induces such maps of the bundles of linear
functionals.

## Main results

* `ComparisonTheorems.FramingNumber.BundleMap.isHomeomorph_total`: homeomorphisms of the bases are covered
  by homeomorphisms.
* `ComparisonTheorems.FramingNumber.BundleMap.functionals`: the map of the bundles of functionals.
* `ComparisonTheorems.FramingNumber.BundleMap.complexified`: the map of the complexifications.
-/

open Bundle ContinuousLinearMap Filter Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber.BundleMap

section Total

variable {𝕜 : Type} [Semiring 𝕜] {B : Type} {F : Type} {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] {B' : Type} {F' : Type} {E' : B' → Type}
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module 𝕜 (E' b)] [TopologicalSpace (TotalSpace F' E')]
  (Φ : BundleMap 𝕜 F E F' E')

/-- The map of the total spaces, as a continuous map. -/
def total : C(TotalSpace F E, TotalSpace F' E') := ⟨Φ.toFun, Φ.continuous_toFun⟩

end Total

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] (Φ : BundleMap 𝕜 F E F' E')

omit [NormedSpace 𝕜 F'] [VectorBundle 𝕜 F' E'] in
/-- The map of the bases is continuous. -/
theorem continuous_baseMap : Continuous Φ.baseMap :=
  (FiberBundle.continuous_proj F' E').comp
    (Φ.continuous_toFun.comp (Trivialization.continuous_zeroSection (F := F) (E := E) 𝕜))

/-- The map of the bases, as a continuous map. -/
abbrev base : C(B, B') := ⟨Φ.baseMap, continuous_baseMap Φ⟩

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- The isomorphism of a fibre, continuous in both directions. -/
def fiberL (b : B) : E b ≃L[𝕜] E' (Φ.baseMap b) :=
  let e := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F E b)
  let e' := (trivializationAt F' E' (Φ.baseMap b)).continuousLinearEquivAt 𝕜 (Φ.baseMap b)
    (mem_baseSet_trivializationAt F' E' (Φ.baseMap b))
  (e.trans (e.symm.toLinearEquiv.trans
    ((Φ.fiberEquiv b).trans e'.toLinearEquiv)).toContinuousLinearEquiv).trans e'.symm

/-- The isomorphism of a fibre, as a map. -/
theorem fiberL_apply (b : B) (v : E b) : fiberL Φ b v = Φ.fiberEquiv b v := by
  let e := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F E b)
  let e' := (trivializationAt F' E' (Φ.baseMap b)).continuousLinearEquivAt 𝕜 (Φ.baseMap b)
    (mem_baseSet_trivializationAt F' E' (Φ.baseMap b))
  change e'.symm (e' (Φ.fiberEquiv b (e.symm (e v)))) = _
  rw [e.symm_apply_apply, e'.symm_apply_apply]

/-- The isomorphism of a fibre in coordinates, near a point. -/
def coordinates (b₀ b : B) (h : b ∈ (trivializationAt F E b₀).baseSet)
    (h' : Φ.baseMap b ∈ (trivializationAt F' E' (Φ.baseMap b₀)).baseSet) : F ≃L[𝕜] F' :=
  (((trivializationAt F E b₀).continuousLinearEquivAt 𝕜 b h).symm.trans (fiberL Φ b)).trans
    ((trivializationAt F' E' (Φ.baseMap b₀)).continuousLinearEquivAt 𝕜 (Φ.baseMap b) h')

/-- The isomorphisms of the fibres in coordinates are continuous, as a family of linear maps. -/
theorem continuousAt_inCoordinates (b₀ : B) :
    ContinuousAt (fun b => inCoordinates F E F' E' b₀ b (Φ.baseMap b₀) (Φ.baseMap b)
      (fiberL Φ b : E b →L[𝕜] E' (Φ.baseMap b))) b₀ := by
  rw [continuousAt_clm_apply]
  intro v
  let e := trivializationAt F E b₀
  let e' := trivializationAt F' E' (Φ.baseMap b₀)
  have hb : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hb' : Φ.baseMap b₀ ∈ e'.baseSet := mem_baseSet_trivializationAt F' E' (Φ.baseMap b₀)
  have h1 : ContinuousAt (fun b => (⟨b, e.symm b v⟩ : TotalSpace F E)) b₀ :=
    ContinuousAt.comp (f := fun b => (b, v)) (x := b₀)
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb, Set.mem_univ v⟩))
      (by fun_prop)
  have h2 : ContinuousAt (fun b => (e' (total Φ ⟨b, e.symm b v⟩)).2) b₀ :=
    (ContinuousAt.comp (f := fun b => total Φ ⟨b, e.symm b v⟩) (x := b₀)
      (e'.continuousAt (e'.mem_source.2 hb')) ((total Φ).continuous.continuousAt.comp h1)).snd
  refine h2.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hb,
    (continuous_baseMap Φ).continuousAt (e'.open_baseSet.mem_nhds hb')] with b hb₀ hb₁
  change _ = e'.linearMapAt 𝕜 (Φ.baseMap b) (fiberL Φ b (e.symmL 𝕜 b v))
  rw [e'.coe_linearMapAt_of_mem hb₁, e.symmL_apply hb₀, fiberL_apply]
  rfl

/-- The inverses of the isomorphisms of the fibres in coordinates are continuous, as a family of
linear maps. -/
theorem continuousAt_inverse_inCoordinates (b₀ : B) :
    ContinuousAt (fun b => ContinuousLinearMap.inverse (inCoordinates F E F' E' b₀ b (Φ.baseMap b₀)
      (Φ.baseMap b) (fiberL Φ b : E b →L[𝕜] E' (Φ.baseMap b)))) b₀ := by
  have : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ (continuousAt_inCoordinates Φ b₀)
  rw [inCoordinates_eq (mem_baseSet_trivializationAt F E b₀)
    (mem_baseSet_trivializationAt F' E' (Φ.baseMap b₀))]
  exact (contDiffAt_map_inverse (n := 0) (coordinates Φ b₀ b₀
    (mem_baseSet_trivializationAt F E b₀)
    (mem_baseSet_trivializationAt F' E' (Φ.baseMap b₀)))).continuousAt

/-- The inverse of the isomorphism of a fibre in coordinates. -/
theorem inverse_inCoordinates (b₀ b : B) (h : b ∈ (trivializationAt F E b₀).baseSet)
    (h' : Φ.baseMap b ∈ (trivializationAt F' E' (Φ.baseMap b₀)).baseSet) :
    ContinuousLinearMap.inverse (inCoordinates F E F' E' b₀ b (Φ.baseMap b₀) (Φ.baseMap b)
        (fiberL Φ b : E b →L[𝕜] E' (Φ.baseMap b))) = (coordinates Φ b₀ b h h').symm := by
  rw [← ContinuousLinearMap.inverse_equiv]
  exact congrArg _ (inCoordinates_eq h h')

/-- The inverse of the isomorphism of a fibre in coordinates takes the coordinates of the image of a
vector back to those of the vector. -/
theorem inverse_inCoordinates_total (b₀ : B) (x : TotalSpace F E)
    (h : x.proj ∈ (trivializationAt F E b₀).baseSet)
    (h' : Φ.baseMap x.proj ∈ (trivializationAt F' E' (Φ.baseMap b₀)).baseSet) :
    ContinuousLinearMap.inverse (inCoordinates F E F' E' b₀ x.proj (Φ.baseMap b₀) (Φ.baseMap x.proj)
        (fiberL Φ x.proj : E x.proj →L[𝕜] E' (Φ.baseMap x.proj)))
        (trivializationAt F' E' (Φ.baseMap b₀) (total Φ x)).2 =
      (trivializationAt F E b₀ x).2 := by
  rw [inverse_inCoordinates Φ b₀ x.proj h h']
  refine (coordinates Φ b₀ x.proj h h').symm_apply_eq.2 ?_
  change (trivializationAt F' E' (Φ.baseMap b₀) (total Φ x)).2 =
    (trivializationAt F' E' (Φ.baseMap b₀) ⟨Φ.baseMap x.proj, fiberL Φ x.proj
      ((trivializationAt F E b₀).symm x.proj (trivializationAt F E b₀ x).2)⟩).2
  rw [(trivializationAt F E b₀).symm_proj_apply x h, fiberL_apply]
  rfl

/-- **A homeomorphism of the bases is covered by a homeomorphism of the total spaces.** -/
theorem isHomeomorph_total (h : IsHomeomorph Φ.baseMap) : IsHomeomorph (total Φ) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨⟨isInducing_iff_nhds.2 fun x₀ => le_antisymm
    (total Φ).continuous.continuousAt.le_comap ?_, ?_⟩, ?_⟩
  · let e := trivializationAt F E x₀.proj
    let e' := trivializationAt F' E' (Φ.baseMap x₀.proj)
    have hb : x₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E x₀.proj
    have hb' : Φ.baseMap x₀.proj ∈ e'.baseSet := mem_baseSet_trivializationAt F' E' _
    obtain ⟨h₁, h₂⟩ := (e'.tendsto_nhds_iff (z := total Φ x₀) (e'.mem_source.2 hb')).1
      (tendsto_comap (f := total Φ))
    have h₃ := h.isInducing.tendsto_nhds_iff.2 h₁
    refine (e.tendsto_nhds_iff (f := id) (e.mem_source.2 hb)).2 ⟨h₃, ?_⟩
    have h₄ := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((continuousAt_inverse_inCoordinates Φ x₀.proj).tendsto.comp h₃).prodMk_nhds h₂)
    rw [inverse_inCoordinates_total Φ x₀.proj x₀ hb hb'] at h₄
    refine h₄.congr' ?_
    filter_upwards [h₃ (e.open_baseSet.mem_nhds hb),
      h₁ (e'.open_baseSet.mem_nhds hb')] with x hx hx'
    exact inverse_inCoordinates_total Φ x₀.proj x hx hx'
  · rintro ⟨b, x⟩ ⟨b', x'⟩ e
    obtain rfl : b = b' := h.injective (congrArg TotalSpace.proj e)
    exact congrArg (TotalSpace.mk b) ((Φ.fiberEquiv b).injective (TotalSpace.mk_inj.1 e))
  · rintro ⟨b', x'⟩
    obtain ⟨b, rfl⟩ := h.surjective b'
    obtain ⟨x, rfl⟩ := (Φ.fiberEquiv b).surjective x'
    exact ⟨⟨b, x⟩, rfl⟩

section Functionals

variable {𝕂 : Type} [NontriviallyNormedField 𝕂] (σ : 𝕜 →+* 𝕂)

/-- The isomorphism `ℓ ↦ ℓ ∘ φ⁻¹` of the spaces of functionals given by the isomorphism `φ` of a
fibre. -/
def functionalsFiber (b : B) : (E b →SL[σ] 𝕂) ≃L[𝕂] (E' (Φ.baseMap b) →SL[σ] 𝕂) :=
  (fiberL Φ b).arrowCongrSL (ContinuousLinearEquiv.refl 𝕂 𝕂)

/-- The functional `ℓ ∘ φ⁻¹` in coordinates. -/
theorem inCoordinates_functionalsFiber (b₀ b : B) (h : b ∈ (trivializationAt F E b₀).baseSet)
    (h' : Φ.baseMap b ∈ (trivializationAt F' E' (Φ.baseMap b₀)).baseSet) (ℓ : E b →SL[σ] 𝕂) :
    inCoordinates F' E' 𝕂 (Trivial B' 𝕂) (Φ.baseMap b₀) (Φ.baseMap b) (Φ.baseMap b₀) (Φ.baseMap b)
        (functionalsFiber Φ σ b ℓ) =
      (inCoordinates F E 𝕂 (Trivial B 𝕂) b₀ b b₀ b ℓ).comp
        (ContinuousLinearMap.inverse (inCoordinates F E F' E' b₀ b (Φ.baseMap b₀) (Φ.baseMap b)
          (fiberL Φ b : E b →L[𝕜] E' (Φ.baseMap b)))) := by
  rw [inverse_inCoordinates Φ b₀ b h h', inCoordinates_eq h' (Set.mem_univ _),
    inCoordinates_eq h (Set.mem_univ _)]
  ext v
  simp [functionalsFiber, coordinates, (trivializationAt F E b₀).symm_apply_apply_mk h]

variable [RingHomIsometric σ]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- The composition of families of linear maps is continuous. -/
theorem continuousAt_comp {X : Type} [TopologicalSpace X] {x₀ : X} {A : X → F →SL[σ] 𝕂}
    {M : X → F' →L[𝕜] F} (hA : ContinuousAt A x₀) (hM : ContinuousAt M x₀) :
    ContinuousAt (fun x => (A x).comp (M x)) x₀ :=
  ((ContinuousLinearMap.flip
    (compSL F' F 𝕂 (RingHom.id 𝕜) σ)).continuous.continuousAt.comp hM).clm_apply hA

/-- The map `ℓ ↦ ℓ ∘ φ⁻¹` of the bundles of functionals given by the isomorphisms `φ` of the
fibres. -/
def functionals : BundleMap 𝕂 (F →SL[σ] 𝕂) (fun b => E b →SL[σ] 𝕂) (F' →SL[σ] 𝕂)
    (fun b => E' b →SL[σ] 𝕂) where
  baseMap := Φ.baseMap
  fiberEquiv b := (functionalsFiber Φ σ b).toLinearEquiv
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have h₀ := (continuousAt_hom_bundle σ (E₁ := E) (E₂ := Trivial B 𝕂)
      (fun x : TotalSpace (F →SL[σ] 𝕂) (fun b => E b →SL[σ] 𝕂) => x) (x₀ := x₀)).1 continuousAt_id
    refine (continuousAt_hom_bundle σ (E₁ := E') (E₂ := Trivial B' 𝕂) _).2 ⟨?_, ?_⟩
    · exact (continuous_baseMap Φ).continuousAt.comp h₀.1
    · refine (continuousAt_comp σ h₀.2
        (Filter.Tendsto.comp (continuousAt_inverse_inCoordinates Φ x₀.proj) h₀.1)).congr ?_
      filter_upwards [h₀.1 ((trivializationAt F E x₀.proj).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F E x₀.proj)),
        ((continuous_baseMap Φ).continuousAt.comp h₀.1)
          ((trivializationAt F' E' (Φ.baseMap x₀.proj)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt F' E' (Φ.baseMap x₀.proj)))] with x h h'
      exact (inCoordinates_functionalsFiber Φ σ x₀.proj x.proj h h' x.snd).symm

end Functionals

section Complexified

attribute [local instance] ringHomIsometric_algebraMap

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E']

/-- The map of the complexifications. -/
def complexified (Φ : BundleMap ℝ F E F' E') : BundleMap ℂ (Complexified F)
    (fun b => Complexified (E b)) (Complexified F') (fun b => Complexified (E' b)) :=
  functionals (functionals Φ (RingHom.id ℝ)) (algebraMap ℝ ℂ)

end Complexified

end ComparisonTheorems.FramingNumber.BundleMap
