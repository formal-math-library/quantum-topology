import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space

/-!
# Moving embedded submanifolds along a linear inclusion

A continuous linear equivalence `L : E' ≃L E × C` exhibits `E` as a closed split subspace of `E'`
through `x ↦ L⁻¹ (x, 0)`. This file shows that this inclusion sends closed smooth submanifolds of
`E` to those of `E'`, sends smooth families to smooth families, and so induces a continuous map
between the spaces of closed submanifolds.

## Main results

* `Manifold.LinearPush.isImmersion_slice`: an immersion followed by a slice inclusion is an
  immersion.
* `Manifold.LinearPush.push L`: the continuous map on spaces of closed submanifolds.
-/

noncomputable section

namespace Manifold.LinearPush

open Set Topology
open scoped ContDiff Manifold

universe u

section Carry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {H : Type*} [TopologicalSpace H]

/-- The atlas of `X` moved to `Y` along a homeomorphism. -/
@[instance_reducible]
def carriedChartedSpace (e : Y ≃ₜ X) [ChartedSpace H X] : ChartedSpace H Y :=
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace e.toOpenPartialHomeomorph_source
  ChartedSpace.comp H X Y

/-- Two charts preceded by the same homeomorphism keep their change of coordinates. -/
theorem carried_transition (e : Y ≃ₜ X) (a b : OpenPartialHomeomorph X H) :
    (e.toOpenPartialHomeomorph ≫ₕ a).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ b) =
      a.symm ≫ₕ b := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

/-- Every chart of the moved atlas is a chart of `X` preceded by the homeomorphism. -/
theorem exists_eq_of_mem_carried (e : Y ≃ₜ X) [ChartedSpace H X] {g : OpenPartialHomeomorph Y H}
    (hg : g ∈ (let _ := carriedChartedSpace (H := H) e; atlas H Y)) :
    ∃ a ∈ atlas H X, g = e.toOpenPartialHomeomorph ≫ₕ a := by
  obtain ⟨f, hf, a, ha, rfl⟩ := hg
  obtain rfl : f = e.toOpenPartialHomeomorph := hf
  exact ⟨a, ha, rfl⟩

/-- The moved atlas has the structure groupoids of the atlas of `X`. -/
theorem hasGroupoid_carried (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    [HasGroupoid X G] : (let _ := carriedChartedSpace (H := H) e; HasGroupoid Y G) := by
  let _ := carriedChartedSpace (H := H) e
  refine ⟨fun hg hg' => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_eq_of_mem_carried e hg
  obtain ⟨b, hb, rfl⟩ := exists_eq_of_mem_carried e hg'
  rw [carried_transition]
  exact HasGroupoid.compatible ha hb

/-- A chart of the maximal atlas of `X`, preceded by the homeomorphism, is in the maximal atlas
of the moved one. -/
theorem trans_mem_maximalAtlas_carried (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    {a : OpenPartialHomeomorph X H} (ha : a ∈ G.maximalAtlas X) :
    (let _ := carriedChartedSpace (H := H) e;
      e.toOpenPartialHomeomorph ≫ₕ a ∈ G.maximalAtlas Y) := by
  intro _ g hg
  obtain ⟨b, hb, rfl⟩ := exists_eq_of_mem_carried e hg
  rw [carried_transition, carried_transition]
  exact ha b hb

end Carry

section Precompose

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {Y : Type*} [TopologicalSpace Y]
  {EN HN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- An immersion read through the moved atlas is an immersion. -/
theorem isImmersion_carried (e : Y ≃ₜ X) {f : X → N} (hf : IsImmersion I J ∞ f) :
    (let _ := carriedChartedSpace (H := HX) e; IsImmersion I J ∞ (f ∘ e)) := by
  intro _
  obtain ⟨F, _, _, hF⟩ := hf
  refine ⟨F, inferInstance, inferInstance, fun y => ?_⟩
  have h := hF (e y)
  refine IsImmersionAtOfComplement.mk_of_continuousAt (h.continuousAt.comp e.continuous.continuousAt)
    h.equiv (e.toOpenPartialHomeomorph ≫ₕ h.domChart) h.codChart ?_ ?_ ?_
    h.codChart_mem_maximalAtlas ?_
  · simpa [mfld_simps] using h.mem_domChart_source
  · exact h.mem_codChart_source
  · exact trans_mem_maximalAtlas_carried e _ h.domChart_mem_maximalAtlas
  · intro v hv
    have hv' : v ∈ (h.domChart.extend I).target := by
      simp only [mfld_simps] at hv ⊢
      exact hv
    have hw := h.writtenInCharts hv'
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simpa using hw

/-- A submersion read through the moved atlas is a submersion. -/
theorem isSubmersion_carried (e : Y ≃ₜ X) {f : X → N} (hf : IsSubmersion I J ∞ f) :
    (let _ := carriedChartedSpace (H := HX) e; IsSubmersion I J ∞ (f ∘ e)) := by
  intro _
  obtain ⟨F, _, _, hF⟩ := hf
  refine ⟨F, inferInstance, inferInstance, fun y => ?_⟩
  have h := hF (e y)
  refine IsSubmersionAtOfComplement.mk_of_continuousAt
    (h.contMDiffAt.continuousAt.comp e.continuous.continuousAt)
    h.equiv (e.toOpenPartialHomeomorph ≫ₕ h.domChart) h.codChart ?_ ?_ ?_
    h.codChart_mem_maximalAtlas ?_
  · simpa [mfld_simps] using h.mem_domChart_source
  · exact h.mem_codChart_source
  · exact trans_mem_maximalAtlas_carried e _ h.domChart_mem_maximalAtlas
  · intro v hv
    have hv' : v ∈ (h.domChart.extend I).target := by
      simp only [mfld_simps] at hv ⊢
      exact hv
    have hw := h.writtenInCharts hv'
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simpa using hw

end Precompose

section Slice

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN EN' C : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [NormedAddCommGroup EN']
  [NormedSpace ℝ EN'] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {HN HN' : Type u} [TopologicalSpace HN] [TopologicalSpace HN']
  {J : ModelWithCorners ℝ EN HN} {J' : ModelWithCorners ℝ EN' HN'}
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N']
  [ChartedSpace HN' N'] [IsManifold J' ∞ N']

omit [IsManifold J' ∞ N'] in
/-- A continuous map of model spaces that is linear on vectors is smooth. -/
theorem contMDiff_model_map {E₁ E₂ H₁ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂} {f : H₁ → H₂}
    (hf : Continuous f) (T : E₁ →L[ℝ] E₂) (hT : ∀ z, J₂ (f z) = T (J₁ z)) :
    ContMDiff J₁ J₂ ∞ f := by
  refine contMDiff_iff.2 ⟨hf, fun x y => T.contDiff.contDiffOn.congr fun v hv => ?_⟩
  have hv' : v ∈ range J₁ := by simpa [mfld_simps, chartAt_self_eq] using hv.1
  obtain ⟨z, rfl⟩ := hv'
  simp [mfld_simps, chartAt_self_eq, hT]

/-- If `A : N' ≅ N × C` is a diffeomorphism, modelled on a diffeomorphism `h` of model spaces
which is `T` on vectors, then an immersion into `N` followed by `z ↦ A⁻¹ (z, 0)` is an immersion
into `N'`. -/
theorem isImmersion_slice (A : N' ≃ₜ N × C) (hA : ContMDiff J' (J.prod 𝓘(ℝ, C)) ∞ A)
    (hA' : ContMDiff (J.prod 𝓘(ℝ, C)) J' ∞ A.symm) (h : HN' ≃ₜ HN × C)
    (T : EN' ≃L[ℝ] EN × C) (hT : ∀ z, T (J' z) = (J (h z).1, (h z).2))
    {f : M → N} (hf : IsImmersion I J ∞ f) :
    IsImmersion I J' ∞ fun x => A.symm (f x, 0) := by
  have hh : ContMDiff J' (J.prod 𝓘(ℝ, C)) ∞ h := by
    rw [chartedSpaceSelf_prod]
    exact contMDiff_model_map h.continuous T.toContinuousLinearMap fun z => (hT z).symm
  have hh' : ContMDiff (J.prod 𝓘(ℝ, C)) J' ∞ h.symm := by
    rw [chartedSpaceSelf_prod]
    refine contMDiff_model_map h.symm.continuous T.symm.toContinuousLinearMap fun z => ?_
    apply T.injective
    rw [hT, h.apply_symm_apply]
    simp
    rfl
  obtain ⟨F, _, _, hF⟩ := hf
  refine ⟨F × C, inferInstance, inferInstance, fun x => ?_⟩
  have hx := hF x
  let φ : OpenPartialHomeomorph (N × C) (HN × C) :=
    hx.codChart.prod (OpenPartialHomeomorph.refl C)
  let ψ : OpenPartialHomeomorph N' HN' :=
    A.toOpenPartialHomeomorph ≫ₕ φ ≫ₕ h.symm.toOpenPartialHomeomorph
  have hψ := hx.codChart_mem_maximalAtlas
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (A.symm.continuous.continuousAt.comp (hx.continuousAt.prodMk continuousAt_const))
    ((ContinuousLinearEquiv.prodAssoc ℝ EM F C).symm.trans
      ((hx.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ C)).trans T.symm))
    hx.domChart ψ hx.mem_domChart_source ?_ hx.domChart_mem_maximalAtlas ?_ ?_
  · simp only [ψ, φ, mfld_simps]
    simpa using hx.mem_codChart_source
  · have h1 : ContMDiffOn (J.prod 𝓘(ℝ, C)) (J.prod 𝓘(ℝ, C)) ∞ φ φ.source :=
      (contMDiffOn_of_mem_maximalAtlas hψ).prodMap contMDiffOn_id
    have h2 : ContMDiffOn (J.prod 𝓘(ℝ, C)) (J.prod 𝓘(ℝ, C)) ∞ φ.symm φ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).prodMap contMDiffOn_id
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · refine ContMDiffOn.congr (hh'.comp_contMDiffOn
        (h1.comp hA.contMDiffOn (fun z hz => ?_))) (fun z _ => ?_)
      · simpa [ψ, mfld_simps] using hz
      · simp [ψ, φ, mfld_simps]
    · refine ContMDiffOn.congr (hA'.comp_contMDiffOn
        (h2.comp hh.contMDiffOn (fun z hz => ?_))) (fun z _ => ?_)
      · simpa [ψ, mfld_simps] using hz
      · simp [ψ, φ, mfld_simps]
  · intro v hv
    have hw := hx.writtenInCharts hv
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simp only [ψ, φ, mfld_simps]
    apply T.injective
    rw [hT]
    simp [hw]
    constructor <;> rfl

end Slice

variable {E E' C : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup C] [NormedSpace ℝ C] (L : E' ≃L[ℝ] E × C)

/-- The inclusion `x ↦ L⁻¹ (x, 0)`. -/
def slice (x : E) : E' := L.symm (x, 0)

/-- `L` takes `slice L x` to `(x, 0)`. -/
theorem apply_slice (x : E) : L (slice L x) = (x, 0) := L.apply_symm_apply _

/-- A point of `E'` is in the image of `S` exactly when `L` takes it into `S × {0}`. -/
theorem mem_image_slice {S : Set E} {y : E'} : y ∈ slice L '' S ↔ (L y).1 ∈ S ∧ (L y).2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [apply_slice, hx]
  · rintro ⟨h1, h2⟩
    exact ⟨(L y).1, h1, L.injective (by rw [apply_slice]; exact Prod.ext rfl h2.symm)⟩

/-- The inclusion is a closed embedding. -/
theorem isClosedEmbedding_slice : IsClosedEmbedding (slice L) :=
  L.symm.toHomeomorph.isClosedEmbedding.comp
    (IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_id.prodMk continuous_const)
      (fun _ _ h => congrArg Prod.fst h) fun S hS => by
        have : (fun x : E => (x, (0 : C))) '' S = S ×ˢ ({0} : Set C) := by
          ext ⟨a, b⟩
          simp [eq_comm]
        rw [this]
        exact hS.prod isClosed_singleton)

/-- A set and its image under the inclusion are homeomorphic. -/
def imageHomeomorph (S : Set E) : (slice L '' S : Set E') ≃ₜ S where
  toFun y := ⟨(L y).1, ((mem_image_slice L).1 y.2).1⟩
  invFun x := ⟨slice L x, x, x.2, rfl⟩
  left_inv y := Subtype.ext (L.injective (by
    rw [apply_slice]
    exact Prod.ext rfl ((mem_image_slice L).1 y.2).2.symm))
  right_inv x := Subtype.ext (by simp only [apply_slice])
  continuous_toFun :=
    (continuous_fst.comp (L.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((isClosedEmbedding_slice L).continuous.comp continuous_subtype_val).subtype_mk _

/-- `L` is smooth for the product model. -/
theorem contMDiff_coordinates :
    ContMDiff 𝓘(ℝ, E') (𝓘(ℝ, E).prod 𝓘(ℝ, C)) ∞ L.toHomeomorph :=
  ((contDiff_fst.comp L.contDiff).contMDiff).prodMk ((contDiff_snd.comp L.contDiff).contMDiff)

/-- The inverse of `L` is smooth for the product model. -/
theorem contMDiff_coordinates_symm :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, C)) 𝓘(ℝ, E') ∞ L.toHomeomorph.symm :=
  L.symm.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The image of a closed submanifold is a closed submanifold. -/
theorem image_mem {d : ℕ} {S : Set E} (hS : S ∈ embeddedSubmanifolds 𝓘(ℝ, E) E d) :
    slice L '' S ∈ embeddedSubmanifolds 𝓘(ℝ, E') E' d := by
  obtain ⟨hc, -, cs, hm, hemb⟩ := hS
  let _ := carriedChartedSpace (H := EuclideanSpace ℝ (Fin d)) (imageHomeomorph L S)
  refine ⟨(isClosedEmbedding_slice L).isClosedMap _ hc,
    by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], inferInstance,
    { toHasGroupoid := hasGroupoid_carried _ _ }, ?_, IsEmbedding.subtypeVal⟩
  have h : IsImmersion (𝓡 d) 𝓘(ℝ, E') ∞ fun x : S => slice L (x : E) :=
    isImmersion_slice (J := 𝓘(ℝ, E)) L.toHomeomorph
      (contMDiff_coordinates L) (contMDiff_coordinates_symm L) L.toHomeomorph L (fun _ => rfl) hemb.isImmersion
  refine (isImmersion_carried (imageHomeomorph L S) h).congr ?_
  funext y
  exact congrArg Subtype.val ((imageHomeomorph L S).symm_apply_apply y)

section Family

variable {k d : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin k)) U]
  [IsManifold (𝓡 k) ∞ U]

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] [IsManifold (𝓡 k) ∞ U] [TopologicalSpace U] in
/-- Membership in the image of a subset of `U × E`. -/
theorem mem_image_family {W : Set (U × E)} {y : U × E'} :
    y ∈ Prod.map id (slice L) '' W ↔ (y.1, (L y.2).1) ∈ W ∧ (L y.2).2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [apply_slice] using hx
  · rintro ⟨h1, h2⟩
    refine ⟨(y.1, (L y.2).1), h1, Prod.ext rfl (L.injective ?_)⟩
    change L (slice L (L y.2).1) = L y.2
    rw [apply_slice]
    exact Prod.ext rfl h2.symm

/-- The part of `U × E'` over a set in `U × E` is homeomorphic to that set. -/
def familyHomeomorph (W : Set (U × E)) :
    (Prod.map id (slice L) '' W : Set (U × E')) ≃ₜ W where
  toFun y := ⟨(y.1.1, (L y.1.2).1), ((mem_image_family L).1 y.2).1⟩
  invFun x := ⟨(x.1.1, slice L x.1.2), x, x.2, rfl⟩
  left_inv y := Subtype.ext (Prod.ext rfl (L.injective (by
    rw [apply_slice]
    exact Prod.ext rfl ((mem_image_family L).1 y.2).2.symm)))
  right_inv x := Subtype.ext (by simp [apply_slice])
  continuous_toFun := (((continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_fst.comp (L.continuous.comp
      (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((isClosedEmbedding_slice L).continuous.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The image of a smooth family of closed submanifolds is a smooth family. -/
theorem isSubmanifoldFamily_image {W : Set (U × E)}
    (hW : IsSubmanifoldFamily 𝓘(ℝ, E) k d W) :
    IsSubmanifoldFamily 𝓘(ℝ, E') k d (Prod.map id (slice L) '' W) := by
  obtain ⟨hc, cs, hm, hemb, hsub⟩ := hW
  let _ := carriedChartedSpace (H := EuclideanSpace ℝ (Fin (k + d))) (familyHomeomorph L W)
  refine ⟨((IsClosedEmbedding.id.prodMap (isClosedEmbedding_slice L))).isClosedMap _ hc,
    inferInstance, { toHasGroupoid := hasGroupoid_carried _ _ },
    ⟨?_, IsEmbedding.subtypeVal⟩, isSubmersion_carried (familyHomeomorph L W) hsub⟩
  let A : U × E' ≃ₜ (U × E) × C :=
    ((Homeomorph.refl U).prodCongr L.toHomeomorph).trans (Homeomorph.prodAssoc U E C).symm
  let R := EuclideanSpace ℝ (Fin k)
  let h : ModelProd R E' ≃ₜ ModelProd R E × C :=
    ((Homeomorph.refl R).prodCongr L.toHomeomorph).trans (Homeomorph.prodAssoc R E C).symm
  let T : (R × E') ≃L[ℝ] (R × E) × C :=
    ((ContinuousLinearEquiv.refl ℝ R).prodCongr L).trans
      (ContinuousLinearEquiv.prodAssoc ℝ R E C).symm
  have h' : IsImmersion (𝓡 (k + d)) ((𝓡 k).prod 𝓘(ℝ, E')) ∞
      fun x : W => A.symm ((x : U × E), 0) := by
    refine isImmersion_slice (J := (𝓡 k).prod 𝓘(ℝ, E)) A ?_ ?_ h T (fun _ => rfl)
      hemb.isImmersion
    · exact (contMDiff_fst.prodMk
        (contMDiff_fst.comp ((contMDiff_coordinates L).comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp ((contMDiff_coordinates L).comp contMDiff_snd))
    · exact (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_coordinates_symm L).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
  refine (isImmersion_carried (familyHomeomorph L W) h').congr ?_
  funext y
  exact congrArg Subtype.val ((familyHomeomorph L W).symm_apply_apply y)

end Family

/-- The continuous map between spaces of closed submanifolds that takes `S` to its image. -/
def push (d : ℕ) :
    C(embeddedSubmanifolds 𝓘(ℝ, E) E d, embeddedSubmanifolds 𝓘(ℝ, E') E' d) where
  toFun S := ⟨slice L '' S.1, image_mem L S.2⟩
  continuous_toFun := by
    refine continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 ?_
    have hgraph : {q : p.Dom × E' | q.2 ∈ slice L '' (p.toFun q.1).1} =
        Prod.map id (slice L) '' {q : p.Dom × E | q.2 ∈ (p.toFun q.1).1} := by
      ext q
      constructor
      · rintro ⟨x, hx, hxq⟩
        exact ⟨(q.1, x), hx, Prod.ext rfl hxq⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx, rfl⟩
    let q : EmbeddedPlot 𝓘(ℝ, E') (M := E') d :=
      { dim := p.dim
        Dom := p.Dom
        toFun := fun u => ⟨slice L '' (p.toFun u).1, image_mem L (p.toFun u).2⟩
        isPlot := by
          have := isSubmanifoldFamily_image L p.isPlot
          rw [← hgraph] at this
          exact this }
    exact show Continuous q.toFun from continuous_iSup_rng (i := q) continuous_coinduced_rng

omit L in
/-- A linear map sends the span of the velocities of curves in a set into that of its image. -/
theorem map_tangentPlane_le (f : E →L[ℝ] E') (S : Set E) (x : E) {w : E}
    (hw : w ∈ tangentPlane 𝓘(ℝ, E) S x) : f w ∈ tangentPlane 𝓘(ℝ, E') (f '' S) (f x) := by
  suffices h : (tangentPlane 𝓘(ℝ, E) S x : Submodule ℝ E) ≤
      (tangentPlane 𝓘(ℝ, E') (f '' S) (f x) : Submodule ℝ E').comap (f : E →ₗ[ℝ] E') from h hw
  refine Submodule.span_le.2 ?_
  rintro v ⟨γ, hγ, h0, hγS, rfl⟩
  refine Submodule.subset_span ⟨f ∘ γ, f.contDiff.contMDiff.comp hγ, congrArg f h0,
    fun t => mem_image_of_mem f (hγS t), ?_⟩
  have hd : HasDerivAt γ (deriv γ 0) 0 :=
    (((contMDiff_iff_contDiff.1 hγ).differentiable (by simp)) 0).hasDerivAt
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  exact (f.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

/-- The value of `push`. -/
theorem push_val (d : ℕ) (S : embeddedSubmanifolds 𝓘(ℝ, E) E d) :
    ((push L d S : embeddedSubmanifolds 𝓘(ℝ, E') E' d) : Set E') = slice L '' S.1 := rfl

end Manifold.LinearPush

namespace Manifold

open Set Topology
open scoped ContDiff Manifold

universe u

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- An injective linear map of finite-dimensional spaces is a slice inclusion. -/
theorem LinearPush.exists_slice_eq (f : E →L[ℝ] E') (hf : Function.Injective f) :
    ∃ (C : Submodule ℝ E') (L : E' ≃L[ℝ] E × C), LinearPush.slice L = f := by
  obtain ⟨C, hC⟩ := (LinearMap.range (f : E →ₗ[ℝ] E')).exists_isCompl
  let K : (E × C) ≃ₗ[ℝ] E' :=
    ((LinearEquiv.ofInjective (f : E →ₗ[ℝ] E') hf).prodCongr (LinearEquiv.refl ℝ C)).trans
      (Submodule.prodEquivOfIsCompl _ C hC)
  refine ⟨C, K.toContinuousLinearEquiv.symm, funext fun x => ?_⟩
  simp [LinearPush.slice, K]

/-- An injective linear map of finite-dimensional spaces induces a continuous map of the spaces
of closed submanifolds, by images. -/
theorem exists_continuous_image (f : E →L[ℝ] E') (hf : Function.Injective f) (d : ℕ) :
    ∃ g : C(embeddedSubmanifolds 𝓘(ℝ, E) E d, embeddedSubmanifolds 𝓘(ℝ, E') E' d),
      ∀ S, ((g S : embeddedSubmanifolds 𝓘(ℝ, E') E' d) : Set E') = f '' S.1 := by
  obtain ⟨C, L, hL⟩ := LinearPush.exists_slice_eq f hf
  exact ⟨LinearPush.push L d, fun S => hL ▸ LinearPush.push_val L d S⟩

/-- The map by images along an injective linear map of finite-dimensional spaces. -/
def imageMap (f : E →L[ℝ] E') (hf : Function.Injective f) (d : ℕ) :
    C(embeddedSubmanifolds 𝓘(ℝ, E) E d, embeddedSubmanifolds 𝓘(ℝ, E') E' d) where
  toFun S := ⟨f '' S.1, by
    obtain ⟨g, hg⟩ := exists_continuous_image f hf d
    rw [← hg S]
    exact (g S).2⟩
  continuous_toFun := by
    obtain ⟨g, hg⟩ := exists_continuous_image f hf d
    exact g.continuous.congr fun S => Subtype.ext (hg S)

/-- The value of `imageMap`. -/
theorem imageMap_val (f : E →L[ℝ] E') (hf : Function.Injective f) (d : ℕ)
    (S : embeddedSubmanifolds 𝓘(ℝ, E) E d) :
    ((imageMap f hf d S : embeddedSubmanifolds 𝓘(ℝ, E') E' d) : Set E') = f '' S.1 := rfl

/-- The images of the members of a smooth family form a smooth family. -/
theorem isEmbeddedPlot_imageMap (f : E →L[ℝ] E') (hf : Function.Injective f) {d : ℕ}
    (p : EmbeddedPlot 𝓘(ℝ, E) (M := E) d) :
    IsEmbeddedPlot 𝓘(ℝ, E') (k := p.dim) fun u => imageMap f hf d (p.toFun u) := by
  obtain ⟨C, L, hL⟩ := LinearPush.exists_slice_eq f hf
  have hgraph : {q : p.Dom × E' | q.2 ∈ (imageMap f hf d (p.toFun q.1) : Set E')} =
      Prod.map id (LinearPush.slice L) '' {q : p.Dom × E | q.2 ∈ (p.toFun q.1).1} := by
    ext q
    rw [mem_ofPred_eq, imageMap_val, hL]
    constructor
    · rintro ⟨x, hx, hxq⟩
      exact ⟨(q.1, x), hx, Prod.ext rfl hxq⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx, rfl⟩
  rw [IsEmbeddedPlot, hgraph]
  exact LinearPush.isSubmanifoldFamily_image L p.isPlot

end Manifold
