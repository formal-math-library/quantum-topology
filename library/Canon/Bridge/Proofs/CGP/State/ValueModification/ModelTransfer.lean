/-
Local modifications carried between the two models of a manifold without boundary.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.ModelModification
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# Local modifications on either model

A diffeomorphism of triples from a manifold with the model of half space to one modelled on space
carries local modifications in the sense of `CGP.IsProjectiveModification` to local modifications
in the sense of `CGP.IsModelModification`, and back.

## Main results

* `CGP.IsTripleDiffeomorphism.exists_isModelModification`
* `CGP.IsTripleDiffeomorphism.exists_isProjectiveModification_of_isModelModification`
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology RibbonGraphB QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP.IsTripleDiffeomorphism

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {r : ℕ} [NeZero r] {f : M ≃ₘ^∞⟮I, I'⟯ M'}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {U : InManifold (WeightModuleB r) o'}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- The part of the figure of a graph in a set, written out. -/
private theorem part_figure (T : InManifold (WeightModuleB r) o) (s : Set M) :
    RibbonGraphB.ManifoldFigure.part T.figure s =
      ({x ∈ T.figure.1 | x.1 ∈ s}, {c ∈ T.figure.2 | ∃ p, c.1 p ∈ s}) := by
  refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_)
  · simp [RibbonGraphB.ManifoldFigure.part]
  · simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]

/-- A change of a graph and of its class inside a set is carried along by a diffeomorphism of
triples. -/
private theorem exists_carried (h : IsTripleDiffeomorphism f T w U u)
    {T' : InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {β : ℝ × ℝ × ℝ → M} {A B : Figure (WeightModuleB r)}
    (h1 : RibbonGraphB.ManifoldFigure.part T.figure (β '' cube) = Figure.image I β A)
    (h2 : RibbonGraphB.ManifoldFigure.part T'.figure (β '' cube) = Figure.image I β B)
    (h3 : RibbonGraphB.ManifoldFigure.part T.figure (β '' cube)ᶜ =
      RibbonGraphB.ManifoldFigure.part T'.figure (β '' cube)ᶜ)
    (hcl : ∃ (ι : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T.support)ᶜ))
        (ι' : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ)),
      (∀ y, (ι y : M) = y) ∧ (∀ y, (ι' y : M) = y) ∧
      singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w') :
    ∃ (U' : InManifold (WeightModuleB r) o')
      (u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsTripleDiffeomorphism f T' w' U' u' ∧
      RibbonGraphB.ManifoldFigure.part U.figure ((f ∘ β) '' cube) = Figure.image I' (f ∘ β) A ∧
      RibbonGraphB.ManifoldFigure.part U'.figure ((f ∘ β) '' cube) = Figure.image I' (f ∘ β) B ∧
      RibbonGraphB.ManifoldFigure.part U.figure ((f ∘ β) '' cube)ᶜ =
        RibbonGraphB.ManifoldFigure.part U'.figure ((f ∘ β) '' cube)ᶜ ∧
      ∃ (ι : C(↥(U.support ∪ (f ∘ β) '' cube)ᶜ, ↥(U.support)ᶜ))
        (ι' : C(↥(U.support ∪ (f ∘ β) '' cube)ᶜ, ↥(U'.support)ᶜ)),
        (∀ y, (ι y : M') = y) ∧ (∀ y, (ι' y : M') = y) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι u =
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' u' := by
  obtain ⟨ι, ι', hι, hι', heq⟩ := hcl
  have hp : o.Preserves o' f := h.1
  set U' := T'.mapDiffeomorph f hp
  have hfi : Function.Injective f := f.injective
  have hsU : U.support = f '' T.support := h.2.1.image_support.symm
  have hsU' : U'.support = f '' T'.support := T'.mapDiffeomorph_support f hp
  have hm' : MapsTo f (T'.support)ᶜ (U'.support)ᶜ := fun x hx hx' =>
    hx (by rwa [hsU', hfi.mem_set_image] at hx')
  have hs' : MapsTo f.symm (U'.support)ᶜ (T'.support)ᶜ := fun y hy hy' =>
    hy (hsU' ▸ ⟨_, hy', f.apply_symm_apply y⟩)
  set k' : C(↥(U'.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hs'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U', singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k' w',
    ⟨hp, InManifold.carries_mapDiffeomorph _ _ hp, hm', ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show k'.comp _ = ContinuousMap.id _ from ContinuousMap.ext fun x =>
        Subtype.ext (by exact f.symm_apply_apply x.1), singularCohomologyB.map_id,
      LinearMap.id_apply]
  · rw [show U.figure = RibbonGraphB.ManifoldFigure.map I' f T.figure from
        Prod.ext (InManifold.carries_iff.1 h.2.1).1 (InManifold.carries_iff.1 h.2.1).2,
      image_comp f β cube, RibbonGraphB.ManifoldFigure.part_map hfi, h1,
      Figure.image_diffeomorph_comp]
    rfl
  · rw [show U'.figure = RibbonGraphB.ManifoldFigure.map I' f T'.figure from rfl,
      image_comp f β cube, RibbonGraphB.ManifoldFigure.part_map hfi, h2,
      Figure.image_diffeomorph_comp]
    rfl
  · rw [show U.figure = RibbonGraphB.ManifoldFigure.map I' f T.figure from
        Prod.ext (InManifold.carries_iff.1 h.2.1).1 (InManifold.carries_iff.1 h.2.1).2,
      show U'.figure = RibbonGraphB.ManifoldFigure.map I' f T'.figure from rfl,
      image_comp f β cube, ← image_compl_eq (show Function.Bijective ⇑f from f.bijective),
      RibbonGraphB.ManifoldFigure.part_map hfi,
      RibbonGraphB.ManifoldFigure.part_map hfi, h3]
  · have hs : MapsTo f.symm (U.support ∪ (f ∘ β) '' cube)ᶜ (T.support ∪ β '' cube)ᶜ := by
      intro y hy hy'
      refine hy ?_
      rw [hsU, image_comp f β cube, ← image_union]
      exact ⟨_, hy', f.apply_symm_apply y⟩
    set g : C(↥(U.support ∪ (f ∘ β) '' cube)ᶜ, ↥(T.support ∪ β '' cube)ᶜ) :=
      ⟨hs.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hU' : MapsTo id (U.support ∪ (f ∘ β) '' cube)ᶜ (U'.support)ᶜ := by
      intro y hy hy'
      have h0 := (ι' (g ⟨y, hy⟩)).2
      rw [mem_compl_iff, hι'] at h0
      rw [id, hsU'] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      refine h0 ?_
      show f.symm (f x) ∈ T'.support
      rwa [f.symm_apply_apply]
    refine ⟨⟨fun y => ⟨y.1, fun h' => y.2 (Or.inl h')⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨hU'.restrict id _ _, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, fun _ => rfl, ?_⟩
    obtain ⟨-, -, hm, hw⟩ := h.symm
    rw [← hw]
    have e := congrArg (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g) heq
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp] at e
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    refine Eq.trans ?_ (e.trans ?_)
    · congr 2
      ext1 y
      exact Subtype.ext (hι (g y)).symm
    · congr 2
      ext1 y
      exact Subtype.ext (hι' (g y))

end General

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M}
  {U : InManifold (WeightModuleB r) oX}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A local modification of a triple on the model with boundary is carried to one of the triple in
the manifold modelled on space. -/
theorem exists_isModelModification (h : IsTripleDiffeomorphism f U u T w)
    {U' : InManifold (WeightModuleB r) oX}
    {u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsProjectiveModification U u U' u') :
    ∃ (T' : InManifold (WeightModuleB r) o)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsModelModification T w T' w' ∧ IsTripleDiffeomorphism f U' u' T' w' := by
  obtain ⟨P, W, α, φ, γ, N, β, hP, hα, hfg, hN, hcube, hβ, hinj, ho, h1, h2, h3, hcl, hcompat⟩ :=
    hmod
  obtain ⟨T', w', htriple, e1, e2, e3, e4⟩ :=
    exists_carried (A := (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure)
      h h1 h2 h3 hcl
  exact ⟨T', w', ⟨P, W, α, φ, γ, ⟨N, f ∘ β, hN, f.contMDiff.comp_contMDiffOn hβ,
    f.injective.comp_injOn hinj, fun p hp => (h.1 (β p)).comp (ho p hp)
      (f.mdifferentiable (by simp) _)
      ((hβ.contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp))⟩,
    hP, hα, hfg, hcube, (part_figure T _).symm.trans e1, (part_figure T' _).symm.trans e2,
    (part_figure T _).symm.trans (e3.trans (part_figure T' _)), e4,
    htriple.isCompatible_iff.2 hcompat⟩, htriple⟩

/-- A local modification of a triple in the manifold modelled on space is carried back to one of
the triple on the model with boundary. -/
theorem exists_isProjectiveModification_of_isModelModification
    (h : IsTripleDiffeomorphism f U u T w) {T' : InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsModelModification T w T' w') :
    ∃ (U' : InManifold (WeightModuleB r) oX)
      (u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification U u U' u' ∧ IsTripleDiffeomorphism f U' u' T' w' := by
  obtain ⟨P, W, α, φ, γ, ψ, hP, hα, hfg, hcube, h1, h2, h3, hcl, hcompat⟩ := hmod
  obtain ⟨U', u', htriple, e1, e2, e3, e4⟩ := exists_carried h.symm
    ((part_figure T (ψ.chart '' cube)).trans h1) ((part_figure T' (ψ.chart '' cube)).trans h2)
    ((part_figure T (ψ.chart '' cube)ᶜ).trans
      (h3.trans (part_figure T' (ψ.chart '' cube)ᶜ).symm)) hcl
  exact ⟨U', u', ⟨P, W, α, φ, γ, ψ.nhd, f.symm ∘ ψ.chart, hP, hα, hfg, ψ.isOpen_nhd, hcube,
    f.symm.contMDiff.comp_contMDiffOn ψ.contMDiffOn, f.symm.injective.comp_injOn ψ.injOn,
    fun p hp => (h.symm.1 (ψ.chart p)).comp (ψ.preservesAt p hp)
      (f.symm.mdifferentiable (by simp) _) (ψ.mdifferentiableAt_chart hp),
    e1, e2, e3, e4, htriple.isCompatible_iff.2 hcompat⟩, htriple.symm⟩

end CGP.IsTripleDiffeomorphism

end
