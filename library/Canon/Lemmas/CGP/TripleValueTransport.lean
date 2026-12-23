/-
Values of `N` for connected admissible triples are carried along by diffeomorphisms of triples.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# Diffeomorphisms of triples and the invariant `N`

A diffeomorphism of triples carries local modifications of the first triple to local
modifications of the second, so the two triples have the same values of `N` in the sense of
`CGP.IsTripleValue`.

## Main results

* `CGP.IsTripleDiffeomorphism.exists_isProjectiveModification`: local modifications are carried
  along.
* `CGP.IsTripleDiffeomorphism.isTripleValue`: values of `N` are carried along.
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology RibbonGraphB QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP

namespace IsTripleDiffeomorphism

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X'] [IsManifold (𝓡∂ (2 + 1)) ∞ X']
  {o' : Manifold.Orientation (𝓡∂ (2 + 1)) X'} {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {U : InManifold (WeightModuleB r) o'}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **Local modifications are carried along.**  If `f` is a diffeomorphism of triples from
`(X, T, ω)` to `(X', U, υ)` and `(T', ω')` is a local modification of `(T, ω)`, then a local
modification of `(U, υ)` is the image of `(X, T', ω')` under `f`. -/
theorem exists_isProjectiveModification (h : IsTripleDiffeomorphism f T w U u)
    {T' : InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsProjectiveModification T w T' w') :
    ∃ (U' : InManifold (WeightModuleB r) o')
      (u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification U u U' u' ∧ IsTripleDiffeomorphism f T' w' U' u' := by
  obtain ⟨P, W, α, φ, ψ, N, β, hP, hα, hfg, hN, hcube, hβ, hinj, ho, h1, h2, h3,
    ⟨ι, ι', hι, hι', heq⟩, hcompat⟩ := hmod
  have hp : o.Preserves o' f := h.1
  set U' := T'.mapDiffeomorph f hp with hU'
  have hfi : Function.Injective f := f.injective
  have hfb : Function.Bijective f := f.bijective
  have hsU : U.support = f '' T.support := h.2.1.image_support.symm
  have hsU' : U'.support = f '' T'.support := T'.mapDiffeomorph_support f hp
  have hm' : MapsTo f (T'.support)ᶜ (U'.support)ᶜ := by
    intro x hx hx'
    rw [hsU', hfi.mem_set_image] at hx'
    exact hx hx'
  have hs' : MapsTo f.symm (U'.support)ᶜ (T'.support)ᶜ := by
    intro y hy hy'
    exact hy (hsU' ▸ ⟨_, hy', f.apply_symm_apply y⟩)
  set k : C(↥(T'.support)ᶜ, ↥(U'.support)ᶜ) :=
    ⟨hm'.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set k' : C(↥(U'.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hs'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set u' := singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k' w'
  have htriple : IsTripleDiffeomorphism f T' w' U' u' := by
    refine ⟨hp, InManifold.carries_mapDiffeomorph _ _ hp, hm', ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show k'.comp _ = ContinuousMap.id _ from ContinuousMap.ext fun x =>
        Subtype.ext (by exact f.symm_apply_apply x.1), singularCohomologyB.map_id, LinearMap.id_apply]
  have himg : (f ∘ β) '' cube = f '' (β '' cube) := image_comp f β cube
  have hfd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f := f.mdifferentiable (by simp)
  have hfigU : U.figure = ManifoldFigure.map f T.figure :=
    Prod.ext (InManifold.carries_iff.1 h.2.1).1 (InManifold.carries_iff.1 h.2.1).2
  have hfigU' : U'.figure = ManifoldFigure.map f T'.figure := rfl
  have hpm : ∀ (F : ManifoldFigure r X) (K : Set X),
      (F.map f).part (f '' K) = (F.part K).map f :=
    fun F K => RibbonGraphB.ManifoldFigure.part_map (I' := 𝓡∂ (2 + 1)) hfi F K
  have hcompl : ((f ∘ β) '' cube)ᶜ = f '' (β '' cube)ᶜ := by
    rw [himg, image_compl_eq hfb]
  refine ⟨U', u', ⟨P, W, α, φ, ψ, N, f ∘ β, hP, hα, hfg, hN, hcube,
    f.contMDiff.comp_contMDiffOn hβ, f.injective.comp_injOn hinj,
    fun p hp' => (h.1 (β p)).comp (ho p hp') (hfd _)
      ((hβ.contMDiffAt (hN.mem_nhds hp')).mdifferentiableAt (by simp)),
    ?_, ?_, ?_, ?_, htriple.isCompatible_iff.2 hcompat⟩, htriple⟩
  · rw [hfigU, himg, hpm, h1, Figure.image_diffeomorph_comp]
    rfl
  · rw [hfigU', himg, hpm, h2, Figure.image_diffeomorph_comp]
    rfl
  · rw [hfigU, hfigU', hcompl, hpm,
      hpm, h3]
  · have hs : MapsTo f.symm (U.support ∪ (f ∘ β) '' cube)ᶜ (T.support ∪ β '' cube)ᶜ := by
      intro y hy hy'
      refine hy ?_
      rw [hsU, himg, ← image_union]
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

/-- **Values of `N` are carried along.**  Diffeomorphic triples have the same values of `N`. -/
theorem isTripleValue (h : IsTripleDiffeomorphism f T w U u) {x : ℂ}
    (hx : IsTripleValue T w x) : IsTripleValue U u x := by
  rcases hx with hx | ⟨hint, T', w', hmod, hx⟩
  · exact Or.inl ((h.isSurgeryValue_iff x).2 hx)
  · obtain ⟨U', u', hmod', htriple⟩ := h.exists_isProjectiveModification hmod
    refine Or.inr ⟨fun y γ => ?_, U', u', hmod', (htriple.isSurgeryValue_iff x).2 hx⟩
    obtain ⟨-, -, hm, hw⟩ := h.symm
    obtain ⟨n, hn⟩ := hint _ (γ.map (f := hm.restrict f.symm _ _)
      ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _))
    refine ⟨n, ?_⟩
    rw [← hn, ← hw, singularCohomologyB.evalLoop_map]

end IsTripleDiffeomorphism

end CGP
