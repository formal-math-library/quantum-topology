import Canon.Lemmas.ComplementaryLemmas.Syntomic.CompleteIntersection

/-!
# Open immersions and syntomic morphisms

Syntomic and syntomic-étale morphisms stay so on an open subscheme of the source.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.Syntomic

variable {U' U X : Scheme.{u}} (i : U' ⟶ U) [IsOpenImmersion i] (f : U ⟶ X)

/-- A syntomic morphism is syntomic on an open subscheme of its source. -/
theorem syntomic_openImmersion_comp [Syntomic f] : Syntomic (i ≫ f) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, W, hx, e, h⟩ := Syntomic.exists_affine (f := f) (i x)
  obtain ⟨g, hg, hxg⟩ := W.2.exists_basicOpen_le (V := i.opensRange) ⟨i x, ⟨x, rfl⟩⟩ hx
  let W' : U'.affineOpens :=
    ⟨i ⁻¹ᵁ U.basicOpen g, (W.2.basicOpen g).preimage_of_isOpenImmersion i hg⟩
  have hW : W'.1 ≤ i ⁻¹ᵁ W.1 := i.preimage_mono (U.basicOpen_le g)
  refine ⟨V, W', hxg, hW.trans (i.preimage_mono e), ?_⟩
  algebraize [(f.appLE V.1 W.1 e).hom, (i.appLE W.1 W'.1 hW).hom,
    ((i ≫ f).appLE V.1 W'.1 (hW.trans (i.preimage_mono e))).hom]
  have : IsScalarTower Γ(X, V.1) Γ(U, W.1) Γ(U', W'.1) := IsScalarTower.of_algebraMap_eq' (by
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE])
  have hloc := W.2.isLocalization_basicOpen g
  have hiso := i.isIso_app (U.basicOpen g) hg
  have key : U.presheaf.map (homOfLE (U.basicOpen_le g)).op ≫ i.app (U.basicOpen g) =
      i.appLE W.1 W'.1 hW := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  let eg : Γ(U, U.basicOpen g) ≃ₐ[Γ(U, W.1)] Γ(U', W'.1) :=
    { (asIso (i.app (U.basicOpen g))).commRingCatIsoToRingEquiv with
      commutes' := fun a ↦ congrArg (fun φ ↦ φ.hom a) key }
  have : IsLocalization.Away g Γ(U', W'.1) := IsLocalization.isLocalization_of_algEquiv _ eg
  exact isSyntomic_away h g

set_option backward.isDefEq.respectTransparency.types false in
/-- A syntomic-étale morphism is syntomic-étale on an open subscheme of its source. -/
theorem syntomicEtale_openImmersion_comp (p : ℕ) [h : SyntomicEtale p f] :
    SyntomicEtale p (i ≫ f) where
  toSyntomic := syntomic_openImmersion_comp i f
  etale_restrict := by
    rw [morphismRestrict_comp]
    exact MorphismProperty.comp_mem @Etale (i ∣_ f ⁻¹ᵁ X.basicOpen (p : Γ(X, ⊤))) _
      inferInstance h.etale_restrict

/-- Open immersions are syntomic-étale. -/
theorem syntomicEtale_of_isOpenImmersion (p : ℕ) : SyntomicEtale p i where
  exists_affine x := by
    obtain ⟨W, hW, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U'.isBasis_affineOpens
      (show x ∈ (⊤ : U'.Opens) from trivial)
    refine ⟨⟨i ''ᵁ W, hW.image_of_isOpenImmersion i⟩, ⟨W, hW⟩, hx, (i.preimage_image_eq W).ge, ?_⟩
    refine @isSyntomic_of_bijective _ _ _ _ (_) ?_
    rw [RingHom.algebraMap_toAlgebra, ← i.appIso_hom' W]
    exact ConcreteCategory.bijective_of_isIso (i.appIso W).hom
  etale_restrict := inferInstance

end ComplementaryLemmas.Syntomic
