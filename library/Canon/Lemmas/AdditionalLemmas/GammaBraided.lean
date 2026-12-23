import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap

/-!
# The braided functor of a map of special Γ-categories

A map of functors from Segal's category to categories that satisfy Segal's condition gives a braided
monoidal functor of the underlying symmetric monoidal categories.

## Main results

* `AdditionalLemmas.exists_braided`: this functor, with its isomorphisms of tensor products and units.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

namespace AdditionalLemmas

variable {P P' : SegalGamma ⥤ Cat.{v, u}} (α : P ⟶ P') (hP : SegalDiagram P)
  (hP' : SegalDiagram P')

/-- The functor of the underlying categories is braided, with the isomorphisms `tensorMapIso` of
tensor products and `unitMapIso` of units. -/
theorem exists_braided :
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    letI := hP'.monoidalCategory
    letI := hP'.symmetricCategory
    ∃ b : (α.app (1 : ℕ)).toFunctor.Braided,
      (∀ x y, b.μ x y = (tensorMapIso α hP hP' x y).hom) ∧ b.ε = (unitMapIso α hP hP').hom := by
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let := hP'.monoidalCategory
  let := hP'.symmetricCategory
  let F : gammaLevel P 1 ⥤ gammaLevel P' 1 := levelFunctor α 1
  let μ (x y : gammaLevel P 1) : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) := tensorMapIso α hP hP' x y
  let η : 𝟙_ (gammaLevel P' 1) ≅ F.obj (𝟙_ (gammaLevel P 1)) := unitMapIso α hP hP'
  have hμ {x x' y y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y') :
      (F.map f ⊗ₘ F.map g) ≫ (μ x' y').hom = (μ x y).hom ≫ F.map (f ⊗ₘ g) :=
    tensorMapIso_naturality α hP hP' f g
  have ha (x y z : gammaLevel P 1) :
      (μ x y).hom ▷ F.obj z ≫ (μ (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
        (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x (y ⊗ z)).hom := by
    change hP'.tensorFunctor.map ((μ x y).hom ×ₘ 𝟙 (F.obj z)) ≫
        (μ _ z).hom ≫ F.map (hP.assocIso x y z).hom =
      (hP'.assocIso _ _ _).hom ≫ hP'.tensorFunctor.map (𝟙 (F.obj x) ×ₘ (μ y z).hom) ≫
        (μ x _).hom
    rw [← cancel_mono (F.map (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← F.map_comp, F, μ]
    rw [hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', map_fold, map_fold,
      ← Category.assoc, hP'.map_comp_fold, ← Category.assoc (hP'.tensorFunctor.map _),
      hP'.map_comp_fold]
    simp only [pushInto, Category.id_comp, ← Category.assoc, map_fold]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc,
      hP'.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃']
  have hl (x : gammaLevel P 1) : (λ_ (F.obj x)).hom =
      η.hom ▷ F.obj x ≫ (μ (𝟙_ _) x).hom ≫ F.map (λ_ x).hom := by
    change (hP'.leftIso (F.obj x)).hom = hP'.tensorFunctor.map (η.hom ×ₘ 𝟙 (F.obj x)) ≫
      (μ _ x).hom ≫ F.map (hP.leftIso x).hom
    rw [← cancel_mono (pushInto α (hP.liftIso₁ x).hom)]
    simp only [pushInto, Category.assoc, F, μ]
    rw [← Category.assoc ((levelFunctor α 1).map (hP.leftIso x).hom), ← Functor.map_comp,
      hP.leftIso_fold (GammaSplit.unitLeft _), ← Category.assoc (tensorMapIso α hP hP' _ _).hom,
      map_fold, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      hP'.map_comp_fold, Category.id_comp, map_baseIso]
    exact hP'.leftIso_fold (GammaSplit.unitLeft _) _
  have hb (x y : gammaLevel P 1) : (μ x y).hom ≫ F.map (β_ x y).hom =
      (β_ (F.obj x) (F.obj y)).hom ≫ (μ y x).hom := by
    change (μ x y).hom ≫ F.map (hP.braidIso x y).hom = (hP'.braidIso _ _).hom ≫ (μ y x).hom
    rw [← cancel_mono (F.map (hP.foldIso split₂.symm (hP.sndIso x y) (hP.fstIso x y)).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← F.map_comp, F, μ]
    rw [hP.braidIso_fold split₂, map_fold, map_fold, ← Category.assoc, hP'.braidIso_fold split₂]
  let b : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := η
      μIso := μ
      μIso_hom_natural_left := fun f x' => Functor.tensorator_natural_left F μ hμ f x'
      μIso_hom_natural_right := fun x' f => Functor.tensorator_natural_right F μ hμ x' f
      associativity := ha
      left_unitality := hl
      right_unitality := Functor.tensorator_rightUnitor F μ η hl hb }
  exact ⟨{ toMonoidal := b, braided := hb }, fun _ _ => rfl, rfl⟩

end AdditionalLemmas
