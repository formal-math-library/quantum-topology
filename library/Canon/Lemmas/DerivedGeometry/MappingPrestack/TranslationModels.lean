import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationCoproduct
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Coproducts with a fixed algebra are tensor products on models

When semifree dg algebras model the animated algebras, let `Q` be a model of `s`.  The end of an
initial triple over an algebra with model `R` has the model `R ⊗ Q`, compatibly with the legs,
and on these models an edge of triples over a map of models `φ` is `φ ⊗ Q`.

## Main results

* `DerivedGeometry.exists_iso_tensor`: the model of the end of an initial triple.
* `DerivedGeometry.iso_tensor_natural`: the model of an edge between such ends.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  SimplicialCategory CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

/-- An equivalence of categories takes a coproduct of two objects to one. -/
theorem CategoryTheory.Functor.existsUnique_desc_of_isEquivalence {C : Type*} {D : Type*}
    [Category C] [Category D] (F : C ⥤ D) [F.IsEquivalence] {a b c : C} (i : a ⟶ c) (j : b ⟶ c)
    (h : ∀ (z : C) (f : a ⟶ z) (g : b ⟶ z), ∃! u : c ⟶ z, i ≫ u = f ∧ j ≫ u = g)
    {y : D} (f : F.obj a ⟶ y) (g : F.obj b ⟶ y) :
    ∃! u : F.obj c ⟶ y, F.map i ≫ u = f ∧ F.map j ≫ u = g := by
  let e : F.obj (F.objPreimage y) ≅ y := F.objObjPreimageIso y
  obtain ⟨u, ⟨hu₁, hu₂⟩, huniq⟩ := h (F.objPreimage y) (F.preimage (f ≫ e.inv))
    (F.preimage (g ≫ e.inv))
  refine ⟨F.map u ≫ e.hom, ⟨?_, ?_⟩, fun v ⟨hv₁, hv₂⟩ => ?_⟩
  · rw [← Category.assoc, ← F.map_comp, hu₁, F.map_preimage, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  · rw [← Category.assoc, ← F.map_comp, hu₂, F.map_preimage, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  · have hv : F.preimage (v ≫ e.inv) = u := huniq _
      ⟨F.map_injective (by rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, hv₁]),
        F.map_injective
          (by rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, hv₂])⟩
    rw [← hv, F.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor of homotopy categories of the comparison with animated algebras. -/
abbrev hoToAnimated :
    ((SSet.truncation 2).obj (DGAlgebra k)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory :=
  SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map (toAnimated k))

variable {k}

/-- The object of the homotopy category that a semifree algebra models. -/
abbrev modelled (X : (semifreeAlgebras k).Obj) :
    ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory :=
  (hoToAnimated k).obj (HomotopyCategory.mk (CoherentNerve.vertexOf X))

variable [Algebra ℚ k]

/-- The map of models that a map of dg algebras gives. -/
abbrev modelledMap {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) : modelled X ⟶ modelled Y :=
  (hoToAnimated k).map (classOfHom (homOfMap φ))

/-- The maps of models compose. -/
theorem modelledMap_comp {X Y Z : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) (ψ : Y.1 ⟶ Z.1) :
    modelledMap (φ ≫ ψ) = modelledMap φ ≫ modelledMap ψ :=
  (congrArg (hoToAnimated k).map ((congrArg classOfHom (homOfMap_comp φ ψ)).trans
    (classOfHom_comp _ _).symm)).trans ((hoToAnimated k).map_comp _ _)

variable (hE : InfinityCat.IsEquivalence (toAnimated k))
include hE

omit [Algebra ℚ k] in
/-- Every animated algebra has a model. -/
theorem exists_model (a : (animatedAlgebras k) _⦋0⦌) :
    ∃ X : (semifreeAlgebras k).Obj, Nonempty
      (HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) a ≅
        modelled X) := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨v, hv⟩ := HomotopyCategory.mk_surjective
    ((hoToAnimated k).objPreimage (HomotopyCategory.mk a))
  obtain ⟨X, rfl⟩ := exists_vertexOf_eq v
  exact ⟨X, ⟨((hoToAnimated k).objObjPreimageIso _).symm ≪≫ eqToIso (by rw [modelled, hv])⟩⟩

/-- Every map between modelled algebras is modelled by a map of dg algebras. -/
theorem exists_modelledMap_eq {X Y : (semifreeAlgebras k).Obj} (f : modelled X ⟶ modelled Y) :
    ∃ φ : X.1 ⟶ Y.1, modelledMap φ = f := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨g, rfl⟩ := (hoToAnimated k).map_surjective f
  obtain ⟨ψ, rfl⟩ := exists_classOfHom_eq g
  obtain ⟨φ, rfl⟩ := exists_homOfMap_eq ψ
  exact ⟨φ, rfl⟩

/-- The tensor product models a coproduct. -/
theorem existsUnique_modelled_desc (X Y : (semifreeAlgebras k).Obj)
    {z : ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory}
    (f : modelled X ⟶ z) (g : modelled Y ⟶ z) :
    ∃! u : modelled (tensorObj X Y) ⟶ z,
      (hoToAnimated k).map (classOfHom (tensorInl X Y)) ≫ u = f ∧
        (hoToAnimated k).map (classOfHom (tensorInr X Y)) ≫ u = g := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  refine (hoToAnimated k).existsUnique_desc_of_isEquivalence _ _ (fun w f g => ?_) f g
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective w
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq v
  obtain ⟨φ, rfl⟩ := exists_classOfHom_eq f
  obtain ⟨ψ, rfl⟩ := exists_classOfHom_eq g
  exact existsUnique_tensor_desc φ ψ

variable {s : (animatedAlgebras k) _⦋0⦌}
  {v w : (pointTriples s (Over.mk (𝟙 (animatedAlgebras k)))) _⦋0⦌}
  {Q R R' : (semifreeAlgebras k).Obj}
  (q : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) s ≅
    modelled Q)

/-- **The end of an initial triple is the tensor product of the models.** -/
theorem exists_iso_tensor (hv : IsInitialOver (pointTriples.point s) v)
    (r : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((pointTriples.point s).app _ v) ≅ modelled R) :
    ∃ θ : HomotopyCategory.mk
        ((pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))).app _ v) ≅
          modelled (tensorObj R Q),
      pointTriples.rightHom s v ≫ θ.hom =
          r.hom ≫ (hoToAnimated k).map (classOfHom (tensorInl R Q)) ∧
        pointTriples.leftHom s v ≫ θ.hom =
          q.hom ≫ (hoToAnimated k).map (classOfHom (tensorInr R Q)) := by
  have := animatedAlgebras.quasicategory k
  have key : ∀ {z : (animatedAlgebras k) _⦋0⦌} {a b : HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))).app _ v) ⟶
          HomotopyCategory.mk z},
      pointTriples.leftHom s v ≫ a = pointTriples.leftHom s v ≫ b →
        pointTriples.rightHom s v ≫ a = pointTriples.rightHom s v ≫ b → a = b :=
    fun h₁ h₂ => (pointTriples.existsUnique_desc s hv _ _).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
  obtain ⟨z, hz⟩ := HomotopyCategory.mk_surjective (modelled (tensorObj R Q))
  obtain ⟨a, ⟨ha₁, ha₂⟩, -⟩ := pointTriples.existsUnique_desc s hv
    (q.hom ≫ (hoToAnimated k).map (classOfHom (tensorInr R Q)) ≫ eqToHom hz.symm)
    (r.hom ≫ (hoToAnimated k).map (classOfHom (tensorInl R Q)) ≫ eqToHom hz.symm)
  obtain ⟨b, ⟨hb₁, hb₂⟩, hb⟩ := existsUnique_modelled_desc hE R Q
    (r.inv ≫ pointTriples.rightHom s v) (q.inv ≫ pointTriples.leftHom s v)
  have hab₁ : pointTriples.leftHom s v ≫ a ≫ eqToHom hz =
      q.hom ≫ (hoToAnimated k).map (classOfHom (tensorInr R Q)) := by
    rw [reassoc_of% ha₁, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hab₂ : pointTriples.rightHom s v ≫ a ≫ eqToHom hz =
      r.hom ≫ (hoToAnimated k).map (classOfHom (tensorInl R Q)) := by
    rw [reassoc_of% ha₂, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨⟨a ≫ eqToHom hz, b, key ?_ ?_, ?_⟩, hab₂, hab₁⟩
  · rw [← Category.assoc, hab₁, Category.assoc, hb₂, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · rw [← Category.assoc, hab₂, Category.assoc, hb₁, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · refine (existsUnique_modelled_desc hE R Q _ _).unique ⟨?_, ?_⟩ ⟨Category.comp_id _,
      Category.comp_id _⟩
    · rw [← Category.assoc, hb₁, Category.assoc, hab₂, Iso.inv_hom_id_assoc]
    · rw [← Category.assoc, hb₂, Category.assoc, hab₁, Iso.inv_hom_id_assoc]

omit hE

/-- **An edge of triples is the tensor product of its map of models.** -/
theorem iso_tensor_natural (hv : IsInitialOver (pointTriples.point s) v) (E : SSet.Edge v w)
    {r : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((pointTriples.point s).app _ v) ≅ modelled R}
    {r' : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((pointTriples.point s).app _ w) ≅ modelled R'} (φ : R.1 ⟶ R'.1)
    (hφ : HomotopyCategory.homMk (E.map (pointTriples.point s)).toTruncated ≫ r'.hom =
      r.hom ≫ modelledMap φ)
    {θ : HomotopyCategory.mk ((pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))).app _ v) ≅
      modelled (tensorObj R Q)}
    {θ' : HomotopyCategory.mk ((pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))).app _ w) ≅
      modelled (tensorObj R' Q)}
    (hθ : pointTriples.rightHom s v ≫ θ.hom =
      r.hom ≫ (hoToAnimated k).map (classOfHom (tensorInl R Q)))
    (hθl : pointTriples.leftHom s v ≫ θ.hom =
      q.hom ≫ (hoToAnimated k).map (classOfHom (tensorInr R Q)))
    (hθ' : pointTriples.rightHom s w ≫ θ'.hom =
      r'.hom ≫ (hoToAnimated k).map (classOfHom (tensorInl R' Q)))
    (hθl' : pointTriples.leftHom s w ≫ θ'.hom =
      q.hom ≫ (hoToAnimated k).map (classOfHom (tensorInr R' Q))) :
    HomotopyCategory.homMk
        (E.map (pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k))))).toTruncated ≫ θ'.hom =
      θ.hom ≫ modelledMap (X := tensorObj R Q) (Y := tensorObj R' Q) (tensorMap φ (𝟙 Q.1)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨z, hz⟩ := HomotopyCategory.mk_surjective (modelled (tensorObj R' Q))
  rw [← cancel_mono (eqToHom hz.symm)]
  refine (pointTriples.existsUnique_desc s hv _ _).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
  · simp only [← Category.assoc]
    rw [pointTriples.leftHom_comp, hθl, hθl', Category.assoc _ _ (modelledMap _),
      ← Functor.map_comp, tensorInr_comp]
  · simp only [← Category.assoc]
    rw [pointTriples.rightHom_comp, hθ]
    simp only [Category.assoc]
    rw [reassoc_of% hθ', reassoc_of% hφ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      tensorInl_comp]

end DerivedGeometry

end
