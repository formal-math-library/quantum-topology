import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.LocalizationWhiskerRight
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# Strict and coherent transformations of diagrams in a localisation

A map `L` from the nerve of a category `A` to a quasicategory sends diagrams `J ⥤ A` and their
natural transformations to coherent diagrams and coherent transformations.  Those are the 2-cells
of the bicategory of quasicategories, and `L` acts by postcomposition.

Let `L` be a localisation at a class `W` of morphisms, `π` a functor on `A` that inverts `W`, and
`η` a natural transformation from the identity of `A` to `π ⋙ c`.  Then every coherent
transformation to a diagram `G` at whose values `η` is invertible comes from exactly one strict
transformation.

## Main results

* `CobordismGeneral.Localisation.bijective_plainTwoCell`: the 2-cells between the maps of nerves of
  two diagrams are the natural transformations.
* `CobordismGeneral.Localisation.bijective_diagramFunctor_map`: coherent transformations are strict.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

namespace CobordismGeneral.Localisation

variable {A : Type (u + 1)} [Category.{u} A] {J : Type} [SmallCategory J]

/-- The homotopy of a natural transformation starts at the map of nerves of its source. -/
theorem ι₀_chainFamily {F G : J ⥤ A} (α : F ⟶ G) :
    ι₀ ≫ chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) = plainMap J F := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.id_comp _

/-- The homotopy of a natural transformation ends at the map of nerves of its target. -/
theorem ι₁_chainFamily {F G : J ⥤ A} (α : F ⟶ G) :
    ι₁ ≫ chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) = plainMap J G := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.id_comp _

/-- The components of the homotopy of a natural transformation are those of the transformation. -/
theorem component_chainFamily {F G : J ⥤ A} (α : F ⟶ G) (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj j))) (𝟙 Δ[1]) ≫
      chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α)) = ComposableArrows.mk₁ (α.app j) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (α.app j ≫ ·) (G.map_id j)).trans (Category.comp_id _)

/-- A homotopy between the maps of nerves of two diagrams is a natural transformation. -/
theorem exists_eq_chainFamily {F G : J ⥤ A} (h : bigNerve.{u} J ⊗ Δ[1] ⟶ nerve A)
    (h₀ : ι₀ ≫ h = plainMap J F) (h₁ : ι₁ ≫ h = plainMap J G) :
    ∃ α : F ⟶ G, h = chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) := by
  let up : ∀ {i j : J}, (i ⟶ j) → (bigNerve.{u} J).Edge (nerveEquiv.symm (AsSmall.up.obj i))
      (nerveEquiv.symm (AsSmall.up.obj j)) := fun f => nerve.edgeMk (AsSmall.up.map f)
  have hmap : ∀ (F : J ⥤ A) {i j : J} (f : i ⟶ j),
      nerve.homEquiv ((up f).map (plainMap J F)) = F.map f := fun F i j f =>
    (nerve.homEquiv_apply _).trans ((Category.id_comp _).trans (Category.comp_id _))
  let α : F ⟶ G :=
    { app := fun j => nerve.homEquiv (componentEdge h h₀ h₁ (nerveEquiv.symm (AsSmall.up.obj j)))
      naturality := fun i j f => by
        have key := homEquiv_map_comp_componentEdge h h₀ h₁ (up f)
        rw [hmap, hmap] at key
        exact key }
  refine ⟨α, cylinder_hom_ext (h₀.trans (ι₀_chainFamily α).symm)
    (h₁.trans (ι₁_chainFamily α).symm) fun x => ?_⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
  have e := component_eq_app_σ (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α))
    (nerveEquiv.symm j)
  exact (((nerve.mk₁_homEquiv_apply (componentEdge h h₀ h₁ (nerveEquiv.symm j))).trans
    (ComposableArrows.mk₁_hom _)).symm.trans
      (component_chainFamily α (AsSmall.down.obj j)).symm).trans e

attribute [local instance] TwoCells.homCategoryQCat

/-- The map of nerves of a diagram, as a functor of quasicategories. -/
def plainQCatMap (F : J ⥤ A) : nerveQCat (AsSmall.{u + 1} J) ⟶ nerveQCat A :=
  ObjectProperty.homMk (plainMap J F)

/-- The 2-cell of a natural transformation of diagrams. -/
noncomputable def plainTwoCell {F G : J ⥤ A} (α : F ⟶ G) : plainQCatMap F ⟶ plainQCatMap G :=
  TwoCells.twoCell (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α)) (ι₀_chainFamily α)
    (ι₁_chainFamily α)

/-- The 2-cells between the maps of nerves of two diagrams are the natural transformations. -/
theorem bijective_plainTwoCell (F G : J ⥤ A) :
    Function.Bijective fun α : F ⟶ G => plainTwoCell α := by
  refine ⟨fun α β h => ?_, fun m => ?_⟩
  · ext j
    refine (OrdinaryMonads.isEquivalence_nerveToHo (C := A)).faithful.map_injective ?_
    have hv : ∀ F : J ⥤ A, nerveToHo.obj (F.obj j) = Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (nerve A)) ((plainQCatMap F).hom.app _
          (nerveEquiv.symm (AsSmall.up.obj j))) := fun F =>
      congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve A)))
        (ComposableArrows.ext₀ rfl)
    have key : ∀ γ : F ⟶ G, eqToHom (hv F) ≫ HoCat.component (f := plainQCatMap F)
        (g := plainQCatMap G) (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ γ)) (ι₀_chainFamily γ)
          (ι₁_chainFamily γ) (nerveEquiv.symm (AsSmall.up.obj j)) ≫ eqToHom (hv G).symm =
        nerveToHo.map (γ.app j) := fun γ =>
      TwoCells.eqToHom_homMk_eqToHom (E := nerve A) _ (nerve.edgeMk (γ.app j)).toTruncated
        (component_chainFamily γ j) _ _
    rw [← key α, ← key β]
    exact congrArg (fun t => _ ≫ t ≫ _) (TwoCells.component_eq_of_twoCell_eq h _)
  · obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
    obtain ⟨α, rfl⟩ := exists_eq_chainFamily h h₀ h₁
    exact ⟨α, rfl⟩

/-- Composing with a map sends the simplex of a family to that of the composite. -/
theorem ihom_map_funSimplex {X Y Z : SSet.{u}} {n : ℕ} (h : X ⊗ Δ[n] ⟶ Y) (φ : Y ⟶ Z) :
    ((ihom X).map φ).app _ (TwoCells.funSimplex h) = TwoCells.funSimplex (h ≫ φ) := by
  rw [TwoCells.funSimplex_eq_yonedaEquiv_curry, TwoCells.funSimplex_eq_yonedaEquiv_curry,
    curry_natural_right]
  exact (SSet.yonedaEquiv_comp _ _).symm

variable {C : SSet.QCat.{u + 1}} (L : nerveQCat A ⟶ C)

/-- The object of a diagram is the vertex of the composite with `L` of its map of nerves. -/
theorem diagramObj_eq_vertex (F : J ⥤ A) :
    diagramObj J L.hom F = TwoCells.vertex (plainQCatMap F ≫ L) :=
  (diagramObj_eq J L.hom F).trans (TwoCells.funSimplex_eq_yonedaEquiv_curry _).symm

/-- The functor to coherent diagrams is bijective on the morphisms from `F` to `G` when
postcomposition with `L` is bijective on the 2-cells between their maps of nerves. -/
theorem bijective_diagramFunctor_map_of_whiskerRight {F G : J ⥤ A}
    (h : Function.Bijective fun m : plainQCatMap F ⟶ plainQCatMap G =>
      Bicategory.whiskerRight m L) :
    Function.Bijective ((diagramFunctor J L.hom).map : (F ⟶ G) → _) := by
  have hv : ∀ F : J ⥤ A, Truncated.HomotopyCategory.mk (V := (truncation 2).obj
      (SimplicialCategory.sHom (nerveQCat (AsSmall.{u + 1} J)).obj C.obj))
        (TwoCells.vertex (plainQCatMap F ≫ L)) = (diagramFunctor J L.hom).obj F := fun F =>
    congrArg Truncated.HomotopyCategory.mk (diagramObj_eq_vertex L F).symm
  have key : ∀ α : F ⟶ G, eqToHom (hv F) ≫ (diagramFunctor J L.hom).map α ≫ eqToHom (hv G).symm =
      CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight (plainTwoCell α) L) := fun α => by
    have h₀ : ι₀ ≫ chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) ≫ L.hom =
        (plainQCatMap F ≫ L).hom := congrArg (· ≫ L.hom) (ι₀_chainFamily α)
    have h₁ : ι₁ ≫ chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) ≫ L.hom =
        (plainQCatMap G ≫ L).hom := congrArg (· ≫ L.hom) (ι₁_chainFamily α)
    have hw : Bicategory.whiskerRight (plainTwoCell α) L = TwoCells.twoCell
        (f := plainQCatMap F ≫ L) (g := plainQCatMap G ≫ L)
        (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) ≫ L.hom) h₀ h₁ :=
      TwoCells.twoCell_whiskerRight (f := plainQCatMap F) (g := plainQCatMap G)
        (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α)) (ι₀_chainFamily α) (ι₁_chainFamily α) L
        h₀ h₁
    have he : ((nerve.edgeMk α).map (diagramMap J L.hom)).edge =
        TwoCells.funSimplex (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ α) ≫ L.hom) :=
      (congrArg (((ihom (bigNerve.{u} J)).map L.hom).app _)
        (TwoCells.funSimplex_eq_yonedaEquiv_curry _).symm).trans (ihom_map_funSimplex _ L.hom)
    refine Eq.trans ?_ (congrArg CatEnrichedOrdinary.Hom.base hw.symm)
    exact TwoCells.eqToHom_homMk_eqToHom (E := (ihom (bigNerve.{u} J)).obj C.obj)
      ((nerve.edgeMk α).map (diagramMap J L.hom)).toTruncated
      (TwoCells.edgeOf (f := plainQCatMap F ≫ L) (g := plainQCatMap G ≫ L) _ h₀ h₁).toTruncated
      he (hv F) (hv G).symm
  have hb : Function.Bijective (CatEnrichedOrdinary.Hom.base :
      (plainQCatMap F ≫ L ⟶ plainQCatMap G ≫ L) → _) :=
    ⟨fun _ _ h => CatEnrichedOrdinary.Hom.ext _ _ h, fun m => ⟨CatEnrichedOrdinary.Hom.mk m, rfl⟩⟩
  have hc := hb.comp (h.comp (bijective_plainTwoCell F G))
  exact ((eqToHom_conj_bijective (hv F) (hv G).symm).of_comp_iff' _).1
    ((congrArg Function.Bijective (funext key)).mpr hc)

/-- Let `L` be a localisation at `W`, let `π` invert `W` and let `η` be a natural transformation
from the identity to `π ⋙ c`. Every coherent transformation to a diagram `G` at whose values `η` is
invertible comes from exactly one strict transformation. -/
theorem bijective_diagramFunctor_map {W : MorphismProperty A}
    (hL : SSet.IsLocalizationAt (nerveEdges W) L.hom) {D : Type (u + 1)} [Category.{u} D]
    {π : A ⥤ D} {c : D ⥤ A} (η : 𝟭 A ⟶ π ⋙ c) (hπ : W.IsInvertedBy π) (F : J ⥤ A) {G : J ⥤ A}
    (hG : ∀ j, IsIso (η.app (G.obj j))) :
    Function.Bijective ((diagramFunctor J L.hom).map : (F ⟶ G) → _) := by
  refine bijective_diagramFunctor_map_of_whiskerRight L
    (whiskerRight_bijective_of_isLocalizationAt hL η hπ fun k => ?_)
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  exact ⟨G.obj (AsSmall.down.obj j), ComposableArrows.ext₀ rfl, hG _⟩

end CobordismGeneral.Localisation
