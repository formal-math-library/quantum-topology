import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Landing diagrams of simplicial sets in a Kan saturated category

A diagram of simplicial sets that receives a levelwise weak equivalence from a value of a Kan
saturated `U : A ⥤ (I ⥤ SSet)` has a Kan replacement isomorphic to a value of `U`.  So functors
to such diagrams lift to `A`, their levelwise weak equivalences to the levelwise weak
equivalences of `A`, and their natural transformations to natural transformations.

## Main definitions

* `CobordismGeneral.Models.IsCovered U Z`: a levelwise weak equivalence from a value to `Z`.
* `CobordismGeneral.Models.land`, `CobordismGeneral.Models.landDiagrams`: the lifts.
* `CobordismGeneral.Models.landTrans`, `CobordismGeneral.Models.intoLand`: the lifted
  transformations.

## Main results

* `CobordismGeneral.Models.diagramEquivalences_land_map` and its companions.
-/

open CategoryTheory HigherCat

universe u

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{u} A] {I : Type} [SmallCategory I] {U : A ⥤ I ⥤ SSet.{u}}

/-- A diagram is covered by `U` when a value of `U` maps to it by a levelwise weak homotopy
equivalence. -/
def IsCovered (U : A ⥤ I ⥤ SSet.{u}) (Z : I ⥤ SSet.{u}) : Prop :=
  ∃ (a : A) (f : U.obj a ⟶ Z), ∀ d, IsWeakEquivalence (f.app d)

/-- A levelwise weak equivalence out of a covered diagram has a covered target. -/
theorem IsCovered.of_map {Z Z' : I ⥤ SSet.{u}} (h : IsCovered U Z) (g : Z ⟶ Z')
    (hg : ∀ d, IsWeakEquivalence (g.app d)) : IsCovered U Z' := by
  obtain ⟨a, f, hf⟩ := h
  exact ⟨a, f ≫ g, fun d ↦ (hf d).comp (hg d)⟩

/-- The cobar construction of a value is covered. -/
theorem isCovered_replacement (a : A) :
    IsCovered U (Canon.InjectiveReplacement.obj (U.obj a)) :=
  ⟨a, Canon.InjectiveReplacement.unit (U.obj a), isWeakEquivalence_unit (U.obj a)⟩

/-- The unit of the levelwise Kan replacement of a diagram. -/
noncomputable def kanDiagramUnit (Z : I ⥤ SSet.{u}) :
    Z ⟶ ((Functor.whiskeringRight I _ _).obj kanReplacement).obj Z :=
  (Functor.rightUnitor Z).inv ≫ Functor.whiskerLeft Z kanReplacementUnit

/-- The unit of the levelwise Kan replacement is a levelwise weak equivalence. -/
theorem isWeakEquivalence_kanDiagramUnit (Z : I ⥤ SSet.{u}) (d : I) :
    IsWeakEquivalence ((kanDiagramUnit Z).app d) :=
  (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_kanReplacementUnit_app _)

/-- The unit of the levelwise Kan replacement is natural. -/
theorem kanDiagramUnit_naturality {Z Z' : I ⥤ SSet.{u}} (g : Z ⟶ Z') :
    g ≫ kanDiagramUnit Z' =
      kanDiagramUnit Z ≫ ((Functor.whiskeringRight I _ _).obj kanReplacement).map g := by
  ext d : 2
  simpa [kanDiagramUnit] using kanReplacementUnit.naturality (g.app d)

/-- The Kan replacement of a covered diagram is a value up to isomorphism. -/
theorem IsKanSaturated.essImage_kanReplacement (hU : IsKanSaturated U) {Z : I ⥤ SSet.{u}}
    (hZ : IsCovered U Z) :
    U.essImage (((Functor.whiskeringRight I _ _).obj kanReplacement).obj Z) := by
  obtain ⟨a, f, hf⟩ := hZ
  exact hU.closed a _ (f ≫ kanDiagramUnit Z)
    (fun d ↦ (hf d).comp (isWeakEquivalence_kanDiagramUnit Z d))
    fun d ↦ kanComplex_kanReplacement_obj _

variable [U.Full] [U.Faithful] (hU : IsKanSaturated U) {E : Type*} [Category E]

/-- The lift to `A` of a functor to covered diagrams. -/
noncomputable def land (G : E ⥤ I ⥤ SSet.{u}) (hG : ∀ e, IsCovered U (G.obj e)) : E ⥤ A :=
  Functor.essImage.liftFunctor (G ⋙ (Functor.whiskeringRight I _ _).obj kanReplacement) U
    fun e ↦ hU.essImage_kanReplacement (hG e)

/-- The values of the lift are the Kan replacements. -/
noncomputable def landIso (G : E ⥤ I ⥤ SSet.{u}) (hG : ∀ e, IsCovered U (G.obj e)) :
    land hU G hG ⋙ U ≅ G ⋙ (Functor.whiskeringRight I _ _).obj kanReplacement :=
  Functor.essImage.liftFunctorCompIso _ _ _

/-- From a functor to covered diagrams to the values of its lift. -/
noncomputable def toLand (G : E ⥤ I ⥤ SSet.{u}) (hG : ∀ e, IsCovered U (G.obj e)) :
    G ⟶ land hU G hG ⋙ U where
  app e := kanDiagramUnit (G.obj e) ≫ (landIso hU G hG).inv.app e
  naturality _ _ g := by
    rw [← Category.assoc, kanDiagramUnit_naturality, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((landIso hU G hG).inv.naturality g)

/-- The comparison with the values of the lift is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toLand (G : E ⥤ I ⥤ SSet.{u}) (hG : ∀ e, IsCovered U (G.obj e))
    (e : E) (d : I) : IsWeakEquivalence (((toLand hU G hG).app e).app d) :=
  (isWeakEquivalence_kanDiagramUnit _ d).comp (isWeakEquivalence_of_isIso _)

/-- Maps between the values are levelwise weak equivalences when they are so before the lift. -/
theorem diagramEquivalences_land_map (G : E ⥤ I ⥤ SSet.{u})
    (hG : ∀ e, IsCovered U (G.obj e)) {e e' : E} (g : e ⟶ e')
    (hg : ∀ d, IsWeakEquivalence ((G.map g).app d)) :
    diagramEquivalences U ((land hU G hG).map g) := fun d ↦ by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLand hU G hG e d) ?_
  rw [← NatTrans.comp_app]
  refine (congrArg (fun τ : G.obj e ⟶ _ ↦ IsWeakEquivalence (τ.app d))
    ((toLand hU G hG).naturality g)).mp ?_
  exact (hg d).comp (isWeakEquivalence_toLand hU G hG e' d)

/-- A natural transformation between functors to covered diagrams, read after changes of the
index, lifts. -/
noncomputable def landTrans {E₁ E₂ : Type*} [Category E₁] [Category E₂] {G₁ : E₁ ⥤ I ⥤ SSet.{u}}
    {G₂ : E₂ ⥤ I ⥤ SSet.{u}} (hG₁ : ∀ e, IsCovered U (G₁.obj e))
    (hG₂ : ∀ e, IsCovered U (G₂.obj e)) (Φ₁ : E ⥤ E₁) (Φ₂ : E ⥤ E₂)
    (σ : Φ₁ ⋙ G₁ ⟶ Φ₂ ⋙ G₂) : Φ₁ ⋙ land hU G₁ hG₁ ⟶ Φ₂ ⋙ land hU G₂ hG₂ where
  app e := U.preimage ((landIso hU G₁ hG₁).hom.app (Φ₁.obj e) ≫
    ((Functor.whiskeringRight I _ _).obj kanReplacement).map (σ.app e) ≫
    (landIso hU G₂ hG₂).inv.app (Φ₂.obj e))
  naturality e e' g := U.map_injective (by
    have h₁ := (landIso hU G₁ hG₁).hom.naturality (Φ₁.map g)
    have h₂ := (landIso hU G₂ hG₂).inv.naturality (Φ₂.map g)
    simp only [Functor.comp_map] at h₁ h₂
    simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Category.assoc]
    rw [← h₂, reassoc_of% h₁, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    exact congrArg (fun τ ↦ _ ≫ ((Functor.whiskeringRight I _ _).obj kanReplacement).map τ ≫ _)
      (σ.naturality g))

/-- The lift of a levelwise weak equivalence consists of levelwise weak equivalences. -/
theorem diagramEquivalences_landTrans {E₁ E₂ : Type*} [Category E₁] [Category E₂]
    {G₁ : E₁ ⥤ I ⥤ SSet.{u}} {G₂ : E₂ ⥤ I ⥤ SSet.{u}} (hG₁ : ∀ e, IsCovered U (G₁.obj e))
    (hG₂ : ∀ e, IsCovered U (G₂.obj e)) (Φ₁ : E ⥤ E₁) (Φ₂ : E ⥤ E₂)
    (σ : Φ₁ ⋙ G₁ ⟶ Φ₂ ⋙ G₂) (hσ : ∀ e d, IsWeakEquivalence ((σ.app e).app d)) (e : E) :
    diagramEquivalences U ((landTrans hU hG₁ hG₂ Φ₁ Φ₂ σ).app e) := fun d ↦ by
  rw [landTrans, U.map_preimage]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_kanReplacement_map (hσ e d)).comp (isWeakEquivalence_of_isIso _))

/-- A natural transformation from values to covered diagrams gives one to their lift. -/
noncomputable def intoLand {E₂ : Type*} [Category E₂] {G : E₂ ⥤ I ⥤ SSet.{u}}
    (hG : ∀ e, IsCovered U (G.obj e)) (S : E ⥤ A) (Φ : E ⥤ E₂) (σ : S ⋙ U ⟶ Φ ⋙ G) :
    S ⟶ Φ ⋙ land hU G hG where
  app e := U.preimage (σ.app e ≫ (toLand hU G hG).app (Φ.obj e))
  naturality e e' g := U.map_injective (by
    have h₁ := σ.naturality g
    have h₂ := (toLand hU G hG).naturality (Φ.map g)
    simp only [Functor.comp_map] at h₁ h₂
    simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Category.assoc]
    rw [reassoc_of% h₁, h₂])

/-- The transformation to the lift consists of levelwise weak equivalences. -/
theorem diagramEquivalences_intoLand {E₂ : Type*} [Category E₂] {G : E₂ ⥤ I ⥤ SSet.{u}}
    (hG : ∀ e, IsCovered U (G.obj e)) (S : E ⥤ A) (Φ : E ⥤ E₂) (σ : S ⋙ U ⟶ Φ ⋙ G)
    (hσ : ∀ e d, IsWeakEquivalence ((σ.app e).app d)) (e : E) :
    diagramEquivalences U ((intoLand hU hG S Φ σ).app e) := fun d ↦ by
  rw [intoLand, U.map_preimage]
  exact (hσ e d).comp (isWeakEquivalence_toLand hU G hG (Φ.obj e) d)

/-! ### Diagrams of covered diagrams -/

variable {J : Type} [SmallCategory J]

/-- The lift to diagrams in `A` of a functor to diagrams of covered diagrams. -/
noncomputable def landDiagrams (G : E ⥤ J ⥤ I ⥤ SSet.{u})
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) : E ⥤ J ⥤ A :=
  Functor.curry.obj (land hU (Functor.uncurry.obj G) fun p ↦ hG p.1 p.2)

/-- The lift of diagrams, read in both variables, is the lift. -/
noncomputable def uncurryLandDiagramsIso (G : E ⥤ J ⥤ I ⥤ SSet.{u})
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) :
    Functor.uncurry.obj (landDiagrams hU G hG) ≅
      land hU (Functor.uncurry.obj G) fun p ↦ hG p.1 p.2 :=
  Functor.currying.counitIso.app _

/-- Maps between the lifted diagrams are levelwise weak equivalences when they are so before the
lift. -/
theorem functorCategory_landDiagrams_map (G : E ⥤ J ⥤ I ⥤ SSet.{u})
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) {e e' : E} (g : e ⟶ e')
    (hg : ∀ j d, IsWeakEquivalence (((G.map g).app j).app d)) :
    (diagramEquivalences U).functorCategory J ((landDiagrams hU G hG).map g) := fun j ↦ by
  refine diagramEquivalences_land_map hU (Functor.uncurry.obj G) (fun p ↦ hG p.1 p.2)
    (e := (e, j)) (e' := (e', j)) _ fun d ↦ ?_
  change IsWeakEquivalence (((G.map g).app j ≫ (G.obj e').map (𝟙 j)).app d)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact hg j d

/-- From a functor to diagrams of covered diagrams to the values of its lift. -/
noncomputable def toLandDiagrams (G : E ⥤ J ⥤ I ⥤ SSet.{u})
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) :
    G ⟶ landDiagrams hU G hG ⋙ (Functor.whiskeringRight J A _).obj U where
  app e :=
    { app := fun j ↦ (toLand hU (Functor.uncurry.obj G) fun p ↦ hG p.1 p.2).app (e, j)
      naturality := fun j j' f ↦ by
        refine Eq.trans (congrArg (· ≫ _) ?_)
          ((toLand hU (Functor.uncurry.obj G) fun p ↦ hG p.1 p.2).naturality
            ((𝟙 e, f) : (e, j) ⟶ (e, j')))
        simp }
  naturality e e' g := by
    ext j : 2
    refine Eq.trans (congrArg (· ≫ _) ?_)
      ((toLand hU (Functor.uncurry.obj G) fun p ↦ hG p.1 p.2).naturality
        ((g, 𝟙 j) : (e, j) ⟶ (e', j)))
    simp

/-- A natural transformation from diagrams of values to covered diagrams gives one to their
lift. -/
noncomputable def intoLandDiagrams {E₂ : Type*} [Category E₂] {G : E₂ ⥤ J ⥤ I ⥤ SSet.{u}}
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) (S : E ⥤ J ⥤ A) (Φ : E ⥤ E₂)
    (σ : S ⋙ (Functor.whiskeringRight J A _).obj U ⟶ Φ ⋙ G) :
    S ⟶ Φ ⋙ landDiagrams hU G hG where
  app e :=
    { app := fun j ↦
        U.preimage ((σ.app e ≫ (toLandDiagrams hU G hG).app (Φ.obj e)).app j)
      naturality := fun j j' f ↦ U.map_injective (by
        rw [U.map_comp, U.map_comp, U.map_preimage, U.map_preimage]
        exact (σ.app e ≫ (toLandDiagrams hU G hG).app (Φ.obj e)).naturality f) }
  naturality e e' g := by
    ext j
    refine U.map_injective ?_
    change U.map ((S.map g).app j ≫ U.preimage _) = U.map (U.preimage _ ≫ _)
    rw [U.map_comp, U.map_comp, U.map_preimage, U.map_preimage]
    exact NatTrans.congr_app ((σ ≫ Functor.whiskerLeft Φ (toLandDiagrams hU G hG)).naturality g) j

/-- The transformation to the lifted diagrams consists of levelwise weak equivalences. -/
theorem functorCategory_intoLandDiagrams {E₂ : Type*} [Category E₂] {G : E₂ ⥤ J ⥤ I ⥤ SSet.{u}}
    (hG : ∀ e j, IsCovered U ((G.obj e).obj j)) (S : E ⥤ J ⥤ A) (Φ : E ⥤ E₂)
    (σ : S ⋙ (Functor.whiskeringRight J A _).obj U ⟶ Φ ⋙ G)
    (hσ : ∀ e j d, IsWeakEquivalence (((σ.app e).app j).app d)) (e : E) :
    (diagramEquivalences U).functorCategory J ((intoLandDiagrams hU hG S Φ σ).app e) :=
  fun j d ↦ by
  change IsWeakEquivalence ((U.map (U.preimage _)).app d)
  rw [U.map_preimage]
  exact (hσ e j d).comp
    (isWeakEquivalence_toLand hU (Functor.uncurry.obj G) (fun p ↦ hG p.1 p.2) (Φ.obj e, j) d)

end CobordismGeneral.Models
