import Canon.Algebra.Homology.DerivedCategory.Filtered

universe v v' u u'

open CategoryTheory Limits Opposite CochainComplex

noncomputable section

namespace ComplementaryLemmas

section Diagram

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The maps `Y(i) ⟶ Y(-∞)` of a diagram `Y` indexed by the integers with `-∞` and `+∞`, with maps
`Y(j) ⟶ Y(i)` for `i ≤ j`. -/
def arrowsToBot : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ D) ⥤ (WithBot (WithTop ℤ))ᵒᵖ ⥤ Arrow D where
  obj Y :=
    { obj i := Arrow.mk (Y.map (homOfLE (bot_le : ⊥ ≤ i.unop)).op)
      map f := Arrow.homMk (Y.map f) (𝟙 _)
        ((Y.map_comp _ _).symm.trans (Category.comp_id _).symm) }
  map g := { app i := Arrow.homMk (g.app _) (g.app _) }

/-- The images of the maps `Y(i) ⟶ Y(-∞)`: a filtration of `Y(-∞)`. -/
def imagesInBot : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ D) ⥤ (WithBot (WithTop ℤ))ᵒᵖ ⥤ D :=
  arrowsToBot ⋙ (Functor.whiskeringRight _ _ _).obj im

variable (Y : (WithBot (WithTop ℤ))ᵒᵖ ⥤ D)

theorem mono_imagesInBot_map {i j : (WithBot (WithTop ℤ))ᵒᵖ} (f : i ⟶ j) :
    Mono ((imagesInBot.obj Y).map f) :=
  @mono_of_mono_fac _ _ _ _ _ _ _ _ (Image.monoFactorisation _).m_mono
    ((image.map_ι ((arrowsToBot.obj Y).map f)).trans (Category.comp_id _))

theorem isIso_imagesInBot_map {i j : (WithBot (WithTop ℤ))ᵒᵖ} (f : i ⟶ j) [IsIso (Y.map f)] :
    IsIso ((imagesInBot.obj Y).map f) := by
  have : IsIso ((arrowsToBot.obj Y).map f).left := ‹IsIso (Y.map f)›
  have : IsIso ((arrowsToBot.obj Y).map f).right := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ((arrowsToBot.obj Y).map f) := Arrow.isIso_of_isIso_left_of_isIso_right _
  exact inferInstanceAs (IsIso (im.map ((arrowsToBot.obj Y).map f)))

theorem isZero_imagesInBot_obj {i : (WithBot (WithTop ℤ))ᵒᵖ} (h : IsZero (Y.obj i)) :
    IsZero ((imagesInBot.obj Y).obj i) := by
  suffices ∀ {X Z : D} (f : X ⟶ Z), IsZero X → IsZero (image f) from this _ h
  intro X Z f hX
  exact .of_epi (factorThruImage f) hX

end Diagram

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.PreservesZeroMorphisms]

/-- The functor of finitely filtered complexes that `T` induces: `T(K)` is filtered by the images of
the maps `T(F^i K) ⟶ T(K)`. -/
def filteredImage : Filtered A ⥤ Filtered B :=
  ObjectProperty.lift _ ((IsFiniteFiltration A).ι ⋙
    (Functor.whiskeringRight _ _ _).obj (T.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
      imagesInBot) fun K ↦ by
    obtain ⟨-, a, b, ha, hb⟩ := K.property
    refine ⟨fun i j h ↦ mono_imagesInBot_map _ _, a, b, fun i hi ↦ ?_, fun i hi ↦
      isZero_imagesInBot_obj _ ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map_isZero (hb i hi))⟩
    have := ha i hi
    have : IsIso ((K.obj ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (homOfLE (bot_le : ⊥ ≤ i)).op) :=
      inferInstanceAs (IsIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map _))
    exact isIso_imagesInBot_map (K.obj ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ)) _

end ComplementaryLemmas
