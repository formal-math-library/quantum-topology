/-
Transposition between morphisms under two adjoint functors of one functor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Mate

/-!
# Transposition under a two-sided adjoint

Let `F ⊣ R` and `R ⊣ F`.  A morphism `G : F P ⟶ F Q` has a transpose `P ⟶ Q`, natural in both
variables; this is the datum of a left adjunction of `R` to `F` when the right one is given.

* `CategoryOfModularObject.transpose_mateSquare`: when the transposed mate of a square
  `σ : T ⋙ F ≅ F ⋙ L` is a left inverse to its mate, transposition commutes with the square.
* `CategoryOfModularObject.exists_lift_square`: when it is a right inverse, every morphism
  `F P ⟶ L y` comes through the square.
-/

universe v v' u u'

open CategoryTheory CategoryTheory.Limits

namespace BordismPresentation

namespace CategoryOfModularObject

open LinearTrace

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {R : D ⥤ C}
  (adj : F ⊣ R) (adj' : R ⊣ F)

/-- The transpose `P ⟶ Q` of a morphism `F P ⟶ F Q` under adjunctions on both sides. -/
def transpose {P Q : C} (G : F.obj P ⟶ F.obj Q) : P ⟶ Q :=
  adj.unit.app P ≫ R.map G ≫ adj'.counit.app Q

/-- Transposition commutes with composition by images on both sides. -/
theorem transpose_map_comp_map {P P' Q Q' : C} (g : P ⟶ P') (G : F.obj P' ⟶ F.obj Q')
    (h : Q' ⟶ Q) :
    transpose adj adj' (F.map g ≫ G ≫ F.map h) = g ≫ transpose adj adj' G ≫ h := by
  simp [transpose]

/-- Between a morphism into and one out of `R y`, the transpose of the two adjuncts composed is
the composite. -/
theorem transpose_counit_comp_unit (y : D) {P Q : C} (a : P ⟶ R.obj y) (b : R.obj y ⟶ Q) :
    transpose adj adj' ((F.map a ≫ adj.counit.app y) ≫ adj'.unit.app y ≫ F.map b) = a ≫ b := by
  simp [transpose]

variable {T : C ⥤ C} {L : D ⥤ D} (σ : T ⋙ F ≅ F ⋙ L)

/-- The mate of a square for the adjunction in the other direction. -/
def transposedMate (y : D) : R.obj (L.obj y) ⟶ T.obj (R.obj y) :=
  R.map (L.map (adj'.unit.app y) ≫ σ.inv.app (R.obj y)) ≫ adj'.counit.app (T.obj (R.obj y))

/-- When the transposed mate is a left inverse to the mate, transposition commutes with the
square. -/
theorem transpose_mateSquare
    (h : ∀ y, mateApp adj σ y ≫ transposedMate adj' σ y = 𝟙 (T.obj (R.obj y))) {P Q : C}
    (G : F.obj P ⟶ F.obj Q) :
    transpose adj adj' (σ.hom.app P ≫ L.map G ≫ σ.inv.app Q) =
      T.map (transpose adj adj' G) := by
  have h1 := congrArg (fun f => T.map (adj.unit.app P) ≫ f ≫
    T.map (R.map G ≫ adj'.counit.app Q)) (h (F.obj P))
  erw [Category.id_comp, ← T.map_comp] at h1
  refine Eq.trans ?_ h1
  have hmid : mateApp adj σ (F.obj P) ≫ transposedMate adj' σ (F.obj P) =
      transpose adj adj' (σ.hom.app (R.obj (F.obj P)) ≫
        L.map (adj.counit.app (F.obj P) ≫ adj'.unit.app (F.obj P)) ≫
          σ.inv.app (R.obj (F.obj P))) := by
    simp [mateApp, transposedMate, transpose]
  erw [hmid, ← transpose_map_comp_map]
  refine congrArg (transpose adj adj') ?_
  have e2 := σ.hom.naturality (adj.unit.app P)
  have e4 := σ.inv.naturality (R.map G ≫ adj'.counit.app Q)
  simp only [Functor.id_obj, Functor.comp_map, Functor.comp_obj] at e2 e4
  simp only [Category.assoc]
  erw [reassoc_of% e2, ← e4]
  simp only [← L.map_comp_assoc]
  congr 3
  simp

/-- When the transposed mate is a right inverse to the mate, every morphism `F P ⟶ L y` comes
through the square. -/
theorem exists_lift_square
    (h : ∀ y, transposedMate adj' σ y ≫ mateApp adj σ y = 𝟙 (R.obj (L.obj y))) {P : C} {y : D}
    (r : F.obj P ⟶ L.obj y) :
    ∃ c : P ⟶ T.obj (R.obj y), F.map c ≫ σ.hom.app (R.obj y) ≫ L.map (adj.counit.app y) = r := by
  refine ⟨adj.unit.app P ≫ R.map r ≫ transposedMate adj' σ y, ?_⟩
  have h1 : mateApp adj σ y = adj.homEquiv (T.obj (R.obj y)) (L.obj y)
      (σ.hom.app (R.obj y) ≫ L.map (adj.counit.app y)) := (adj.homEquiv_unit ..).symm
  refine (adj.homEquiv _ (L.obj y)).injective ?_
  erw [Adjunction.homEquiv_naturality_left]
  rw [← h1]
  simp only [Category.assoc, h y, Category.comp_id]
  exact (adj.homEquiv_unit ..).symm

end CategoryOfModularObject

end BordismPresentation
