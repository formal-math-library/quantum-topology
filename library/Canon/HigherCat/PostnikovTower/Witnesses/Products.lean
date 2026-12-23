import Canon.Lemmas.FurtherTheorems.TangleHypothesis.UniversalProperty

/-!
# Restriction of functors out of products

Let `f : A ⟶ B` be a map of n-uple simplicial spaces such that restriction along the products of `f`
with the walking cells is a weak equivalence into a diagram `E` of Kan complexes. Then restriction
along the product of `f` with any `(∞, n)`-category `P` is one: up to equivalence `P` is restricted
from the category of walking cells, and the functors out of the product of `A` with such a diagram
are the maps from it to the functors out of the products of `A` with the walking cells.

A functor `f : C ⟶ D` also induces functors from the products with `C` to those with `D`, naturally
on the homotopy category.

## Main results

* `HigherCat.isWeakEquivalence_precomp_whiskerRight_of_cells`
* `HigherCat.InftyNCat.hoProdRight_map_comp`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open Checks.FunctorSpace (directionSpace)
open FurtherTheorems.TangleHypothesis

namespace HigherCat

section Naturality

variable {C D : Type} [SmallCategory C] [SmallCategory D] (p : D ⥤ C) {F F' : D ⥤ SSet.{0}}
  (f : F ⟶ F') (G : D ⥤ SSet.{0})

/-- Restriction along `f` of the coherent transformations out of the products with the
corepresented diagrams. -/
def directionPrecomp : directionSpace p F' G ⟶ directionSpace p F G where
  app _ := coherentNat.precomp (f ▷ _) G
  naturality _ _ _ :=
    (coherentNat.precomp_comp _ _ _).symm.trans ((congrArg (coherentNat.precomp · G)
      (whisker_exchange f _).symm).trans (coherentNat.precomp_comp _ _ _))

/-- The passage from the coherent transformations out of a product to those out of its second
factor is natural in the first one. -/
theorem precomp_whiskerRight_transpose (Q : C ⥤ SSet.{0}) :
    coherentNat.precomp (f ▷ (p ⋙ Q)) G ≫ (representsDirection p F G).transpose Q =
      (representsDirection p F' G).transpose Q ≫
        coherentNat.postcomp Q (directionPrecomp p f G) := by
  have h : coherentNat.postcomp Q (directionPrecomp p f G) ≫
      ((representsDirection p F G).barIso Q).hom =
        ((representsDirection p F' G).barIso Q).hom ≫
          coherentNat.precomp (f ▷ (p ⋙ coherentBar Q)) G :=
    SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext rfl
  have h' : coherentNat.precomp (f ▷ (p ⋙ coherentBar Q)) G ≫
      ((representsDirection p F G).barIso Q).inv =
        ((representsDirection p F' G).barIso Q).inv ≫
          coherentNat.postcomp Q (directionPrecomp p f G) := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have e : coherentNat.precomp (f ▷ (p ⋙ Q)) G ≫
      coherentNat.precomp (F ◁ Functor.whiskerLeft p (coherentBar.counit Q)) G =
        coherentNat.precomp (F' ◁ Functor.whiskerLeft p (coherentBar.counit Q)) G ≫
          coherentNat.precomp (f ▷ (p ⋙ coherentBar Q)) G := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, whisker_exchange]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

variable {G}

/-- Restriction along the product of `f` with a diagram from the other category is a weak
equivalence when the restrictions along the products with the corepresented diagrams are. -/
theorem isWeakEquivalence_precomp_whiskerRight_comp (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ c, IsWeakEquivalence ((directionPrecomp p f G).app c)) (Q : C ⥤ SSet.{0}) :
    IsWeakEquivalence (coherentNat.precomp (f ▷ (p ⋙ Q)) G) := by
  have ht : ∀ F : D ⥤ SSet.{0}, IsWeakEquivalence ((representsDirection p F G).transpose Q) :=
    fun F => (representsDirection p F G).isWeakEquivalence_transpose hG fun d =>
      (coherentBar.isWeakEquivalence_counit_app Q _).tensor_left _
  have hp := isWeakEquivalence_postcomp Q (directionPrecomp p f G) h
    (fun _ => coherentNat.kanComplex_of_kanComplex hG)
    (fun _ => coherentNat.kanComplex_of_kanComplex hG)
  refine (ht F).of_comp_right ?_
  rw [precomp_whiskerRight_transpose]
  exact (ht F').comp hp

end Naturality

universe u

/-- The order of the factors does not matter. -/
theorem isWeakEquivalence_precomp_whiskerLeft_iff_whiskerRight {D : Type} [SmallCategory D]
    {A B : D ⥤ SSet.{u}} (f : A ⟶ B) (P G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (coherentNat.precomp (P ◁ f) G) ↔
      IsWeakEquivalence (coherentNat.precomp (f ▷ P) G) := by
  have e : coherentNat.precomp (β_ P B).hom G ≫ coherentNat.precomp (P ◁ f) G =
      coherentNat.precomp (f ▷ P) G ≫ coherentNat.precomp (β_ P A).hom G := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp,
      BraidedCategory.braiding_naturality_right]
  have h : ∀ F : D ⥤ SSet.{u}, IsWeakEquivalence (coherentNat.precomp (β_ P F).hom G) :=
    fun F => isWeakEquivalence_of_isIso _
  exact ⟨fun h' => (h A).of_comp_right (e ▸ (h B).comp h'),
    fun h' => (h B).of_comp_left (e ▸ h'.comp (h A))⟩

variable {n : ℕ} {A B E : NUpleSimplicialSpace.{0} n} (f : A ⟶ B)

/-- Whether restriction along the product of `f` with a diagram is a weak equivalence depends on
the diagram only up to levelwise weak equivalence. -/
theorem isWeakEquivalence_precomp_whiskerRight_iff (hE : ∀ k, SSet.KanComplex (E.obj k))
    {X Y : NUpleSimplicialSpace.{0} n} (t : X ⟶ Y) (ht : ∀ k, IsWeakEquivalence (t.app k)) :
    IsWeakEquivalence (coherentNat.precomp (f ▷ X) E) ↔
      IsWeakEquivalence (coherentNat.precomp (f ▷ Y) E) := by
  have h : ∀ F : NUpleSimplicialSpace.{0} n, IsWeakEquivalence (coherentNat.precomp (F ◁ t) E) :=
    fun F => HigherFusion.coherentNat.isWeakEquivalence_precomp _
      (fun k => (ht k).tensor_left (F.obj k)) hE
  have e : coherentNat.precomp (B ◁ t) E ≫ coherentNat.precomp (f ▷ X) E =
      coherentNat.precomp (f ▷ Y) E ≫ coherentNat.precomp (A ◁ t) E := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, whisker_exchange]
  exact ⟨fun hX => (h A).of_comp_right (e ▸ (h B).comp hX),
    fun hY => (h B).of_comp_left (e ▸ hY.comp (h A))⟩

/-- **Functors out of products.** If restriction along the products of `f` with the walking cells is
a weak equivalence into `E`, then restriction along the product of `f` with any `(∞, n)`-category
is. -/
theorem isWeakEquivalence_precomp_whiskerRight_of_cells (hE : ∀ k, SSet.KanComplex (E.obj k))
    (h : ∀ k : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence
      (coherentNat.precomp (f ▷ (NUpleSimplicialSpace.cell.{0} n).obj k.unop) E))
    {P : NUpleSimplicialSpace.{0} n} (hP : IsCompleteNFoldSegal P) :
    IsWeakEquivalence (coherentNat.precomp (f ▷ P) E) := by
  refine (isWeakEquivalence_precomp_whiskerRight_iff f hE (cobar.unit P)
    (cobar.isWeakEquivalence_unit_app P)).2
      ((isWeakEquivalence_precomp_whiskerRight_iff f hE ((ranRestrict (toCells n)).app P)
        (isWeakEquivalence_ranRestrict ⟨P, hP⟩)).1
          (isWeakEquivalence_precomp_whiskerRight_comp (toCells n) f hE (fun c => ?_) _))
  have : IsIso (Functor.whiskerRight (cellToCorepresented (op c.unop.as)) discrete) := inferInstance
  exact (isWeakEquivalence_precomp_whiskerRight_iff f hE
    (Functor.whiskerRight (cellToCorepresented (op c.unop.as)) discrete)
    fun k => isWeakEquivalence_of_isIso _).1 (h (op c.unop.as))

/-- A functor `f : C ⟶ D` induces functors from the products with `C` to those with `D`. -/
def InftyNCat.prodRightMap {C D : InftyNCat.{u} n} (f : C ⟶ D) : C.prodRight ⟶ D.prodRight where
  app X := ObjectProperty.homMk (X.obj ◁ f.hom)
  naturality _ _ _ := ObjectProperty.hom_ext _ rfl

/-- They are natural on the homotopy category. -/
theorem InftyNCat.hoProdRight_map_comp {C D : InftyNCat.{u} n} (f : C ⟶ D) {X Y : InftyNCat.{u} n}
    (G : (levelwiseWeakEquivalences.{u} n).Q.obj X ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj Y) :
    C.hoProdRight.map G ≫ (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightMap f).app Y) =
      (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightMap f).app X) ≫ D.hoProdRight.map G :=
  (Localization.Construction.natTransExtension (F₁ := C.hoProdRight) (F₂ := D.hoProdRight)
    { app X := (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightMap f).app X)
      naturality _ _ g := ((levelwiseWeakEquivalences.{u} n).Q.map_comp _ _).symm.trans
        ((congrArg _ ((prodRightMap f).naturality g)).trans
          ((levelwiseWeakEquivalences.{u} n).Q.map_comp _ _)) }).naturality G

end HigherCat
