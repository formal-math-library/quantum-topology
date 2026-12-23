/-
Equivalent objects of a bicategory and invertible edges of its Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.ReadingMap
import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Equivalent objects and the Duskin nerve

A map to the Duskin nerve of a bicategory sends the ends of an invertible edge to equivalent
objects.  For the bicategory of diagrams these are equivalent diagrams, which have equivalent
values.

* `ComparisonTheorems.TCPresentation.nonempty_equivalence_of_core`: the ends of an edge of the core.
* `ComparisonTheorems.TCPresentation.Diagrams.valueEquivalence`: the values of equivalent diagrams.
-/

universe w v u w'

open CategoryTheory SSet Simplicial Bicategory InfinityCat Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {B : Type u} [Bicategory.{w', v} B]

/-- Equivalence of the objects of a bicategory is an equivalence relation. -/
theorem equivalence_nonempty_equivalence :
    _root_.Equivalence fun x y : B => Nonempty (Bicategory.Equivalence x y) where
  refl x := ⟨.id x⟩
  symm := fun ⟨e⟩ => ⟨.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩
  trans := by
    have key {x y z : B} {f : x ⟶ y} {g : y ⟶ x} {f' : y ⟶ z} {g' : z ⟶ y} (e : 𝟙 x ≅ f ≫ g)
        (e' : 𝟙 y ≅ f' ≫ g') : 𝟙 x ≅ (f ≫ f') ≫ g' ≫ g :=
      e ≪≫ whiskerLeftIso f ((λ_ g).symm ≪≫ whiskerRightIso e' g ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
    rintro x y z ⟨e⟩ ⟨e'⟩
    exact ⟨.mkOfAdjointifyCounit (key e.unit e'.unit) (key e'.counit.symm e.counit.symm).symm⟩

/-- A diagram sends the ends of an invertible edge to equivalent objects. -/
theorem nonempty_equivalence_of_isInvertibleEdge {K : SSet.{w}} (X : Diagram K B) {x y : K _⦋0⦌}
    {e : Edge x y} (h : IsInvertibleEdge e) :
    Nonempty (Bicategory.Equivalence (X.obj x) (X.obj y)) := by
  obtain ⟨g, l, ⟨c⟩, ⟨c'⟩⟩ := h
  have e₁ : X.map e ≫ X.map g ≅ 𝟙 _ := X.comp c ≪≫ eqToIso (X.map_id x)
  have e₂ : X.map l ≫ X.map e ≅ 𝟙 _ := X.comp c' ≪≫ eqToIso (X.map_id y)
  have e₃ : X.map g ≅ X.map l := (λ_ _).symm ≪≫ whiskerRightIso e₂.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ e₁ ≪≫ ρ_ _
  exact ⟨.mkOfAdjointifyCounit e₁.symm (whiskerRightIso e₃ _ ≪≫ e₂)⟩

/-- The object of a vertex of the Duskin nerve. -/
def vertexObj (x : duskinNerve B _⦋0⦌) : B :=
  Diagram.obj x (stdSimplex.obj₀Equiv.symm 0)

/-- The ends of the image of an edge of the core are equivalent objects. -/
theorem nonempty_equivalence_of_core {X : SSet.{max u v w'}} (φ : X ⟶ duskinNerve B)
    (s : (core X : SSet.{max u v w'}) _⦋1⦌) :
    Nonempty (Bicategory.Equivalence (vertexObj ((duskinNerve B).δ 1 (φ.app _ s.1)))
      (vertexObj ((duskinNerve B).δ 0 (φ.app _ s.1)))) := by
  have key := nonempty_equivalence_of_isInvertibleEdge (Diagram.homEquiv.symm φ) (s.2 (𝟙 ⦋1⦌))
  rw [op_id, CategoryTheory.Functor.map_id] at key
  rw [← δ_naturality_apply, ← δ_naturality_apply]
  exact key

/-- Equivalent diagrams have equivalent values. -/
def Diagrams.valueEquivalence {K : SSet.{w}} {X Y : Diagrams K B} (E : Bicategory.Equivalence X Y)
    (p : K _⦋0⦌) : Bicategory.Equivalence (X.as.obj p) (Y.as.obj p) :=
  .mkOfAdjointifyCounit (Diagrams.isoApp E.unit p) (Diagrams.isoApp E.counit p)

end ComparisonTheorems.TCPresentation
