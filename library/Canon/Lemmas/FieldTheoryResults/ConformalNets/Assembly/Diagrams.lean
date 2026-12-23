/-
Diagrams of a dicategory object at cells that meet on the nose.
-/
import Canon.FieldTheoryResults.Dicategory

/-!
# Diagrams at cells that meet on the nose

The axioms of a dicategory object compare composites of components along equalities of cells.
Where these equalities hold by definition, as at explicit cells of conformal nets, a composite is
the composite of the morphisms and an axiom is an equation of morphisms. The operations applied to
an isomorphism and a cell are then values of the structure functors.

## Main results

* `FieldTheoryResults.agree_of_hom_eq`, `FieldTheoryResults.glue_hom`, `FieldTheoryResults.glue_hom_trans`: diagrams as
  equations of morphisms.
* `FieldTheoryResults.Dicategory.Operations.mapVLeft_hom`,
  `FieldTheoryResults.Dicategory.Operations.mapVRight_hom`, `FieldTheoryResults.Dicategory.Operations.mapRLeft_hom`,
  `FieldTheoryResults.Dicategory.Operations.mapLRight_hom`: operations at an isomorphism and a cell.
-/

universe u v

open CategoryTheory

namespace FieldTheoryResults

section Category

variable {C : Type*} [Category C] {a b d : C}

/-- Isomorphisms with one source and one target agree when their morphisms are equal. -/
theorem agree_of_hom_eq {f g : a ≅ b} {e : a = a} {e' : b = b} (h : f.hom = g.hom) :
    Agree f g e e' := by
  simpa [Agree] using h

/-- The morphism of a composite through one object is the composite of the morphisms. -/
theorem glue_hom (f : a ≅ b) (g : b ≅ d) {e : b = b} : (glue e f g).hom = f.hom ≫ g.hom := by
  simp [glue]

/-- The morphism of a composite whose second factor has a known morphism. -/
theorem glue_hom_trans (f : a ≅ b) {g : b ≅ d} {e : b = b} {x : b ⟶ d} (h : g.hom = x) :
    (glue e f g).hom = f.hom ≫ x :=
  (glue_hom f g).trans (congrArg (f.hom ≫ ·) h)

end Category

namespace Dicategory.Operations

open ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Operations K)

/-- An isomorphism composed with a cell below is a value of vertical composition. -/
theorem mapVLeft_hom {h h' : C.C₂.carrier} (f : h ≅ h') (k : C.C₂.carrier)
    [w : IsEqToHom (C.t₁.toFunctor.map f.hom)] (e : C.tgt₁ h = C.src₁ k) :
    (C.mapVLeft f k e).hom = C.vcomp.toFunctor.map
      (⟨f.hom, 𝟙 k, ((w.isEqUpTo e).trans ⟨rfl, rfl, by simp⟩).comm e _⟩ :
        (⟨h, k, e⟩ : C.V.carrier) ⟶ ⟨h', k, w.eq.symm.trans e⟩) :=
  rfl

/-- An isomorphism composed with a cell above is a value of vertical composition. -/
theorem mapVRight_hom (h : C.C₂.carrier) {k k' : C.C₂.carrier} (g : k ≅ k')
    [w : IsEqToHom (C.s₁.toFunctor.map g.hom)] (e : C.tgt₁ h = C.src₁ k) :
    (C.mapVRight h g e).hom = C.vcomp.toFunctor.map
      (⟨𝟙 h, g.hom, (IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' e)).comm e _⟩ :
        (⟨h, k, e⟩ : C.V.carrier) ⟶ ⟨h, k', e.trans w.eq⟩) :=
  rfl

/-- An isomorphism whiskered on the right is a value of the right whisker. -/
theorem mapRLeft_hom {h h' : C.C₂.carrier} (f : h ≅ h') (E : C.C₁.carrier)
    [w : IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map f.hom))]
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    (C.mapRLeft f E e).hom = C.whiskerR.toFunctor.map
      (⟨f.hom, 𝟙 E,
          ((w.isEqUpTo ((C.tgt₀_tgt₁ h).trans e)).trans ⟨rfl, rfl, by simp⟩).comm
            ((C.tgt₀_tgt₁ h).trans e) _⟩ :
        (⟨h, E, (C.tgt₀_tgt₁ h).trans e⟩ : C.R.carrier) ⟶
          ⟨h', E, w.eq.symm.trans ((C.tgt₀_tgt₁ h).trans e)⟩) :=
  rfl

/-- An isomorphism whiskered on the left is a value of the left whisker. -/
theorem mapLRight_hom (D : C.C₁.carrier) {k k' : C.C₂.carrier} (g : k ≅ k')
    [w : IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map g.hom))]
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) :
    (C.mapLRight D g e).hom = C.whiskerL.toFunctor.map
      (⟨𝟙 D, g.hom, (IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' e)).comm e _⟩ :
        (⟨D, k, e⟩ : C.L.carrier) ⟶ ⟨D, k', e.trans w.eq⟩) :=
  rfl

end Dicategory.Operations

end FieldTheoryResults
