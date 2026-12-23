/-
Inequivalent objects of tricategories, and trifunctors that are no equivalences.
-/
import Canon.Lemmas.StatementNotions.Tricategory.PseudofunctorEquivalence
import Canon.StatementNotions.Triequivalence
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.PUnit

/-!
# What is no equivalence of tricategories

Objects between which 1-morphisms run in both directions need not be equivalent: in the tricategory
of categories, the discrete categories with one object and with two.

The two conditions on an equivalence of tricategories are independent.  The functor from sets to the
point reaches every object and is no equivalence on arrows; the functor from the point to sets that
picks a set with one element is an equivalence on arrows and misses the set with two elements.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory StatementNotions

namespace Checks.TriequivalenceFailures

/-- **Inequivalent objects.**  In the tricategory of categories the discrete categories with one
object and with two are not equivalent. -/
theorem not_areEquivalent_discrete :
    ¬ AreEquivalent (𝒯 := ofBicategory Cat.{0, 0}) (Cat.of (Discrete PUnit))
      (Cat.of (Discrete Bool)) := by
  rintro ⟨f, g, -, h⟩
  obtain ⟨e⟩ := equivalent_locallyDiscrete_iff.1 h
  let e' : g.as.toFunctor ⋙ f.as.toFunctor ≅ 𝟭 (Discrete Bool) := Cat.Hom.toNatIso e
  have h1 (b : Bool) : f.as.toFunctor.obj (g.as.toFunctor.obj ⟨b⟩) = ⟨b⟩ :=
    Discrete.ext (Discrete.eq_of_hom (e'.hom.app ⟨b⟩))
  have h2 : g.as.toFunctor.obj ⟨true⟩ = g.as.toFunctor.obj ⟨false⟩ :=
    Discrete.ext (Subsingleton.elim (α := PUnit) _ _)
  have h3 := (h1 true).symm.trans ((congrArg f.as.toFunctor.obj h2).trans (h1 false))
  exact Bool.true_eq_false_eq_False (congrArg Discrete.as h3)

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Objects of a category are equivalent, in it as a tricategory, when they are isomorphic. -/
theorem areEquivalent_iff_nonempty_iso (x y : D) :
    AreEquivalent (𝒯 := ofBicategory (LocallyDiscrete D)) ⟨x⟩ ⟨y⟩ ↔ Nonempty (x ≅ y) := by
  constructor
  · rintro ⟨f, g, h, h'⟩
    obtain ⟨e⟩ := equivalent_locallyDiscrete_iff.1 h
    obtain ⟨e'⟩ := equivalent_locallyDiscrete_iff.1 h'
    exact ⟨⟨f.as.as, g.as.as, congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.hom),
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom e'.hom)⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨⟨e.hom⟩⟩, ⟨⟨e.inv⟩⟩,
      equivalent_locallyDiscrete_iff.2 ⟨eqToIso (congrArg Discrete.mk e.hom_inv_id)⟩,
      equivalent_locallyDiscrete_iff.2 ⟨eqToIso (congrArg Discrete.mk e.inv_hom_id)⟩⟩

/-- On the arrows from `a` to `b` a functor is an equivalence, as a trifunctor, when it is bijective
on the morphisms from `a` to `b`. -/
theorem isEquivalence_hom_iff (F : C ⥤ D) (a b : C) :
    ((Trifunctor.ofPseudofunctor F.toPseudofunctor).hom
        (CobordismLurie.LabelledSimplex.pair ⟨a⟩ ⟨b⟩) (i := 0) (j := 1)
          (Fin.zero_le 1)).IsEquivalence ↔ Function.Bijective (F.map : (a ⟶ b) → _) :=
  (isEquivalence_value_iff F.toPseudofunctor ⟨a⟩ ⟨b⟩).trans (isEquivalence_mapFunctor_iff F a b)

/-- **A trifunctor that reaches every object and is no equivalence**: the functor from sets to the
point. -/
theorem not_isTriequivalence_star :
    (∀ c, ∃ a, AreEquivalent
        ((Trifunctor.ofPseudofunctor (Functor.star Type).toPseudofunctor).obj a) c) ∧
      ¬ (Trifunctor.ofPseudofunctor (Functor.star Type).toPseudofunctor).IsTriequivalence := by
  refine ⟨fun c => ⟨⟨Bool⟩, (areEquivalent_iff_nonempty_iso _ _).2 ⟨eqToIso rfl⟩⟩, fun h => ?_⟩
  have h1 := (isEquivalence_hom_iff (Functor.star Type) Bool Bool).1 (h.isEquivalence_hom _ _)
  have h2 := h1.1 (a₁ := 𝟙 Bool) (a₂ := ↾fun _ => true) (Subsingleton.elim _ _)
  have h3 := ConcreteCategory.congr_hom h2 (x := false)
  exact Bool.false_ne_true h3

/-- **A trifunctor that is an equivalence on arrows and misses an object**: the functor from the
point to sets that picks a set with one element. -/
theorem not_isTriequivalence_fromPUnit :
    (∀ a b, ((Trifunctor.ofPseudofunctor
        (Functor.fromPUnit PUnit : Discrete PUnit ⥤ Type).toPseudofunctor).hom
          (CobordismLurie.LabelledSimplex.pair a b) (i := 0) (j := 1)
            (Fin.zero_le 1)).IsEquivalence) ∧
      ¬ (Trifunctor.ofPseudofunctor
        (Functor.fromPUnit PUnit : Discrete PUnit ⥤ Type).toPseudofunctor).IsTriequivalence := by
  refine ⟨fun a b => (isEquivalence_hom_iff _ a.as b.as).2 ?_, fun h => ?_⟩
  · refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨eqToHom (Subsingleton.elim _ _), ?_⟩⟩
    ext
    exact Subsingleton.elim (α := PUnit) _ _
  · obtain ⟨a, h⟩ := h.exists_areEquivalent (⟨Bool⟩ : LocallyDiscrete Type)
    obtain ⟨e⟩ := (areEquivalent_iff_nonempty_iso _ _).1 h
    exact Bool.false_ne_true (e.symm.toEquiv.injective (Subsingleton.elim (α := PUnit) _ _))

end Checks.TriequivalenceFailures
