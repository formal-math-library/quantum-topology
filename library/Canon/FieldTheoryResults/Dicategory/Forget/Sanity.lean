/-
Tests for forgetting the structure of a dicategory object.
-/
import Canon.FieldTheoryResults.Dicategory.Forget
import Canon.Lemmas.FurtherNotions.MarkedNumbers
import Canon.Lemmas.FurtherNotions.OrderedPairs
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.Lemmas.FieldTheoryResults.Dicategory.Forget
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests for forgetting the structure

Forgetting keeps the categories, functors and isomorphisms, and does nothing to data in categories.
The data under a dicategory object are a dicategory object of categories. Of data in symmetric
monoidal categories forgetting keeps the cells, their composition, the directions of all morphisms
and the 3-morphisms that have no inverse, and it loses the tensor product.
Among labelled arrows between two ends, 1- and 2-morphisms have the right ends, in order; cells
joined by a morphism have the same ends, and the composition of 3-morphisms is associative. In a
braided monoidal category all morphisms are 3-morphisms; among pairs of signs only the
identities are.
-/

noncomputable section

namespace FieldTheoryResults.DicategoryForgetTests

open CategoryTheory ConcreteTwoCategory Dicategory

universe u v

/-- **Forgetting does nothing in the 2-category of categories.** -/
theorem forget_cat (C : Transformations ConcreteTwoCategory.cat.{u, v}) : C.forget = C := rfl

/-- **The data under a dicategory object are a dicategory object of categories.** -/
theorem exists_dicategory_forget {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    ∃ D : Dicategory ConcreteTwoCategory.cat.{u, v},
      D.toTransformations = C.toTransformations.forget :=
  ⟨C.forget, rfl⟩

/-- **Forgetting keeps the categories of cells with their sources and targets.** -/
theorem forget_cells {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget.toCells
    let E := C.toCells
    D.C₀ = forgetObj E.C₀ ∧ D.C₁ = forgetObj E.C₁ ∧ D.C₂ = forgetObj E.C₂ ∧
      D.s₀ = forgetHom E.s₀ ∧ D.t₀ = forgetHom E.t₀ ∧ D.s₁ = forgetHom E.s₁ ∧
      D.t₁ = forgetHom E.t₁ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Forgetting keeps the structure functors.** -/
theorem forget_toFunctor {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget.toOperations
    let E := C.toOperations
    D.id₁ = forgetHom E.id₁ ∧ D.id₂ = forgetHom E.id₂ ∧ D.hcomp = forgetHom E.hcomp ∧
      D.vcomp = forgetHom E.vcomp ∧ D.whiskerR = forgetHom E.whiskerR ∧
      D.whiskerL = forgetHom E.whiskerL ∧ D.leftId = forgetHom E.leftId ∧
      D.rightId = forgetHom E.rightId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Forgetting keeps the isomorphisms for associativity.** -/
theorem forget_associators {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget
    D.vassoc = C.vassoc ∧ D.hassoc = C.hassoc ∧ D.whiskerAssocR = C.whiskerAssocR ∧
      D.whiskerAssocL = C.whiskerAssocL ∧ D.whiskerAssocM = C.whiskerAssocM :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Forgetting keeps the isomorphisms for exchange.** -/
theorem forget_exchanges {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget
    D.switch = C.switch ∧ D.passL = C.passL ∧ D.passR = C.passR ∧ D.swap = C.swap :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Forgetting keeps the isomorphisms that whisker an identity.** -/
theorem forget_expansions {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget
    D.expandR = C.expandR ∧ D.expandL = C.expandL ∧ D.idExpandL = C.idExpandL ∧
      D.idExpandR = C.idExpandR :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Forgetting keeps the isomorphisms that compose with an identity.** -/
theorem forget_unitors {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget
    D.topId = C.topId ∧ D.bottomId = C.bottomId ∧ D.flip = C.flip :=
  ⟨rfl, rfl, rfl⟩

/-- **Forgetting keeps the isomorphisms that whisker a vertical composite.** -/
theorem forget_dewhiskers {K : ConcreteTwoCategory.{u, v}} (C : Transformations K) :
    let D := C.forget
    D.dewhiskerR = C.dewhiskerR ∧ D.dewhiskerL = C.dewhiskerL :=
  ⟨rfl, rfl⟩

/-! ### Data in symmetric monoidal categories -/

section SymmetricMonoidal

open FurtherNotions ConcreteTwoCategory StatementNotions

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)
  (e : Q →* M) (he : ∀ q, r (e q) 1)

/-- **In the data of pairs of elements of one degree, a 1-morphism joins two elements if and only if
their degrees agree.** -/
theorem nonempty_oneCell_graded (a b : N) :
    Nonempty ((Graded.transformations d r e he).forget.OneCell ⟨a⟩ ⟨b⟩) ↔ d a = d b :=
  ⟨fun ⟨⟨D, hs, ht⟩⟩ => by
    obtain rfl : D.val.src = a := congrArg DegreeCategory.val hs
    obtain rfl : D.val.tgt = b := congrArg DegreeCategory.val ht
    exact D.val.deg_eq, fun h => ⟨⟨⟨⟨a, b, 1, h⟩⟩, rfl, rfl⟩⟩⟩

/-- **The ends of a 1-morphism are met exactly, not up to isomorphism**: with one weight only, there
is at most one 1-morphism from an element to another, however many elements have their degree. -/
theorem subsingleton_oneCell_graded [Subsingleton M] (a b : N) :
    Subsingleton ((Graded.transformations d r e he).forget.OneCell ⟨a⟩ ⟨b⟩) :=
  ⟨fun ⟨_, hs, ht⟩ ⟨_, hs', ht'⟩ => Subtype.ext (DegreeCategory.ext (Graded.Arrow.ext
    (congrArg DegreeCategory.val (hs.trans hs'.symm))
    (congrArg DegreeCategory.val (ht.trans ht'.symm)) (Subsingleton.elim _ _)))⟩

/-- **A 2-morphism joins two such pairs with the same ends if and only if their weights are
congruent.** -/
theorem nonempty_twoCell_graded (a b : N) (h : d a = d b) (m n : M) :
    Nonempty ((Graded.transformations d r e he).forget.TwoCell ⟨⟨a, b, m, h⟩⟩ ⟨⟨a, b, n, h⟩⟩) ↔
      r m n :=
  ⟨fun ⟨⟨k, hs, ht⟩⟩ => by
    obtain rfl : k.val.top.weight = m := congrArg (fun D => D.val.weight) hs
    obtain rfl : k.val.weight = n := congrArg (fun D => D.val.weight) ht
    exact k.val.rel, fun w => ⟨⟨⟨⟨⟨a, b, m, h⟩, n, w⟩⟩, rfl, rfl⟩⟩⟩

/-- **Every homomorphism of monoids comes from data in symmetric monoidal categories**: with the
structure forgotten, the 0-cells are the elements of the monoid, and a 1-morphism joins two of them
if and only if their images agree. -/
theorem exists_nonempty_oneCell_iff (d : N →* Q) :
    ∃ (C : Transformations smc.{0, 0}) (p : N ≃ C.forget.C₀.carrier),
      ∀ a b, Nonempty (C.forget.OneCell (p a) (p b)) ↔ d a = d b :=
  ⟨Graded.transformations d ⊤ (1 : Q →* Q) fun _ => trivial, ⟨fun a => ⟨a⟩, fun a => a.val,
    fun _ => rfl, fun _ => rfl⟩, nonempty_oneCell_graded d _ _ _⟩

/-- **Of an ordered commutative monoid, forgetting keeps the order**: a 1-morphism leads from one
element to another if and only if the second is larger or equal. -/
theorem nonempty_oneCell_orderedPairs (N : Type) [CommMonoid N] [PartialOrder N]
    [IsOrderedMonoid N] (a b : N) :
    Nonempty ((OrderedPairs.transformations N).forget.OneCell ⟨a⟩ ⟨b⟩) ↔ a ≤ b :=
  ⟨fun ⟨⟨D, hs, ht⟩⟩ => (congrArg DegreeCategory.val hs).symm.trans_le
    (D.val.2.trans_eq (congrArg DegreeCategory.val ht)), fun h => ⟨⟨⟨⟨(a, b), h⟩⟩, rfl, rfl⟩⟩⟩

/-- **Some marked numbers form a chain of 3-morphisms in the order of the numbers.** -/
theorem exists_chain_markedNumbers :
    ∃ p : ℕ → (MarkedNumber.transformations (· && ·)).forget.C₂.carrier, ∀ m n,
      Nonempty ((MarkedNumber.transformations (· && ·)).forget.ThreeCell (p m) (p n)) ↔ m ≤ n :=
  ⟨fun n => (⟨n, false⟩ : MarkedNumber), fun _ _ => ⟨fun ⟨f⟩ => f.1.down, fun h =>
    ⟨⟨⟨h⟩, MarkedNumber.isEqToHom_point _, MarkedNumber.isEqToHom_point _⟩⟩⟩⟩

/-- **Marked numbers that are isomorphic but have different marks stay two 2-cells.** -/
theorem exists_ne_forget :
    ∃ x y : (MarkedNumber.transformations (· && ·)).forget.C₂.carrier,
      Nonempty (x ≅ y) ∧ x ≠ y :=
  ⟨(⟨0, false⟩ : MarkedNumber), (⟨0, true⟩ : MarkedNumber), ⟨MarkedNumber.iso rfl⟩,
    fun h => Bool.false_ne_true (congrArg MarkedNumber.mark h)⟩

/-- **The 3-morphism from zero to one stays, and has no inverse.** -/
theorem exists_not_isIso_forget :
    ∃ (x y : (MarkedNumber.transformations (· && ·)).forget.C₂.carrier) (f : x ⟶ y),
      ¬ IsIso f :=
  ⟨(⟨0, false⟩ : MarkedNumber), (⟨1, false⟩ : MarkedNumber), ⟨Nat.zero_le 1⟩,
    fun h => absurd (show 1 ≤ 0 from h.out.choose.down) (by decide)⟩

/-- **Some data in symmetric monoidal categories keep, with the structure forgotten, two isomorphic
2-cells that differ and a 3-morphism without an inverse.** -/
theorem exists_ne_and_not_isIso_forget :
    ∃ C : Transformations smc.{0, 0}, (∃ x y : C.forget.C₂.carrier, Nonempty (x ≅ y) ∧ x ≠ y) ∧
      ∃ (x y : C.forget.C₂.carrier) (f : x ⟶ y), ¬ IsIso f :=
  ⟨_, exists_ne_forget, exists_not_isIso_forget⟩

/-- **Forgetting loses the tensor product**: marked numbers with two rules for the marks of tensor
products have the same underlying data. -/
theorem exists_forget_eq_of_ne :
    ∃ C D : Transformations smc.{0, 0}, C.forget = D.forget ∧ C ≠ D := by
  refine ⟨MarkedNumber.transformations (fun a _ => a), MarkedNumber.transformations (· && ·),
    rfl, fun w => ?_⟩
  have hc : ∀ x y : (MarkedNumber.transformations (· && ·)).C₂.carrier,
      (MarkedNumber.transformations (· && ·)).C₂.str.monoidal.tensorObj x y =
        (MarkedNumber.transformations (· && ·)).C₂.str.monoidal.tensorObj y x := fun x y =>
    MarkedNumber.ext (Nat.add_comm _ _) (Bool.and_comm _ _)
  rw [← w] at hc
  exact Bool.false_ne_true (congrArg MarkedNumber.mark (hc (⟨0, false⟩ : MarkedNumber)
    (⟨0, true⟩ : MarkedNumber)))

end SymmetricMonoidal

/-! ### Arrows with ends and labels -/

open ConcreteTwoCategory BraidedDicategory

/-- Two points. -/
abbrev ends : cat.{0, 0}.Obj := ⟨Discrete Bool, PUnit.unit⟩

/-- Arrows between two points, each with one of two labels. -/
abbrev arrows : cat.{0, 0}.Obj := ⟨Discrete (Bool × Bool × Bool), PUnit.unit⟩

/-- Pairs of arrows with the same ends. -/
abbrev parallels : cat.{0, 0}.Obj := ⟨Discrete (Bool × Bool × Bool × Bool), PUnit.unit⟩

/-- A map of sets as a morphism of discrete categories. -/
abbrev ofMap {X Y : Type} (f : X → Y) :
    (⟨Discrete X, PUnit.unit⟩ : cat.{0, 0}.Obj) ⟶ ⟨Discrete Y, PUnit.unit⟩ :=
  ⟨Discrete.functor fun x => ⟨f x⟩, PUnit.unit⟩

/-- Points, arrows and parallel pairs of arrows as cells. -/
def arrowCells : Cells cat.{0, 0} where
  C₀ := ends
  C₁ := arrows
  C₂ := parallels
  s₀ := ofMap fun x => x.1
  t₀ := ofMap fun x => x.2.1
  s₁ := ofMap fun x => (x.1, x.2.1, x.2.2.1)
  t₁ := ofMap fun x => (x.1, x.2.1, x.2.2.2)
  target_source := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  target_target := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete Bool) f)
  isIso₁ f := inferInstanceAs (IsIso (C := Discrete (Bool × Bool × Bool)) f)
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- An arrow with the label `l`. -/
abbrev arrow (a b l : Bool) : arrowCells.C₁.carrier :=
  (⟨(a, b, l)⟩ : Discrete (Bool × Bool × Bool))

/-- **The 1-morphisms between two points are the two arrows from the first to the second.** -/
theorem oneCell_arrows (a b : Bool) :
    (∀ l, ∃ x : arrowCells.OneCell ⟨a⟩ ⟨b⟩, x.1 = arrow a b l) ∧
      ∀ x : arrowCells.OneCell ⟨a⟩ ⟨b⟩, ∃ l, x.1 = arrow a b l := by
  refine ⟨fun l => ⟨⟨arrow a b l, rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨⟨a', b', l⟩⟩, ha, hb⟩
  obtain rfl : a' = a := congrArg Discrete.as ha
  obtain rfl : b' = b := congrArg Discrete.as hb
  exact ⟨l, rfl⟩

/-- **A 2-morphism from one arrow to another is their pair**, so their ends agree. -/
theorem twoCell_arrows (a b a' b' l l' : Bool) :
    ((∃ x : arrowCells.TwoCell (arrow a b l) (arrow a' b' l'), x.1 = ⟨(a, b, l, l')⟩) ↔
        a = a' ∧ b = b') ∧
      Subsingleton (arrowCells.TwoCell (arrow a b l) (arrow a' b' l')) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_⟩⟩
  · rintro ⟨⟨x, hs, ht⟩, rfl⟩
    have h := congrArg Discrete.as ht
    exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨⟨(a, b, l, l')⟩, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨c, d, m, m'⟩⟩, hs, ht⟩ ⟨⟨⟨c', d', k, k'⟩⟩, hs', ht'⟩
    have h : (c, d, m) = (c', d', k) :=
      (congrArg Discrete.as hs).trans (congrArg Discrete.as hs').symm
    have h' : (c, d, m') = (c', d', k') :=
      (congrArg Discrete.as ht).trans (congrArg Discrete.as ht').symm
    cases h
    cases h'
    rfl

/-- One arrow from the first of two points to the second, as cells. -/
def edgeCells : Cells cat.{0, 0} where
  C₀ := ends
  C₁ := ⟨Discrete Unit, PUnit.unit⟩
  C₂ := ⟨Discrete Unit, PUnit.unit⟩
  s₀ := ofMap fun _ => false
  t₀ := ofMap fun _ => true
  s₁ := ofMap fun x => x
  t₁ := ofMap fun x => x
  target_source := rfl
  target_target := rfl
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete Bool) f)
  isIso₁ f := inferInstanceAs (IsIso (C := Discrete Unit) f)
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **The arrow is a 1-morphism from the first point to the second, none goes back.** -/
theorem oneCell_edge :
    Nonempty (edgeCells.OneCell ⟨false⟩ ⟨true⟩) ∧ IsEmpty (edgeCells.OneCell ⟨true⟩ ⟨false⟩) :=
  ⟨⟨⟨⟨()⟩, rfl, rfl⟩⟩, ⟨fun x => Bool.false_ne_true (congrArg Discrete.as x.2.1)⟩⟩

/-- Two arrows from a point to itself and one 2-cell, from the first arrow to the second. -/
def oneWay : Cells cat.{0, 0} where
  C₀ := ⟨Discrete Unit, PUnit.unit⟩
  C₁ := ends
  C₂ := ⟨Discrete Unit, PUnit.unit⟩
  s₀ := ofMap fun _ => ()
  t₀ := ofMap fun _ => ()
  s₁ := ofMap fun _ => false
  t₁ := ofMap fun _ => true
  target_source := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  target_target := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete Unit) f)
  isIso₁ f := inferInstanceAs (IsIso (C := Discrete Bool) f)
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, Discrete.ext rfl, Discrete.ext rfl,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **A 2-morphism leads from its source to its target**, and not back. -/
theorem twoCell_oneWay :
    Nonempty (oneWay.TwoCell ⟨false⟩ ⟨true⟩) ∧ IsEmpty (oneWay.TwoCell ⟨true⟩ ⟨false⟩) :=
  ⟨⟨⟨⟨()⟩, rfl, rfl⟩⟩, ⟨fun x => Bool.false_ne_true (congrArg Discrete.as x.2.1)⟩⟩

/-- **At most one 2-morphism joins two arrows.** -/
theorem twoCell_subsingleton (a b a' b' l l' : Bool) :
    Subsingleton (arrowCells.TwoCell (arrow a b l) (arrow a' b' l')) :=
  (twoCell_arrows a b a' b' l l').2

section Ends

variable {K : ConcreteTwoCategory.{u, v}} {C : Cells K}

/-- **Two 1-cells joined by a 2-morphism have the same ends.** -/
theorem ends_eq_of_twoCell {D E : C.C₁.carrier} (h : C.TwoCell D E) :
    C.s₀.toFunctor.obj D = C.s₀.toFunctor.obj E ∧ C.t₀.toFunctor.obj D = C.t₀.toFunctor.obj E := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨(Functor.congr_obj (congrArg Hom.toFunctor C.target_source) x).symm,
    (Functor.congr_obj (congrArg Hom.toFunctor C.target_target) x).symm⟩

/-- **Two 2-cells joined by a 3-morphism have the same ends.** -/
theorem ends_eq_of_threeCell {h k : C.C₂.carrier} (f : C.ThreeCell h k) :
    C.s₁.toFunctor.obj h = C.s₁.toFunctor.obj k ∧ C.t₁.toFunctor.obj h = C.t₁.toFunctor.obj k :=
  ⟨f.2.1.eq, f.2.2.eq⟩

/-- **The composition of 3-morphisms is associative.** -/
theorem threeCell_comp_assoc {h k l m : C.C₂.carrier} (f : C.ThreeCell h k) (g : C.ThreeCell k l)
    (e : C.ThreeCell l m) : (f.comp g).comp e = f.comp (g.comp e) :=
  Subtype.ext (Category.assoc _ _ _)

end Ends

/-! ### Morphisms over identities -/

/-- The category with one object and one morphism. -/
abbrev singlePoint : cat.{0, 0}.Obj := ⟨Discrete PUnit, PUnit.unit⟩

/-- The functor to it. -/
abbrev toSinglePoint (X : cat.{0, 0}.Obj) : X ⟶ singlePoint :=
  ⟨(Functor.const _).obj ⟨⟨⟩⟩, PUnit.unit⟩

/-- The two signs as a category with one object. -/
abbrev Signs : Type := SingleObj (Multiplicative (ZMod 2))

/-- The sign minus one. -/
abbrev minus :
    SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2)) :=
  Multiplicative.ofAdd (1 : ZMod 2)

/-- One point, signs and pairs of signs as cells. -/
def pairCells : Cells cat.{0, 0} where
  C₀ := singlePoint
  C₁ := ⟨Signs, PUnit.unit⟩
  C₂ := ⟨Signs × Signs, PUnit.unit⟩
  s₀ := toSinglePoint _
  t₀ := toSinglePoint _
  s₁ := ⟨CategoryTheory.Prod.fst _ _, PUnit.unit⟩
  t₁ := ⟨CategoryTheory.Prod.snd _ _, PUnit.unit⟩
  target_source := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  target_target := cat_hom_ext
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete PUnit) f)
  isIso₁ f := IsGroupoid.all_isIso (C := Signs) f
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ _ D E φ ψ _ _ := ⟨(D, E), φ.prod ψ, rfl, rfl, Category.comp_id _, Category.comp_id _⟩

/-- **In one point and one arrow every morphism is a 3-morphism.** -/
theorem threeCell_braided (M : Type) [Category.{0} M] (h k : M) (f : h ⟶ k) :
    ∃ x : (cells M).ThreeCell h k, x.1 = f :=
  ⟨⟨f, isEqToHom_point _, isEqToHom_point _⟩, rfl⟩

/-- **3-morphisms have a direction**: one leads from the smaller of two numbers to the larger, none
leads back. -/
theorem threeCell_order : Nonempty ((cells (Fin 2)).ThreeCell (0 : Fin 2) (1 : Fin 2)) ∧
    IsEmpty ((cells (Fin 2)).ThreeCell (1 : Fin 2) (0 : Fin 2)) :=
  ⟨⟨homOfLE (Fin.zero_le (1 : Fin 2)), isEqToHom_point _, isEqToHom_point _⟩,
    ⟨fun x => absurd (leOfHom (X := Fin 2) x.1) (by decide)⟩⟩

/-- **Every category is the category of 2-cells of some cells, with all its morphisms as
3-morphisms.** -/
theorem exists_threeCell_of_category (M : Type) [Category.{0} M] :
    ∃ (C : Cells cat.{0, 0}) (F : M ≌ C.C₂.carrier),
      ∀ h k (f : F.functor.obj h ⟶ F.functor.obj k), ∃ x : C.ThreeCell _ _, x.1 = f :=
  ⟨cells M, CategoryTheory.Equivalence.refl, threeCell_braided M⟩

/-- **In some cells a 3-morphism leads from one 2-cell to another, and none leads back.** -/
theorem exists_threeCell_one_way :
    ∃ (C : Cells cat.{0, 0}) (h k : C.C₂.carrier),
      Nonempty (C.ThreeCell h k) ∧ IsEmpty (C.ThreeCell k h) :=
  ⟨_, _, _, threeCell_order⟩

/-- **A 3-morphism of pairs is the identity in both members.** -/
theorem threeCell_pairs (a b : Signs) (f : (a, b) ⟶ (a, b)) :
    (∃ x : pairCells.ThreeCell (a, b) (a, b), x.1 = f) ↔ f = 𝟙 (a, b) := by
  constructor
  · rintro ⟨⟨g, ⟨e, he⟩, ⟨e', he'⟩⟩, rfl⟩
    exact Prod.ext (he.trans (eqToHom_refl _ e)) (he'.trans (eqToHom_refl _ e'))
  · rintro rfl
    exact ⟨⟨𝟙 _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩

/-- **A pair of signs has one endomorphism over identities.** -/
theorem threeCell_subsingleton (a b : Signs) : Subsingleton (pairCells.ThreeCell (a, b) (a, b)) :=
  ⟨fun x y => Subtype.ext (((threeCell_pairs a b x.1).1 ⟨x, rfl⟩).trans
    ((threeCell_pairs a b y.1).1 ⟨y, rfl⟩).symm)⟩

/-- **3-morphisms compose as morphisms**: two signs minus one give one. -/
theorem threeCell_comp_signs
    (f g : (cells Signs).ThreeCell (SingleObj.star _) (SingleObj.star _))
    (hf : f.1 = minus) (hg : g.1 = minus) : (f.comp g).1 = 𝟙 _ := by
  show f.1 ≫ g.1 = 𝟙 _
  rw [hf, hg]
  exact (show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) :
      Multiplicative (ZMod 2)) = (1 : Multiplicative (ZMod 2)) by decide)

/-- **Forgetting keeps the braiding of a braided monoidal category.** -/
theorem forget_switch (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]
    (h k : M) :
    (transformations M).forget.switch h k rfl = BraidedCategory.braiding (C := M) h k :=
  rfl

end FieldTheoryResults.DicategoryForgetTests

end
