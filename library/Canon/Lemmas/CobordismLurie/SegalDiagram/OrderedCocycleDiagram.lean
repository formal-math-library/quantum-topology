import Canon.Lemmas.CobordismLurie.SegalDiagram.CochainDiagram
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The diagram of ordered cocycles of an ordered abelian group

For a partially ordered abelian group `A` the edge cocycles of a simplex are ordered by their
values on the pairs `i ≤ j`; this is the order on their values along the spine. Read as thin
categories they form a diagram over labelled simplices whose spine functors are equivalences. A
2-morphism of the bicategory of this diagram is an inequality, so it has a direction and need not
be invertible.

## Main definitions and results

* `CobordismLurie.OrderedCocycleDiagram.diagram A O`: the diagram.
* `CobordismLurie.OrderedCocycleDiagram.isEquivalence_spine`: its spine functors are equivalences.
* `CobordismLurie.OrderedCocycleDiagram.value`: the value of a cocycle of an edge.
-/

open CategoryTheory Opposite

namespace CobordismLurie.OrderedCocycleDiagram

variable (A : Type) [AddCommGroup A] [PartialOrder A]

/-- The edge cocycles of `⦋N⦌` with values in an ordered group. -/
structure Cocycle (N : ℕ) : Type where
  /-- The values at the pairs of vertices. -/
  val : CochainDiagram.cocycles A N

/-- Cocycles are compared on the pairs `i ≤ j`. -/
instance (N : ℕ) : Preorder (Cocycle A N) where
  le x y := ∀ i j, i ≤ j → x.val.1 i j ≤ y.val.1 i j
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h h' i j hij := (h i j hij).trans (h' i j hij)

/-- Two arrows between cocycles are equal. -/
theorem hom_ext {N : ℕ} {x y : Cocycle A N} (f g : x ⟶ y) : f = g := Subsingleton.elim f g

/-- An inequality of cocycles as an arrow. -/
def homOfLe {N : ℕ} {x y : Cocycle A N} (h : x ≤ y) : x ⟶ y := homOfLE h

/-- An arrow of cocycles is an inequality. -/
theorem leOfArrow {N : ℕ} {x y : Cocycle A N} (f : x ⟶ y) : x ≤ y := leOfHom f

variable [IsOrderedAddMonoid A]

/-- Inequalities along the spine give inequalities at all pairs `i ≤ j`. -/
theorem le_of_steps {N : ℕ} {x y : Cocycle A N}
    (h : ∀ k : Fin N, x.val.1 k.castSucc k.succ ≤ y.val.1 k.castSucc k.succ) : x ≤ y := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
    rw [add_eq_left.mp (x.val.2 0 0 0), add_eq_left.mp (y.val.2 0 0 0)]
  | succ k ih =>
    rcases hij.lt_or_eq with hlt | rfl
    · have hk : i ≤ k.castSucc := by simpa [Fin.le_castSucc_iff] using hlt
      rw [← x.val.2 i k.castSucc k.succ, ← y.val.2 i k.castSucc k.succ]
      exact add_le_add (ih hk) (h k)
    · rw [add_eq_left.mp (x.val.2 k.succ k.succ k.succ),
        add_eq_left.mp (y.val.2 k.succ k.succ k.succ)]

omit [IsOrderedAddMonoid A] in
/-- Restriction along a map of vertices is monotone. -/
theorem monotone_restrict {M N : ℕ} (φ : Fin (M + 1) →o Fin (N + 1)) :
    Monotone fun x : Cocycle A N => (⟨CochainDiagram.restrict A φ x.val⟩ : Cocycle A M) :=
  fun _ _ h _ _ hij => h _ _ (φ.monotone hij)

/-- The diagram of the ordered cocycles, each a thin category. -/
def diagram (O : Type) : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0} where
  obj s := Cat.of (Cocycle A s.unop.len)
  map f := (monotone_restrict A f.unop.1.toOrderHom).functor.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The spine functors of the diagram are equivalences. -/
theorem isEquivalence_spine (O : Type) (s : LabelledSimplex O) :
    (Functor.pi' fun i : Fin s.len =>
      ((diagram A O).map (s.spineEdge i).op).toFunctor).IsEquivalence := by
  refine { faithful := ⟨fun {p q} => fun {d d'} _ =>
             hom_ext A d d'⟩,
           full := ⟨fun {p q} v => ?_⟩, essSurj := ⟨fun v => ?_⟩ }
  · exact ⟨homOfLe A (le_of_steps A fun k => leOfArrow A (v k) (0 : Fin 2) 1 (Fin.zero_le _)),
      funext fun k => hom_ext A _ _⟩
  · obtain ⟨d, hd⟩ := (CochainDiagram.bijective_steps (A := A) s.len).2
      fun k => (v k).val.1 (0 : Fin 2) 1
    refine ⟨(⟨d⟩ : Cocycle A s.len), ⟨Pi.isoMk fun k =>
      { hom := homOfLe A (le_of_steps A fun m => ?_)
        inv := homOfLe A (le_of_steps A fun m => ?_)
        hom_inv_id := hom_ext A _ _
        inv_hom_id := hom_ext A _ _ }⟩⟩
    · obtain rfl : m = 0 := Subsingleton.elim _ _
      exact (congrFun hd k).le
    · obtain rfl : m = 0 := Subsingleton.elim _ _
      exact (congrFun hd k).ge

variable {A} {O : Type}

/-- The value of an ordered cocycle of an edge. -/
def value {a b : O} (f : (diagram A O).obj (op (LabelledSimplex.pair a b))) : A :=
  (f : Cocycle A 1).val.1 0 1

/-- Between two cocycles of an edge there is an arrow exactly along their values. -/
theorem nonempty_hom_iff {a b : O} (f g : (diagram A O).obj (op (LabelledSimplex.pair a b))) :
    Nonempty (f ⟶ g) ↔ value f ≤ value g :=
  ⟨fun ⟨u⟩ => leOfArrow A (N := 1) u 0 1 (Fin.zero_le _),
    fun h => ⟨homOfLe A (N := 1) (le_of_steps A fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact h)⟩⟩

end CobordismLurie.OrderedCocycleDiagram
