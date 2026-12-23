import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The diagram of edge cocycles of an abelian group

For an abelian group `A` the edge cocycles of a simplex `⦋N⦌` with values in `A` form an abelian
group, isomorphic by restriction to the spine to `A ^ N`. Read as categories with one object they
form a diagram over labelled simplices whose spine functors are equivalences; the bicategory of
this diagram has one 1-morphism between any two labels and the elements of `A` as 2-morphisms.

## Main definitions and results

* `CobordismLurie.CochainDiagram.cocycles A N`: the edge cocycles.
* `CobordismLurie.CochainDiagram.diagram A O`: the diagram.
* `CobordismLurie.CochainDiagram.bijective_steps`: a cocycle is a family of values on the spine.
-/

open CategoryTheory

namespace CobordismLurie.CochainDiagram

variable (A : Type) [AddCommGroup A]

/-- The edge cocycles of `⦋N⦌`: the values at the pairs of vertices that add up along triples. -/
def cocycles (N : ℕ) : AddSubgroup (Fin (N + 1) → Fin (N + 1) → A) where
  carrier := {d | ∀ i j k, d i j + d j k = d i k}
  zero_mem' := fun _ _ _ => add_zero 0
  add_mem' := fun {d d'} h h' i j k => by
    simp only [Pi.add_apply]
    rw [← h i j k, ← h' i j k]
    abel
  neg_mem' := fun {d} h i j k => by
    simp only [Pi.neg_apply]
    rw [← h i j k]
    abel

variable {A}

/-- The values of a cocycle on the spine. -/
def steps {N : ℕ} (d : cocycles A N) : Fin N → A := fun i => d.1 i.castSucc i.succ

/-- A cocycle is a family of values on the spine. -/
theorem bijective_steps (N : ℕ) : Function.Bijective (steps (A := A) (N := N)) := by
  refine ⟨fun d d' h => ?_, fun v => ?_⟩
  · have h0 : ∀ i : Fin (N + 1), d.1 0 i = d'.1 0 i := fun i => by
      induction i using Fin.induction with
      | zero =>
        have e := d.2 0 0 0
        have e' := d'.2 0 0 0
        rw [add_eq_left.mp e, add_eq_left.mp e']
      | succ j ih =>
        rw [← d.2 0 j.castSucc j.succ, ← d'.2 0 j.castSucc j.succ, ih]
        exact congrArg (d'.1 0 j.castSucc + ·) (congrFun h j)
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have e := d.2 0 i j
    rw [h0 i, h0 j, ← d'.2 0 i j] at e
    exact add_left_cancel e
  · refine ⟨⟨fun i j => Fin.partialSum v j - Fin.partialSum v i,
      fun _ _ _ => sub_add_sub_cancel' _ _ _⟩,
      funext fun i => ?_⟩
    show Fin.partialSum v i.succ - Fin.partialSum v i.castSucc = v i
    rw [Fin.partialSum_succ]
    abel

variable (A)

/-- Restriction of cocycles along a map of vertices. -/
def restrict {M N : ℕ} (φ : Fin (M + 1) → Fin (N + 1)) : cocycles A N →+ cocycles A M where
  toFun d := ⟨fun i j => d.1 (φ i) (φ j), fun i j k => d.2 (φ i) (φ j) (φ k)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The diagram of groups of edge cocycles, each as a category with one object. -/
def diagram (O : Type) : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0} where
  obj s := Cat.of (SingleObj (Multiplicative (cocycles A s.unop.len)))
  map f :=
    (MonoidHom.toFunctor (AddMonoidHom.toMultiplicative
      (restrict A f.unop.1.toOrderHom))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The spine functors of the diagram are equivalences. -/
theorem isEquivalence_spine (O : Type) (s : LabelledSimplex O) :
    (Functor.pi' fun i : Fin s.len =>
      ((diagram A O).map (s.spineEdge i).op).toFunctor).IsEquivalence := by
  refine { faithful := ⟨fun {p q d d'} h => ?_⟩, full := ⟨fun {p q} v => ?_⟩,
           essSurj := ⟨fun v =>
             ⟨SingleObj.star (Multiplicative (cocycles A s.len)),
               ⟨eqToIso (funext fun _ => rfl)⟩⟩⟩ }
  · refine (bijective_steps s.len).1 (funext fun i => ?_)
    exact congrFun (congrFun (congrArg Subtype.val (congrFun h i)) 0) 1
  · obtain ⟨d, hd⟩ := (bijective_steps s.len).2
      (fun i => (Subtype.val (Multiplicative.toAdd (v i)) : _ → _ → A) 0 1)
    refine ⟨d, funext fun i => (bijective_steps 1).1 (funext fun k => ?_)⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact congrFun hd i

end CobordismLurie.CochainDiagram
