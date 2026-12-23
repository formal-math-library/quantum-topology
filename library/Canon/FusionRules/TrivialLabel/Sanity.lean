import Canon.FusionRules.TangleWord.Sanity
import Canon.FusionRules.TrivialLabel
import Canon.Lemmas.FusionRules.GroupHomSystem
import Canon.Lemmas.FusionRules.TangleWeight
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for the trivial label axiom

* Removing ribbons: a word none of whose ribbons is marked keeps its simple tangles.
* Weights: the word without its marked ribbons has the weight of the word for the function that is
  `1` at every crossing of a marked ribbon.
-/

namespace FusionRules

namespace TrivialLabelSanity

open scoped DirectSum TensorProduct

open TangleWordSanity DeletesTrivialLabel

universe u v w

variable {k : Type w} [Field k]

/-! ### The lines of a commutative group -/

section Weight

variable {M : Type u} {dual : M → M}

/-- The weight of an elementary tangle without its marked strands, `1` if a strand is marked,
is its weight for the function that is `1` when one of the two labels is the mark. -/
theorem weight_eraseLetter (β : M → M → k) (g : TangleLetter (Option M)) :
    ((eraseLetter g).map (TangleLetter.weight β)).getD 1 =
      g.weight fun a b => a.elim 1 fun a => b.elim 1 fun b => β a b := by
  rcases g with ⟨_ | a, _ | b⟩ | ⟨_ | a, _ | b⟩ | (_ | a) | (_ | a) <;>
    first | rfl | exact inv_one.symm

/-- The weight of a word without its marked ribbons is the weight of the word for the function
that is `1` when one of the two labels is the mark. -/
theorem weight_erase (β : M → M → k) {r r' : List (Option M)}
    (D : TangleWord (Option.map dual) r r') :
    (erase D).weight β = D.weight fun a b => a.elim 1 fun a => b.elim 1 fun b => β a b := by
  obtain ⟨l, hl⟩ := D
  change ((l.filterMap fun t => (eraseLetter t.2.1).map fun g =>
    (t.1.reduceOption, g, t.2.2.reduceOption)).map fun t => t.2.1.weight β).prod =
      (l.map fun t => t.2.1.weight fun a b => a.elim 1 fun a => b.elim 1 fun b => β a b).prod
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨p, g, s⟩ := t
    rw [List.map_cons, List.prod_cons, ← ih, ← weight_eraseLetter β g]
    cases hc : eraseLetter g with
    | none =>
      rw [List.filterMap_cons_none (by simp [hc])]
      exact (one_mul _).symm
    | some g' =>
      rw [List.filterMap_cons_some (b := (p.reduceOption, g', s.reduceOption)) (by simp [hc]),
        List.map_cons, List.prod_cons]
      rfl

theorem reduceOption_map_some (p : List M) : (p.map some).reduceOption = p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]

/-- Removing the marked ribbons of a word none of whose ribbons is marked gives back the simple
tangles of the word. -/
theorem erase_map_some {r r' : List M} (w : TangleWord dual r r') :
    (erase (w.map some fun _ => rfl : TangleWord (Option.map dual) _ _)).1 = w.1 := by
  obtain ⟨l, hl⟩ := w
  change (l.map fun t => (t.1.map some, t.2.1.map some, t.2.2.map some)).filterMap
    (fun t => (eraseLetter t.2.1).map fun g => (t.1.reduceOption, g, t.2.2.reduceOption)) = l
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨p, g, s⟩ := t
    have hg : eraseLetter (g.map some) = some g := by
      rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a <;> rfl
    rw [List.map_cons, List.filterMap_cons_some (b := (p, g, s))
      (by simp [hg, reduceOption_map_some]), ih]

/-- Removing the marked ribbons of a word none of whose ribbons is marked keeps the simple
tangles of the word, in their places, and its crossings. -/
theorem shape_erase_map_some {r r' : List M} (w : TangleWord dual r r') :
    shape (erase (w.map some fun _ => rfl : TangleWord (Option.map dual) _ _)) = shape w ∧
      writhe (erase (w.map some fun _ => rfl : TangleWord (Option.map dual) _ _)) = writhe w :=
  ⟨by
    change (erase _).1.map _ = w.1.map _
    rw [erase_map_some], by
    change ((erase _).1.map _).sum = (w.1.map _).sum
    rw [erase_map_some]⟩

end Weight

section Group

variable {G : Type} [CommGroup G]

theorem getD_map_inv (a : Option G) :
    (Option.map (fun a : G => a⁻¹) a).getD 1 = (a.getD 1)⁻¹ := by
  cases a <;> simp

end Group

end TrivialLabelSanity

end FusionRules
