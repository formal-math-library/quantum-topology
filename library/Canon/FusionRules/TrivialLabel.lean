import Canon.FusionRules.HomSystem
import Canon.FusionRules.TangleWord
import Mathlib.Data.List.ReduceOption

/-!
# The trivial label axiom

A reduced tangle functor for a set of labels `L` with a trivial label `1` consists of a Hom
system `W` for `L` and of linear maps `[t]^x : W^x_{l₁} → W^x_{l₂}`, one for every label `x` and
every ribbon tangle `t` with labelled ribbons, where `l₁` and `l₂` are the rows of labels of the
ends of `t` below and above. The trivial label axiom says that ribbons labelled `1` can be
removed from a tangle without changing its value, once the spaces of the rows with and without
the ends of the removed ribbons are identified by the Hom system. The axiom itself is not declared;
this file removes the ribbons.

## Main definitions

* `FusionRules.DeletesTrivialLabel.erase`: a word of elementary tangles, some of whose ribbons
  are marked, without its marked ribbons.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe u v w

namespace DeletesTrivialLabel

section Erase

variable {M : Type u} {dual : M → M}

/-- An elementary tangle some of whose strands are marked, the label `none` being the mark,
without its marked strands: the elementary tangle itself if no strand is marked, and no
elementary tangle otherwise. -/
def eraseLetter : TangleLetter (Option M) → Option (TangleLetter M)
  | .crossing (some a) (some b) => some (.crossing a b)
  | .crossingInv (some a) (some b) => some (.crossingInv a b)
  | .cup (some a) => some (.cup a)
  | .cap (some a) => some (.cap a)
  | _ => none

/-- The rows of ends of an elementary tangle without its marked strands are its rows without
their marked ends, for the involution `Option.map dual` that keeps the mark; if a strand is
marked, the two rows without their marked ends are equal. -/
theorem eraseLetter_rows (g : TangleLetter (Option M)) :
    match eraseLetter g with
    | some g' => (g.bottom (Option.map dual)).reduceOption = g'.bottom dual ∧
      (g.top (Option.map dual)).reduceOption = g'.top dual
    | none =>
      (g.bottom (Option.map dual)).reduceOption = (g.top (Option.map dual)).reduceOption := by
  rcases g with ⟨_ | a, _ | b⟩ | ⟨_ | a, _ | b⟩ | (_ | a) | (_ | a) <;>
    first | exact ⟨rfl, rfl⟩ | rfl

theorem isWord_erase {w : List (List (Option M) × TangleLetter (Option M) × List (Option M))}
    {r r' : List (Option M)} (hw : TangleWord.IsWord (Option.map dual) w r r') :
    TangleWord.IsWord dual
      (w.filterMap fun t =>
        (eraseLetter t.2.1).map fun g => (t.1.reduceOption, g, t.2.2.reduceOption))
      r.reduceOption r'.reduceOption := by
  induction w generalizing r with
  | nil => exact congrArg List.reduceOption hw
  | cons t w ih =>
    obtain ⟨p, g, s⟩ := t
    have h1 := hw.1
    have h2 := ih hw.2
    have hg := eraseLetter_rows (dual := dual) g
    cases hc : eraseLetter g with
    | none =>
      rw [hc] at hg
      rw [List.filterMap_cons_none (by simp [hc])]
      rw [h1, List.reduceOption_append, List.reduceOption_append, hg,
        ← List.reduceOption_append, ← List.reduceOption_append]
      exact h2
    | some g' =>
      rw [hc] at hg
      rw [List.filterMap_cons_some (b := (p.reduceOption, g', s.reduceOption)) (by simp [hc])]
      refine ⟨?_, ?_⟩
      · rw [h1, List.reduceOption_append, List.reduceOption_append, hg.1]
      · rw [List.reduceOption_append, List.reduceOption_append, hg.2] at h2
        exact h2

/-- A word of elementary tangles some of whose ribbons are marked, the label `none` being the
mark, without its marked ribbons: the rows lose their marked ends, and every elementary tangle
with a marked strand is left out. -/
def erase {r r' : List (Option M)} (w : TangleWord (Option.map dual) r r') :
    TangleWord dual r.reduceOption r'.reduceOption :=
  ⟨w.1.filterMap fun t =>
    (eraseLetter t.2.1).map fun g => (t.1.reduceOption, g, t.2.2.reduceOption), isWord_erase w.2⟩

end Erase

end DeletesTrivialLabel

end FusionRules
