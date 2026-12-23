/-
Tests of paths and duals in the word category.
-/
import Canon.Lemmas.Autonomous.WordCat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases

/-!
# Tests of the word category

One strand with winding numbers and one box from two strands to one serve as the example.  The
zig-zags compose and are the identity, a slab with the passive strands on the wrong side does not
compose, duals of lists reverse and shift, and a single strand is not carried to a strand of
another parity by cups and caps.
-/

namespace Autonomous.WordCat.PathTests

universe u

open CategoryTheory MonoidalCategory

/-- One object variable with its winding numbers, and one box from `x x*` to `x**`. -/
@[reducible] def windings : Sig.{0} where
  Label := ℤ
  dual := ⟨fun n => n + 1, fun n => n - 1, fun n => by simp, fun n => by simp⟩
  Box := Unit
  dom _ := [0, 1]
  cod _ := [2]

variable {S : Sig.{u}}

/-- The two zig-zags are composable: a strand is bent by a cup and straightened by a cap. -/
theorem zigzag_isPath {S : Sig.{0}} (x : S.Label) :
    IsPath [x] [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] [x] ∧
      IsPath [S.dual x] [⟨[S.dual x], .cup x, []⟩, ⟨[], .cap x, [S.dual x]⟩] [S.dual x] := by
  simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- With the passive strand on the other side the cap does not follow the cup. -/
theorem not_isPath_wrong_zigzag (Y : List windings.Label) :
    ¬ IsPath (S := windings) [(0 : ℤ)] [⟨[(0 : ℤ)], .cup 0, []⟩, ⟨[], .cap 0, [(0 : ℤ)]⟩] Y := by
  simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- The box between passive strands leads from the five and seven around its inputs to the five
and seven around its output, and the passive strands cannot be exchanged. -/
theorem box_slab :
    IsPath (S := windings) [5, 0, 1, 7] [⟨[5], .box (), [7]⟩] [5, 2, 7] ∧
      ¬ IsPath (S := windings) [5, 0, 1, 7] [⟨[7], .box (), [5]⟩] [5, 2, 7] := by
  simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- Two slabs with disjoint supports compose in either order, between the same words. -/
theorem interchange_isPath (l m r : List S.Label) (g g' : Gen S) :
    IsPath (l ++ (g.dom ++ (m ++ (g'.dom ++ r))))
        [⟨l, g, m ++ (g'.dom ++ r)⟩, ⟨l ++ (g.cod ++ m), g', r⟩]
        (l ++ (g.cod ++ (m ++ (g'.cod ++ r)))) ∧
      IsPath (l ++ (g.dom ++ (m ++ (g'.dom ++ r))))
        [⟨l ++ (g.dom ++ m), g', r⟩, ⟨l, g, m ++ (g'.cod ++ r)⟩]
        (l ++ (g.cod ++ (m ++ (g'.cod ++ r)))) := by
  simp [IsPath, Slab.src, Slab.tgt, List.append_assoc]

/-- A slab is its generator tensored with identities. -/
theorem slab_eq_whiskered (l r : List S.Label) (g : Gen S) :
    (homMk (⟨[⟨l, g, r⟩], rfl, rfl⟩ : Word (Obj.mk (l ++ (g.dom ++ r))) (Obj.mk (l ++ (g.cod ++ r))))) =
      Obj.mk l ◁ (genHom g ▷ Obj.mk r) := by
  refine homMk_congr ?_
  simp [Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft, Slab.addRight, Obj.mk, Obj.as]

/-- A label is paired exactly with its dual, so the word category is rigid. -/
theorem nonempty_exactPairing (x : S.Label) :
    Nonempty (ExactPairing (Obj.mk [x] : Obj S) (Obj.mk [S.dual x])) :=
  ⟨exactPairingOfEq x _ rfl⟩

/-- The right dual of a word reverses it and raises the winding numbers, the left dual lowers
them. -/
theorem duals_of_list :
    ((Obj.mk [(0 : ℤ), 5] : Obj windings)ᘁ).as = [(6 : ℤ), 1] ∧
      (ᘁ(Obj.mk [(0 : ℤ), 5] : Obj windings)).as = [(4 : ℤ), -1] :=
  ⟨rfl, rfl⟩

/-- The same data without boxes. -/
@[reducible] def free : Sig.{0} where
  Label := ℤ
  dual := ⟨fun n => n + 1, fun n => n - 1, fun n => by simp, fun n => by simp⟩
  Box := Empty
  dom b := b.elim
  cod b := b.elim

/-- The alternating count of the strands of a word. -/
def balance (l : List ℤ) : ℤ := (l.map fun n => if Even n then 1 else -1).sum

/-- Cups and caps keep the alternating count, so they do not carry a strand to its dual. -/
theorem no_word_to_dual (w : List (Slab free)) :
    ¬ IsPath (S := free) [(0 : ℤ)] w [(1 : ℤ)] := by
  suffices H : ∀ X Y, IsPath (S := free) X w Y → balance X = balance Y from fun h => by
    simpa [balance] using H _ _ h
  induction w with
  | nil => exact fun X Y h => congrArg balance h
  | cons s w ih =>
    rintro X Y ⟨rfl, h⟩
    rw [← ih _ _ h]
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box b => exact b.elim
    | cup x =>
      simp only [balance, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
      by_cases hx : Even x <;> simp [hx, ← Int.not_even_iff_odd]
    | cap x =>
      simp only [balance, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
      by_cases hx : Even x <;> simp [hx, ← Int.not_even_iff_odd]

end Autonomous.WordCat.PathTests
