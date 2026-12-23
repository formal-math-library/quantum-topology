/-
Presented classes and delta moves of words.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# Presented classes and delta moves of words

A framed tangle with standard ends presents a class of cobordisms when some surgery presentation
with this tangle presents a member of it.  A delta step changes a word of slabs without changing
its morphism of the ribbon category, or inserts a commutator of the double crossings of the two
neighbouring pairs among three strands.

## Main definitions

* `FiniteTypeFoundations.IsPresentedClass`, `FiniteTypeFoundations.HasWrithe`.
* `FiniteTypeFoundations.borromeanSlabs`, `FiniteTypeFoundations.DeltaStep`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- Some surgery presentation with the framed tangle `S` presents a member of the class `x`. -/
def IsPresentedClass (S : FramedTangleB (g + f) k) (x : CobordismClass g f) : Prop :=
  ∃ (B : BottomTopTangle g f) (M : Cobordism g f),
    IsSurgeryOn S B ∧ B.Presents M ∧ Quot.mk _ M = x

/-- The framed tangle `S` has standard ends and a diagram in which two components cross, with
signs, twice as often as the entry of `Q` says and a component crosses itself as often as its
diagonal entry says. -/
def HasWrithe (S : FramedTangleB (g + f) k)
    (Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ) : Prop :=
  HasStandardEnds S ∧ ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
    D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S ∧
      ∀ u v, D.writhe u v = (if u = v then 1 else 2) * Q u v

/-- Two crossings of the sign `p` of two neighbouring strands: a full twist of the pair. -/
def doubleCrossing (p : Bool) (l : List Bool) (s t : Bool) (r : List Bool) :
    List (Slab RibbonCat.sig) :=
  [⟨l, .box (p, s, t), r⟩, ⟨l, .box (p, t, s), r⟩]

/-- The commutator of the double crossings of the first two and of the last two of three
strands. -/
def borromeanSlabs (l : List Bool) (s t u : Bool) (r : List Bool) : List (Slab RibbonCat.sig) :=
  doubleCrossing true l s t (u :: r) ++ doubleCrossing true (l ++ [s]) t u r ++
    doubleCrossing false l s t (u :: r) ++ doubleCrossing false (l ++ [s]) t u r

/-- A step between words from `v` to `w`: the same morphism, or the insertion of the commutator
of two double crossings. -/
inductive DeltaStep (v w : List Bool) : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig) → Prop
  | same {W W' : List (Slab RibbonCat.sig)} (h : IsPath v W w) (h' : IsPath v W' w)
      (e : RibbonCat.ofWord W h = RibbonCat.ofWord W' h') : DeltaStep v w W W'
  | insert (W₁ W₂ : List (Slab RibbonCat.sig)) (l : List Bool) (s t u : Bool) (r : List Bool)
      (h₁ : IsPath v W₁ (l ++ [s, t, u] ++ r)) (h₂ : IsPath (l ++ [s, t, u] ++ r) W₂ w) :
      DeltaStep v w (W₁ ++ W₂) (W₁ ++ borromeanSlabs l s t u r ++ W₂)

end FiniteTypeFoundations

end
