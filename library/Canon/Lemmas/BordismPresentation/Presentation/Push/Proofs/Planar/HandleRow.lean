/-
Twists of segments of the ends of a row of handles carried along its scan.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.IntervalMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Separation

/-!
# The ends of a row of handles

Scanning a torus in front of a row of handles merges twice at the letter and moves a new pair in
front of it, and scanning the cup forgets the letter.  So the intervals of ends which end at the
letter grow over the new pair, those among the ends stay, and after the cup the former end at the
last end.  The letters in the middle of a torus start as the right end of the pair, and as the
left end with the rest skipping the right one.

## Main definitions

* `Push.rowState`, `Push.frontHom`: a row of handles in front of a state, and its ends.
* `Push.pairPastMove`, `Push.torusPull`, `Push.unitPull`: what the scans do to the ends.
* `Push.HasFlipAbsorbed`: the law of a pair passing the letter used.

## Main results

* `Push.scanEnds_openTorus`, `Push.scanEnds_rowCup`: the scans.
* `Push.torusPull_intervalTwist_ends`, `Push.unitPull_intervalTwist_ends`: the intervals.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- Handles and letters of a newest colour in front of a state. -/
abbrev rowState (ps : List (Fin q × Fin q)) (g : ℕ) (L : List PUnit.{u + 1}) : State L :=
  ⟨q + 1, constNest 0 L, loops q g ++ olderPairs ps⟩

variable (D) in
/-- Automorphisms of the row of the newest colour at ends and letters. -/
def frontHom (ps : List (Fin q × Fin q)) (g : ℕ) (L : List PUnit.{u + 1}) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L)) →* EndsAut D (rowState ps g L) :=
  (regroup D ps g L).comp (endsBehind D (olderPairs ps) _)

/-- Behind all ends is behind the newest ones in the row. -/
theorem endsBehind_rowState (ps : List (Fin q × Fin q)) : ∀ (g : ℕ) (L : List PUnit.{u + 1})
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) L)),
    endsBehind D (loops q g ++ olderPairs ps) (constNest 0 L) x =
      frontHom D ps g L (rowBehind D g L x)
  | 0, _, _ => rfl
  | g + 1, L, _ => endsBehind_rowState ps g (PUnit.unit :: PUnit.unit :: L) _

/-- A move of rows behind all ends acts on the row. -/
theorem endsLift_frontHom (ps : List (Fin q × Fin q)) (g : ℕ) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L'))) :
    (endsLift D (loops q g ++ olderPairs ps) ν).pull (frontHom D ps g L' x) =
      frontHom D ps g L ((rowLift D g ν).pull x) :=
  (endsLift_regroup ps g ν _).trans (congrArg _ (endsLift_endsBehind _ _ _))

variable (D q) in
/-- The flip of the exchange at the head of a row. -/
abbrev flipMove (L : List PUnit.{u + 1}) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L)) :=
  Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).flip

variable (D q) in
/-- A new pair moved in front of the letter. -/
def pairPastMove :
    Move (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter])
      (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter]) :=
  (Move.refl (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter])).lift.comp
    ((flipMove D q [letter]).comp (flipMove D q ([] : List PUnit.{u + 1})).lift)

variable (D) in
/-- The merge at the head of a row. -/
abbrev mergeMove (L : List PUnit.{u + 1}) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L)) :=
  Move.merge (row D.mul D.unit (0 : Fin (q + 1)) L) (Forest.merge D.mul D.assoc (q + 1) 0)

variable (D) in
/-- The last two layers of a torus on the ends and the letters. -/
def openTorusPull (g : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}, letter])) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q (g + 1) [letter.{u}])) :=
  (rowLift D g (pairPastMove.{w, v, u₁, u} D q)).pull.comp (rowLift D g (mergeMove D [letter])).pull

variable (D) in
/-- A torus scanned on the ends and the letter. -/
def torusPull (g : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}])) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q (g + 1) [letter.{u}])) :=
  (openTorusPull.{w, v, u₁, u} D g).comp (rowLift D g (mergeMove D [])).pull

variable (D) in
/-- The cup scanned on the ends and the letter. -/
def unitPull (g : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}])) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1}))) :=
  (rowLift D g (L := ([] : List PUnit.{u + 1})) (L' := [letter])
    (Move.unit (Forest.absorb D.mul D.leftUnit (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) ([] : List PUnit.{u + 1})))).pull

/-- The last two layers of a torus carry the row by their pull. -/
theorem scanEnds_openTorus (ps : List (Fin q × Fin q)) (g : ℕ)
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}, letter]))) :
    scanEnds D (.cons letter (.of (.pair []))) (rowState ps g [letter.{u}, letter, letter])
        (scanEnds D (.of (.pants [letter])) (rowState ps g [letter.{u}, letter])
          (frontHom D ps g _ x)) =
      frontHom D ps (g + 1) [letter] (openTorusPull D g x) :=
  (congrArg _ (endsLift_frontHom ps g (mergeMove D [letter]) x)).trans
    (endsLift_frontHom ps g (pairPastMove D q) _)

/-- The cup carries the row by its pull. -/
theorem scanEnds_rowCup (ps : List (Fin q × Fin q)) (g : ℕ)
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}]))) :
    scanEnds D (.of (.cup [])) (rowState ps g [letter.{u}]) (frontHom D ps g _ x) =
      frontHom D ps g [] (unitPull D g x) :=
  endsLift_frontHom ps g _ x

variable (D q) in
/-- The merge absorbs the flip of the exchange. -/
def HasFlipAbsorbed : Prop :=
  ∀ L : List PUnit.{u + 1},
    Move.Agrees ((mergeMove D L).comp (flipMove D q L)) (mergeMove D L)

variable (hl : HasPlanarColourLaws D (q + 1))
include hl

/-- The moved pair keeps the segments through it and the letter. -/
theorem carriesNewest_pairPastMove (hf : HasFlipAbsorbed.{w, v, u₁, u} D q) :
    CarriesNewest D (pairPastMove.{w, v, u₁, u} D q) 3 3 :=
  (CarriesFirst.behind (hl.self 0) (carriesFirst_refl [letter, letter] 2)).comp
    ((carriesFirst_exchange (hl.self 0) (hf [letter]) 1).comp
      ((carriesFirst_exchange (hl.self 0) (hf ([] : List PUnit.{u + 1})) 0).behind (hl.self 0)))

/-- A torus keeps the intervals of the ends. -/
theorem torusPull_intervalTwist_ends (g : ℕ) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ 2 * g) :
    torusPull D (q := q) g (newestInterval D (newestEnds q g [letter.{u}]) s t) =
      newestInterval D (newestEnds q (g + 1) [letter.{u}]) s t :=
  (congrArg (openTorusPull D g) (rowLift_intervalTwist_ends hl g (mergeMove D []) hs ht)).trans
    ((congrArg (rowLift D g (pairPastMove D q)).pull
      (rowLift_intervalTwist_ends hl g (mergeMove D [letter]) hs ht)).trans
        (rowLift_intervalTwist_ends hl g (pairPastMove D q) hs ht))

/-- The cup keeps the intervals of the ends. -/
theorem unitPull_intervalTwist_ends (g : ℕ) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ 2 * g) :
    unitPull D (q := q) g (newestInterval D (newestEnds q g [letter.{u}]) s t) =
      newestInterval D (newestEnds q g ([] : List PUnit.{u + 1})) s t :=
  rowLift_intervalTwist_ends hl g _ hs ht

omit hl in
/-- The second letter in the middle of a torus becomes the right end. -/
theorem openTorusPull_second (g : ℕ) :
    openTorusPull D (q := q) g (rowBehind D g [letter.{u}, letter]
        (newestInterval D [letter, letter] 1 2)) =
      newestInterval D (newestEnds q (g + 1) [letter.{u}]) (2 * g + 1) (2 * g + 2) := by
  refine (congrArg _ (rowLift_rowBehind g (mergeMove D [letter]) _)).trans
    ((rowLift_rowBehind g (pairPastMove D q) _).trans ?_)
  refine (congrArg _ ?_).trans
    (rowBehind_intervalTwist g [letter.{u}, letter, letter] 1 2)
  refine (congrArg _ (Move.pull_merge_behind _ _)).trans ?_
  refine (Move.pull_comp _ _ _).trans ?_
  refine (congrArg _ (Move.pull_lift _ _)).trans ?_
  rw [Move.pull_refl]
  refine (Move.pull_comp _ _ _).trans ((congrArg _ (Move.pull_exchange_behind _ _)).trans ?_)
  exact (Move.pull_lift _ _).trans (congrArg _ (Move.pull_exchange_second _ _))

omit hl in
variable (D q) in
/-- The left tube of a torus whose pair stands at `a`, the row ending at `n`, as intervals. -/
def skipTwist (L : List PUnit.{u + 1}) (a n : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L) :=
  (newestInterval D L a (a + 2))⁻¹ *
    (newestInterval D L a n * newestInterval D L (a + 2) n *
      newestInterval D L (a + 1) (a + 2) * newestInterval D L a (a + 1) *
      (newestInterval D L (a + 1) n)⁻¹)

end BordismPresentation.Push
