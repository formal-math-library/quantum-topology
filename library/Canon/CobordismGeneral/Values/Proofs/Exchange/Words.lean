import Mathlib.Data.Nat.Bits
import Canon.CobordismGeneral.Values.Proofs.Exchange.Mate

/-!
# Bending by alternating words in two 1-morphisms

Two 1-morphisms `f` and `h` of the third direction, composable both ways, have composites indexed
by alternating words.  A word system gives an object for every word with pairs and triples for
its cuts, and says that whiskering by an empty word does nothing.  In a word system with two
invertible zigzags bending by `f` and `h` is an equivalence, on either side and at all words.

## Main definitions and results

* `CobordismGeneral.Exchange.IsAlternating`, `WordSystem`
* `WordSystem.leftBend`, `rightBend`: bending by a unit.
* `WordSystem.rightBendIso`, `rightBendIso'`, `leftBendIso`, `leftBendIso'`
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

/-- There is an alternating word of length `n` from the end `a` to the end `b`. -/
def IsAlternating (a b : Bool) (n : ℕ) : Prop :=
  b = (a ^^ n.bodd)

/-- Alternating words compose. -/
theorem IsAlternating.add {a b c : Bool} {m n k : ℕ} (hm : IsAlternating a b m)
    (hn : IsAlternating b c n) (e : m + n = k) : IsAlternating a c k := by
  unfold IsAlternating at *
  rw [hn, hm, ← e, Nat.bodd_add, Bool.xor_assoc]

/-- The empty word. -/
theorem IsAlternating.zero (a : Bool) : IsAlternating a a 0 := by
  simp [IsAlternating]

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} (hY : IsSegalFamily Y)
  (edge : Bool → Bool → K)
  (cut : ∀ a b c, ShapePair Y (edge a b) (edge b c) (edge a c))
  (cut₃ : ∀ a b c d, ShapeTriple Y (cut a b c) (cut a c d) (cut b c d) (cut a b d))

/-- Objects for all alternating words, with their pairs and triples, in which whiskering by an
empty word does nothing. -/
structure WordSystem where
  /-- The object of a word. -/
  word : ∀ {a b : Bool} (n : ℕ), IsAlternating a b n → ShapeBicat hY (edge a b)
  /-- A word cut in two. -/
  pair : ∀ {a b c : Bool} {m n k : ℕ} (hm : IsAlternating a b m) (hn : IsAlternating b c n)
    (e : m + n = k),
    CompObj hY (cut a b c) (word m hm) (word n hn) (word k (hm.add hn e))
  /-- A word cut in three. -/
  triple : ∀ {a b c d : Bool} {m n l i j k : ℕ} (hm : IsAlternating a b m)
    (hn : IsAlternating b c n) (hl : IsAlternating c d l) (e₁ : m + n = i) (e₂ : n + l = j)
    (e : i + l = k) (e' : m + j = k), TripleObj hY (cut₃ a b c d) (pair hm hn e₁)
      (pair (hm.add hn e₁) hl e) (pair hn hl e₂) (pair hm (hn.add hl e₂) e')
  /-- An empty word on the right. -/
  unitRight : ∀ {a b : Bool} {m m' : ℕ} (hm : IsAlternating a b m) (hm' : IsAlternating a b m'),
    CompObj.whiskRight (pair hm (IsAlternating.zero b) (Nat.add_zero m))
      (pair hm' (IsAlternating.zero b) (Nat.add_zero m')) ≅ 𝟭 (word m hm ⟶ word m' hm')
  /-- An empty word on the left. -/
  unitLeft : ∀ {a b : Bool} {m m' : ℕ} (hm : IsAlternating a b m) (hm' : IsAlternating a b m'),
    CompObj.whiskLeft (pair (IsAlternating.zero a) hm (Nat.zero_add m))
      (pair (IsAlternating.zero a) hm' (Nat.zero_add m')) ≅ 𝟭 (word m hm ⟶ word m' hm')

namespace WordSystem

variable {hY edge cut cut₃} (D : WordSystem hY edge cut cut₃) {x y : Bool}
  (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

/-- The identity of an end. -/
abbrev empty (a : Bool) : ShapeBicat hY (edge a a) :=
  D.word 0 (IsAlternating.zero a)

/-- The composite of two letters. -/
abbrev loop : ShapeBicat hY (edge x x) :=
  D.word 2 (hf.add hh rfl)

/-- A unit of the duality whiskered on the right by the first letter. -/
abbrev unitThenLetter (u : D.empty x ⟶ D.loop hf hh) :=
  (CompObj.whiskRight (D.pair (IsAlternating.zero x) hf rfl)
    (D.pair (hf.add hh rfl) hf (rfl : 2 + 1 = 3))).obj u

/-- A unit of the duality whiskered on the left by the second letter. -/
abbrev letterThenUnit (u : D.empty x ⟶ D.loop hf hh) :=
  (CompObj.whiskLeft (D.pair hh (IsAlternating.zero x) rfl)
    (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))).obj u

/-- A counit of the duality whiskered on the left by the first letter. -/
abbrev letterThenCounit (v : D.loop hh hf ⟶ D.empty y) :=
  (CompObj.whiskLeft (D.pair hf (hh.add hf rfl) (rfl : 1 + 2 = 3))
    (D.pair hf (IsAlternating.zero y) rfl)).obj v

/-- A counit of the duality whiskered on the right by the second letter. -/
abbrev counitThenLetter (v : D.loop hh hf ⟶ D.empty y) :=
  (CompObj.whiskRight (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))
    (D.pair (IsAlternating.zero y) hh rfl)).obj v

/-- The two zigzags of a unit and a counit are invertible. -/
structure Zigzags (u : D.empty x ⟶ D.loop hf hh) (v : D.loop hh hf ⟶ D.empty y) where
  /-- The zigzag at the first letter. -/
  first : D.unitThenLetter hf hh u ≫ D.letterThenCounit hf hh v ≅ 𝟙 (D.word 1 hf)
  /-- The zigzag at the second letter. -/
  second : D.letterThenUnit hf hh u ≫ D.counitThenLetter hf hh v ≅ 𝟙 (D.word 1 hh)

variable (u : D.empty x ⟶ D.loop hf hh) (v : D.loop hh hf ⟶ D.empty y)

section Right

variable {a : Bool} {n k : ℕ} (hp : IsAlternating a x n) (hc : IsAlternating a y k)

/-- Bending by the unit at the words `p` and `c`: `p f ⟶ c` to `p ⟶ c h`. -/
abbrev rightBend : (D.word (n + 1) (hp.add hf rfl) ⟶ D.word k hc) ⥤
    (D.word n hp ⟶ D.word (k + 1) (hc.add hh rfl)) :=
  bendUnit
    ((CompObj.whiskLeft (D.pair hp (IsAlternating.zero x) (Nat.add_zero n))
      (D.pair hp (hf.add hh rfl) (rfl : n + 2 = n + 2))).obj u)
    (CompObj.whiskRight (D.pair (hp.add hf rfl) hh (rfl : n + 1 + 1 = n + 2))
      (D.pair hc hh rfl))

/-- Bending by the counit at the words `p` and `c`: `p ⟶ c h` to `p f ⟶ c`. -/
abbrev rightBendBack : (D.word n hp ⟶ D.word (k + 1) (hc.add hh rfl)) ⥤
    (D.word (n + 1) (hp.add hf rfl) ⟶ D.word k hc) :=
  bendCounit
    (CompObj.whiskRight (D.pair hp hf rfl)
      (D.pair (hc.add hh rfl) hf (rfl : k + 1 + 1 = k + 2)))
    ((CompObj.whiskLeft (D.pair hc (hh.add hf rfl) (rfl : k + 2 = k + 2))
      (D.pair hc (IsAlternating.zero y) (Nat.add_zero k))).obj v)

/-- Bending on the right and back, from the side of the unit. -/
def rightBendIso (z : D.Zigzags hf hh u v) :
    D.rightBend hf hh u hp hc ⋙ D.rightBendBack hf hh v hp hc ≅ 𝟭 _ :=
  rightUnitCounitIso
    (D.triple (hp.add hf rfl) hh hf (k := n + 3) rfl rfl rfl rfl)
    (D.triple hc hh hf rfl rfl rfl rfl)
    (D.triple hp (IsAlternating.zero x) hf (Nat.add_zero n) rfl rfl rfl)
    (D.triple hp (hf.add hh rfl) hf (k := n + 3) rfl rfl rfl rfl)
    (D.triple hp hf (hh.add hf rfl) (k := n + 3) rfl rfl rfl rfl)
    (D.triple hp hf (IsAlternating.zero y) rfl rfl (Nat.add_zero _) rfl)
    (D.unitRight (hp.add hf rfl) hc) u v z.first

/-- Bending on the right and back, from the side of the counit. -/
def rightBendIso' (z : D.Zigzags hf hh u v) :
    D.rightBendBack hf hh v hp hc ⋙ D.rightBend hf hh u hp hc ≅ 𝟭 _ :=
  rightCounitUnitIso
    (D.triple hp hf hh rfl rfl rfl rfl)
    (D.triple (hc.add hh rfl) hf hh (k := k + 3) rfl rfl rfl rfl)
    (D.triple hc (hh.add hf rfl) hh (k := k + 3) rfl rfl rfl rfl)
    (D.triple hc (IsAlternating.zero y) hh (Nat.add_zero k) rfl rfl rfl)
    (D.triple hc hh (IsAlternating.zero x) rfl rfl (Nat.add_zero _) rfl)
    (D.triple hc hh (hf.add hh rfl) (k := k + 3) rfl rfl rfl rfl)
    (D.unitRight hp (hc.add hh rfl)) u v z.second

end Right

section Left

variable {b : Bool} {n k : ℕ} (hp : IsAlternating x b n) (hc : IsAlternating y b k)

/-- Bending by the unit at the words `p` and `c`: `h p ⟶ c` to `p ⟶ f c`. -/
abbrev leftBend : (D.word (1 + n) (hh.add hp rfl) ⟶ D.word k hc) ⥤
    (D.word n hp ⟶ D.word (1 + k) (hf.add hc rfl)) :=
  bendUnit
    ((CompObj.whiskRight (D.pair (IsAlternating.zero x) hp (Nat.zero_add n))
      (D.pair (hf.add hh rfl) hp (rfl : 2 + n = 2 + n))).obj u)
    (CompObj.whiskLeft (D.pair hf (hh.add hp rfl) (by omega : 1 + (1 + n) = 2 + n))
      (D.pair hf hc rfl))

/-- Bending by the counit at the words `p` and `c`: `p ⟶ f c` to `h p ⟶ c`. -/
abbrev leftBendBack : (D.word n hp ⟶ D.word (1 + k) (hf.add hc rfl)) ⥤
    (D.word (1 + n) (hh.add hp rfl) ⟶ D.word k hc) :=
  bendCounit
    (CompObj.whiskLeft (D.pair hh hp rfl)
      (D.pair hh (hf.add hc rfl) (by omega : 1 + (1 + k) = 2 + k)))
    ((CompObj.whiskRight (D.pair (hh.add hf rfl) hc (rfl : 2 + k = 2 + k))
      (D.pair (IsAlternating.zero y) hc (Nat.zero_add k))).obj v)

/-- Bending on the left and back, from the side of the unit. -/
def leftBendIso (z : D.Zigzags hf hh u v) :
    D.leftBend hf hh u hp hc ⋙ D.leftBendBack hf hh v hp hc ≅ 𝟭 _ :=
  leftUnitCounitIso
    (D.triple hh hf (hh.add hp rfl) rfl (by omega) (k := 3 + n) (by omega) (by omega))
    (D.triple hh hf hc rfl rfl rfl (by omega))
    (D.triple hh (IsAlternating.zero x) hp rfl (Nat.zero_add n) rfl rfl)
    (D.triple hh (hf.add hh rfl) hp rfl rfl (k := 3 + n) rfl (by omega))
    (D.triple (hh.add hf rfl) hh hp rfl rfl (k := 3 + n) rfl (by omega))
    (D.triple (IsAlternating.zero y) hh hp rfl rfl rfl (Nat.zero_add _))
    (D.unitLeft (hh.add hp rfl) hc) u v z.second

/-- Bending on the left and back is precomposing with the whiskered zigzag at the second letter. -/
def leftBendPreIso :
    D.leftBend hf hh u hp hc ⋙ D.leftBendBack hf hh v hp hc ≅
      (Bicategory.precomposing _ _ _).obj
        ((CompObj.whiskRight (D.pair hh hp rfl) (D.pair hh hp rfl)).obj
          (D.letterThenUnit hf hh u ≫ D.counitThenLetter hf hh v)) :=
  leftUnitCounitPreIso
    (D.triple hh hf (hh.add hp rfl) rfl (by omega) (k := 3 + n) (by omega) (by omega))
    (D.triple hh hf hc rfl rfl rfl (by omega))
    (D.triple hh (IsAlternating.zero x) hp rfl (Nat.zero_add n) rfl rfl)
    (D.triple hh (hf.add hh rfl) hp rfl rfl (k := 3 + n) rfl (by omega))
    (D.triple (hh.add hf rfl) hh hp rfl rfl (k := 3 + n) rfl (by omega))
    (D.triple (IsAlternating.zero y) hh hp rfl rfl rfl (Nat.zero_add _))
    (D.unitLeft (hh.add hp rfl) hc) u v

/-- Bending on the left and back, from the side of the counit. -/
def leftBendIso' (z : D.Zigzags hf hh u v) :
    D.leftBendBack hf hh v hp hc ⋙ D.leftBend hf hh u hp hc ≅ 𝟭 _ :=
  leftCounitUnitIso
    (D.triple hf hh hp rfl rfl rfl (by omega))
    (D.triple hf hh (hf.add hc rfl) rfl (by omega) (k := 3 + k) (by omega) (by omega))
    (D.triple (IsAlternating.zero x) hf hc rfl rfl rfl (Nat.zero_add _))
    (D.triple (hf.add hh rfl) hf hc rfl rfl (k := 3 + k) rfl (by omega))
    (D.triple hf (hh.add hf rfl) hc rfl rfl (k := 3 + k) rfl (by omega))
    (D.triple hf (IsAlternating.zero y) hc rfl (Nat.zero_add k) rfl rfl)
    (D.unitLeft hp (hf.add hc rfl)) u v z.first

end Left

end WordSystem

end CobordismGeneral.Exchange
