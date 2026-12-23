/-
Forms of surgeries on the product: frames of leaves and braids in slots on their caps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.SlotWords
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv

/-!
# Forms of surgeries on the product

A tangle without circles whose arcs are caps and cups joined by a braid gives a plat class.  The
slot cap of a pure braid `c` on `m` strands is the plat class of `m` cups with `c` on their left
legs.  A frame is the plat class of the identity tangle together with `m` further arcs, each a
small ring about one leg, or clasped with one other, or free with a framing.  A frame form is the
composite of a frame with the slot cap of `c`.

## Main definitions

* `FiniteTypeFoundations.IsPlatClass`, `FiniteTypeFoundations.IsSlotCap`,
  `FiniteTypeFoundations.besideBraid`.
* `FiniteTypeFoundations.CylinderLie.LeafSite`, `besideSites`, `IsFrame`, `IsFrameForm`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)
open Braid

noncomputable section

namespace FiniteTypeFoundations

variable {g f m n : ℕ}

/-- The word of a plat: curls on the left legs of the bottom arcs, cups to their right, the
crossings, and caps on the first ends. -/
def platSlabs (g f : ℕ) (ts : Fin f → ℤ) (w : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  ((List.finRange f).flatMap fun a : Fin f =>
      twistSlabs (ts a) true ((pairSigns f).take (2 * a))
        ((pairSigns f).drop (2 * a + 1))) ++
    ((List.range g).map fun i => ⟨pairSigns (f + i), .cup true, []⟩) ++
    crossingSlabs w (pairSigns (f + g)) ++
    (List.range f).map fun i => ⟨[], .cap false, pairSigns (f + g - (i + 1))⟩

/-- `x` is the class of the plat with the framings `ts` and the crossings `w`. -/
def IsPlatClass (ts : Fin f → ℤ) (w : List (ℕ × Bool)) (x : CobordismClass g f) : Prop :=
  PresentsWord (pairSigns f) (pairSigns g) (platSlabs g f ts w) x

/-- The crossings that gather the left legs of `n` cups on the left. -/
def gatherLegs (n : ℕ) : List (ℕ × Bool) :=
  (List.range n).flatMap fun a => (List.range a).map fun i => (2 * a - 1 - i, true)

/-- A word of crossings undone. -/
def undoCrossings (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.reverse.map fun c => (c.1, !c.2)

/-- `X` is the slot cap of `c`: `m` cups with `c` on their left legs. -/
def IsSlotCap (c : BraidGroup m) (X : LagrangianClass m 0) : Prop :=
  ∃ v : List (Fin (m - 1) × Bool), BraidGroup.mk m (FreeGroup.mk v) = c ∧
    IsPlatClass (g := m) (f := 0) Fin.elim0
      (gatherLegs m ++ positions v ++ undoCrossings (gatherLegs m)) X.1

/-- A class with a slot cap under it, beside the product over `F_g`. -/
abbrev withCap (R : LagrangianClass g (f + m)) (X : LagrangianClass m 0) : LagrangianClass g f :=
  LagrangianClass.comp R (LagrangianClass.tensor (idClass f) X)

/-- The negative clasp of the strands `p < q`, the first carried over those between. -/
def claspAt (p q : ℕ) : List (ℕ × Bool) :=
  let move := (List.range (q - 1 - p)).map fun i => (p + i, true)
  move ++ [(q - 1, false), (q - 1, false)] ++ undoCrossings move

/-- Two pure braids side by side. -/
def besideBraid (c : ↥(PureBraidGroup m)) (d : ↥(PureBraidGroup n)) :
    ↥(PureBraidGroup (m + n)) :=
  ⟨BraidGroup.shiftHom 0 (by omega : 0 + m ≤ m + n) c.1 * BraidGroup.shiftHom m le_rfl d.1,
    mul_mem (shiftHom_mem_pureBraidGroup 0 _ c.2) (shiftHom_mem_pureBraidGroup m le_rfl d.2)⟩

namespace CylinderLie

/-- The place of a leaf of a frame: round a leg of the bottom or top arc of the product, with a
sign, clasped with another leaf, or free with a framing. -/
inductive LeafSite (g m : ℕ)
  | bottom (i : Fin g) (σ : Bool)
  | top (i : Fin g) (σ : Bool)
  | pair (b : Fin m) (σ : Bool)
  | free (t : ℤ)

/-- A place with the numbers of the leaves changed along `e`. -/
def LeafSite.move (e : Fin m → Fin n) : LeafSite g m → LeafSite g n
  | .bottom i σ => .bottom i σ
  | .top i σ => .top i σ
  | .pair b σ => .pair (e b) σ
  | .free t => .free t

/-- The places of two families of leaves side by side, none of one clasped with one of the
other. -/
def besideSites (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    Fin (m + n) → LeafSite g (m + n) :=
  Fin.addCases (fun a => (col a).move (Fin.castAdd n)) fun b => (col' b).move (Fin.natAdd m)

/-- The left leg of the leaf `a` for `false`, the right one for `true`.  The negative clasp
with a left leg links the leaf by the sign of the right one, that with a right leg by the opposite
sign. -/
def leafLeg (g a : ℕ) (σ : Bool) : ℕ := 2 * (g + a) + σ.toNat

/-- The clasp of the leaf `a` with a later one. -/
def pairClasps (a : Fin m) : LeafSite g m → List (ℕ × Bool)
  | .pair b σ => if a < b then claspAt (leafLeg g a σ) (2 * (g + b)) else []
  | _ => []

/-- The clasp of the leaf `a` with the bottom arc `i` of the product, on its right leg. -/
def bottomClasps (i : Fin g) (a : Fin m) : LeafSite g m → List (ℕ × Bool)
  | .bottom j σ => if j = i then claspAt (2 * i + 1) (leafLeg g a !σ) else []
  | _ => []

/-- The clasp of the leaf `a` with the top arc `i` of the product. -/
def topClasps (i : Fin g) (a : Fin m) : LeafSite g m → List (ℕ × Bool)
  | .top j σ => if j = i then claspAt (leafLeg g a σ) (2 * (g + m + i)) else []
  | _ => []

/-- The framings of the bottom arcs of a frame. -/
def frameTwists (col : Fin m → LeafSite g m) : Fin (g + m) → ℤ :=
  Fin.addCases (fun _ => 0) fun a =>
    match col a with
    | .free t => t
    | _ => 0

/-- The crossings of a frame, from the bottom up: the pairs of leaves; then for each arc of the
product from the last one down, the leaves round its bottom arc, the nearer first, and its own
clasp, both on the right leg of that arc, and the leaves round its top arc, the farther first. -/
def frameCrossings (col : Fin m → LeafSite g m) : List (ℕ × Bool) :=
  ((List.finRange m).flatMap fun a => pairClasps a (col a)) ++
    (List.finRange g).reverse.flatMap fun i : Fin g =>
      ((List.finRange m).flatMap fun a => bottomClasps i a (col a)) ++
        (claspAt (2 * i + 1) (2 * (g + m + i)) ++
          (List.finRange m).flatMap fun a => topClasps i a (col a))

/-- The places are consistent: the partner of a clasped leaf is another one, clasped with it
with the same sign. -/
def IsFramePlaces (col : Fin m → LeafSite g m) : Prop :=
  ∀ a b σ, col a = .pair b σ → b ≠ a ∧ col b = .pair a σ

/-- `R` is the frame with the leaves at the places `col`. -/
def IsFrame (col : Fin m → LeafSite g m) (R : LagrangianClass g (g + m)) : Prop :=
  IsFramePlaces col ∧ IsPlatClass (frameTwists col) (frameCrossings col) R.1

/-- `u` is the composite of the frame at `col` with the slot cap of `c`. -/
def IsFrameForm (col : Fin m → LeafSite g m) (c : BraidGroup m) (u : Cylinder g) : Prop :=
  ∃ (R : LagrangianClass g (g + m)) (X : LagrangianClass m 0),
    IsFrame col R ∧ IsSlotCap c X ∧ u.1 = (withCap R X).1

/-- `u` is a frame form of degree `k`. -/
def IsForm (k : ℕ) (u : Cylinder g) : Prop :=
  ∃ (m : ℕ) (col : Fin m → LeafSite g m) (c : ↥(PureBraidGroup m)),
    c ∈ pureLCS m k ∧ IsFrameForm col c u

end CylinderLie

end FiniteTypeFoundations

end
