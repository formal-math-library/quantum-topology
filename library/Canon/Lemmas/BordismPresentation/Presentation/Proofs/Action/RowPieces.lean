/-
The tori and joints of a row as pieces of its value.
-/
import Canon.Lemmas.BordismPresentation.EmptyValues
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.PieceCells

/-!
# The pieces of a row of tori

For data of a modular object in the bordism bicategory the row `u ≫ T^g ≫ e` contains a copy of
`T` for each torus and one of `T ≫ T` for each two neighbours.  An automorphism of `T` or of
`T ≫ T` placed in the row moves only this copy.  For data of an input of the circle the row is
the value of the standard closed sentence, with the same copies of the handles.

## Main definitions

* `BordismPresentation.Action.towerHandle`, `surfaceHandle`: the copies of `T`.
* `BordismPresentation.Action.towerPair`, `surfacePair`: the copies of `T ≫ T`.

## Main results

* `BordismPresentation.Action.isPieceAut_torusAt`, `isPieceAut_joinAt`: the supports.
* `BordismPresentation.Action.surface_eq`: the row of an input is the standard value.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.MappingClass

variable (D : ModularObjectData (BordismBicat 1))

/-- The value of a row of `g` tori. -/
abbrev towerValue (g : ℕ) : BordismB D.obj.as D.obj.as :=
  tower D g

/-- The value of the closed row of `g` tori. -/
abbrev surfaceValue (g : ℕ) :
    BordismB (BordismBicat 1).monoidal.tensorUnit.unit.as
      (BordismBicat 1).monoidal.tensorUnit.unit.as :=
  surface D g

/-- The value of one torus. -/
abbrev torusValue : BordismB D.obj.as D.obj.as :=
  torus D

/-- The copy of the `i`-th torus in a row, counted from the source. -/
def towerHandle : ∀ g, Fin g → (torusValue D).carrier → (towerValue D g).carrier
  | 0 => fun i => i.elim0
  | g + 1 => Fin.cases (glueL (torusValue D) (towerValue D g))
      fun i => glueR (torusValue D) (towerValue D g) ∘ towerHandle g i

/-- The copy of the tori `i` and `i + 1` in a row. -/
def towerPair : ∀ g i, i + 1 < g →
    (glue (torusValue D) (torusValue D)).carrier → (towerValue D g).carrier
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | g + 2, 0, _ => assocDiffeo (torusValue D) (torusValue D) (towerValue D g) ∘
      glueL (glue (torusValue D) (torusValue D)) (towerValue D g)
  | g + 2, i + 1, h => glueR (torusValue D) (towerValue D (g + 1)) ∘
      towerPair (g + 1) i (by omega)

/-- A row of tori inside the closed row. -/
def rowPiece (g : ℕ) : (towerValue D g).carrier → (surfaceValue D g).carrier :=
  glueR (show BordismB _ _ from D.unit) (glue (towerValue D g) (show BordismB _ _ from D.counit)) ∘
    glueL (towerValue D g) (show BordismB _ _ from D.counit)

/-- The copy of the `i`-th torus in the closed row. -/
def surfaceHandle (g : ℕ) (i : Fin g) : (torusValue D).carrier → (surfaceValue D g).carrier :=
  rowPiece D g ∘ towerHandle D g i

/-- The copy of the tori `i` and `i + 1` in the closed row. -/
def surfacePair (g i : ℕ) (h : i + 1 < g) :
    (glue (torusValue D) (torusValue D)).carrier → (surfaceValue D g).carrier :=
  rowPiece D g ∘ towerPair D g i h

/-- The copy of two neighbours is made of their two copies. -/
theorem towerPair_apply : ∀ g i (h : i + 1 < g) (w : (torusValue D).carrier),
    towerPair D g i h (glueL (torusValue D) (torusValue D) w) =
        towerHandle D g ⟨i, Nat.lt_of_succ_lt h⟩ w ∧
      towerPair D g i h (glueR (torusValue D) (torusValue D) w) = towerHandle D g ⟨i + 1, h⟩ w
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, _, h, _ => absurd h (by omega)
  | _ + 2, 0, _, w => ⟨assocDiffeo_left _ _ _ w, assocDiffeo_middle _ _ _ w⟩
  | g + 2, i + 1, h, w =>
    ⟨congrArg _ (towerPair_apply (g + 1) i (by omega) w).1,
      congrArg _ (towerPair_apply (g + 1) i (by omega) w).2⟩

/-- The copy of a torus is an oriented piece. -/
theorem isOrientedPiece_towerHandle : ∀ g (i : Fin g),
    IsOrientedPiece (torusValue D) (towerValue D g) (towerHandle D g i)
  | 0, i => i.elim0
  | g + 1, i => Fin.cases (isOrientedPiece_id.left (towerValue D g))
      (fun j => (isOrientedPiece_towerHandle g j).right (torusValue D)) i

/-- The copy of two neighbours is an oriented piece. -/
theorem isOrientedPiece_towerPair : ∀ g i (h : i + 1 < g),
    IsOrientedPiece (glue (torusValue D) (torusValue D)) (towerValue D g) (towerPair D g i h)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | g + 2, 0, _ => (isOrientedPiece_collarDiffeo _).comp
      (isOrientedPiece_id.left (towerValue D g))
  | g + 2, i + 1, h => (isOrientedPiece_towerPair (g + 1) i (by omega)).right (torusValue D)

/-- The row is an oriented piece of the closed row. -/
theorem isOrientedPiece_rowPiece (g : ℕ) :
    IsOrientedPiece (towerValue D g) (surfaceValue D g) (rowPiece D g) :=
  ((isOrientedPiece_id.left (show BordismB _ _ from D.counit)).right
    (show BordismB _ _ from D.unit))

variable {D} {M N : ClosedOrientedManifold 1} {S : BordismB M N} {L : S.carrier → S.carrier}

/-- **An automorphism of one torus in the row** moves only its copy. -/
theorem isPieceAut_torusAt {x : Aut (torus D)} {F : S.carrier → (torusValue D).carrier}
    (hx : IsPieceAut x F L) : ∀ g (i : Fin g),
    IsPieceAut (torusAt D g (i + 1) x) (towerHandle D g i ∘ F) L
  | 0, i => i.elim0
  | g + 1, i => Fin.cases (hx.after (tower D g))
      (fun j => (isPieceAut_torusAt hx g j).before (torus D)) i

/-- **An automorphism of two neighbours in the row** moves only their copy. -/
theorem isPieceAut_joinAt {x : Aut (torus D ≫ torus D)}
    {F : S.carrier → (glue (torusValue D) (torusValue D)).carrier} (hx : IsPieceAut x F L) :
    ∀ g i (h : i + 1 < g), IsPieceAut (joinAt D g (i + 1) x) (towerPair D g i h ∘ F) L
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | g + 2, 0, _ => (hx.after (tower D g)).carry (assocDiffeo (torus D) (torus D) (tower D g))
  | g + 2, i + 1, h => (isPieceAut_joinAt hx (g + 1) i (by omega)).before (torus D)

/-- An automorphism of the row moves in the closed row what it moves in the row. -/
theorem isPieceAut_surfaceHom {g : ℕ} {x : Aut (tower D g)}
    {F : S.carrier → (towerValue D g).carrier} (hx : IsPieceAut x F L) :
    IsPieceAut (surfaceHom D g x) (rowPiece D g ∘ F) L :=
  (hx.after D.counit).before D.unit

variable (I : BuildInput)

/-- The row of an input is the value of its handles, torus by torus. -/
theorem tower_eq : ∀ g, towerValue I.data g = Generation.handlesValue I g ∧
    HEq (towerHandle I.data g) (Generation.handlesPiece I g)
  | 0 => ⟨rfl, heq_of_eq (funext fun i => i.elim0)⟩
  | g + 1 => by
    have step : ∀ (X : BordismB circle circle)
        (F : Fin g → (Generation.handleBordism I).carrier → X.carrier),
        X = Generation.handlesValue I g → HEq F (Generation.handlesPiece I g) →
        glue (Generation.handleBordism I) X = Generation.handlesValue I (g + 1) ∧
          HEq (Fin.cases (motive := fun _ => (Generation.handleBordism I).carrier →
              (glue (Generation.handleBordism I) X).carrier) (glueL (Generation.handleBordism I) X)
              fun i => glueR (Generation.handleBordism I) X ∘ F i)
            (Generation.handlesPiece I (g + 1)) := by
      rintro _ _ rfl h
      obtain rfl := eq_of_heq h
      exact ⟨rfl, HEq.rfl⟩
    exact step _ _ (tower_eq g).1 (tower_eq g).2

/-- **The closed row of an input is the standard value**, handle by handle. -/
theorem surface_eq (g : ℕ) :
    surfaceValue I.data g = Generation.valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (Generation.closedComponentSentence.{0} g) ∧
      HEq (surfaceHandle I.data g) (Generation.componentHandle I g) := by
  have step : ∀ (X : BordismB circle circle)
      (F : Fin g → (Generation.handleBordism I).carrier → X.carrier),
      X = Generation.handlesValue I g → HEq F (Generation.handlesPiece I g) →
      glue I.unit (glue X (BordismB.reverse I.unit)) = Generation.valueBordism (fun _ => I.data.obj)
          (dataHom I.data) (Generation.closedComponentSentence.{0} g) ∧
        HEq (fun i => glueR I.unit (glue X (BordismB.reverse I.unit)) ∘
            glueL X (BordismB.reverse I.unit) ∘ F i) (Generation.componentHandle I g) := by
    rintro _ _ rfl h
    obtain rfl := eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩
  exact step _ _ (tower_eq I g).1 (tower_eq I g).2

end BordismPresentation.Action
