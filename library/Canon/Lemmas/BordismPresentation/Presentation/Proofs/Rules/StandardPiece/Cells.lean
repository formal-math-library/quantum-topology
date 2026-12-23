/-
The standard pieces between the standard surfaces and their cells in a model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardGivesCell
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective

/-!
# Standard pieces from the standard paragraphs

The six standard paragraphs are one family of cells between standard closed sentences: a new
component, a handle inserted and two components joined, and the three reversed.  Under a model in
bordisms each has a class between standard surfaces and under a second model a value, and these,
with values of diffeomorphisms, are standard pieces.  The rules of surgery which standard pieces
give have the value of the second model on each of the six and on every diffeomorphism cell with
the value given to its class.

## Main definitions

* `BordismPresentation.StandardPiece.Cell`, with `src`, `tgt`, `para`, `cls`: the cells.
* `BordismPresentation.StandardPiece.IsStandardCell P`: one of the six, or a cell of `P`.
* `BordismPresentation.StandardPiece.standardPieces`: the standard pieces.

## Main results

* `BordismPresentation.StandardPiece.givesCell_of_isStandardCell`: the rules give the cells.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation RibbonGen₁ RibbonGen₂

/-- The standard pieces: a component without handles added or removed, a handle of the first
component inserted or removed, the first two components joined or the first one split. -/
inductive Cell : Type
  /-- A component without handles added. -/
  | birth (hs : List ℕ)
  /-- A component without handles removed. -/
  | death (hs : List ℕ)
  /-- A handle inserted in a component with `a` handles. -/
  | genus (a : ℕ) (hs : List ℕ)
  /-- A handle removed from a component with `a + 1` handles. -/
  | lower (a : ℕ) (hs : List ℕ)
  /-- Components with `a` and `b` handles joined. -/
  | join (a b : ℕ) (hs : List ℕ)
  /-- A component split into components with `a` and `b` handles. -/
  | split (a b : ℕ) (hs : List ℕ)

/-- The incoming standard surface of a standard piece. -/
def Cell.src : Cell → List ℕ
  | .birth hs => hs
  | .death hs => 0 :: hs
  | .genus a hs => a :: hs
  | .lower a hs => (a + 1) :: hs
  | .join a b hs => a :: b :: hs
  | .split a b hs => (b + a) :: hs

/-- The outgoing standard surface of a standard piece. -/
def Cell.tgt : Cell → List ℕ
  | .birth hs => 0 :: hs
  | .death hs => hs
  | .genus a hs => (a + 1) :: hs
  | .lower a hs => a :: hs
  | .join a b hs => (b + a) :: hs
  | .split a b hs => a :: b :: hs

/-- The paragraph of a standard piece. -/
def Cell.para : ∀ c : Cell,
    Paragraph RibbonGen₂.{0} (closedStandard c.src) (closedStandard c.tgt)
  | .birth hs => birthPara hs
  | .death hs => deathPara hs
  | .genus a hs => genusPara a hs
  | .lower a hs => lowerPara a hs
  | .join a b hs => joinPara a b hs
  | .split a b hs => splitPara a b hs

/-- One of the six standard cells, or a cell of `P`. -/
inductive IsStandardCell
    (P : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop) :
    ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop
  /-- A standard piece. -/
  | piece (c : Cell) : IsStandardCell P c.src c.tgt c.para
  /-- A cell of `P`. -/
  | other {hs hs' : List ℕ} {p} : P hs hs' p → IsStandardCell P hs hs' p

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- The class of a standard piece between the standard surfaces. -/
def Cell.cls (c : Cell) : standardSurface φ₀ c.src ⟶ standardSurface φ₀ c.tgt :=
  (toClass_surjective (φ₀.paragraph c.para)).choose

/-- It is the value of the paragraph. -/
theorem Cell.toClass_cls (c : Cell) : toClass (c.cls φ₀) = φ₀.paragraph c.para :=
  (toClass_surjective (φ₀.paragraph c.para)).choose_spec

open Surgery in
/-- **The standard pieces with the values of a model**, from values of diffeomorphisms, the
structures of pieces, the cover, the translations and naturality. -/
@[reducible] def standardPieces
    (map : ∀ {i j : List ℕ} (x : standardSurface φ₀ i ⟶ standardSurface φ₀ j),
      diffeoClasses 2 x → (φ.sentence (closedStandard i) ⟶ φ.sentence (closedStandard j)))
    (map_id : ∀ i, map (𝟙 (standardSurface φ₀ i)) ((diffeoClasses 2).id_mem _) = 𝟙 _)
    (map_comp : ∀ {i j k : List ℕ} {x : standardSurface φ₀ i ⟶ standardSurface φ₀ j}
      {y : standardSurface φ₀ j ⟶ standardSurface φ₀ k} (hx : diffeoClasses 2 x)
      (hy : diffeoClasses 2 y),
      map (x ≫ y) ((diffeoClasses 2).comp_mem x y hx hy) = map x hx ≫ map y hy)
    (piece : ∀ c : Cell, Piece (c.cls φ₀))
    (cover : ∀ L : ClosedOrientedManifold 2, ∃ (i : List ℕ)
      (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ i).carrier),
      L.orientation.Preserves (standardSurface φ₀ i).orientation f)
    (exists_translate : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x), ∃ (c : Cell)
      (f : (standardSurface φ₀ c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hf : (standardSurface φ₀ c.src).orientation.Preserves L.orientation f)
      (g : (standardSurface φ₀ c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
      (hg : (standardSurface φ₀ c.tgt).orientation.Preserves M.orientation g),
      (piece c).IsTranslate f hf g hg p)
    (natural : ∀ {c c' : Cell}
      (f : (standardSurface φ₀ c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ c'.src).carrier)
      (hf : (standardSurface φ₀ c.src).orientation.Preserves
        (standardSurface φ₀ c'.src).orientation f)
      (g : (standardSurface φ₀ c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ c'.tgt).carrier)
      (hg : (standardSurface φ₀ c.tgt).orientation.Preserves
        (standardSurface φ₀ c'.tgt).orientation g),
      (piece c).IsTranslate f hf g hg (piece c') →
      φ.paragraph c.para ≫ map _ (diffeoClasses.ofDiffeo g hg) =
        map _ (diffeoClasses.ofDiffeo f hf) ≫ φ.paragraph c'.para) :
    StandardPieces (φ.word .unit ⟶ φ.word .unit) (standardSurface φ₀) where
  obj hs := φ.sentence (closedStandard hs)
  map := map
  map_id := map_id
  map_comp := map_comp
  Cell := Cell
  src := Cell.src
  tgt := Cell.tgt
  cls := Cell.cls φ₀
  piece := piece
  cell c := φ.paragraph c.para
  cover := cover
  exists_translate := exists_translate
  natural := natural

variable {φ₀ φ} {map map_id map_comp piece cover exists_translate natural}

/-- **The rules give the standard cells**, if on the classes of the cells of `P` the values of
diffeomorphisms are those of the model. -/
theorem givesCell_of_isStandardCell
    (hexchange hcancel)
    {P : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop}
    (hP : ∀ {hs hs' : List ℕ} (p), P hs hs' p →
      ∀ x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs', toClass x = φ₀.paragraph p →
        ∃ hx, map x hx = φ.paragraph p)
    {hs hs' : List ℕ} {p} (h : IsStandardCell P hs hs' p) :
    ((standardPieces φ₀ φ map map_id map_comp piece cover exists_translate natural).toRules
        hexchange hcancel).GivesCell
      ((standardPieces φ₀ φ map map_id map_comp piece cover exists_translate
        natural).modelIso hexchange hcancel fun _ => Iso.refl _) p := by
  cases h with
  | piece c =>
    refine Surgery.StandardPieces.givesCell_of_cell _ hexchange hcancel _ c (c.toClass_cls φ₀) ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  | other hp =>
    obtain ⟨x, hx⟩ := toClass_surjective (φ₀.paragraph p)
    obtain ⟨hd, e⟩ := hP p hp x hx
    refine Surgery.StandardPieces.givesCell_of_map _ hexchange hcancel _ hd hx ?_
    exact (Category.id_comp _).trans ((Category.comp_id _).trans e)

end BordismPresentation.StandardPiece
