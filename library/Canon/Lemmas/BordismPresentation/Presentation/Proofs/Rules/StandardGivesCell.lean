/-
Standard cells get the values of the model from rules made of standard pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.FaithfulOfRules
import Canon.Lemmas.BordismPresentation.Presentation.Rules.OfStandard

/-!
# The values of standard cells

Values of standard pieces in the category of closed 1-cells of a model give, through the
identifications of the values of standard surfaces, the model's values to the paragraphs whose
classes are those of the standard pieces or of diffeomorphisms.

## Main results

* `Surgery.Rules.givesCell_of_piece`, `Surgery.Rules.givesCell_of_diffeo`: one class decides.
* `Surgery.StandardPieces.givesCell_of_cell`, `Surgery.StandardPieces.givesCell_of_map`: the
  cells of standard pieces and of diffeomorphisms between standard surfaces.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.Surgery

open Generation

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}

namespace Rules

variable {R : Rules (φ.word .unit ⟶ φ.word .unit)}
  {i : ∀ hs, R.obj (standardSurface φ₀ hs) ≅ φ.sentence (closedStandard hs)} {hs hs' : List ℕ}
  {c : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs) (closedStandard hs')}
  {x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs'}

/-- A piece on the class of a cell with the value of the cell gives the cell. -/
theorem givesCell_of_piece (h : toClass x = φ₀.paragraph c) (p : Piece x)
    (e : (i hs).inv ≫ R.el p ≫ (i hs').hom = φ.paragraph c) : R.GivesCell i c := by
  intro y hy
  obtain rfl : x = y := toClass_injective (h.trans hy.symm)
  exact .inr ⟨p, e⟩

/-- A diffeomorphism on the class of a cell with the value of the cell gives the cell. -/
theorem givesCell_of_diffeo (h : toClass x = φ₀.paragraph c) (hx : diffeoClasses 2 x)
    (e : (i hs).inv ≫ R.map x hx ≫ (i hs').hom = φ.paragraph c) : R.GivesCell i c := by
  intro y hy
  obtain rfl : x = y := toClass_injective (h.trans hy.symm)
  exact .inl ⟨hx, e⟩

end Rules

namespace StandardPieces

variable (S : StandardPieces (φ.word .unit ⟶ φ.word .unit) (standardSurface φ₀))
  (hexchange : ∀ {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'}
    {y' : M' ⟶ N} (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y'),
    x ≫ y = x' ≫ y' → p.index = p'.index → q.index = q'.index →
    Carried y p.outCircle p'.outCircle → Carried y' q'.outCircle q.outCircle →
    Carried x q'.inCircle q.inCircle → Carried x' p.inCircle p'.inCircle →
    Apart p.outCircle q.inCircle → Apart q'.outCircle p'.inCircle →
    Apart p'.outCircle q.outCircle → Apart p.inCircle q'.inCircle →
    S.el p ≫ S.el q = S.el q' ≫ S.el p')
  (hcancel : ∀ {L M N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} (p : Piece x)
    (q : Piece y) (hxy : diffeoClasses 2 (x ≫ y)),
    q.index = p.index + 1 → CrossesOnce p.outCircle q.inCircle →
    S.el p ≫ S.el q = S.mapOf _ hxy)
  (j : ∀ hs, S.obj hs ≅ φ.sentence (closedStandard hs))

/-- The identification of the values of a standard surface under the rules and under the model. -/
abbrev modelIso (hs : List ℕ) :
    (S.toRules hexchange hcancel).obj (standardSurface φ₀ hs) ≅
      φ.sentence (closedStandard hs) :=
  S.standardIso hs ≪≫ j hs

/-- **The cell of a standard piece is given** its value. -/
theorem givesCell_of_cell (c : S.Cell)
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (S.src c))
      (closedStandard (S.tgt c))}
    (hcls : toClass (S.cls c) = φ₀.paragraph p)
    (hval : (j (S.src c)).inv ≫ S.cell c ≫ (j (S.tgt c)).hom = φ.paragraph p) :
    (S.toRules hexchange hcancel).GivesCell (S.modelIso hexchange hcancel j) p := by
  refine Rules.givesCell_of_piece hcls (S.piece c) ?_
  rw [← hval, ← S.el_standard c]
  simp [modelIso, toRules]

/-- **The cell of a diffeomorphism is given** its value. -/
theorem givesCell_of_map {hs hs' : List ℕ} {x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs'}
    (hx : diffeoClasses 2 x)
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs)
      (closedStandard hs')}
    (hcls : toClass x = φ₀.paragraph p)
    (hval : (j hs).inv ≫ S.map x hx ≫ (j hs').hom = φ.paragraph p) :
    (S.toRules hexchange hcancel).GivesCell (S.modelIso hexchange hcancel j) p := by
  refine Rules.givesCell_of_diffeo hcls hx ?_
  rw [← hval, ← S.mapOf_standard x hx]
  simp [modelIso, toRules]

end StandardPieces

end BordismPresentation.Surgery
