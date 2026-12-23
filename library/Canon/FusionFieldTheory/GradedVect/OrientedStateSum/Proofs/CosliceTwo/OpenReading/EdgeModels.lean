/-
The levels of the décalages resolved over their rows, receiving the cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitResolved

/-!
# The cells in the resolved levels

The levels of the replacements of the décalages, resolved along the projection to the rows, have
strict rows and receive the cells of the décalages by levelwise trivial cofibrations, compatibly
with the moves of places and the rows.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.resolvedValue`, `resolvedValueMap`: the resolved levels.
* `FusionFieldTheory.CosliceTwo.toResolvedValue`: **the cells in them.**
* `FusionFieldTheory.CosliceTwo.horEval`, `verEval`: the two edges of an edge of the totals.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom lineIndex decalageFunctor)
open CobordismLow.Local (Index IsTarget)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The replacements of the rows at a place. -/
abbrev rowsValue (a b : SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridValue Z rowsConstant (levelEval m a b)

/-- The rows in their replacements. -/
def toRowsValue (a b : SimplexCategory) : placeRows Z m (pairIndex a b) ⟶ rowsValue Z m a b where
  app q := (Codiagonal.toLevels (rowsConstant.obj ((gridPower Z).obj q)) m).app (op (pairIndex a b))
  naturality _ _ u := (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map (rowsConstant.map ((gridPower Z).map u))))
      (Index.mk m (pairIndex a b))).symm

/-- A move of the place on the rows and their replacements. -/
theorem toRowsValue_move {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    toRowsValue Z m a' b' ≫ gridValueMap Z rowsConstant (levelEvalMap m f g) =
      placeRowsMove Z m (pairHom f g) ≫ toRowsValue Z m a b :=
  NatTrans.ext (funext fun q ↦
    ((Codiagonal.toLevels (rowsConstant.obj ((gridPower Z).obj q)) m).naturality
      (pairHom f g).op).symm)

/-- The projection to the rows commutes with the maps to the replacements. -/
theorem toGridModel_rowsValue (a b : SimplexCategory) :
    toGridModel Z m (pairIndex a b) ≫ projValue Z (levelEval m a b) =
      placeProj Z m (pairIndex a b) ≫ toRowsValue Z m a b :=
  NatTrans.ext (funext fun q ↦ NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map (decalageProjNat.app ((gridPower Z).obj q))))
      (Index.mk m (pairIndex a b)))

variable {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}

variable (E) in
/-- An invariant of the décalages resolved over that of the rows. -/
abbrev resolvedValue : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  resolved (projValue Z E)

/-- A map of resolved invariants. -/
abbrev resolvedValueMap (τ : E ⟶ E') : resolvedValue Z E ⟶ resolvedValue Z E' :=
  resolvedMap (gridValueMap Z decalageFunctor τ) (gridValueMap Z rowsConstant τ)
    (projValue_naturality Z τ)

/-- **The cells of the décalages in the resolved levels.** -/
def toResolvedValue (a b : SimplexCategory) :
    gridDecalage Z m (pairIndex a b) ⟶ resolvedValue Z (levelEval m a b) :=
  toGridModel Z m (pairIndex a b) ≫ resolve (projValue Z (levelEval m a b))

/-- The rows of a cell. -/
theorem toResolvedValue_image (a b : SimplexCategory) :
    toResolvedValue Z m a b ≫ resolvedImage _ =
      placeProj Z m (pairIndex a b) ≫ toRowsValue Z m a b := by
  rw [toResolvedValue, Category.assoc, resolve_image, toGridModel_rowsValue]

/-- Cells move with the places. -/
theorem toResolvedValue_move {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    toResolvedValue Z m a' b' ≫ resolvedValueMap Z (levelEvalMap m f g) =
      gridDecalageMove Z m (pairHom f g) ≫ toResolvedValue Z m a b := by
  rw [toResolvedValue, toResolvedValue, Category.assoc, resolve_resolvedMap, ← Category.assoc,
    ← Category.assoc (gridDecalageMove Z m (pairHom f g))]
  exact congrArg (· ≫ _) (toGridModel_move Z m (pairHom f g))

/-- The horizontal edge of an edge of the totals. -/
abbrev horEval : totalEval m ⦋1⦌ ⟶ levelEval m ⦋1⦌ ⦋0⦌ :=
  restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _)

/-- The vertical edge of an edge of the totals. -/
abbrev verEval : totalEval m ⦋1⦌ ⟶ levelEval m ⦋0⦌ ⦋1⦌ :=
  restrictNat m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (Codiagonal.isBelow_const_last _ _)

/-- An end of a horizontal edge, on the levels. -/
abbrev horEndEval (e : Fin 2) : levelEval m ⦋1⦌ ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
  levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)

/-- An end of a vertical edge, on the levels. -/
abbrev verEndEval (e : Fin 2) : levelEval m ⦋0⦌ ⦋1⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
  levelEvalMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)

/-- The horizontal edge ends where the vertical edge starts. -/
theorem horEval_end : horEval m ≫ horEndEval m 1 = verEval m ≫ verEndEval m 0 :=
  NatTrans.ext (funext fun C ↦ (Codiagonal.isPullback_edge C m).w)

/-- Maps of resolved invariants compose. -/
theorem resolvedValueMap_comp {E'' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    (τ : E ⟶ E') (τ' : E' ⟶ E'') :
    resolvedValueMap Z τ ≫ resolvedValueMap Z τ' = resolvedValueMap Z (τ ≫ τ') :=
  resolvedMap_comp ..

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The cells are Kan complexes. -/
theorem kanComplex_placeRows (p : Fin 2 → SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((placeRows Z m p).obj q) :=
  (isTarget_rowsConstant hZ hZ' q).kan ((m : SegalGamma), op p)

/-- The replaced rows are Kan complexes. -/
theorem kanComplex_rowsValue (a b : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((rowsValue Z m a b).obj q) :=
  kanComplex_levelEval a b _ (isTarget_rowsConstant hZ hZ' q)

/-- Resolved invariants with fibrant values are Kan complexes. -/
theorem kanComplex_resolvedValue (hE : ∀ C, IsTarget C → SSet.KanComplex (E.obj C))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((resolvedValue Z E).obj q) :=
  have : SSet.KanComplex ((gridValue Z decalageFunctor E).obj q) :=
    hE _ (isTarget_gridDecalage hZ hZ' q)
  have : SSet.KanComplex ((gridValue Z rowsConstant E).obj q) :=
    hE _ (isTarget_rowsConstant hZ hZ' q)
  kanComplex_hoPullback ((projValue Z E).app q) ((𝟙 (gridValue Z rowsConstant E) : _ ⟶ _).app q)

/-- **The cells are equivalent to the resolved levels.** -/
theorem isWeakEquivalence_toResolvedValue (a b : SimplexCategory)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toResolvedValue Z m a b).app q) := by
  have : SSet.KanComplex ((gridModel Z m (pairIndex a b)).obj q) :=
    Codiagonal.kanComplex_level (isTarget_gridDecalage hZ hZ' q) (op (pairIndex a b))
  have := kanComplex_rowsValue m hZ hZ' a b q
  refine (Codiagonal.isWeakEquivalence_toLevels (Codiagonal.decalage ((gridPower Z).obj q)) m
    (op (pairIndex a b))).comp ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
      ((projValue Z (levelEval m a b)).app q) (isWeakEquivalence_id _)) ?_
  refine (congrArg IsWeakEquivalence
    (NatTrans.congr_app (resolve_cell (projValue Z (levelEval m a b))) q)).mpr ?_
  exact isWeakEquivalence_id _

omit hZ hZ' in
/-- The cells inject into the resolved levels. -/
theorem mono_toResolvedValue (a b : SimplexCategory) : Mono (toResolvedValue Z m a b) :=
  have : ∀ q, Mono ((toGridModel Z m (pairIndex a b)).app q) := fun q ↦
    Codiagonal.mono_toLevels_app (Codiagonal.decalage ((gridPower Z).obj q)) m (op (pairIndex a b))
  have : Mono (toGridModel Z m (pairIndex a b)) := NatTrans.mono_of_mono_app _
  have : Mono (resolve (projValue Z (levelEval m a b))) := mono_of_mono_fac (resolve_cell _)
  mono_comp _ _

omit hZ hZ' in
/-- The rows inject into their replacements. -/
theorem mono_toRowsValue (a b : SimplexCategory) : Mono (toRowsValue Z m a b) :=
  have : ∀ q, Mono ((toRowsValue Z m a b).app q) := fun q ↦
    Codiagonal.mono_toLevels_app (rowsConstant.obj ((gridPower Z).obj q)) m (op (pairIndex a b))
  NatTrans.mono_of_mono_app _

omit hZ hZ' in
/-- The rows are equivalent to their replacements. -/
theorem isWeakEquivalence_toRowsValue (a b : SimplexCategory)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toRowsValue Z m a b).app q) :=
  Codiagonal.isWeakEquivalence_toLevels (rowsConstant.obj ((gridPower Z).obj q)) m
    (op (pairIndex a b))

end FusionFieldTheory.CosliceTwo
