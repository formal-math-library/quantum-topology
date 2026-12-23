/-
Cyclic words with one letter.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Pieces
import Canon.Lemmas.ChainFactorization.CircleResolution.Arrow
import Canon.Lemmas.FurtherNotions.CircleCap.Doubling

/-!
# Cyclic words with one letter

The annulus with one interval on a side and a circle as the other factors through the complex of
cyclic words.

* `ChainFactorization.CircleResolution.letter`: the cyclic word with one letter.
* `ChainFactorization.CircleResolution.exists_comp_annuli`: the factorisation.
-/

universe u

noncomputable section

namespace CategoryTheory.Twisted

open ChainDGCategory

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {X : Twisted R (Sums.{u} R C)} {r : X.obj.ι → ℕ}

/-- The inclusion of a summand of lowest rank is closed. -/
theorem HasRank.closedDegZero_summandIncl (hX : X.HasRank r) {i : X.obj.ι} (hi : ∀ j, r i ≤ r j) :
    closedDegZero _ (summandIncl X i) :=
  ⟨summandIncl_mem i, Subtype.ext (funext fun _ =>
    (d_summandIncl_apply i).trans (Sums.row_ext fun j => hX i j (hi j)))⟩

end CategoryTheory.Twisted

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau AnnulusFreeness
  ClosedSector CellList FurtherNotions.CircleCap

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} (b : L)

/-- The cyclic word with one letter. -/
def letter : ClosedWord L := .ofCorners [b] (List.cons_ne_nil b [])

/-- The interval of a cyclic word with one letter. -/
def letterIso : BoundaryIso (capInterval b) (openBoundary (arcs (letter b).1)) where
  closed := Equiv.refl (Fin 0)
  intervals := Equiv.refl (Fin 1)
  src_eq o := by
    obtain rfl : o = 0 := Subsingleton.elim (α := Fin 1) o 0
    rfl
  tgt_eq o := by
    obtain rfl : o = 0 := Subsingleton.elim (α := Fin 1) o 0
    rfl

theorem genCell_letter : genCell (circleWord (letter b).corners) =
    (annulusCell b).reindex ((letterIso b).trans (letter b).cornersIso) (.refl _) := by
  let s : Fin (circleTarget (letter b).corners).numOpen :=
    cutSlot _ (circleWord (letter b).corners) (.inr ⟨0, (0 : Fin 1)⟩)
  let e := (letterIso b).trans (letter b).cornersIso
  have h : s = e.intervals 0 := Subsingleton.elim (α := Fin 1) _ _
  have h₀ : s.val = 0 := congrArg Fin.val (Subsingleton.elim (α := Fin 1) s 0)
  change [.annulus 0 [(s.val, some b)], .openIn s s.val] =
    [CellItem.annulus 0 [(0, some b)], .openIn (e.intervals 0) 0]
  rw [h₀, h]

/-- The annulus of a word with one letter. -/
theorem relabelIso_comp_annulus :
    (OpenClosed.relabelIso (X := ⟨capInterval b⟩)
      (Y := (openInclusion K d L).obj (wordObject (letter b))) (letterIso b)).hom ≫
        annulus K d (letter b) = closeInterval K d b := by
  let e := (letterIso b).trans (letter b).cornersIso
  have hr := (isNodal_annulusCell b).reindex e (.refl _)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ annulusGen K d (letter b)) (glueChain_surfaceRelabel (letterIso b)
    (letter b).cornersIso)).trans ?_
  change glueChain K d _ _ _ (surfaceRelabel K d e)
    (chainClass K d (genCell (circleWord (letter b).corners))) = chainClass K d (annulusCell b)
  rw [genCell_letter, surfaceRelabel, glueChain_chainClass (isNodal_relabelling_iso e) hr,
    glueSum_relabelling_iso_left e hr]
  exact congrArg _ (reindex_symm_reindex e (.refl _) _)

/-- **The annulus of an interval, through the complex of cyclic words.** -/
theorem exists_comp_annuli : ∃ j : (TwistedComplexes.inclusion K (OpenClosed K d L)).obj
    ⟨capInterval b⟩ ⟶ closedResolution K d L, closedDegZero _ j ∧
      j ≫ annuli K d L = (TwistedComplexes.inclusion K _).map (closeInterval K d b) := by
  let F := TwistedComplexes.inclusion.{u} K (OpenClosed K d L)
  let e : (⟨capInterval b⟩ : OpenClosed K d L) ⟶
    (openInclusion K d L).obj (wordObject (letter b)) := (OpenClosed.relabelIso (letterIso b)).hom
  let i : F.obj ((openInclusion K d L).obj (wordObject (letter b))) ⟶ closedResolution K d L :=
    Twisted.summandIncl (closedResolution K d L) (letter b)
  have hi : i ≫ annuli K d L = F.map (annulus K d (letter b)) :=
    Subtype.ext (funext fun _ => Sums.one_mul (annuliMat K d L) (letter b))
  refine ⟨F.map e ≫ i, (closedDegZero _).comp_mem _ _ (F.closedDegZero_map ?_) ?_, ?_⟩
  · exact ⟨surfaceRelabel_mem _, boundaryChain_surfaceRelabel _⟩
  · exact hasRank_closedResolution.closedDegZero_summandIncl fun V => V.one_le_size
  · rw [Category.assoc, hi, ← F.map_comp]
    exact congrArg F.map (relabelIso_comp_annulus b)

end ChainFactorization.CircleResolution
