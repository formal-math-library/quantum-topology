/-
Endomorphisms in the homotopy bicategory read in a category of endomorphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedArrows
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopCrossing

/-!
# Endomorphisms of an object read in a category exhibiting them

A monoidal category `Φ` exhibiting the endomorphisms of an object `f` of a complete fold Segal
space is equivalent to the endomorphisms of `f` in the homotopy bicategory, the tensor product
being composition with the right factor first.

* `HigherFusion.endRead`: the equivalence.
* `HigherFusion.endReadIso`: it realises the arrows.
* `HigherFusion.nonempty_postcomposing_endRead`: composition with an endomorphism is tensoring
  with its value on the left.
-/

universe u v w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} (hY : IsCompleteNFoldSegal Y) {f : Y.Obj}
  {Φ : Type w} [Category.{v} Φ] [MonoidalCategory Φ] (EC : EndComparisons Y f Φ)

/-- The endomorphisms of the mark of `f`, read in `Φ`. -/
def endRead : (markedObj hY f ⟶ markedObj hY f) ⥤ Φ :=
  mopFunctor _ ⋙ markedTransfer hY (markedObj hY f) rfl EC.toReading

/-- On the arrows it is the comparison. -/
def endReadIso : markedHom hY f f ⋙ endRead hY EC ≅ EC.realize :=
  haveI := markedReading_realize_isEquivalence hY f (markedObj hY f) rfl
  EndReading.functorIso (markedReading hY f (markedObj hY f) rfl) EC.toReading

/-- The reading is an equivalence. -/
theorem isEquivalence_endRead : (endRead hY EC).IsEquivalence := by
  have := EC.isEquivalence
  have := markedReading_realize_isEquivalence hY f (markedObj hY f) rfl
  have : (mopFunctor (markedObj hY f ⟶ markedObj hY f)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  have : EC.toReading.realize.IsEquivalence := EC.isEquivalence
  unfold endRead markedTransfer EndReading.functor
  infer_instance

/-- **Composition with an endomorphism is tensoring with it on the left.** -/
theorem nonempty_postcomposing_endRead (y : markedObj hY f ⟶ markedObj hY f) :
    Nonempty ((Bicategory.postcomposing _ _ _).obj y ⋙ endRead hY EC ≅
      endRead hY EC ⋙ tensorLeft ((endRead hY EC).obj y)) := by
  let F := markedTransfer hY (markedObj hY f) rfl EC.toReading
  let _ : F.Monoidal := markedTransferMonoidal hY (markedObj hY f) rfl EC.toReading
  exact ⟨NatIso.ofComponents (fun x => (Functor.Monoidal.μIso F (MonoidalOpposite.mop y)
      (MonoidalOpposite.mop x)).symm)
    fun {x x'} φ => (Functor.OplaxMonoidal.δ_natural_right F (MonoidalOpposite.mop y)
      φ.mop).symm⟩

end HigherFusion

end
