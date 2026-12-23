/-
Products of endomorphisms on classes.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.WitnessComposites
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.EndRead

/-!
# Products of endomorphisms on classes

Composition of bimodule functors is composition of the classes of their 2-morphisms, and a
category exhibiting endomorphisms has as tensor product their composite, the right factor first.

* `HigherFusion.homMk_two_comp`: composites of bimodule functors.
* `HigherFusion.nonempty_realize_compFunctor`: products in a category exhibiting endomorphisms.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading
open FusionFieldTheory (isCompleteNFoldSegal_oneHom)

noncomputable section

namespace HigherFusion

/-- The class of a composite of bimodule functors is the composite of their classes. -/
theorem homMk_two_comp {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    {C D : FinTensorCat.{0, 0, 1} ℂ} {M N Q : FinBimodCat ℂ C D} (f : M ⟶ N) (g : N ⟶ Q) :
    hoCat.homMk (P.two f) ≫ hoCat.homMk (P.two g) = hoCat.homMk (P.two (f ≫ g)) := by
  refine (P.three_hcomp M N Q).elim fun t ht => ht.elim fun a h => h.elim fun b h => h.elim
    fun c h => ?_
  have hinv := h.1 (f, g)
  exact homMk_comp_of_witness_two (isCompleteNFoldSegal_oneHom P C D) (hoCat.mk (t (f, g)))
    (@asIso _ _ _ _ (hoCat.homMk (a (f, g)))
      (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.1))
    (@asIso _ _ _ _ (hoCat.homMk (b (f, g)))
      (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.2.1))
    (@asIso _ _ _ _ (hoCat.homMk (c (f, g)))
      (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.2.2))

/-- The value of a composite of endomorphisms is the product of their values. -/
theorem nonempty_realize_compFunctor {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {f : Y.Obj} {Φ : Type 1} [Category.{0} Φ] [MonoidalCategory Φ]
    (EC : EndComparisons Y f Φ) (t t' : hoCat (Y.homSpace f f)) :
    Nonempty (EC.realize.obj ((compFunctor hY f f f).obj (t, t')) ≅
      EC.realize.obj t' ⊗ EC.realize.obj t) := by
  obtain ⟨i⟩ := nonempty_postcomposing_endRead hY EC ((markedHom hY f f).obj t')
  exact ⟨(endReadIso hY EC).symm.app _ ≪≫
    (endRead hY EC).mapIso (markedCompIsoApp hY t t') ≪≫ i.app ((markedHom hY f f).obj t) ≪≫
    MonoidalCategory.tensorIso ((endReadIso hY EC).app t') ((endReadIso hY EC).app t)⟩

end HigherFusion

end
