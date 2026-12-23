/-
Splittings of arrows whiskered by an arrow with a right adjoint.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.CounitArrows
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.WhiskerAdjoints
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.WhiskeredSplitting

/-!
# Splittings whiskered by an adjoint arrow

In a complete fold Segal space whiskering on the right by an arrow with a right adjoint is a left
and a right adjoint, when the 2-morphisms between the arrows whiskered have adjoints. So it carries
a splitting to one between the composites.

* `HigherFusion.adjoints_whiskerSnd_arrows`
* `HigherFusion.ArrowSplitting.exists_whiskered_arrows`
-/

universe v

open CategoryTheory CategoryTheory.Limits HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {a b c : X.Obj} {f : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
  (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
    ((arrowHom hX b a).obj (hoCat.mk g)))
  (hadj : ∀ {x y : (X.homSpace c a).Obj}
    (h : markedObj (isCompleteNFoldSegal_homSpace hX c a) x ⟶
      markedObj (isCompleteNFoldSegal_homSpace hX c a) y),
    (∃ l, Nonempty (Bicategory.Adjunction l h)) ∧ ∃ r, Nonempty (Bicategory.Adjunction h r))

include adj hadj in
/-- **Whiskering on the right by a left adjoint is an adjoint on both sides.** -/
theorem adjoints_whiskerSnd_arrows {y : (X.homSpace c a).Obj} {p : (X.homSpace c b).Obj}
    (τ : (arrowSpan hX c a b).Point y f p) :
    ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ.swap
        (hoCat.mk ((X.homSpace a b).idHom f))).IsLeftAdjoint ∧
      ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ.swap
        (hoCat.mk ((X.homSpace a b).idHom f))).IsRightAdjoint :=
  adjoints_whiskerFst (isCompleteNFoldSegal_homSpace hX c a)
    (isCompleteNFoldSegal_homSpace hX c b)
    ((arrowFrame hX a b a).swap (isCompleteNFoldSegal_homSpace hX a a))
    ((arrowFrame hX c a b).swap (isCompleteNFoldSegal_homSpace hX c b))
    ((arrowFrame hX b a b).swap (isCompleteNFoldSegal_homSpace hX b b))
    ((arrowFrame hX c a a).swap (isCompleteNFoldSegal_homSpace hX c a))
    ((arrowFrame hX c b a).swap (isCompleteNFoldSegal_homSpace hX c a))
    ((arrowFrame hX c b b).swap (isCompleteNFoldSegal_homSpace hX c b))
    (tripleAssoc hX c a b a).swap ((isFramed_tripleAssoc hX c a b a).swap
      (isCompleteNFoldSegal_homSpace hX c b) (isCompleteNFoldSegal_homSpace hX a a)
      (isCompleteNFoldSegal_homSpace hX c a))
    (tripleAssoc hX c b a b).swap ((isFramed_tripleAssoc hX c b a b).swap
      (isCompleteNFoldSegal_homSpace hX c a) (isCompleteNFoldSegal_homSpace hX b b)
      (isCompleteNFoldSegal_homSpace hX c b))
    (rightUnitPoint hX c a) (exists_whiskerFst_rightUnitPoint hX c a)
    (fun _ => (nonempty_pathArrow_iso_id hX a _).map
      (_root_.Bicategory.Opposite.opFunctor _ _).mapIso)
    (rightUnitPoint hX c b) (exists_whiskerFst_rightUnitPoint hX c b)
    (fun _ => (nonempty_pathArrow_iso_id hX b _).map
      (_root_.Bicategory.Opposite.opFunctor _ _).mapIso)
    hadj τ.swap (opAdjunction adj)

include adj hadj in
/-- **A splitting whiskered by an arrow with a right adjoint.** -/
theorem ArrowSplitting.exists_whiskered_arrows {o q : (X.homSpace c a).Obj}
    {o' q' : (X.homSpace c b).Obj} {κ : Type} (τo : (arrowSpan hX c a b).Point o f o')
    (τq : (arrowSpan hX c a b).Point q f q')
    (A : ArrowSplitting (isCompleteNFoldSegal_homSpace hX c a) o q κ) :
    ∃ A' : ArrowSplitting (isCompleteNFoldSegal_homSpace hX c b) o' q' κ,
      ∀ j, A'.s j = ((arrowSpan hX c a b).swap.whiskerFst τo.swap τq.swap
          (hoCat.mk ((X.homSpace a b).idHom f))).obj (A.s j) ∧
        A'.p j = ((arrowSpan hX c a b).swap.whiskerFst τq.swap τo.swap
          (hoCat.mk ((X.homSpace a b).idHom f))).obj (A.p j) := by
  obtain ⟨_, _⟩ := adjoints_whiskerSnd_arrows hX adj hadj τq
  obtain ⟨_, _⟩ := adjoints_whiskerSnd_arrows hX adj hadj τo
  refine ArrowSplitting.exists_whiskered (arrowSpan hX c a b).swap
    (isCompleteNFoldSegal_homSpace hX c b) τo.swap τq.swap A fun {k} hk => ?_
  let W := (arrowSpan hX c a b).swap.whiskerFst τo.swap τo.swap
    (hoCat.mk ((X.homSpace a b).idHom f))
  let i := IsInitial.isInitialObj W k hk.isInitial
  let t := IsTerminal.isTerminalObj W k hk.isTerminal
  exact ⟨fun Y => ⟨⟨⟨i.to Y⟩, fun _ => i.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨t.from Y⟩, fun _ => t.hom_ext _ _⟩⟩⟩

end HigherFusion

end
