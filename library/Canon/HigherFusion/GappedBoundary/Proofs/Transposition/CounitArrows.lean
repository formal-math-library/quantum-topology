/-
Whiskering arrows followed by the counit of an adjunction.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Counit

/-!
# Transposition of 2-morphisms along adjoint arrows

In a complete fold Segal space let `f ⊣ g` in the homotopy bicategory. Whiskering by `g` on the
left, or by `f` on the right, followed by an arrow read as the whiskered counit, is an equivalence
of the homotopy categories of spaces of 2-morphisms.

* `HigherFusion.isEquivalence_whiskerFst_arrows`: whiskering on the left.
* `HigherFusion.isEquivalence_whiskerSnd_arrows`: whiskering on the right.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {a b c : X.Obj}

/-- **Whiskering on the left followed by the counit is an equivalence**: the arrows from `y` to
the composite of `f` and `o` are those from the composite of `g` and `y` to `o`, for `f ⊣ g`. -/
theorem isEquivalence_whiskerFst_arrows {f : (X.homSpace a b).Obj} {g g' : (X.homSpace b a).Obj}
    {y w : (X.homSpace a c).Obj} {p p' o : (X.homSpace b c).Obj}
    (τ : (arrowSpan hX b a c).Point g y p) (τ' : (arrowSpan hX b a c).Point g' w p')
    (l : hoCat ((X.homSpace b a).homSpace g g')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX a c).obj (hoCat.mk w) ≅
      (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b c).obj (hoCat.mk o))
    (e₀ : hoCat ((X.homSpace b c).homSpace p' o))
    (he₀ : (arrowHom hX b c).map (hoCat.homMk e₀.as) = ((arrowFrame hX b a c).iso τ').hom ≫
      inv ((arrowHom hX b a).map (hoCat.homMk l.as)) ▷ (arrowHom hX a c).obj (hoCat.mk w) ≫
        (arrowHom hX b a).obj (hoCat.mk g) ◁ ψ.hom ≫ (α_ _ _ _).inv ≫
          adj.counit ▷ (arrowHom hX b c).obj (hoCat.mk o) ≫ (λ_ _).hom) :
    ((arrowSpan hX b a c).whiskerFst τ τ' l ⋙
      compRight (isCompleteNFoldSegal_homSpace hX b c) p e₀).IsEquivalence :=
  isEquivalence_whiskerFst_counit (isCompleteNFoldSegal_homSpace hX a c)
    (isCompleteNFoldSegal_homSpace hX b c) (arrowFrame hX a b a) (arrowFrame hX b a c)
    (arrowFrame hX b a b) (arrowFrame hX a a c) (arrowFrame hX a b c) (arrowFrame hX b b c)
    (tripleAssoc hX a b a c) (isFramed_tripleAssoc hX a b a c) (tripleAssoc hX b a b c)
    (isFramed_tripleAssoc hX b a b c) (leftUnitPoint hX a c)
    (exists_whiskerFst_leftUnitPoint hX a c) (fun _ => nonempty_pathArrow_iso_id hX a _)
    (leftUnitPoint hX b c) (exists_whiskerFst_leftUnitPoint hX b c)
    (fun _ => nonempty_pathArrow_iso_id hX b _) τ τ' l adj ψ e₀ he₀

/-- **Whiskering on the right followed by the counit is an equivalence**: the arrows from `y` to
the composite of `o` and `g` are those from the composite of `y` and `f` to `o`, for `f ⊣ g`. -/
theorem isEquivalence_whiskerSnd_arrows {f f' : (X.homSpace a b).Obj} {g : (X.homSpace b a).Obj}
    {y w : (X.homSpace c a).Obj} {p p' o : (X.homSpace c b).Obj}
    (τ : (arrowSpan hX c a b).Point y f p) (τ' : (arrowSpan hX c a b).Point w f' p')
    (l : hoCat ((X.homSpace a b).homSpace f f')) [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
      (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
    (e₀ : hoCat ((X.homSpace c b).homSpace p' o))
    (he₀ : (arrowHom hX c b).map (hoCat.homMk e₀.as) = ((arrowFrame hX c a b).iso τ').hom ≫
      (arrowHom hX c a).obj (hoCat.mk w) ◁ inv ((arrowHom hX a b).map (hoCat.homMk l.as)) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX c b).obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom) :
    ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap l ⋙
      compRight (isCompleteNFoldSegal_homSpace hX c b) p e₀).IsEquivalence :=
  isEquivalence_whiskerSnd_counit (isCompleteNFoldSegal_homSpace hX c a)
    (isCompleteNFoldSegal_homSpace hX c b) (arrowFrame hX a b a) (arrowFrame hX c a b)
    (arrowFrame hX b a b) (arrowFrame hX c a a) (arrowFrame hX c b a) (arrowFrame hX c b b)
    (tripleAssoc hX c a b a) (isFramed_tripleAssoc hX c a b a) (tripleAssoc hX c b a b)
    (isFramed_tripleAssoc hX c b a b) (rightUnitPoint hX c a)
    (exists_whiskerFst_rightUnitPoint hX c a) (fun _ => nonempty_pathArrow_iso_id hX a _)
    (rightUnitPoint hX c b) (exists_whiskerFst_rightUnitPoint hX c b)
    (fun _ => nonempty_pathArrow_iso_id hX b _) τ τ' l adj ψ e₀ he₀

end HigherFusion

end
