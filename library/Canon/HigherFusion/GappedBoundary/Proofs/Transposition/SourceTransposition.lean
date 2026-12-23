/-
A 1-morphism out of an object transposed to the 1-morphisms from the object to itself.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.EndDuals
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.CounitArrows

/-!
# Transposition to the source

For a 1-morphism `f : a ⟶ b` with a right adjoint, whiskering by `f` followed by a counit is an
equivalence from the 2-morphisms out of an identity of `a` into some `w : a ⟶ a` onto the
endomorphisms of `f`.

* `HigherFusion.exists_transposition_source`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

/-- Whiskering by `f` followed by some counit is an equivalence onto the endomorphisms of `f`. -/
theorem exists_isEquivalence_whiskerSnd_counit {f f' : (X.homSpace a b).Obj}
    {g : (X.homSpace b a).Obj} {w : (X.homSpace a a).Obj} {p' : (X.homSpace a b).Obj}
    (τ' : (arrowSpan hX a a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f f'))
    [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
      (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk g)) :
    ∃ e₀ : hoCat ((X.homSpace a b).homSpace p' f),
      ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
        compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀).IsEquivalence := by
  obtain ⟨e₀, he₀⟩ := exists_map_homMk_eq (arrowHom hX a b)
    (isCompleteNFoldSegal_homSpace hX a b).1
    (((arrowFrame hX a a b).iso τ').hom ≫
      (arrowHom hX a a).obj (hoCat.mk w) ◁ inv ((arrowHom hX a b).map (hoCat.homMk l.as)) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX a b).obj (hoCat.mk f) ◁ adj.counit ≫ (ρ_ _).hom)
  exact ⟨e₀, isEquivalence_whiskerSnd_arrows hX (leftUnitPoint hX a b f) τ' l adj ψ e₀ he₀⟩

/-- **Transposition to the source.** When the arrows have adjoints, whiskering by `f : a ⟶ b` and
composing with a counit is an equivalence from the 2-morphisms out of an identity of `a` to some
arrow `w` onto the endomorphisms of `f`. -/
theorem exists_transposition_source (h : AdmitsAdjointCells (X.cells 1))
    (f : (X.homSpace a b).Obj) :
    ∃ (w : (X.homSpace a a).Obj) (f' p' : (X.homSpace a b).Obj)
      (τ' : (arrowSpan hX a a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f f'))
      (e₀ : hoCat ((X.homSpace a b).homSpace p' f)),
      ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
        compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀).IsEquivalence := by
  obtain ⟨g₁, ⟨adj₁⟩⟩ := (adjoints_of_admitsAdjointCells (n := n + 1) hX h
    ((arrowHom hX a b).obj (hoCat.mk f))).2
  have := essSurj_markedHom (n := n + 1) hX (x := b) (y := a)
  let g := (arrowHom hX b a).objPreimage g₁
  let adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj g) := adj₁.ofIsoRight ((arrowHom hX b a).objObjPreimageIso g₁).symm
  have := essSurj_markedHom (n := n + 1) hX (x := a) (y := a)
  let w₀ := (arrowHom hX a a).objPreimage
    ((arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj g)
  let i₀ := (arrowHom hX a a).objObjPreimageIso
    ((arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj g)
  have := (arrowSpan hX a a b).isPairSpan.isEquivalence
  let S := Functor.prod' (hoCat.map (arrowSpan hX a a b).first)
    (hoCat.map (arrowSpan hX a a b).second)
  let t := (S.objPreimage (w₀, hoCat.mk f)).as
  let it : S.obj (hoCat.mk t) ≅ (w₀, hoCat.mk f) := S.objObjPreimageIso _
  let τ' : (arrowSpan hX a a b).Point (objMap (arrowSpan hX a a b).first t)
      (objMap (arrowSpan hX a a b).second t) (objMap (arrowSpan hX a a b).third t) :=
    ⟨t, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a b).1
    ((CategoryTheory.Prod.snd _ _).mapIso it).symm
  let ψ : (arrowHom hX a a).obj (hoCat.mk (objMap (arrowSpan hX a a b).first t)) ≅
      (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk g.as) :=
    (arrowHom hX a a).mapIso ((CategoryTheory.Prod.fst _ _).mapIso it) ≪≫ i₀
  obtain ⟨e₀, he⟩ :=
    @exists_isEquivalence_whiskerSnd_counit _ _ hX _ _ _ _ g.as _ _ τ' (hoCat.mk k) hk adj ψ
  exact ⟨_, _, _, τ', hoCat.mk k, e₀, he⟩

end HigherFusion

end
