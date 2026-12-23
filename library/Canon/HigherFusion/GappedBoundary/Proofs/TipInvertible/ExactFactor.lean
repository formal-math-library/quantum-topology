/-
An arrow cut from another by an exact idempotent is carried to it by an invertible arrow once the
idempotent splits.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageSplit
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SplitTranspose

/-!
# Exact factors

An arrow `r` is an exact factor of an arrow `f` when both have sections and `r` splits, bijectively
on classes, the whiskering by `f` of an exact idempotent of an arrow with a right adjoint. In a
target where this idempotent and its mate split, `f` followed by an invertible arrow is `r`.

* `HigherFusion.IsExactFactor`
* `HigherFusion.IsExactFactor.exists_isIso_comp`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X}

/-- The mate of an idempotent is an idempotent. -/
theorem comp_self_of_conjugateEquiv {x z : X.Obj} {K : (X.homSpace x z).Obj}
    {K' : (X.homSpace z x).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX x z).obj (hoCat.mk K))
      ((arrowHom hX z x).obj (hoCat.mk K')))
    {q : hoCat.mk K ⟶ hoCat.mk K} {q' : hoCat.mk K' ⟶ hoCat.mk K'}
    (hm : Bicategory.conjugateEquiv adj adj ((arrowHom hX x z).map q) =
      (arrowHom hX z x).map q') (hq : q ≫ q = q) : q' ≫ q' = q' := by
  refine (arrowHom hX z x).map_injective ?_
  rw [Functor.map_comp, ← hm, Bicategory.conjugateEquiv_comp, ← Functor.map_comp, hq]

variable (hX) in
/-- The arrow `r` splits, bijectively on classes, the whiskering by `f` of an idempotent class of a
retract of the identity on an arrow with a right adjoint, and both arrows have sections. -/
def IsExactFactor {u x z : X.Obj} (f : (X.homSpace u x).Obj) (r : (X.homSpace u z).Obj) : Prop :=
  ∃ (g : (X.homSpace x u).Obj) (r' : (X.homSpace z u).Obj)
    (_ : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    (_ : Bicategory.Adjunction ((arrowHom hX u z).obj (hoCat.mk r))
      ((arrowHom hX z u).obj (hoCat.mk r')))
    (_ : HasSection hX f g) (_ : HasSection hX r r')
    (K : (X.homSpace x z).Obj) (K' : (X.homSpace z x).Obj)
    (adj : Bicategory.Adjunction ((arrowHom hX x z).obj (hoCat.mk K))
      ((arrowHom hX z x).obj (hoCat.mk K')))
    (_ : HasPartner hX adj.unit) (_ : HasPartner hX adj.counit)
    (q : hoCat.mk K ⟶ hoCat.mk K) (q' : hoCat.mk K' ⟶ hoCat.mk K')
    (_ : IsIdRetractClass q) (_ : IsIdRetractClass q') (_ : q ≫ q = q)
    (_ : Bicategory.conjugateEquiv adj adj ((arrowHom hX x z).map q) = (arrowHom hX z x).map q')
    (i : (arrowHom hX u z).obj (hoCat.mk r) ⟶
      (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K))
    (pr : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K) ⟶
      (arrowHom hX u z).obj (hoCat.mk r)),
    i ≫ pr = 𝟙 _ ∧
      pr ≫ i = (arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x z).map q ∧
      ∀ A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u,
        Function.Bijective fun t : A ≫ (arrowHom hX u x).obj (hoCat.mk f) ⟶
            (arrowHom hX u x).obj (hoCat.mk f) => Bicategory.whiskerBetween i pr t

/-- **An exact factor is reached by an invertible arrow** where its idempotents split. -/
theorem IsExactFactor.exists_isIso_comp {Y : NUpleSimplicialSpace.{0} (n + 3)}
    (hY : IsCompleteNFoldSegal Y) (δ : X ⟶ Y) {u x z : X.Obj}
    {f : (X.homSpace u x).Obj} {r : (X.homSpace u z).Obj} (h : IsExactFactor hX f r)
    (h₁ : SplitsIdempotents (homSpaceMap δ x z)) (h₂ : SplitsIdempotents (homSpaceMap δ z x)) :
    ∃ c : (Y.homSpace (objMap δ x) (objMap δ z)).Obj, IsIso (hoCat.homMk c) ∧
      hoCat.homMk (objMap (homSpaceMap δ u x) f) ≫ hoCat.homMk c =
        hoCat.homMk (objMap (homSpaceMap δ u z) r) := by
  obtain ⟨g, r', adjf, adjr, hf, hr, K, K', adj, hη, hε, q, q', hq, hq', hqq, hm, i, pr, hi, hpr,
    hK⟩ := h
  obtain ⟨c, π, ι, hι, hπ⟩ := h₁ K q hq hqq
  obtain ⟨k, π', ι', hι', hπ'⟩ := h₂ K' q' hq' (comp_self_of_conjugateEquiv adj hm hqq)
  exact ⟨c, isIso_homMk_of_split_image hY δ adjf adjr hf hr adj hη hε hm hq hq' i pr hi hpr hK
    hι hι' hπ hπ'⟩

end HigherFusion

end
