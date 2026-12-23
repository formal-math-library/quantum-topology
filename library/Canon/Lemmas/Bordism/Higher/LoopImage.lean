import Canon.Lemmas.Bordism.Higher.CircleLoop

/-!
# Images of loops of the framed bordisms

A map `k` of `Γ`-objects from the framed `n`-dimensional bordisms to a `Γ`-object `B` induces a
map from the `n`-fold looping of the framed bordisms at an object `e` of their value at `⟨0⟩`
to the `n`-fold looping of `B` at the image of `e`.  This file names the image of a loop under
that map and records that the identity map induces the identity on loops.

## Main definitions

* `HigherBord.framedLoopImage k γ₀`: the image in the looping of `B` of a loop `γ₀` of the
  framed bordisms.
-/

universe w

open CategoryTheory Opposite HigherCat Simplicial

noncomputable section

namespace HigherBord

/-- The identity map of a `Γ`-object `A` of n-uple simplicial spaces induces the identity on the
objects of the `n`-fold looping of `A`, extended by a constant last direction. -/
theorem objMap_nFoldLoopGammaMap_whiskerRight_id {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (e : (A.obj (0 : ℕ)).Obj)
    (γ : ((nFoldLoopGamma n (A ⋙ NUpleSimplicialSpace.extensionFunctor n) e).obj (1 : ℕ)).Obj) :
    NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
      (Functor.whiskerRight (𝟙 A) (NUpleSimplicialSpace.extensionFunctor n))
      (e := e) (e' := e) rfl).app (1 : ℕ)) γ = γ := by
  have key : ∀ (Z : A ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      A ⋙ NUpleSimplicialSpace.extensionFunctor n) (_ : Z = 𝟙 _)
      (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e),
      (nFoldLoopGammaMap n Z h).app (1 : ℕ) = 𝟙 _ := by
    intro Z hZ h
    subst hZ
    exact NUpleSimplicialSpace.iteratedLoopingMap_id n _ _ _
  exact congrArg (fun t => NUpleSimplicialSpace.objMap t γ)
    (key _ (Functor.whiskerRight_id' _) rfl)

/-- The image, under a map `k` of `Γ`-objects from the framed `n`-dimensional bordisms to `B`,
of a loop `γ₀` of the framed bordisms at an object `e` of their value at `⟨0⟩`: the object of
the `n`-fold looping of `B` at the image of `e` that the map of loopings induced by `k` makes
of `γ₀`. -/
abbrev framedLoopImage {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : frGammaLift.{w} n ⟶ B) {e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj}
    (γ₀ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
      e).obj (1 : ℕ)).Obj) :
    ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n)
      (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e)).obj (1 : ℕ)).Obj :=
  NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
    (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n))
    (e := e) (e' := ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e) rfl).app (1 : ℕ)) γ₀

/-- The image of a loop of the framed bordisms under the identity map is the loop itself. -/
theorem framedLoopImage_id {n : ℕ} {e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj}
    (γ₀ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
      e).obj (1 : ℕ)).Obj) :
    framedLoopImage (𝟙 (frGammaLift.{w} n)) γ₀ = γ₀ :=
  objMap_nFoldLoopGammaMap_whiskerRight_id (frGammaLift.{w} n) e γ₀

end HigherBord
