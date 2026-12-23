import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismLurie.Framed.Proofs.Levelwise
import Canon.CobordismLurie.FullyDualizableAction

/-!
# Framed theories over the objects of the target

The framed field theories with values in `C` are a space with an action of the orthogonal group, and
their values at the point map this space to the objects of `C`.  The space of theories on the
bordisms lifted to the same universe, in which the action on fully dualizable objects is defined, is
equivalent to it.

## Main definitions

* `CobordismLurie.framedTheoriesOver n C`: the framed field theories, over the objects of `C`.

## Main results

* `CobordismLurie.areEquivalentOver_framedTheoriesMod`: the theories on the lifted bordisms.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie

/-- Restriction of the group keeps equivalences of spaces with an action over `Y`. -/
theorem AreEquivalentOver.comap {G H Y : SSet.{u}} [MonObj G] [MonObj H] (f : G ⟶ H) [IsMonHom f]
    {P Q : Σ A : Mod SSet.{u} H, A.X ⟶ Y} (h : AreEquivalentOver P Q) :
    AreEquivalentOver (⟨(Mod.comap f).obj P.1, P.2⟩ : Σ A : Mod SSet.{u} G, A.X ⟶ Y)
      ⟨(Mod.comap f).obj Q.1, Q.2⟩ := by
  induction h with
  | rel P Q h =>
    obtain ⟨g, hg, h⟩ := h
    exact .rel _ _ ⟨(Mod.comap f).map g, hg, h⟩
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A small simplicial set is isomorphic to its lift to the same universe. -/
def liftSSetIso (X : SSet.{0}) : X ≅ liftSSet.{0} X :=
  NatIso.ofComponents fun _ => Equiv.ulift.symm.toIso

instance (G : SSet.{0}) [GrpObj G] : IsMonHom (liftSSetIso G).hom where

variable (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The framed field theories with their values at the framed point: a space over the objects of
`C`, with the action of the orthogonal group that changes the framings. -/
def framedTheoriesOver : Σ A : Mod SSet.{0}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)),
      A.X ⟶ (C.obj (1 : ℕ)).core :=
  ⟨⟨(symmMonoidalFun (PBordFrGamma n n) C).core⟩, PBordFrGamma.evalPoint n C⟩

variable {n C}

/-- The lift of the framed theories to the same universe keeps their action and their values. -/
theorem areEquivalentOver_framedTheoriesMod (hC : IsSymmetricMonoidalComplete C) :
    AreEquivalentOver (framedTheoriesOver n C)
      ⟨(Mod.comap (liftSSetIso _).hom).obj (framedTheoriesMod n C), liftedEvalPoint n C⟩ := by
  let t : PBordFrGamma n n ⟶ liftGamma.{0} (PBordFrGamma n n) :=
    { app m := { app K := (liftSSetIso (((PBordFrGamma n n).obj m).obj K)).hom } }
  refine .symm _ _ (.rel _ _ ⟨?_, ?_, ?_⟩)
  · exact
      { hom := (symmMonoidalFun.precomp t C).app (op (zeroIndex n))
        isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl }
  · exact Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise _
      (fun m K => isWeakEquivalence_of_isIso (liftSSetIso _).hom) hC _
  · exact Framed.precomp_app_evalObj _ _ _

end CobordismLurie
