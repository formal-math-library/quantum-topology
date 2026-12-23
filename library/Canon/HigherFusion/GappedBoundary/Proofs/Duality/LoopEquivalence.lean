/-
Loops at an object and endomorphisms of an evaluation.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.ArrowEnds
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerBase

/-!
# Loops at an object and endomorphisms of an evaluation

In a symmetric monoidal complete threefold space let `a` be a universal arrow from the fold of an
object over `⟨2⟩` to a unit whose first part has a dual. Then the endomorphisms of the identity of
an object equivalent to the second part form a category equivalent to the endomorphisms of any
arrow in the component of `a` among all arrows.

* `HigherFusion.nonempty_loops_equivalence_arrowEnd`: the equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.LevelTheory HigherFusion.PairingSpan
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- Equivalent objects have equivalent categories of loops. -/
theorem nonempty_loops_equivalence_of_isEquivalentObj {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (h : IsEquivalentObj X x y) :
    Nonempty (hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ≌
      hoCat ((X.homSpace y y).homSpace (X.idHom y) (X.idHom y))) := by
  obtain ⟨F, -, -, hid, hE⟩ := FusionFieldTheory.Core.exists_arrows_transport hX
    (ι := Unit) (a := fun _ => x) (b := fun _ => y) fun _ => h
  obtain ⟨e, -⟩ := hE () ()
  obtain ⟨d, -⟩ := FusionFieldTheory.Core.exists_equivalence_hoCat_homSpace
    (isCompleteNFoldSegal_homSpace hX y y) (ι := Unit)
    (a := fun _ => F () () (X.idHom x)) (b := fun _ => X.idHom y) fun _ => hid ()
  exact ⟨(e (X.idHom x) (X.idHom x)).trans (d () ())⟩

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **Loops at an object are the endomorphisms of an evaluation.** -/
theorem nonempty_loops_equivalence_arrowEnd (hD : IsSymmetricMonoidalComplete D)
    {T : (D.obj (2 : ℕ)).Obj} {O : (D.obj (0 : ℕ)).Obj}
    (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {x : (D.obj (1 : ℕ)).Obj} (hx : IsEquivalentObj (D.obj (1 : ℕ)) x (secondPart T))
    {p u : (D.obj (1 : ℕ)).Obj} (e : ((D.obj (1 : ℕ)).homSpace p u).Obj)
    (he : SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) p u) e) =
      SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) (foldObj T) (unitObj O)) a)) :
    Nonempty (hoCat (((D.obj (1 : ℕ)).homSpace x x).homSpace ((D.obj (1 : ℕ)).idHom x)
        ((D.obj (1 : ℕ)).idHom x)) ≌
      hoCat (((D.obj (1 : ℕ)).homSpace p u).homSpace e e)) := by
  obtain ⟨E⟩ := nonempty_loops_equivalence_of_isEquivalentObj (hD.2 (1 : ℕ)) hx
  obtain ⟨w, h, hk⟩ := exists_whiskerBase a hD
  have := isEquivalence_baseTarget a hD h h
  have := isEquivalence_baseComposite a hD hf hd hk hk
  obtain ⟨G⟩ := ArrowEnds.nonempty_endEquivalence (hD.2 (1 : ℕ)) he.symm
  exact ⟨E.trans ((hoCat.map (homSpaceMapOfEq (whiskerTarget a) h h)).asEquivalence.symm.trans
    ((hoCat.map (homSpaceMapOfEq (whiskerComposite a) hk hk)).asEquivalence.trans G))⟩

end HigherFusion

end
