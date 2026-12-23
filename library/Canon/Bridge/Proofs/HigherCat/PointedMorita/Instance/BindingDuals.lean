import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingHalves
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingMoves

/-!
# Duals over the ground of a Segal diagram from binding data

Binding data of a cap and of a cup on the chains of the ground calculus, with invertible snakes
of their families and a horizontal snake of families, give duals of the family of the object.

## Main result

* `HigherCat.GammaFibred.exists_duals_of_bindingData`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita SquareData

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} {hA : IsSegalDiagram A}

/-- Binding data of a cap and a cup with invertible snakes and a horizontal snake give duals. -/
theorem exists_duals_of_bindingData {B σB : (groundCalculus hA).Ob 0}
    {e c : (weakCalculus hA).Mor 0}
    (L : BindingData (groundHom hA).toHom e ((groundCalculus hA).ten B σB)
      ((groundCalculus hA).unit 0))
    (M : BindingData (groundHom hA).toHom c ((groundCalculus hA).unit 0)
      ((groundCalculus hA).ten σB B))
    (es : (weakCalculus hA).src e = (groundHom hA).ob ((groundCalculus hA).ten B σB))
    (et : (weakCalculus hA).tgt e = (weakCalculus hA).unit 0)
    (cs : (weakCalculus hA).src c = (weakCalculus hA).unit 0)
    (ct : (weakCalculus hA).tgt c = (groundHom hA).ob ((groundCalculus hA).ten σB B))
    (hs : ∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
      ((weakCalculus hA).families.tenM
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of B)))
        (WeakCalculus.FamilyHom.of c))
      ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of e)
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of B)))) h))
    (hs' : ∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
      ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of c)
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of σB))))
      ((weakCalculus hA).families.tenM
        ((weakCalculus hA).families.one ((gammaGround hA).U.ob (WeakCalculus.Family.of σB)))
        (WeakCalculus.FamilyHom.of e)) h))
    (H : BindingData.HorizontalSnake (groundCalculus hA).families (WeakCalculus.Family.of B)
      (WeakCalculus.Family.of σB) (WeakCalculus.Family.of L.E) (WeakCalculus.Family.of M.E)
      (WeakCalculus.FamilyHom.of L.p) (WeakCalculus.FamilyHom.of M.o)) :
    ∃ D : (gammaGround hA).Duals (WeakCalculus.Family.of B),
      D.σB = WeakCalculus.Family.of σB ∧ D.duals.e = WeakCalculus.FamilyHom.of e := by
  have hten : ∀ x y : (groundCalculus hA).Ob 0,
      WeakCalculus.Family.of ((groundCalculus hA).ten x y) =
        (WeakCalculus.Family.of x).tensor (WeakCalculus.Family.of y) :=
    fun x y => (WeakCalculus.Family.tensor_of x y).symm
  obtain ⟨L', hLE, hLp, -⟩ := BindingData.exists_of_eq L.families (hten B σB) rfl
  obtain ⟨M', hME, -, hMo⟩ := BindingData.exists_of_eq M.families rfl (hten σB B)
  have key : ∀ x y : (groundCalculus hA).Ob 0,
      WeakCalculus.Family.of ((groundHom hA).ob ((groundCalculus hA).ten x y)) =
        ((groundHom hA).family (WeakCalculus.Family.of x)).tensor
          ((groundHom hA).family (WeakCalculus.Family.of y)) := fun x y => by
    rw [(groundHom hA).family_of, (groundHom hA).family_of, WeakCalculus.Family.tensor_of,
      (groundHom hA).ob_ten]
  refine Ground.Duals.exists_of_sources (G := gammaGround hA)
    (BindingData.objectSources (C₀ := (gammaGround hA).base) (C := (gammaGround hA).cells)
      L' M' (fun _ => trivial) ?_ ?_ ?_ ?_ hs hs' ?_)
  · exact (congrArg WeakCalculus.Family.of es).trans (key B σB)
  · exact congrArg WeakCalculus.Family.of et
  · exact congrArg WeakCalculus.Family.of cs
  · exact (congrArg WeakCalculus.Family.of ct).trans (key σB B)
  · rw [hLE, hME, hLp, hMo]
    exact H

end HigherCat.GammaFibred
