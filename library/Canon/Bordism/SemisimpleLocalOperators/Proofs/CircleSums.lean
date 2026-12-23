/-
Punctured sums of S² × S¹, times the circle.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.SemisimpleLocalOperators.Proofs.HandleMoments
import Canon.Lemmas.Bordism.CircleClass
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.ThickenedCircle

/-!
# Punctured sums of `S² × S¹`, times the circle

The ball, the pair of pants and so the ball with handles of the pair of pants are 3-dimensional
bordisms, the last ones the punctured sums of copies of `S² × S¹`.  Their products with the circle
are the bordisms which give the unit of the fusion algebra and the powers of its handle element.

## Main results

* `RefinedNotions.exists_prodCircle_handleChain`: chains of handles are products with the circle.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

open BordismB

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ (ClosedOrientedManifold.sphere 2).carrier × Circle}
  (he : Y.orientation.Preserves
    ((ClosedOrientedManifold.sphere 2).orientation.prod Surface.circleOrientation) e)

/-- The ball times the circle. -/
theorem exists_prodCircle_ball {W : BordismB (ClosedOrientedManifold.empty 3) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hW : IsThickenedCircle W e ι) :
    ∃ f : Hom (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2),
      Hom.prodCircle (emptyCircleProd 2) (fun x => isEmptyElim x) e he f = Hom.mk W := by
  obtain ⟨B, κ, hκ, ho, hr, hout⟩ := exists_spaceBall
  obtain ⟨κ', hinj, hsm, hlift, hor, hran, -, hend⟩ :=
    prodCircle_domain hκ ho (emptyCircleProd 2) (fun x => isEmptyElim x) e he
  refine ⟨Hom.mk B, Hom.mk_eq_mk (IsDomain.equiv ⟨hinj, hsm, hlift, hor⟩ hW.1 ?_ ?_ ?_)⟩
  · rw [hran, hr, hW.2.1]
  · exact fun x => isEmptyElim x
  · exact fun y => (hend y).trans ((congrArg (·, (e y).2) (hout (e y).1)).trans (hW.2.2 y).symm)

/-- The pair of pants times the circle. -/
theorem exists_prodCircle_pants {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hP : IsPantsTimesCircle P e ι) :
    ∃ f : Hom ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
        (ClosedOrientedManifold.sphere 2),
      Hom.prodCircle (sumCircleMap (I₃ := 𝓡 3) e e) (preserves_sumCircleMap (I₃ := 𝓡 3) he he)
        e he f = Hom.mk P := by
  obtain ⟨B, κ, hκ, ho, hr, hl, hrt, hout⟩ := exists_spaceBallMinusTwoBalls
  obtain ⟨κ', hinj, hsm, hlift, hor, hran, hin, hend⟩ :=
    prodCircle_domain (S := Y.sum Y) hκ ho (sumCircleMap (I₃ := 𝓡 3) e e)
      (preserves_sumCircleMap (I₃ := 𝓡 3) he he) e he
  refine ⟨Hom.mk B, Hom.mk_eq_mk (IsDomain.equiv ⟨hinj, hsm, hlift, hor⟩ hP.1 ?_ ?_ ?_)⟩
  · rw [hran, hr, hP.2.1]
  · rintro (y | y)
    · exact (hin (Sum.inl y)).trans
        ((congrArg (·, (e y).2) (hl (e y).1)).trans (hP.2.2.1 y).symm)
    · exact (hin (Sum.inr y)).trans
        ((congrArg (·, (e y).2) (hrt (e y).1)).trans (hP.2.2.2.1 y).symm)
  · exact fun y => (hend y).trans ((congrArg (·, (e y).2) (hout (e y).1)).trans (hP.2.2.2.2 y).symm)

/-- **Punctured sums of copies of `S² × S¹`, times the circle.**  The ball times the circle
followed by handles of the pair of pants times the circle is the product with the circle of a
3-dimensional bordism from the empty surface to the sphere. -/
theorem exists_prodCircle_handleChain {W : BordismB (ClosedOrientedManifold.empty 3) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hW : IsThickenedCircle W e ι)
    {P : BordismB (Y.sum Y) Y} {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hP : IsPantsTimesCircle P e ι') (a : ℕ) :
    ∃ V : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2),
      Hom.mk (prodCircleBordism V (emptyCircleProd 2) (fun x => isEmptyElim x) e he) =
          handleChain (Hom.mk W) (Hom.mk P) a ∧
        Hom.mk (prodCircleBordism V.reverse e he (emptyCircleProd 2) fun x => isEmptyElim x) =
          Hom.reverse (handleChain (Hom.mk W) (Hom.mk P) a) := by
  suffices h : ∃ f : Hom (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2),
      Hom.prodCircle (emptyCircleProd 2) (fun x => isEmptyElim x) e he f =
        handleChain (Hom.mk W) (Hom.mk P) a by
    obtain ⟨f, hf⟩ := h
    obtain ⟨V, rfl⟩ := f.exists_rep
    exact ⟨V, hf, (Hom.prodCircle_reverse (emptyCircleProd 2) (fun x => isEmptyElim x) e he
      (Hom.mk V)).trans (congrArg Hom.reverse hf)⟩
  induction a with
  | zero => exact exists_prodCircle_ball he hW
  | succ a ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨p, hp⟩ := exists_prodCircle_pants he hP
    let e₂ : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier × Circle :=
      sumCircleMap (I₃ := 𝓡 3) e e
    have he₂ : (Y.sum Y).orientation.Preserves (((ClosedOrientedManifold.sphere 2).sum
        (ClosedOrientedManifold.sphere 2)).orientation.prod Surface.circleOrientation) e₂ :=
      preserves_sumCircleMap (I₃ := 𝓡 3) he he
    refine ⟨f.comp ((Hom.reverse p).comp p),
      (Hom.prodCircle_comp (emptyCircleProd 2) (fun x => isEmptyElim x) e he e he _ _).trans
        (congrArg₂ Hom.comp hf ((Hom.prodCircle_comp e he e₂ he₂ e he _ _).trans
          (congrArg₂ Hom.comp ((Hom.prodCircle_reverse e₂ he₂ e he p).trans
            (congrArg Hom.reverse hp)) hp)))⟩

end RefinedNotions
