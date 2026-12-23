/-
The gluing of the two vacuum sectors from an adjunction of the annulus.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusAdjunction

/-!
# The annulus as a gluing

An adjoint of the bimodule of the two arcs that is the vacuum circle of the evaluation gives a
gluing of the vacuum sectors of the coevaluation and of the evaluation on the fusion of the
adjunction. The arcs act from the left as on the first space and from the right as on the second.

## Main definitions

* `ConformalNet.Net.IsEvaluation.annulusGluing`: the gluing.

## Main results

* `ConformalNet.Net.IsEvaluation.annulusGluing_actsOnFirst`,
  `ConformalNet.Net.IsEvaluation.annulusGluing_actsOnSecond`: the two actions of the arcs.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net} {τ : TensorProduct A A.reverse T}

/-- The inclusion of the doubled left half of the standard interval in the inner arc. -/
def toInnerArc : Interval.Emb BiInterval.standard.leftPart.mirrorBlack.oriented innerArc :=
  Interval.Emb.incl (by
      rw [BiInterval.mirrorBlack_oriented_lo]
      show (-1 / 3 : ℝ) ≤ -(1 / 3)
      norm_num)
    (by
      rw [BiInterval.mirrorBlack_oriented_hi]
      exact le_rfl)

/-- The inclusion of the doubled right half of the standard interval, shifted by `2`, in the outer
arc. -/
def toOuterArc :
    Interval.Emb (BiInterval.standard.rightPart.mirrorWhite.oriented.shifted 2) outerArc :=
  Interval.Emb.incl (by
      show (5 / 3 : ℝ) ≤ BiInterval.standard.rightPart.mirrorWhite.oriented.lo + 2
      rw [BiInterval.mirrorWhite_oriented_lo]
      show (5 / 3 : ℝ) ≤ -(1 / 3) + 2
      norm_num)
    (by
      show BiInterval.standard.rightPart.mirrorWhite.oriented.hi + 2 ≤ (7 / 3 : ℝ)
      rw [BiInterval.mirrorWhite_oriented_hi]
      show -(-(1 / 3 : ℝ)) + 2 ≤ 7 / 3
      norm_num)

namespace IsCoevaluation

variable {s : BicolouredNet trivial T} (hs : IsCoevaluation τ.swap s)

/-- The left half of the coevaluation in the algebra of the two arcs. -/
def innerFactor : NormalStarAlgHom (s.alg BiInterval.standard.leftPart).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg) :=
  (leftFactorHom _ _).comp
    ((A.normalMapHom toInnerArc (Interval.Emb.isPreserving_incl _ _)).comp (hs.fold _))

end IsCoevaluation

namespace IsEvaluation

variable {r : BicolouredNet T trivial} {s : BicolouredNet trivial T} (hr : IsEvaluation τ r)
  (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal) {C : CircleRep A}

/-- The right half of the evaluation in the algebra of the two arcs. -/
def outerFactor : NormalStarAlgHom (r.alg BiInterval.standard.rightPart).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg) :=
  (rightFactorHom _ _).comp ((A.normalMapHom toOuterArc (Interval.Emb.isPreserving_incl _ _)).comp
    ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp (hr.fold _)))

/-- The inner arc acts through the left half of the coevaluation. -/
theorem annulusBimodule_innerFactor (x : (s.alg BiInterval.standard.leftPart).Elements) :
    (IsCoevaluation.annulusBimodule hs hA C).left (hs.innerFactor x) =
      (hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x :=
  (C.pairRep_left hA separated_innerArc_outerArc _ _ _).trans
    (C.act_incl _ _ _ (fun _ => rfl) _)

variable {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))

include hW' in
/-- The outer arc acts through the right half of the evaluation. -/
theorem outerFactor_right (y : (r.alg BiInterval.standard.rightPart).Elements) (v : Y.space) :
    W ((Y.right (hr.outerFactor y)).unop v) =
      ((hr.vacuumSector hA C).secondBimodule.right y).unop (W v) := by
  refine (hW' _ v).trans (congrArg (fun g : C.space →L[ℂ] C.space => g (W v)) ?_)
  show C.act outerArc _ (A.map outerArcReflect (A.map toOuterArc
      (A.map (Interval.toShifted _ 2) (hr.fold _ y)))) =
    C.act _ _ (A.map (Interval.toShifted _ 2)
      (hr.fold _ (r.map BiInterval.standard.rightPart.flip y)))
  rw [hr.fold_map, ← A.map_comp, ← A.map_comp, ← A.map_comp]
  refine C.act_map_eq _ _ _ _ (fun t => ?_) _
  show 4 - ((t : ℝ) + 2) = BiInterval.standard.reverse.rightPart.mirrorWhite.sign *
      ((BiInterval.standard.rightPart.flip).whiteDouble.toFun
        (BiInterval.standard.rightPart.mirrorWhite.ofOriented t) : ℝ) + 2
  rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.standard.rightPart.mirrorWhite.flip)
    fun _ _ _ => ⟨id, id⟩]
  show 4 - ((t : ℝ) + 2) = BiInterval.standard.reverse.rightPart.mirrorWhite.sign *
    (BiInterval.standard.rightPart.mirrorWhite.sign * (t : ℝ)) + 2
  rw [BiInterval.sign_of_positive (I := BiInterval.standard.rightPart.mirrorWhite) rfl,
    BiInterval.sign_of_negative (I := BiInterval.standard.reverse.rightPart.mirrorWhite) rfl]
  ring

/-- **The annulus as a gluing** of the two vacuum sectors, on the fusion of the adjunction. -/
def annulusGluing : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C) where
  std := Tn
  product :=
    { toBimodule := a.fusion.toBimodule.restrict hs.innerFactor hr.outerFactor
      tmul := fun ξ η => a.fusion.tmul ⟨ξ.1, ξ.2⟩ (W.symm η)
      inner_tmul := fun ξ ξ' η η' =>
        (a.fusion.inner_tmul ⟨ξ.1, ξ.2⟩ ⟨ξ'.1, ξ'.2⟩ (W.symm η) (W.symm η')).trans <|
          (W.inner_map_map _ _).symm.trans <| by
            rw [hW]
            exact congr_arg₂ (fun u v : C.space => inner ℂ u
                ((hr.vacuumSector hA C).secondBimodule.left _ v))
              (W.apply_symm_apply η) (W.apply_symm_apply η')
      dense_span := a.fusion.dense_span.mono (Submodule.span_mono (by
        rintro _ ⟨⟨ξ, η⟩, rfl⟩
        exact ⟨(⟨ξ.1, ξ.2⟩, W η),
          congrArg (a.fusion.tmul _) (W.symm_apply_apply η)⟩))
      left_tmul := fun x ξ ξ' η h =>
        a.fusion.left_tmul (hs.innerFactor x) ⟨ξ.1, ξ.2⟩ ⟨ξ'.1, ξ'.2⟩ (W.symm η) (by
          rw [annulusBimodule_innerFactor hs hA]
          exact h)
      tmul_right := fun y ξ η => (a.fusion.tmul_right (hr.outerFactor y) ⟨ξ.1, ξ.2⟩ _).trans
        (congrArg (a.fusion.tmul ⟨ξ.1, ξ.2⟩) (W.injective
          ((outerFactor_right hr hA W hW' y _).trans ((congrArg
            (fun v : C.space => ((hr.vacuumSector hA C).secondBimodule.right y).unop v)
              (W.apply_symm_apply η)).trans (W.apply_symm_apply _).symm)))) }

/-- A left action on the annulus is that action on the first space. -/
theorem annulusGluing_actsOnFirst
    (z : (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg).toStarSubalgebra) :
    (annulusGluing hr hs hA a W hW hW').ActsOnFirst
      ((IsCoevaluation.annulusBimodule hs hA C).left z) (a.fusion.toBimodule.left z) :=
  fun ξ ξ' η h => a.fusion.left_tmul z ⟨ξ.1, ξ.2⟩ ⟨ξ'.1, ξ'.2⟩ (W.symm η) h

/-- A right action on the annulus is that action on the second space, read through `W`. -/
theorem annulusGluing_actsOnSecond
    (z : (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg).toStarSubalgebra)
    {b : C.space →L[ℂ] C.space} (hb : ∀ v, W ((Y.right z).unop v) = b (W v)) :
    (annulusGluing hr hs hA a W hW hW').ActsOnSecond b (a.fusion.toBimodule.right z).unop :=
  fun ξ η => (a.fusion.tmul_right z ⟨ξ.1, ξ.2⟩ (W.symm η)).trans
    (congrArg (a.fusion.tmul ⟨ξ.1, ξ.2⟩) (W.injective
      ((hb _).trans ((congrArg b (W.apply_symm_apply η)).trans (W.apply_symm_apply _).symm))))

end IsEvaluation

end Net

end ConformalNet
