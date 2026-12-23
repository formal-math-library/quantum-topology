/-
The twists of the right passes and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs

/-!
# Twists of the right passes and tensor products

On the right the twists of the passes are moved back by the mirrored implementations, which act
through the black nets. These implementations of a tensor product are products of those of the
factors, so the comparisons of right identity sectors with tensor products carry tensor products of
the twists of the passes to the twist of the tensor product.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.rightPassTwist_tensor`: the comparison on right pass twists.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

namespace Choices

variable (C : Choices)

/-- The implementation of a tensor product of nets in the algebra of a tensor product of defects
acts on the standard space as the two implementations. -/
theorem rightImplementer_rep_tensor (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (X Y : DefectObj) (j : BiInterval.BlackEmb C.rightConversion.mirrorInterval standard)
    (hj : j.IsPreserving) (v : (C.op.standard (DefectObj.tensor X Y).defect).space) :
    C.op.tensorStandardIso X Y ((C.op.standard (DefectObj.tensor X Y).defect).rep
        ((DefectObj.tensor X Y).defect.net.black j
          (star (C.rightImplementer (X.tgt.tensor Y.tgt)))) v) =
      map ((C.op.standard X.defect).rep (X.defect.net.black j (star (C.rightImplementer X.tgt))))
        ((C.op.standard Y.defect).rep (Y.defect.net.black j (star (C.rightImplementer Y.tgt))))
        (C.op.tensorStandardIso X Y v) := by
  let τ := X.tgt.tensorProduct Y.tgt
  let φ := DefectObj.tensorProduct X Y
  let F := (DefectObj.tensor X Y).defect.net
  let u := C.rightImplementer X.tgt
  let u' := C.rightImplementer Y.tgt
  have hu : C.rightImplementer (X.tgt.tensor Y.tgt) = τ.first _ u * τ.second _ u' :=
    ((C.isRightImplementer _).eq
      ((C.isRightImplementer X.tgt).tensor τ hab.1 hab.2 (C.isRightImplementer Y.tgt)))
  have hs : star (C.rightImplementer (X.tgt.tensor Y.tgt)) =
      τ.second _ (star u') * τ.first _ (star u) := by
    rw [hu, star_mul]
    exact congrArg₂ (· * ·) (StarHomClass.map_star (τ.second _).toStarAlgHom u').symm
      (StarHomClass.map_star (τ.first _).toStarAlgHom u).symm
  have hw := C.op.isTensorStandard_tensorStandardIso X Y
  have hl := (hw.1 _ _ (φ.black_left j (τ.first _ (star u)) (star u) (τ.iso_first _ _))).1
  have hr := (hw.2.1 _ _ (φ.black_right j (τ.second _ (star u')) (star u') (τ.iso_second _ _))).1
  refine (congrArg (fun z => C.op.tensorStandardIso X Y
    ((C.op.standard (DefectObj.tensor X Y).defect).rep z v))
    ((congrArg (F.black j) hs).trans ((F.black_oriented j).map_mul hj _ _))).trans ?_
  refine (congrArg (fun T => C.op.tensorStandardIso X Y (T v))
    (map_mul (C.op.standard (DefectObj.tensor X Y).defect).rep _ _)).trans ?_
  refine ((hr _).trans (congrArg _ (hl v))).trans ?_
  exact DFunLike.congr_fun (HilbertTensor.ext (f := rightAmp _ ∘L leftAmp _) fun a b => by
    show rightAmp _ (leftAmp _ (tensorVector a b)) = map _ _ (tensorVector a b)
    rw [leftAmp_tensorVector, rightAmp_tensorVector, map_tensorVector]) _

/-- **The comparison of right identity sectors carries a tensor product of twists of the passes to
the twist of the pass of the tensor product.** -/
theorem rightPassTwist_tensor (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (X Y : DefectObj) (v : (C.op.standard (DefectObj.tensor X Y).defect).space) :
    letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    SectorHom.toCLM
      (Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist) X Y)
      (Operations.tensorTwist (H := (C.op.rightTwisting C.isRightTwist).obj X)
        (K := (C.op.rightTwisting C.isRightTwist).obj Y)
        (C.rightPassTwist X.defect) (C.rightPassTwist Y.defect) v) =
      C.rightPassTwist (DefectObj.tensor X Y).defect v := by
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  let T := C.op.rightTwisting C.isRightTwist
  let j : BiInterval.BlackEmb C.rightConversion.mirrorInterval standard :=
    BiInterval.BlackEmb.incl (neg_pos.2 C.rightConversion.hi_lt_zero)
      (neg_le.1 C.rightConversion.neg_one_lt.le)
  have hj : j.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  let m := (C.op.standard (DefectObj.tensor X Y).defect).rep
    ((DefectObj.tensor X Y).defect.net.black j (star (C.rightImplementer (X.tgt.tensor Y.tgt))))
  have e : Operations.tensorTwist (H := T.obj X) (K := T.obj Y) (C.rightPassTwist X.defect)
      (C.rightPassTwist Y.defect) v =
      Operations.tensorTwist (H := T.obj X) (K := T.obj Y) (C.rightTwist X.defect)
        (C.rightTwist Y.defect) (m v) := by
    refine (SectorObj.space (T.obj X) (T.obj Y)).injective
      ((Operations.space_tensorTwist _ _ v).trans
        (Eq.trans ?_ (Operations.space_tensorTwist _ _ (m v)).symm))
    refine Eq.trans ?_ (congrArg (map _ _) (C.rightImplementer_rep_tensor hab X Y j hj v)).symm
    refine DFunLike.congr_fun (HilbertTensor.ext (g := map _ _ ∘L map _ _) fun a b => ?_) _
    show _ = map _ _ (map _ _ (tensorVector a b))
    rw [map_tensorVector, map_tensorVector, map_tensorVector]
    exact congrArg₂ tensorVector (C.rightPassTwist_eq X.defect j (fun _ => rfl) a)
      (C.rightPassTwist_eq Y.defect j (fun _ => rfl) b)
  refine (congrArg _ e).trans ?_
  exact ((Operations.Twisting.isTwistHom_comparison (C.op.rightUnit_isTensorCompatible
    C.isRightTwist) X Y).2.2 (isCanonicalUnitary_id _) (m v)).trans
      (C.rightPassTwist_eq (DefectObj.tensor X Y).defect j (fun _ => rfl) v).symm

end Choices

end FieldTheoryResults.ConformalNets
