/-
The twists of the passes and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs

/-!
# Twists of the passes and tensor products

The twists of the passes are those of the flip moved back by the implementations of the conversion,
and these implementations of a tensor product of nets are products of those of the factors. So the
comparisons of identity sectors with tensor products carry tensor products of the twists of the
passes to the twist of the tensor product.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.leftPassTwist_tensor`: the comparison on left pass twists.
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
theorem leftImplementer_rep_tensor (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (X Y : DefectObj) (j : BiInterval.WhiteEmb C.leftConversion.K standard)
    (hj : j.IsPreserving) (v : (C.op.standard (DefectObj.tensor X Y).defect).space) :
    C.op.tensorStandardIso X Y ((C.op.standard (DefectObj.tensor X Y).defect).rep
        ((DefectObj.tensor X Y).defect.net.white j
          (star (C.leftImplementer (X.src.tensor Y.src)))) v) =
      map ((C.op.standard X.defect).rep (X.defect.net.white j (star (C.leftImplementer X.src))))
        ((C.op.standard Y.defect).rep (Y.defect.net.white j (star (C.leftImplementer Y.src))))
        (C.op.tensorStandardIso X Y v) := by
  let τ := X.src.tensorProduct Y.src
  let φ := DefectObj.tensorProduct X Y
  let F := (DefectObj.tensor X Y).defect.net
  let u := C.leftImplementer X.src
  let u' := C.leftImplementer Y.src
  have hu : C.leftImplementer (X.src.tensor Y.src) = τ.first _ u * τ.second _ u' :=
    ((C.isLeftImplementer _).eq
      ((C.isLeftImplementer X.src).tensor τ hab.1 hab.2 (C.isLeftImplementer Y.src)))
  have hs : star (C.leftImplementer (X.src.tensor Y.src)) =
      τ.second _ (star u') * τ.first _ (star u) := by
    rw [hu, star_mul]
    exact congrArg₂ (· * ·) (StarHomClass.map_star (τ.second _).toStarAlgHom u').symm
      (StarHomClass.map_star (τ.first _).toStarAlgHom u).symm
  have hw := C.op.isTensorStandard_tensorStandardIso X Y
  have hl := (hw.1 _ _ (φ.white_left j (τ.first _ (star u)) (star u) (τ.iso_first _ _))).1
  have hr := (hw.2.1 _ _ (φ.white_right j (τ.second _ (star u')) (star u') (τ.iso_second _ _))).1
  refine (congrArg (fun z => C.op.tensorStandardIso X Y
    ((C.op.standard (DefectObj.tensor X Y).defect).rep z v))
    ((congrArg (F.white j) hs).trans ((F.white_oriented j).map_mul hj _ _))).trans ?_
  refine (congrArg (fun T => C.op.tensorStandardIso X Y (T v))
    (map_mul (C.op.standard (DefectObj.tensor X Y).defect).rep _ _)).trans ?_
  refine ((hr _).trans (congrArg _ (hl v))).trans ?_
  exact DFunLike.congr_fun (HilbertTensor.ext (f := rightAmp _ ∘L leftAmp _) fun a b => by
    show rightAmp _ (leftAmp _ (tensorVector a b)) = map _ _ (tensorVector a b)
    rw [leftAmp_tensorVector, rightAmp_tensorVector, map_tensorVector]) _

/-- **The comparison of left identity sectors carries a tensor product of twists of the passes to
the twist of the pass of the tensor product.** -/
theorem leftPassTwist_tensor (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (X Y : DefectObj) (v : (C.op.standard (DefectObj.tensor X Y).defect).space) :
    letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    SectorHom.toCLM
      (Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist) X Y)
      (Operations.tensorTwist (H := (C.op.leftTwisting C.isLeftTwist).obj X)
        (K := (C.op.leftTwisting C.isLeftTwist).obj Y)
        (C.leftPassTwist X.defect) (C.leftPassTwist Y.defect) v) =
      C.leftPassTwist (DefectObj.tensor X Y).defect v := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  let T := C.op.leftTwisting C.isLeftTwist
  let j : BiInterval.WhiteEmb C.leftConversion.K standard :=
    BiInterval.WhiteEmb.incl C.leftConversion.neg_one_lt.le C.leftConversion.hi_lt_zero
  have hj : j.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  let m := (C.op.standard (DefectObj.tensor X Y).defect).rep
    ((DefectObj.tensor X Y).defect.net.white j (star (C.leftImplementer (X.src.tensor Y.src))))
  have e : Operations.tensorTwist (H := T.obj X) (K := T.obj Y) (C.leftPassTwist X.defect)
      (C.leftPassTwist Y.defect) v =
      Operations.tensorTwist (H := T.obj X) (K := T.obj Y) (C.leftTwist X.defect)
        (C.leftTwist Y.defect) (m v) := by
    refine (SectorObj.space (T.obj X) (T.obj Y)).injective
      ((Operations.space_tensorTwist _ _ v).trans
        (Eq.trans ?_ (Operations.space_tensorTwist _ _ (m v)).symm))
    refine Eq.trans ?_ (congrArg (map _ _) (C.leftImplementer_rep_tensor hab X Y j hj v)).symm
    refine DFunLike.congr_fun (HilbertTensor.ext (g := map _ _ ∘L map _ _) fun a b => ?_) _
    show _ = map _ _ (map _ _ (tensorVector a b))
    rw [map_tensorVector, map_tensorVector, map_tensorVector]
    exact congrArg₂ tensorVector (C.leftPassTwist_eq X.defect j (fun _ => rfl) a)
      (C.leftPassTwist_eq Y.defect j (fun _ => rfl) b)
  refine (congrArg _ e).trans ?_
  exact ((Operations.Twisting.isTwistHom_comparison (C.op.leftUnit_isTensorCompatible
    C.isLeftTwist) X Y).2.2 (isCanonicalUnitary_id _) (m v)).trans
      (C.leftPassTwist_eq (DefectObj.tensor X Y).defect j (fun _ => rfl) v).symm

end Choices

end FieldTheoryResults.ConformalNets

end
