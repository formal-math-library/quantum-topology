import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc
import Canon.Models.ConformalNet.ConstantDefect
import Canon.FieldTheoryResults.ConformalNets.Tensor

/-!
# Isomorphisms of tensor products that are not the expected ones

For the algebra `ℂ²` the removal of a scalar factor and the reassociation of three factors cease to
be what they are when the two entries of `ℂ²` are exchanged afterwards, and the negative of the
identity of `ℂ² ⊗ ℂ²` is not the tensor product of two identities.

## Main results

* `Checks.ConformalNetMaps.not_isRightUnitMap_swap`
* `Checks.ConformalNetMaps.not_isReassociationMap_swap`
* `Checks.ConformalNetMaps.not_isTensorOperator_neg`
-/

noncomputable section

namespace Checks.ConformalNetMaps

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open ConformalNet.Constant (diagAlgebra swap firstProjection swap_firstProjection_ne)

/-- The spatial tensor product as a bundled algebra. -/
abbrev tensor (M N : VonNeumannAlgCat.{0}) : VonNeumannAlgCat.{0} :=
  ⟨HilbertTensor M.space N.space, spatialTensor M.alg N.alg⟩

/-- The identification of the bundled tensor product with the spatial one. -/
abbrev tensorId (M N : VonNeumannAlgCat.{0}) :
    NormalStarAlgHom (tensor M N).alg (spatialTensor M.alg N.alg) :=
  NormalStarAlgHom.id _

/-- **The removal of a factor, followed by the exchange of the entries,** is no removal. -/
theorem not_isRightUnitMap_swap {S : VonNeumannAlgCat.{0}}
    {χ : NormalStarAlgHom (tensor diagAlgebra S).alg diagAlgebra.alg}
    (h : IsRightUnitMap (tensorId _ _) χ) :
    ¬ IsRightUnitMap (tensorId diagAlgebra S) (swap.comp χ) := fun h' =>
  swap_firstProjection_ne ((congrArg (fun y => swap y) (h.left _ firstProjection rfl)).symm.trans
    (h'.left (leftFactor _ firstProjection) firstProjection rfl))

/-- **The reassociation, followed by the exchange of the entries of the first factor,** is no
reassociation. -/
theorem not_isReassociationMap_swap {N R : VonNeumannAlgCat.{0}} [Nontrivial N.space]
    [Nontrivial R.space]
    {χ : NormalStarAlgHom (tensor (tensor diagAlgebra N) R).alg
      (tensor diagAlgebra (tensor N R)).alg}
    (h : IsReassociationMap (tensorId _ _) (tensorId _ _) (tensorId _ _) (tensorId _ _) χ)
    {θ : NormalStarAlgHom (tensor diagAlgebra (tensor N R)).alg
      (tensor diagAlgebra (tensor N R)).alg}
    (hθ : IsTensorMap (tensorId _ _) (tensorId _ _) swap (NormalStarAlgHom.id _) θ) :
    ¬ IsReassociationMap (tensorId diagAlgebra N) (tensorId _ R) (tensorId _ _) (tensorId _ _)
      (θ.comp χ) := fun h' => by
  obtain ⟨v, hv⟩ := exists_ne (0 : N.space)
  obtain ⟨w, hw⟩ := exists_ne (0 : R.space)
  have : Nontrivial (tensor N R).space := ⟨tensorVector v w, 0, fun e => by
    have e := congrArg norm e
    rw [HilbertTensor.norm_tensorVector, norm_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at e
    exact e.elim hv hw⟩
  have e := h'.1 firstProjection _ (leftFactor _ (leftFactor _ firstProjection)) rfl rfl
  have e₁ := h.1 firstProjection _ (leftFactor _ (leftFactor _ firstProjection)) rfl rfl
  exact swap_firstProjection_ne (injective_leftFactorHom
    ((hθ.1 _ firstProjection e₁).symm.trans e))

/-- **The negative of the identity** is not the tensor product of two identities. -/
theorem not_isTensorOperator_neg : ¬ IsTensorOperator (LinearIsometryEquiv.refl ℂ _)
    (LinearIsometryEquiv.refl ℂ _) (1 : StandardForm.C2 →L[ℂ] StandardForm.C2)
    (1 : StandardForm.C2 →L[ℂ] StandardForm.C2) (-1) := fun h => by
  let v : StandardForm.C2 := EuclideanSpace.single 0 1
  have e := congrArg (fun z => inner ℂ (tensorVector v v) z) (h v v)
  change inner ℂ (tensorVector v v) (-tensorVector v v) =
    inner ℂ (tensorVector v v) (tensorVector v v) at e
  rw [inner_neg_right, HilbertTensor.inner_tensorVector] at e
  norm_num [v] at e

end Checks.ConformalNetMaps
