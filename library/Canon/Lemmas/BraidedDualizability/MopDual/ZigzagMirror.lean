/-
The second zigzag of the duality between a tensor category in the presentable setting and its
monoidal opposite.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.Lemmas.BraidedDualizability.MopDual.Lineators
import Canon.Lemmas.BraidedDualizability.MopDual.RecognitionExistence
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirrorChain
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirrorSource
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirrorTarget
import Canon.Lemmas.TensorCat.Dual.ZigzagChainLineatorMirror
import Canon.Lemmas.TensorCat.Dual.ZigzagChainMirrorIso

/-!
# The second zigzag composite is the identity bimodule category

Let `C` be a tensor category in the presentable setting, `W` the triple product
`Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)`, presented also as `(Cᴹᵒᵖ ⊠ C) ⊠ Cᴹᵒᵖ`, `I` a product `coev ⊠ id` and `J`
a product `id ⊠ ev`, the identity being that of `Cᴹᵒᵖ`.

* `BraidedDualizability.TensDual.exists_zigzagMirrorBalancedFunctor`: `I` and `J` have a
  relative Deligne–Kelly product over `W` with values in `Cᴹᵒᵖ` that is the chain functor
  `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` with its balancing on the generators.
* `BraidedDualizability.TensDual.nonempty_composite_zigzagMirror`: the identity bimodule
  category of `Cᴹᵒᵖ` is the composite of `I` and `J`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C E E' W : TensCat k}
  {P : TensCat.Product C (mop C) E} {P' : TensCat.Product (mop C) C E'}
  {T : TensCat.Product (mop C) E W} {T' : TensCat.Product E' (mop C) W}
  {U : TensCat.Product (mop C) (BrTensCat.vect k).toTensCat (mop C)}
  {U' : TensCat.Product (BrTensCat.vect k).toTensCat (mop C) (mop C)}
  {I : BimodCatB (mop C) W} {J : BimodCatB W (mop C)}

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  _root_.TensorCat.zigzagMirrorRightAction _root_.TensorCat.zigzagMirrorLeftAction

attribute [local instance] mopPreadditiveStructure mopLinearStructure in
/-- The relative Deligne–Kelly product of the two bimodule categories of the second zigzag:
when the generators of `I = coev ⊠ id` and `J = id ⊠ ev` commute with the actions of the
second zigzag through the generators of `W`, there is a universal cocontinuous balanced
functor `I × J → Cᴹᵒᵖ` that is the chain functor with its balancing on generators. -/
theorem exists_zigzagMirrorBalancedFunctor
    (eI : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) U' T' I)
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) T U J)
    (r : RightLinearOver (zigzagMirrorGenerators P T) (zigzagMirrorSource eI))
    (l : LeftLinearOver (zigzagMirrorGenerators P T) (zigzagMirrorTarget eJ)) :
    ∃ B : BalancedFunctor k W.carrier I.carrier J.carrier (mop C).carrier,
      IsRelativeDeligneKellyProduct k B ∧
        Nonempty ((B.restrictData r l).Iso (chainMirrorData C.carrier)) := by
  have hC := C.isPrTensor.isCocontinuousBilinear_curriedTensor
  have : IsLocallyPresentable.{u} C.carrierᴹᵒᵖ := (mop C).isPrTensor.locallyPresentable
  obtain ⟨F, hF, ⟨e₀⟩⟩ := exists_bifunctor_iso (L := C.carrierᴹᵒᵖ) eI.isDeligneKellyProduct
    eJ.isDeligneKellyProduct
    (chainMirrorFunctor C.carrier)
    (isCocontinuousBilinear_curry_chainMirrorFunctor_obj C.carrier hC)
    (isCocontinuousBilinear_curry_chainMirrorFunctor_flip_obj C.carrier hC)
  exact exists_isRelativeDeligneKellyProduct I.rightAction_bilinear J.leftAction_bilinear
    (isCocontDense_zigzagMirrorGenerators P T)
    (isCocontDense_zigzagMirrorSource eI) (isCocontDense_zigzagMirrorTarget eJ) r l
    (chainMirrorData C.carrier) F hF e₀ (𝟙_ C.carrier, 𝟙_ (mop C).carrier)
    (chainMirrorSection C.carrier)
    (isCocontinuousLinear_chainMirrorSection_comp_uncurry C.carrier
      eJ.isDeligneKellyProduct.isCocontinuousBilinear)
    (chainMirrorFunctorUnitIso C.carrier) (fun _ _ Γ => Γ.nonempty_chainMirrorDataIso)

attribute [local instance] zigzagMirrorOuterLeftAction zigzagMirrorOuterRightAction
  zigzagMirrorRightBimodule zigzagMirrorLeftBimodule

/-- The second zigzag of the duality between a tensor category `C` and its monoidal opposite:
the composite of a product `coev ⊠ id` and a product `id ⊠ ev` over the triple product
`Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ) = (Cᴹᵒᵖ ⊠ C) ⊠ Cᴹᵒᵖ` is the identity bimodule category of `Cᴹᵒᵖ`. -/
theorem nonempty_composite_zigzagMirror
    (hT : IsAssociatedProduct P'.functor P.functor T.functor T'.functor)
    (hU : IsRightUnitProduct U.functor) (hU' : IsLeftUnitProduct U'.functor)
    (eI : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) U' T' I)
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) T U J) :
    Nonempty (BimodCatB.Composite I J (BimodCatB.regular (mop C))) := by
  obtain ⟨lo, r, hlo⟩ := exists_linearOver_zigzagMirrorSource hT hU' eI
  obtain ⟨l, ro, hro⟩ := exists_linearOver_zigzagMirrorTarget hU eJ
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_zigzagMirrorBalancedFunctor eI eJ r l
  have := (mop C).isPrTensor.locallyPresentable
  have hD := (mop C).isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨s⟩ := nonempty_bimoduleStructure I.rightAction_bilinear J.leftAction_bilinear
    I.leftAction_bilinear.1 hD.1 J.rightAction_bilinear.1 hD.2
    (isCocontDense_zigzagMirrorGenerators P T) (isCocontDense_zigzagMirrorSource eI)
    (isCocontDense_zigzagMirrorTarget eJ) hlo hro B hB.isCocontinuousBilinear
    (BalancedData.LeftLineator.ofIso e (chainMirrorLeftLineator C.carrier))
    (BalancedData.RightLineator.ofIso e (chainMirrorRightLineator C.carrier))
    (BalancedData.LeftLineator.IsCompatible.ofIso e
      (chainMirrorLeftLineator_isCompatible C.carrier))
  exact ⟨⟨B, s, hB⟩⟩

end BraidedDualizability.TensDual
