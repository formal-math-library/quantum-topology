/-
The first zigzag of the duality between a tensor category in the presentable setting and its
monoidal opposite.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ChainExtension
import Canon.Lemmas.BraidedDualizability.MopDual.Lineators
import Canon.Lemmas.BraidedDualizability.MopDual.RecognitionExistence
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagSource
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagTarget
import Canon.Lemmas.TensorCat.Dual.ZigzagChainLineator

/-!
# The first zigzag composite is the identity bimodule category, in the presentable setting

Let `C` be a tensor category in the presentable setting, `W` the triple product
`C ⊠ (Cᴹᵒᵖ ⊠ C)`, presented also as `(C ⊠ Cᴹᵒᵖ) ⊠ C`, `I` a product `id_C ⊠ coev` and `J` a
product `ev ⊠ id_C`.

* `exists_zigzagBalancedFunctor`: there is a relative Deligne–Kelly product of `I` and `J` over
  `W` with values in `C` that is, on generators, the chain functor
  `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` with its balancing.
* `nonempty_composite_zigzag`: the identity bimodule category of `C` is the composite of `I`
  and `J`.

The argument is the one of `Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimodule` for finite
tensor categories, with right exact functors replaced by cocontinuous ones.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C E E' W : TensCat k} {P : TensCat.Product C (mop C) E}
  {P' : TensCat.Product (mop C) C E'} {T : TensCat.Product C E' W}
  {T' : TensCat.Product E C W} {U : TensCat.Product C (BrTensCat.vect k).toTensCat C}
  {U' : TensCat.Product (BrTensCat.vect k).toTensCat C C}
  {I : BimodCatB C W} {J : BimodCatB W C}

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction zigzagRightBimodule zigzagLeftBimodule
  TensorCat.zigzagRightAction TensorCat.zigzagLeftAction

/-- A relative Deligne–Kelly product of the two bimodule categories of the zigzag, with values in
`C`, that restricts to the chain functor with its balancing on the generators. -/
theorem exists_zigzagBalancedFunctor
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I)
    (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J)
    (r : TensorCat.RightLinearOver (zigzagGenerators P' T) (zigzagSource eI))
    (l : TensorCat.LeftLinearOver (zigzagGenerators P' T) (zigzagTarget eJ)) :
    ∃ B : TensorCat.BalancedFunctor k W.carrier I.carrier J.carrier C.carrier,
      IsRelativeDeligneKellyProduct k B ∧
        Nonempty ((B.restrictData r l).Iso (TensorCat.chainData C.carrier)) := by
  have := C.isPrTensor.locallyPresentable
  obtain ⟨F, hF, ⟨e₀⟩⟩ :=
    exists_chainExtension C eI.isDeligneKellyProduct eJ.isDeligneKellyProduct
  exact exists_isRelativeDeligneKellyProduct
    I.rightAction_bilinear J.leftAction_bilinear (isCocontDense_zigzagGenerators P' T)
    (isCocontDense_zigzagSource eI) (isCocontDense_zigzagTarget eJ) r l
    (TensorCat.chainData C.carrier) F hF e₀
    (𝟙_ C.carrier, 𝟙_ C.carrier)
    (Prod.sectL C.carrier (𝟙_ C.carrier))
    (isCocontinuousLinear_sectL_comp_uncurry eJ.isDeligneKellyProduct.isCocontinuousBilinear
      (𝟙_ C.carrier))
    (TensorCat.chainFunctorUnitIso C.carrier) (fun _ _ Γ => ⟨Γ.chainDataIso⟩)

/-- The first zigzag: the composite of a product `id_C ⊠ coev` and a product `ev ⊠ id_C` over
the triple product is the identity bimodule category of `C`. -/
theorem nonempty_composite_zigzag
    (hT : IsAssociatedProduct P.functor P'.functor T.functor T'.functor)
    (hU : IsRightUnitProduct U.functor) (hU' : IsLeftUnitProduct U'.functor)
    (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I)
    (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J) :
    Nonempty (BimodCatB.Composite I J (BimodCatB.regular C)) := by
  have := C.isPrTensor.locallyPresentable
  obtain ⟨lo, r, hlo⟩ := exists_linearOver_zigzagSource hU eI
  obtain ⟨l, ro, hro⟩ := exists_linearOver_zigzagTarget hT hU' eJ
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_zigzagBalancedFunctor eI eJ r l
  have hAL : ∀ a : C.carrier, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction C.carrier C.carrier).obj a) :=
    (BimodCatB.regular C).leftAction_bilinear.1
  have hCL : ∀ c : C.carrier, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction C.carrier C.carrier).obj c) :=
    (BimodCatB.regular C).rightAction_bilinear.1
  obtain ⟨s⟩ := nonempty_bimoduleStructure I.rightAction_bilinear J.leftAction_bilinear
    I.leftAction_bilinear.1 hAL J.rightAction_bilinear.1 hCL
    (isCocontDense_zigzagGenerators P' T) (isCocontDense_zigzagSource eI)
    (isCocontDense_zigzagTarget eJ) hlo hro B hB.isCocontinuousBilinear
    (TensorCat.BalancedData.LeftLineator.ofIso e (TensorCat.chainLeftLineator C.carrier))
    (TensorCat.BalancedData.RightLineator.ofIso e (TensorCat.chainRightLineator C.carrier))
    (TensorCat.BalancedData.LeftLineator.IsCompatible.ofIso e
      (TensorCat.chainLeftLineator_isCompatible C.carrier))
  exact ⟨{ functor := B
           bimoduleStructure := s
           isRelativeDeligneKellyProduct := hB }⟩

end BraidedDualizability.TensDual
