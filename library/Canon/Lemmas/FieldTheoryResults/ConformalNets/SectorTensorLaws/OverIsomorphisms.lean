/-
Maps of Connes fusions over isomorphisms and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The interchanges are natural over isomorphisms

The comparison of a fusion of tensor products with the tensor product of the fusions commutes with
the maps induced by morphisms over an isomorphism of the middle algebras that is a tensor product:
the canonical unitary over it is, through the splittings of the middle standard forms, the tensor
product of the two canonical unitaries. This is what makes the vertical and the horizontal
composition of sectors monoidal functors.

## Main results

* `FieldTheoryResults.ConformalNets.interchange_natural_over`: the statement, for Connes fusions; the
  defining properties of `IsVerticalInterchange` and `IsHorizontalInterchange` are its
  hypotheses on the two comparisons.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Fusions

variable {M₁ M₂ M N₁ N₂ N P₁ P₂ P M₁' M₂' M' N₁' N₂' N' P₁' P₂' P' : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)}
  {S₁ : StandardForm N₁.alg} {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg}
  {S₁' : StandardForm N₁'.alg} {S₂' : StandardForm N₂'.alg} {S' : StandardForm N'.alg}
  {X₁ : Bimodule M₁.alg N₁.alg} {Y₁ : Bimodule N₁.alg P₁.alg} {X₂ : Bimodule M₂.alg N₂.alg}
  {Y₂ : Bimodule N₂.alg P₂.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
  {X₁' : Bimodule M₁'.alg N₁'.alg} {Y₁' : Bimodule N₁'.alg P₁'.alg}
  {X₂' : Bimodule M₂'.alg N₂'.alg} {Y₂' : Bimodule N₂'.alg P₂'.alg}
  {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {R₁ : RelativeTensorProduct S₁ X₁ Y₁} {R₂ : RelativeTensorProduct S₂ X₂ Y₂}
  {R : RelativeTensorProduct S X Y} {R₁' : RelativeTensorProduct S₁' X₁' Y₁'}
  {R₂' : RelativeTensorProduct S₂' X₂' Y₂'} {R' : RelativeTensorProduct S' X' Y'}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁'.space S₂'.space}
  {U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {V : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}
  {U' : X'.space ≃ₗᵢ[ℂ] HilbertTensor X₁'.space X₂'.space}
  {V' : Y'.space ≃ₗᵢ[ℂ] HilbertTensor Y₁'.space Y₂'.space}
  {L₁ L₂ L Q L₁' L₂' L' Q' : Type} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup L₁'] [InnerProductSpace ℂ L₁']
  [NormedAddCommGroup L₂'] [InnerProductSpace ℂ L₂'] [NormedAddCommGroup L']
  [InnerProductSpace ℂ L'] [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q']
  {c₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] L₁} {c₂ : R₂.toBimodule.space ≃ₗᵢ[ℂ] L₂}
  {c : R.toBimodule.space ≃ₗᵢ[ℂ] L} {c₁' : R₁'.toBimodule.space ≃ₗᵢ[ℂ] L₁'}
  {c₂' : R₂'.toBimodule.space ≃ₗᵢ[ℂ] L₂'} {c' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
  {O : Q ≃ₗᵢ[ℂ] HilbertTensor L₁ L₂} {O' : Q' ≃ₗᵢ[ℂ] HilbertTensor L₁' L₂'}
  {σ₁ : NormalStarAlgHom N₁.alg N₁'.alg} {σ₂ : NormalStarAlgHom N₂.alg N₂'.alg}
  {σ : NormalStarAlgHom N.alg N'.alg} {f₁ : X₁.space →L[ℂ] X₁'.space}
  {f₂ : X₂.space →L[ℂ] X₂'.space} {f : X.space →L[ℂ] X'.space} {g₁ : Y₁.space →L[ℂ] Y₁'.space}
  {g₂ : Y₂.space →L[ℂ] Y₂'.space} {g : Y.space →L[ℂ] Y'.space} {T₁ : L₁ →L[ℂ] L₁'}
  {T₂ : L₂ →L[ℂ] L₂'} {T : L →L[ℂ] L'} {T'' : Q →L[ℂ] Q'}

/-- A bounded vector over a tensor product of maps is the tensor product of those over the maps. -/
theorem tensor_boundedVector_over {ξ₁ : S₁.space →L[ℂ] X₁.space} {ξ₂ : S₂.space →L[ℂ] X₂.space}
    {ξ₁' : S₁'.space →L[ℂ] X₁'.space} {ξ₂' : S₂'.space →L[ℂ] X₂'.space}
    {ξ : S.space →L[ℂ] X.space} {ξ' : S'.space →L[ℂ] X'.space}
    {W₁ : S₁.space ≃ₗᵢ[ℂ] S₁'.space} {W₂ : S₂.space ≃ₗᵢ[ℂ] S₂'.space}
    {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : ∀ v, w' (W v) = map (W₁.toContinuousLinearEquiv : S₁.space →L[ℂ] S₁'.space)
      (W₂.toContinuousLinearEquiv : S₂.space →L[ℂ] S₂'.space) (w v))
    (hf : IsTensorOperator U U' f₁ f₂ f) (hξ : ∀ v, U (ξ v) = map ξ₁ ξ₂ (w v))
    (h₁ : ∀ v, ξ₁' (W₁ v) = f₁ (ξ₁ v)) (h₂ : ∀ v, ξ₂' (W₂ v) = f₂ (ξ₂ v))
    (h : ∀ v, ξ' (W v) = f (ξ v)) (v : S'.space) : U' (ξ' v) = map ξ₁' ξ₂' (w' v) := by
  obtain ⟨v, rfl⟩ := W.surjective v
  rw [h, hW, isTensorOperator_iff.1 hf, apply_tensorConj, hξ,
    ← ContinuousLinearMap.comp_apply (map ξ₁' ξ₂'),
    ← ContinuousLinearMap.comp_apply (map f₁ f₂), ← HilbertTensor.map_comp,
    ← HilbertTensor.map_comp]
  exact congrArg₂ (fun a b => map a b (w v)) (ContinuousLinearMap.ext fun u => (h₁ u).symm)
    (ContinuousLinearMap.ext fun u => (h₂ u).symm)

/-- **An interchange commutes with maps of fusions over a tensor product of isomorphisms.** -/
theorem interchange_natural_over (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorSplit e w)
    (hWt : ∀ {W₁ : S₁.space ≃ₗᵢ[ℂ] S₁'.space} {W₂ : S₂.space ≃ₗᵢ[ℂ] S₂'.space}
      {W : S.space ≃ₗᵢ[ℂ] S'.space}, IsCanonicalUnitary S₁ S₁' σ₁ W₁ →
      IsCanonicalUnitary S₂ S₂' σ₂ W₂ → IsCanonicalUnitary S S' σ W →
      ∀ v, w' (W v) = map (W₁.toContinuousLinearEquiv : S₁.space →L[ℂ] S₁'.space)
        (W₂.toContinuousLinearEquiv : S₂.space →L[ℂ] S₂'.space) (w v))
    (hU₁ : ∀ z x, e z = leftFactor _ x → ∀ v,
      U ((X.right z).unop v) = leftAmp (X₁.right x).unop (U v))
    (hU₂ : ∀ z y, e z = rightFactor _ y → ∀ v,
      U ((X.right z).unop v) = rightAmp (X₂.right y).unop (U v))
    (hft : IsTensorOperator U U' f₁ f₂ f) (hgt : IsTensorOperator V V' g₁ g₂ g)
    (hT₁ : IsConnesFusionMap σ₁ R₁ c₁ R₁' c₁' f₁ g₁ T₁)
    (hT₂ : IsConnesFusionMap σ₂ R₂ c₂ R₂' c₂' f₂ g₂ T₂)
    (hT : IsConnesFusionMap σ R c R' c' f g T) (hTt : IsTensorOperator O O' T₁ T₂ T'')
    {Θ : L →L[ℂ] Q} (hΘ : ∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂)
      (ξ : S.boundedVectors X) η₁ η₂, (∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
      O (Θ (c (R.tmul ξ (V.symm (tensorVector η₁ η₂))))) =
        tensorVector (c₁ (R₁.tmul ξ₁ η₁)) (c₂ (R₂.tmul ξ₂ η₂)))
    {Θ' : L' →L[ℂ] Q'} (hΘ' : ∀ (ξ₁ : S₁'.boundedVectors X₁') (ξ₂ : S₂'.boundedVectors X₂')
      (ξ : S'.boundedVectors X') η₁ η₂, (∀ v, U' (ξ.1 v) = map ξ₁.1 ξ₂.1 (w' v)) →
      O' (Θ' (c' (R'.tmul ξ (V'.symm (tensorVector η₁ η₂))))) =
        tensorVector (c₁' (R₁'.tmul ξ₁ η₁)) (c₂' (R₂'.tmul ξ₂ η₂))) :
    Θ' ∘L T = T'' ∘L Θ := by
  obtain ⟨W₁, hT₁⟩ := hT₁
  obtain ⟨W₂, hT₂⟩ := hT₂
  obtain ⟨W, hT⟩ := hT
  have h : (Θ' ∘L T) ∘L (c.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L) =
      (T'' ∘L Θ) ∘L (c.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L) :=
    ext_tmul_tensor (V := V) he hw hU₁ hU₂ R fun ξ₁ ξ₂ ξ η₁ η₂ hξ => O'.injective <| by
      obtain ⟨ξ₁', h₁⟩ := hT₁.exists_boundedVector ξ₁
      obtain ⟨ξ₂', h₂⟩ := hT₂.exists_boundedVector ξ₂
      obtain ⟨ξ', h'⟩ := hT.exists_boundedVector ξ
      have hξ' := tensor_boundedVector_over (hWt hT₁.isCanonicalUnitary hT₂.isCanonicalUnitary
        hT.isCanonicalUnitary) hft hξ h₁ h₂ h'
      have hη : g (V.symm (tensorVector η₁ η₂)) = V'.symm (tensorVector (g₁ η₁) (g₂ η₂)) :=
        V'.injective ((hgt η₁ η₂).trans (V'.apply_symm_apply _).symm)
      have hx : T (c (R.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
          c' (R'.tmul ξ' (V'.symm (tensorVector (g₁ η₁) (g₂ η₂)))) :=
        c'.symm.injective (((hT.map_tmul ξ ξ' _ h').trans (congrArg (R'.tmul ξ') hη)).trans
          (c'.symm_apply_apply _).symm)
      have hx₁ : T₁ (c₁ (R₁.tmul ξ₁ η₁)) = c₁' (R₁'.tmul ξ₁' (g₁ η₁)) :=
        c₁'.symm.injective ((hT₁.map_tmul ξ₁ ξ₁' _ h₁).trans (c₁'.symm_apply_apply _).symm)
      have hx₂ : T₂ (c₂ (R₂.tmul ξ₂ η₂)) = c₂' (R₂'.tmul ξ₂' (g₂ η₂)) :=
        c₂'.symm.injective ((hT₂.map_tmul ξ₂ ξ₂' _ h₂).trans (c₂'.symm_apply_apply _).symm)
      show O' (Θ' (T (c _))) = O' (T'' (Θ (c _)))
      rw [hx, hΘ' _ _ _ _ _ hξ', ← hx₁, ← hx₂, isTensorOperator_iff.1 hTt, apply_tensorConj,
        hΘ _ _ _ _ _ hξ, map_tensorVector]
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := c.surjective v
  exact DFunLike.congr_fun h t

end Fusions

end FieldTheoryResults.ConformalNets
