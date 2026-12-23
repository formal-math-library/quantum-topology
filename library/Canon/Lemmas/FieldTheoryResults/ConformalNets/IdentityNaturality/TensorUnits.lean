/-
Units of Connes fusion and interchanges with tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.BoundedVectors

/-!
# Units of fusion and tensor products

An interchange carries the fusion of tensor products to the tensor product of the fusions by
`(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂) ↦ (ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`. So it carries the first and the second unit of
a tensor product of identifications to the tensor products of the units, and moved along a fused
unitary it is again an interchange.

## Main results

* `FieldTheoryResults.ConformalNets.firstUnit_tensor`, `FieldTheoryResults.ConformalNets.secondUnit_tensor`: units of
  tensor products.
* `FieldTheoryResults.ConformalNets.interchange_of_fused`: interchanges moved along fused unitaries.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {M₁ M₂ M N₁ N₂ N P₁ P₂ P : VonNeumannAlgCat.{0}} {S₁ : StandardForm N₁.alg}
  {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg} {X₁ : Bimodule M₁.alg N₁.alg}
  {X₂ : Bimodule M₂.alg N₂.alg} {X : Bimodule M.alg N.alg} {Y₁ : Bimodule N₁.alg P₁.alg}
  {Y₂ : Bimodule N₂.alg P₂.alg} {Y : Bimodule N.alg P.alg} {L₁ L₂ L L' : Type}
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [NormedAddCommGroup L₂]
  [InnerProductSpace ℂ L₂] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L']
  [InnerProductSpace ℂ L'] {R₁ : RelativeTensorProduct S₁ X₁ Y₁}
  {R₂ : RelativeTensorProduct S₂ X₂ Y₂} {R : RelativeTensorProduct S X Y}
  {i₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] L₁} {i₂ : R₂.toBimodule.space ≃ₗᵢ[ℂ] L₂}
  {i : R.toBimodule.space ≃ₗᵢ[ℂ] L} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {V : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space} {W : L' ≃ₗᵢ[ℂ] HilbertTensor L₁ L₂}
  {Θ : L →L[ℂ] L'}
  (hΘ : ∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S.boundedVectors X) η₁ η₂,
    (∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
      W (Θ (i (R.tmul ξ (V.symm (tensorVector η₁ η₂))))) =
        tensorVector (i₁ (R₁.tmul ξ₁ η₁)) (i₂ (R₂.tmul ξ₂ η₂)))

include hΘ

/-- **An interchange carries the first unit of a tensor product to the tensor product of the first
units.** -/
theorem firstUnit_tensor {u₁ : S₁.space ≃ₗᵢ[ℂ] X₁.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] X₂.space}
    {u : S.space ≃ₗᵢ[ℂ] X.space}
    (hu₁ : ∀ y v, u₁ ((S₁.right y).unop v) = (X₁.right y).unop (u₁ v))
    (hu₂ : ∀ y v, u₂ ((S₂.right y).unop v) = (X₂.right y).unop (u₂ v))
    (hu' : ∀ y v, u ((S.right y).unop v) = (X.right y).unop (u v))
    (hu : ∀ v, U (u v) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] X₁.space)
      (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] X₂.space) (w v))
    {Υ₁ : Y₁.space ≃ₗᵢ[ℂ] L₁} (h₁ : IsFirstUnit u₁ R₁ i₁ Υ₁) {Υ₂ : Y₂.space ≃ₗᵢ[ℂ] L₂}
    (h₂ : IsFirstUnit u₂ R₂ i₂ Υ₂) {Υ : Y.space ≃ₗᵢ[ℂ] L} (h : IsFirstUnit u R i Υ)
    (η : Y.space) :
    W (Θ (Υ η)) = map (Υ₁.toContinuousLinearEquiv : Y₁.space →L[ℂ] L₁)
      (Υ₂.toContinuousLinearEquiv : Y₂.space →L[ℂ] L₂) (V η) := by
  refine DFunLike.congr_fun (SectorObj.operator_ext V
    (S := W.toLinearIsometry.toContinuousLinearMap ∘L Θ ∘L
      (Υ.toContinuousLinearEquiv : Y.space →L[ℂ] L))
    (T := map (Υ₁.toContinuousLinearEquiv : Y₁.space →L[ℂ] L₁)
      (Υ₂.toContinuousLinearEquiv : Y₂.space →L[ℂ] L₂) ∘L V.toLinearIsometry.toContinuousLinearMap)
    fun a b => ?_) η
  refine ((congrArg (fun z => W (Θ z)) (h.apply hu' _)).trans
    (hΘ (unitVector u₁ hu₁) (unitVector u₂ hu₂) (unitVector u hu') a b hu)).trans ?_
  refine (congrArg₂ tensorVector (h₁.apply hu₁ a).symm (h₂.apply hu₂ b).symm).trans ?_
  exact ((congrArg (map (Υ₁.toContinuousLinearEquiv : Y₁.space →L[ℂ] L₁)
    (Υ₂.toContinuousLinearEquiv : Y₂.space →L[ℂ] L₂)) (V.apply_symm_apply _)).trans
      (map_tensorVector _ _ _ _)).symm

/-- **An interchange carries the second unit of a tensor product to the tensor product of the
second units.** -/
theorem secondUnit_tensor
    (hbdd : ∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂),
      ∃ ξ : S.boundedVectors X, ∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v))
    {u₁ : S₁.space ≃ₗᵢ[ℂ] Y₁.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] Y₂.space} {u : S.space ≃ₗᵢ[ℂ] Y.space}
    (hu : ∀ v, V (u v) = map (u₁.toContinuousLinearEquiv : S₁.space →L[ℂ] Y₁.space)
      (u₂.toContinuousLinearEquiv : S₂.space →L[ℂ] Y₂.space) (w v))
    {Υ₁ : X₁.space ≃ₗᵢ[ℂ] L₁} (h₁ : IsSecondUnit u₁ R₁ i₁ Υ₁) {Υ₂ : X₂.space ≃ₗᵢ[ℂ] L₂}
    (h₂ : IsSecondUnit u₂ R₂ i₂ Υ₂) {Υ : X.space ≃ₗᵢ[ℂ] L} (h : IsSecondUnit u R i Υ)
    (x : X.space) :
    W (Θ (Υ x)) = map (Υ₁.toContinuousLinearEquiv : X₁.space →L[ℂ] L₁)
      (Υ₂.toContinuousLinearEquiv : X₂.space →L[ℂ] L₂) (U x) := by
  let T : HilbertTensor X₁.space X₂.space →L[ℂ] HilbertTensor L₁ L₂ :=
    W.toLinearIsometry.toContinuousLinearMap ∘L Θ ∘L
      (Υ.toContinuousLinearEquiv : X.space →L[ℂ] L) ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  have key : ∀ (ξ₁ : S₁.boundedVectors X₁) a (ξ₂ : S₂.boundedVectors X₂) b,
      T (tensorVector (ξ₁.1 a) (ξ₂.1 b)) = tensorVector (Υ₁ (ξ₁.1 a)) (Υ₂ (ξ₂.1 b)) := by
    intro ξ₁ a ξ₂ b
    obtain ⟨ξ, hξ⟩ := hbdd ξ₁ ξ₂
    refine (congrArg (fun z => W (Θ (Υ z))) (apply_symm_tensorVector (f := ξ.1) hξ a b).symm).trans
      ((congrArg (fun z => W (Θ z)) (h ξ _)).trans ?_)
    refine (congrArg (fun z => W (Θ (i (R.tmul ξ z))))
      (apply_symm_tensorVector (f := (u.toContinuousLinearEquiv : S.space →L[ℂ] Y.space))
        hu a b)).trans ?_
    exact (hΘ ξ₁ ξ₂ ξ _ _ hξ).trans (congrArg₂ tensorVector (h₁ ξ₁ a).symm (h₂ ξ₂ b).symm)
  have hT : T = map (Υ₁.toContinuousLinearEquiv : X₁.space →L[ℂ] L₁)
      (Υ₂.toContinuousLinearEquiv : X₂.space →L[ℂ] L₂) := by
    refine HilbertTensor.ext fun p q => ?_
    rw [map_tensorVector]
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S₂) (X := X₂)
      (A := T ∘L tensorCLM p)
      (B := tensorCLM (Υ₁ p) ∘L (Υ₂.toContinuousLinearEquiv : X₂.space →L[ℂ] L₂))
      fun ξ₂ b => ?_) q
    exact DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S₁) (X := X₁)
      (A := T ∘L tensorCLM.flip (ξ₂.1 b))
      (B := tensorCLM.flip (Υ₂ (ξ₂.1 b)) ∘L (Υ₁.toContinuousLinearEquiv : X₁.space →L[ℂ] L₁))
      fun ξ₁ a => key ξ₁ a ξ₂ b) p
  exact (congrArg (fun z => W (Θ (Υ z))) (U.symm_apply_apply x).symm).trans
    (DFunLike.congr_fun hT (U x))

/-- **An interchange moved along a fused unitary is an interchange**: if `T` after the fused
operator `F` of two unitaries is `Θ`, then `T` is an interchange for the identifications moved
along the unitaries. -/
theorem interchange_of_fused {M' N' P' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {σ : NormalStarAlgHom N.alg N'.alg} {X' : Bimodule M'.alg N'.alg}
    {Y' : Bimodule N'.alg P'.alg} {L'' : Type}
    [NormedAddCommGroup L''] [InnerProductSpace ℂ L''] {R' : RelativeTensorProduct S' X' Y'}
    {i' : R'.toBimodule.space ≃ₗᵢ[ℂ] L''} {W' : S.space ≃ₗᵢ[ℂ] S'.space}
    {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space} {F : L →L[ℂ] L''}
    (hF : IsFusedOperator σ R R' W' f g
      ((i'.symm.toContinuousLinearEquiv : L'' →L[ℂ] R'.toBimodule.space) ∘L
        F ∘L (i.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)))
    (hf : ∀ ξ' : S'.boundedVectors X', ∃ ξ : S.boundedVectors X, ∀ v, ξ'.1 (W' v) = f (ξ.1 v))
    {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space} (hw : ∀ v, w' (W' v) = w v)
    {U' : X'.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space} (hU : ∀ x, U' (f x) = U x)
    {V' : Y'.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space} (hV : ∀ y, V' (g y) = V y)
    {T : L'' →L[ℂ] L'} (hT : ∀ x, T (F x) = Θ x)
    (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ' : S'.boundedVectors X')
    (η₁ : Y₁.space) (η₂ : Y₂.space) (hξ : ∀ v, U' (ξ'.1 v) = map ξ₁.1 ξ₂.1 (w' v)) :
    W (T (i' (R'.tmul ξ' (V'.symm (tensorVector η₁ η₂))))) =
      tensorVector (i₁ (R₁.tmul ξ₁ η₁)) (i₂ (R₂.tmul ξ₂ η₂)) := by
  obtain ⟨ξ, hξξ'⟩ := hf ξ'
  have hη : g (V.symm (tensorVector η₁ η₂)) = V'.symm (tensorVector η₁ η₂) :=
    V'.injective ((hV _).trans ((V.apply_symm_apply _).trans (V'.apply_symm_apply _).symm))
  have hx := i'.symm_apply_eq.1 (hF.map_tmul ξ ξ' (V.symm (tensorVector η₁ η₂)) hξξ')
  rw [hη] at hx
  refine (congrArg (fun z => W (T z)) hx.symm).trans ((congrArg W (hT _)).trans ?_)
  exact hΘ ξ₁ ξ₂ ξ η₁ η₂ fun v => (hU _).symm.trans ((congrArg U' (hξξ' v).symm).trans
    ((hξ (W' v)).trans (congrArg (map ξ₁.1 ξ₂.1) (hw v))))

omit hΘ

/-- A bounded vector is the image of one by a unitary over a homomorphism. -/
theorem exists_boundedVector_comap {M' N' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {X' : Bimodule M'.alg N'.alg} {σ : NormalStarAlgHom N.alg N'.alg} {W' : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : ∀ n v, W' ((S.right n).unop v) = (S'.right (σ n)).unop (W' v))
    {f : X.space →L[ℂ] X'.space} (hf : Function.Bijective f)
    (hf' : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f)
    (ξ' : S'.boundedVectors X') :
    ∃ ξ : S.boundedVectors X, ∀ v, ξ'.1 (W' v) = f (ξ.1 v) := by
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hf.1)
    (LinearMap.range_eq_top.2 hf.2)
  have he : ∀ y, f (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨⟨(e.symm : X'.space →L[ℂ] X.space) ∘L ξ'.1 ∘L
    (W'.toContinuousLinearEquiv : S.space →L[ℂ] S'.space),
    StandardForm.mem_boundedVectors.2 fun n => ContinuousLinearMap.ext fun v => hf.1 ?_⟩,
    fun v => (he _).symm⟩
  show f (e.symm (ξ'.1 (W' ((S.right n).unop v)))) = f ((X.right n).unop (e.symm (ξ'.1 (W' v))))
  rw [he, hW]
  exact ((DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ'.2 (σ n)) (W' v)).trans
    (congrArg (X'.right (σ n)).unop (he _).symm)).trans (DFunLike.congr_fun (hf' n) _).symm

end FieldTheoryResults.ConformalNets

end
