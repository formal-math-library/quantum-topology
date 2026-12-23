/-
Horizontal fusion of sectors and tensor products.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Horizontal fusion is compatible with tensor products

For sectors `H = H₁ ⊗ H₂` and `K = K₁ ⊗ K₂` the horizontal fusion of `H` and `K`, between fusions
of defects whose maps are tensor products, is the tensor product of the two horizontal fusions by
the unitary intertwiner that carries `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)` to `(ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`. It is
natural in fused intertwiners.

## Main results

* `FieldTheoryResults.ConformalNets.exists_unitary_isHorizontalInterchange`: the unitary, which intertwines
  the fused defects by `IsHorizontalInterchange.comp_upper`, `IsHorizontalInterchange.comp_lower`.
* `FieldTheoryResults.ConformalNets.IsHorizontalInterchange.eq`: its uniqueness.
* `FieldTheoryResults.ConformalNets.IsHorizontalInterchange.natural`: naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval

variable {A₁ A₂ A B₁ B₂ B C₁ C₂ C : Net} {τ : Net.TensorProduct A₁ A₂ A}
  {σ : Net.TensorProduct B₁ B₂ B} {ρ : Net.TensorProduct C₁ C₂ C}
  {D₁ E₁ : BicolouredNet A₁ B₁} {D₁' E₁' : BicolouredNet B₁ C₁} {F₁ G₁ : BicolouredNet A₁ C₁}
  {D₂ E₂ : BicolouredNet A₂ B₂} {D₂' E₂' : BicolouredNet B₂ C₂} {F₂ G₂ : BicolouredNet A₂ C₂}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet B C} {F G F' G' : BicolouredNet A C}
  {φ₁ : BicolouredNet.Fusion D₁ D₁' F₁} {ψ₁ : BicolouredNet.Fusion E₁ E₁' G₁}
  {φ₂ : BicolouredNet.Fusion D₂ D₂' F₂} {ψ₂ : BicolouredNet.Fusion E₂ E₂' G₂}
  {φ : BicolouredNet.Fusion D D' F} {ψ : BicolouredNet.Fusion E E' G}
  {χD : BicolouredNet.TensorProduct τ σ D₁ D₂ D} {χE : BicolouredNet.TensorProduct τ σ E₁ E₂ E}
  {χD' : BicolouredNet.TensorProduct σ ρ D₁' D₂' D'}
  {χE' : BicolouredNet.TensorProduct σ ρ E₁' E₂' E'}
  {χF : BicolouredNet.TensorProduct τ ρ F₁ F₂ F'} {χG : BicolouredNet.TensorProduct τ ρ G₁ G₂ G'}
  {S₁ : StandardForm (B₁.alg gluingInterval).alg} {S₂ : StandardForm (B₂.alg gluingInterval).alg}
  {S : StandardForm (B.alg gluingInterval).alg}
  {H₁ : ConformalNet.Sector D₁ E₁} {K₁ : ConformalNet.Sector D₁' E₁'}
  {L₁ : ConformalNet.Sector F₁ G₁} {H₂ : ConformalNet.Sector D₂ E₂}
  {K₂ : ConformalNet.Sector D₂' E₂'} {L₂ : ConformalNet.Sector F₂ G₂}
  {H : ConformalNet.Sector D E} {K : ConformalNet.Sector D' E'} {L : ConformalNet.Sector F G}
  {L' : ConformalNet.Sector F' G'}

/-- `Θ` carries `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)` to `(ξ₁ ⊠ η₁) ⊗ (ξ₂ ⊠ η₂)`. -/
def IsHorizontalInterchange (c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁)
    (c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂) (c : HorizontalFusion S φ ψ H K L)
    (w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (U : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space)
    (V : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space)
    (W : L'.space ≃ₗᵢ[ℂ] HilbertTensor L₁.space L₂.space) (Θ : L.space →L[ℂ] L'.space) : Prop :=
  ∀ (ξ₁ : S₁.boundedVectors H₁.firstBimodule) (ξ₂ : S₂.boundedVectors H₂.firstBimodule)
    (ξ : S.boundedVectors H.firstBimodule) η₁ η₂,
    (∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
    W (Θ (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂))))) =
      tensorVector (c₁.iso (c₁.product.tmul ξ₁ η₁)) (c₂.iso (c₂.product.tmul ξ₂ η₂))

variable {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {U : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space}
  {V : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space}
  {W : L'.space ≃ₗᵢ[ℂ] HilbertTensor L₁.space L₂.space}

/-- Two operators out of a horizontal fusion of tensor products are equal when they agree on the
vectors `(ξ₁ ⊗ ξ₂) ⊠ (η₁ ⊗ η₂)`. -/
theorem ext_horizontalFusion_tensor (hU : Sector.IsTensor χD χE H₁ H₂ H U)
    (hw : IsTensorSplit (σ.iso gluingInterval) w) (c : HorizontalFusion S φ ψ H K L) {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] {T T' : L.space →L[ℂ] X}
    (h : ∀ (ξ₁ : S₁.boundedVectors H₁.firstBimodule) (ξ₂ : S₂.boundedVectors H₂.firstBimodule)
      (ξ : S.boundedVectors H.firstBimodule) η₁ η₂, (∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
        T (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
          T' (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂))))) : T = T' := by
  have he : T ∘L c.iso.toLinearIsometry.toContinuousLinearMap =
      T' ∘L c.iso.toLinearIsometry.toContinuousLinearMap :=
    ext_tmul_tensor (X₁ := H₁.firstBimodule) (X₂ := H₂.firstBimodule) (X := H.firstBimodule)
      (U := U) (Y₁ := K₁.secondBimodule) (Y₂ := K₂.secondBimodule) (Y := K.secondBimodule)
      (V := V) (σ.bijective gluingInterval) hw
      (fun z x hz v => (hU.2.1 _ _ _ v).1 _ (σ.map_left toGluingBlack z x hz))
      (fun z y hz v => (hU.2.1 _ _ _ v).2 _ (σ.map_right toGluingBlack z y hz))
      c.product fun _ _ _ _ _ => h _ _ _ _ _
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := c.iso.surjective v
  exact DFunLike.congr_fun he t

/-- The interchange is unique. -/
theorem IsHorizontalInterchange.eq {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁}
    {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c : HorizontalFusion S φ ψ H K L}
    {Θ Θ' : L.space →L[ℂ] L'.space} (hU : Sector.IsTensor χD χE H₁ H₂ H U)
    (hw : IsTensorSplit (σ.iso gluingInterval) w)
    (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    (hΘ' : IsHorizontalInterchange c₁ c₂ c w U V W Θ') : Θ = Θ' :=
  ext_horizontalFusion_tensor (V := V) hU hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ =>
    W.injective ((hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ).trans (hΘ' ξ₁ ξ₂ ξ η₁ η₂ hξ).symm)

/-- The interchange intertwines operators that act through the first space with the tensor
products of such operators of the two fusions. -/
theorem IsHorizontalInterchange.comp_first {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁}
    {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c : HorizontalFusion S φ ψ H K L}
    {Θ : L.space →L[ℂ] L'.space} (hU : Sector.IsTensor χD χE H₁ H₂ H U)
    (hw : IsTensorSplit (σ.iso gluingInterval) w)
    (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    {a : H.space →L[ℂ] H.space} {a₁ : H₁.space →L[ℂ] H₁.space} {a₂ : H₂.space →L[ℂ] H₂.space}
    (ha : ∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a)
    (ha₁ : ∀ y, a₁ ∘L (H₁.firstBimodule.right y).unop = (H₁.firstBimodule.right y).unop ∘L a₁)
    (ha₂ : ∀ y, a₂ ∘L (H₂.firstBimodule.right y).unop = (H₂.firstBimodule.right y).unop ∘L a₂)
    (hUa : ∀ v, U (a v) = map a₁ a₂ (U v))
    {T : L.space →L[ℂ] L.space} {T'' : L'.space →L[ℂ] L'.space}
    {T₁ : L₁.space →L[ℂ] L₁.space} {T₂ : L₂.space →L[ℂ] L₂.space}
    (hT : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnFirst a
      ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L T ∘L
        (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)))
    (hT₁ : (⟨S₁, c₁.product⟩ : Sector.Gluing H₁ K₁).ActsOnFirst a₁
      ((c₁.iso.symm.toContinuousLinearEquiv : L₁.space →L[ℂ] c₁.product.toBimodule.space) ∘L T₁ ∘L
        (c₁.iso.toContinuousLinearEquiv : c₁.product.toBimodule.space →L[ℂ] L₁.space)))
    (hT₂ : (⟨S₂, c₂.product⟩ : Sector.Gluing H₂ K₂).ActsOnFirst a₂
      ((c₂.iso.symm.toContinuousLinearEquiv : L₂.space →L[ℂ] c₂.product.toBimodule.space) ∘L T₂ ∘L
        (c₂.iso.toContinuousLinearEquiv : c₂.product.toBimodule.space →L[ℂ] L₂.space)))
    (hW : ∀ v, W (T'' v) = map T₁ T₂ (W v)) : Θ ∘L T = T'' ∘L Θ := by
  refine ext_horizontalFusion_tensor (V := V) hU hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ => W.injective ?_
  let ξ₁' := S₁.boundedVectorsComp (X' := H₁.firstBimodule) a₁ ha₁ ξ₁
  let ξ₂' := S₂.boundedVectorsComp (X' := H₂.firstBimodule) a₂ ha₂ ξ₂
  let ξ' := S.boundedVectorsComp (X' := H.firstBimodule) a ha ξ
  have h₁ : T₁ (c₁.iso (c₁.product.tmul ξ₁ η₁)) = c₁.iso (c₁.product.tmul ξ₁' η₁) :=
    c₁.iso.symm.injective ((hT₁ ξ₁ ξ₁' η₁ rfl).trans (c₁.iso.symm_apply_apply _).symm)
  have h₂ : T₂ (c₂.iso (c₂.product.tmul ξ₂ η₂)) = c₂.iso (c₂.product.tmul ξ₂' η₂) :=
    c₂.iso.symm.injective ((hT₂ ξ₂ ξ₂' η₂ rfl).trans (c₂.iso.symm_apply_apply _).symm)
  have h : T (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
      c.iso (c.product.tmul ξ' (V.symm (tensorVector η₁ η₂))) :=
    c.iso.symm.injective ((hT ξ ξ' _ rfl).trans (c.iso.symm_apply_apply _).symm)
  show W (Θ (T _)) = W (T'' (Θ _))
  rw [h, hW, hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ, map_tensorVector, h₁, h₂]
  refine hΘ ξ₁' ξ₂' ξ' η₁ η₂ fun v => ?_
  refine (hUa _).trans ((congrArg (map a₁ a₂) (hξ v)).trans ?_)
  exact (DFunLike.congr_fun (HilbertTensor.map_comp a₁ ξ₁.1 a₂ ξ₂.1) (w v)).symm

/-- The interchange intertwines operators that act through the second space with the tensor
products of such operators of the two fusions. -/
theorem IsHorizontalInterchange.comp_second {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁}
    {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c : HorizontalFusion S φ ψ H K L}
    {Θ : L.space →L[ℂ] L'.space} (hU : Sector.IsTensor χD χE H₁ H₂ H U)
    (hw : IsTensorSplit (σ.iso gluingInterval) w)
    (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    {b : K.space →L[ℂ] K.space} {b₁ : K₁.space →L[ℂ] K₁.space} {b₂ : K₂.space →L[ℂ] K₂.space}
    (hVb : ∀ v, V (b v) = map b₁ b₂ (V v))
    {T : L.space →L[ℂ] L.space} {T'' : L'.space →L[ℂ] L'.space}
    {T₁ : L₁.space →L[ℂ] L₁.space} {T₂ : L₂.space →L[ℂ] L₂.space}
    (hT : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnSecond b
      ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L T ∘L
        (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)))
    (hT₁ : (⟨S₁, c₁.product⟩ : Sector.Gluing H₁ K₁).ActsOnSecond b₁
      ((c₁.iso.symm.toContinuousLinearEquiv : L₁.space →L[ℂ] c₁.product.toBimodule.space) ∘L T₁ ∘L
        (c₁.iso.toContinuousLinearEquiv : c₁.product.toBimodule.space →L[ℂ] L₁.space)))
    (hT₂ : (⟨S₂, c₂.product⟩ : Sector.Gluing H₂ K₂).ActsOnSecond b₂
      ((c₂.iso.symm.toContinuousLinearEquiv : L₂.space →L[ℂ] c₂.product.toBimodule.space) ∘L T₂ ∘L
        (c₂.iso.toContinuousLinearEquiv : c₂.product.toBimodule.space →L[ℂ] L₂.space)))
    (hW : ∀ v, W (T'' v) = map T₁ T₂ (W v)) : Θ ∘L T = T'' ∘L Θ := by
  refine ext_horizontalFusion_tensor (V := V) hU hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ => W.injective ?_
  have h₁ : T₁ (c₁.iso (c₁.product.tmul ξ₁ η₁)) = c₁.iso (c₁.product.tmul ξ₁ (b₁ η₁)) :=
    c₁.iso.symm.injective ((hT₁ ξ₁ η₁).trans (c₁.iso.symm_apply_apply _).symm)
  have h₂ : T₂ (c₂.iso (c₂.product.tmul ξ₂ η₂)) = c₂.iso (c₂.product.tmul ξ₂ (b₂ η₂)) :=
    c₂.iso.symm.injective ((hT₂ ξ₂ η₂).trans (c₂.iso.symm_apply_apply _).symm)
  have hb : b (V.symm (tensorVector η₁ η₂)) = V.symm (tensorVector (b₁ η₁) (b₂ η₂)) :=
    V.injective (by rw [hVb, V.apply_symm_apply, V.apply_symm_apply, map_tensorVector])
  have h : T (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
      c.iso (c.product.tmul ξ (V.symm (tensorVector (b₁ η₁) (b₂ η₂)))) :=
    c.iso.symm.injective (((hT ξ _).trans (congrArg (c.product.tmul ξ) hb)).trans
      (c.iso.symm_apply_apply _).symm)
  show W (Θ (T _)) = W (T'' (Θ _))
  rw [h, hW, hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ, map_tensorVector, h₁, h₂]
  exact hΘ ξ₁ ξ₂ ξ _ _ hξ

section Unit

variable {A B C : Net} {D E : BicolouredNet A B} {D' E' : BicolouredNet B C}
  {F G : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D D' F} {ψ : BicolouredNet.Fusion E E' G}
  {H : ConformalNet.Sector D E} {K : ConformalNet.Sector D' E'} {L : ConformalNet.Sector F G}
  (c : HorizontalFusion S φ ψ H K L)

/-- The identity acts through the first space. -/
theorem actsOnFirst_one : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnFirst 1
    ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L 1 ∘L
      (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)) :=
  fun _ _ η h => (c.iso.symm_apply_apply _).trans
    (congrArg (fun ζ => c.product.tmul ζ η) (Subtype.ext h.symm))

/-- The identity acts through the second space. -/
theorem actsOnSecond_one : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnSecond 1
    ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L 1 ∘L
      (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)) :=
  fun _ _ => c.iso.symm_apply_apply _

end Unit

/-- An amplification on the left is a tensor product with the identity. -/
theorem eq_map_one {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {a : X →L[ℂ] X} {t r : HilbertTensor X Y}
    (h : r = leftAmp a t) : r = map a 1 t :=
  h.trans (DFunLike.congr_fun (leftAmp_eq_map _) _)

/-- An amplification on the right is a tensor product with the identity. -/
theorem eq_one_map {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {b : Y →L[ℂ] Y} {t r : HilbertTensor X Y}
    (h : r = rightAmp b t) : r = map 1 b t :=
  h.trans (DFunLike.congr_fun (rightAmp_eq_map _) _)

/-- There is a unitary with the property of the interchange. -/
theorem exists_unitary_isHorizontalInterchange
    (hU : Sector.IsTensor χD χE H₁ H₂ H U) (hV : Sector.IsTensor χD' χE' K₁ K₂ K V)
    (hw : IsTensorSplit (σ.iso gluingInterval) w)
    (W : L'.space ≃ₗᵢ[ℂ] HilbertTensor L₁.space L₂.space)
    (c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁) (c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂)
    (c : HorizontalFusion S φ ψ H K L) :
    ∃ u : L.space ≃ₗᵢ[ℂ] L'.space, IsHorizontalInterchange c₁ c₂ c w U V W
      (u.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) := by
  obtain ⟨ι, hι, hι'⟩ := (σ.iso gluingInterval).exists_inverse (σ.bijective gluingInterval)
  have hN : ∀ z, σ.iso gluingInterval (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hιb : Function.Bijective ι.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨σ.iso gluingInterval, hN, fun z => congrArg (fun f => f z) hι⟩
  let X₀ := H.firstBimodule.restrict (NormalStarAlgHom.id _) ι
  let Y₀ := K.secondBimodule.restrict ι (NormalStarAlgHom.id _)
  let R := c.product.pullMiddle (X' := X₀) (Y' := Y₀) ι hιb (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (fun _ _ => rfl)
  obtain ⟨e, he, -, -⟩ := R.exists_tensorEquiv c₁.product c₂.product w
    (fun x v => (hw.1 _ x (hN _)).1 v) (fun y v => (hw.2 _ y (hN _)).1 v)
    (fun x v => (hw.1 _ x (hN _)).2 v) (fun y v => (hw.2 _ y (hN _)).2 v)
    U (fun y v => (hU.2.1 _ _ _ v).1 _ (σ.map_left toGluingBlack _ y (hN _)))
    (fun y v => (hU.2.1 _ _ _ v).2 _ (σ.map_right toGluingBlack _ y (hN _)))
    V (fun x v => (hV.1 _ _ _ v).1 _ (σ.map_left toGluingWhite _ x (hN _)))
    (fun x v => (hV.1 _ _ _ v).2 _ (σ.map_right toGluingWhite _ x (hN _)))
  obtain ⟨m, hm⟩ := exists_tensorUnitary c₁.iso c₂.iso
  let e' : c.product.toBimodule.space ≃ₗᵢ[ℂ]
      HilbertTensor c₁.product.toBimodule.space c₂.product.toBimodule.space := e
  let u : L.space ≃ₗᵢ[ℂ] L'.space := ((c.iso.symm.trans e').trans m).trans W.symm
  refine ⟨u, fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_⟩
  refine ((W.apply_symm_apply _).trans
    (congrArg (fun t => m (e' t)) (c.iso.symm_apply_apply _))).trans ?_
  let ξ₀ : (S.pullback ι hιb).boundedVectors X₀ :=
    ⟨ξ.1, mem_boundedVectors.2 fun y => mem_boundedVectors.1 ξ.2 (ι y)⟩
  exact (congrArg m (he ξ₁ ξ₂ ξ₀ η₁ η₂ hξ)).trans (hm _ _)

/-- The interchange intertwines the actions of the fused defects around the upper defect point. -/
theorem IsHorizontalInterchange.comp_upper {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁}
    {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c : HorizontalFusion S φ ψ H K L}
    (hU : Sector.IsTensor χD χE H₁ H₂ H U) (hV : Sector.IsTensor χD' χE' K₁ K₂ K V)
    (hW : Sector.IsTensor χF χG L₁ L₂ L' W) (hw : IsTensorSplit (σ.iso gluingInterval) w)
    {κ : NormalStarAlgHom (F.alg standard).alg (F'.alg standard).alg}
    (hφl : IsTensorMap (χD.iso standard.leftPart) (χF.iso standard)
      (φ₁.left standard) (φ₂.left standard) (κ.comp (φ.left standard)))
    (hφr : IsTensorMap (χD'.iso standard.rightPart) (χF.iso standard)
      (φ₁.right standard) (φ₂.right standard) (κ.comp (φ.right standard)))
    {Θ : L.space →L[ℂ] L'.space} (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    (x : (F.alg standard).Elements) :
    Θ ∘L L.upper _ isUpper_standard x = L'.upper _ isUpper_standard (κ x) ∘L Θ := by
  obtain ⟨hc₁, hc₂, -⟩ := c.isHorizontalFusionUnitary.halves
  obtain ⟨hd₁, hd₂, -⟩ := c₁.isHorizontalFusionUnitary.halves
  obtain ⟨he₁, he₂, -⟩ := c₂.isHorizontalFusionUnitary.halves
  have hul : ∀ z, Θ ∘L L.upper _ isUpper_standard (φ.left standard z) =
      L'.upper _ isUpper_standard
        (κ (φ.left standard z)) ∘L Θ :=
    comp_eq_comp_of_factors (χD.iso standard.leftPart) (χD.bijective _)
      ((L.upper _ isUpper_standard).comp (φ.left standard).toStarAlgHom)
      ((L.upper_normal _ _).comp (φ.left standard))
      ((L'.upper _ isUpper_standard).comp (κ.comp (φ.left standard)).toStarAlgHom)
      ((L'.upper_normal _ _).comp (κ.comp (φ.left standard))) Θ
      (fun z x hz => hΘ.comp_first hU hw (upper_leftPart_comp_right H isUpper_standard z)
        (upper_leftPart_comp_right H₁ isUpper_standard x) (fun _ => rfl)
        (fun v => eq_map_one ((hU.2.2.1 _ _ z v).1 x hz)) (hc₁ z) (hd₁ x) (actsOnFirst_one c₂)
        fun v => eq_map_one ((hW.2.2.1 _ _ _ v).1 _ (hφl.1 z x hz)))
      fun z y hz => hΘ.comp_first hU hw (upper_leftPart_comp_right H isUpper_standard z)
        (fun _ => rfl) (upper_leftPart_comp_right H₂ isUpper_standard y)
        (fun v => eq_one_map ((hU.2.2.1 _ _ z v).2 y hz)) (hc₁ z) (actsOnFirst_one c₁) (he₁ y)
        fun v => eq_one_map ((hW.2.2.1 _ _ _ v).2 _ (hφl.2 z y hz))
  have hur : ∀ z, Θ ∘L L.upper _ isUpper_standard (φ.right standard z) =
      L'.upper _ isUpper_standard
        (κ (φ.right standard z)) ∘L Θ :=
    comp_eq_comp_of_factors (χD'.iso standard.rightPart) (χD'.bijective _)
      ((L.upper _ isUpper_standard).comp (φ.right standard).toStarAlgHom)
      ((L.upper_normal _ _).comp (φ.right standard))
      ((L'.upper _ isUpper_standard).comp (κ.comp (φ.right standard)).toStarAlgHom)
      ((L'.upper_normal _ _).comp (κ.comp (φ.right standard))) Θ
      (fun z x hz => hΘ.comp_second hU hw (fun v => eq_map_one ((hV.2.2.1 _ _ z v).1 x hz)) (hc₂ z)
        (hd₂ x) (actsOnSecond_one c₂)
        fun v => eq_map_one ((hW.2.2.1 _ _ _ v).1 _ (hφr.1 z x hz)))
      fun z y hz => hΘ.comp_second hU hw (fun v => eq_one_map ((hV.2.2.1 _ _ z v).2 y hz)) (hc₂ z)
        (actsOnSecond_one c₁) (he₂ y)
        fun v => eq_one_map ((hW.2.2.1 _ _ _ v).2 _ (hφr.2 z y hz))
  exact Sector.comp_eq_of_generated (π' := (L'.upper _ isUpper_standard).comp κ.toStarAlgHom)
    (f₁ := φ.left standard)
    (f₂ := φ.right standard) (L.upper_normal _ _)
    ((L'.upper_normal _ _).comp κ) (fun x => map_star (φ.left standard).toStarAlgHom x)
    (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard) Θ hul hur x

/-- The interchange intertwines the actions of the fused defects around the lower defect point. -/
theorem IsHorizontalInterchange.comp_lower {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁}
    {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c : HorizontalFusion S φ ψ H K L}
    (hU : Sector.IsTensor χD χE H₁ H₂ H U) (hV : Sector.IsTensor χD' χE' K₁ K₂ K V)
    (hW : Sector.IsTensor χF χG L₁ L₂ L' W) (hw : IsTensorSplit (σ.iso gluingInterval) w)
    {κ : NormalStarAlgHom (G.alg standard.reverse).alg (G'.alg standard.reverse).alg}
    (hψl : IsTensorMap (χE.iso standard.reverse.leftPart) (χG.iso standard.reverse)
      (ψ₁.left standard.reverse) (ψ₂.left standard.reverse) (κ.comp (ψ.left standard.reverse)))
    (hψr : IsTensorMap (χE'.iso standard.reverse.rightPart) (χG.iso standard.reverse)
      (ψ₁.right standard.reverse) (ψ₂.right standard.reverse) (κ.comp (ψ.right standard.reverse)))
    {Θ : L.space →L[ℂ] L'.space} (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    (x : (G.alg standard.reverse).Elements) :
    Θ ∘L L.lower _ isLower_standard_reverse x = L'.lower _ isLower_standard_reverse (κ x) ∘L Θ := by
  obtain ⟨-, -, hc₃, hc₄⟩ := c.isHorizontalFusionUnitary.halves
  obtain ⟨-, -, hd₃, hd₄⟩ := c₁.isHorizontalFusionUnitary.halves
  obtain ⟨-, -, he₃, he₄⟩ := c₂.isHorizontalFusionUnitary.halves
  have hll : ∀ z, Θ ∘L L.lower _ isLower_standard_reverse (ψ.left standard.reverse z) =
      L'.lower _ isLower_standard_reverse
        (κ (ψ.left standard.reverse z)) ∘L Θ :=
    comp_eq_comp_of_factors (χE.iso standard.reverse.leftPart) (χE.bijective _)
      ((L.lower _ isLower_standard_reverse).comp (ψ.left standard.reverse).toStarAlgHom)
      ((L.lower_normal _ _).comp (ψ.left standard.reverse))
      ((L'.lower _ isLower_standard_reverse).comp (κ.comp (ψ.left standard.reverse)).toStarAlgHom)
      ((L'.lower_normal _ _).comp (κ.comp (ψ.left standard.reverse))) Θ
      (fun z x hz => hΘ.comp_first hU hw (lower_leftPart_comp_right H z)
        (lower_leftPart_comp_right H₁ x) (fun _ => rfl)
        (fun v => eq_map_one ((hU.2.2.2 _ _ z v).1 x hz)) (hc₃ z) (hd₃ x) (actsOnFirst_one c₂)
        fun v => eq_map_one ((hW.2.2.2 _ _ _ v).1 _ (hψl.1 z x hz)))
      fun z y hz => hΘ.comp_first hU hw (lower_leftPart_comp_right H z)
        (fun _ => rfl) (lower_leftPart_comp_right H₂ y)
        (fun v => eq_one_map ((hU.2.2.2 _ _ z v).2 y hz)) (hc₃ z) (actsOnFirst_one c₁) (he₃ y)
        fun v => eq_one_map ((hW.2.2.2 _ _ _ v).2 _ (hψl.2 z y hz))
  have hlr : ∀ z, Θ ∘L L.lower _ isLower_standard_reverse (ψ.right standard.reverse z) =
      L'.lower _ isLower_standard_reverse
        (κ (ψ.right standard.reverse z)) ∘L Θ :=
    comp_eq_comp_of_factors (χE'.iso standard.reverse.rightPart) (χE'.bijective _)
      ((L.lower _ isLower_standard_reverse).comp (ψ.right standard.reverse).toStarAlgHom)
      ((L.lower_normal _ _).comp (ψ.right standard.reverse))
      ((L'.lower _ isLower_standard_reverse).comp (κ.comp (ψ.right standard.reverse)).toStarAlgHom)
      ((L'.lower_normal _ _).comp (κ.comp (ψ.right standard.reverse))) Θ
      (fun z x hz => hΘ.comp_second hU hw (fun v => eq_map_one ((hV.2.2.2 _ _ z v).1 x hz)) (hc₄ z)
        (hd₄ x) (actsOnSecond_one c₂)
        fun v => eq_map_one ((hW.2.2.2 _ _ _ v).1 _ (hψr.1 z x hz)))
      fun z y hz => hΘ.comp_second hU hw (fun v => eq_one_map ((hV.2.2.2 _ _ z v).2 y hz)) (hc₄ z)
        (actsOnSecond_one c₁) (he₄ y)
        fun v => eq_one_map ((hW.2.2.2 _ _ _ v).2 _ (hψr.2 z y hz))
  exact Sector.comp_eq_of_generated
    (π' := (L'.lower _ isLower_standard_reverse).comp κ.toStarAlgHom)
    (f₁ := ψ.left standard.reverse)
    (f₂ := ψ.right standard.reverse) (L.lower_normal _ _)
    ((L'.lower_normal _ _).comp κ) (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
    (fun y => map_star (ψ.right standard.reverse).toStarAlgHom y)
    (ψ.generate standard.reverse) Θ hll hlr x

/-- **The interchange is natural** in fused intertwiners. -/
theorem IsHorizontalInterchange.natural {H₁' : ConformalNet.Sector D₁ E₁}
    {K₁' : ConformalNet.Sector D₁' E₁'} {M₁ : ConformalNet.Sector F₁ G₁}
    {H₂' : ConformalNet.Sector D₂ E₂} {K₂' : ConformalNet.Sector D₂' E₂'}
    {M₂ : ConformalNet.Sector F₂ G₂} {H' : ConformalNet.Sector D E}
    {K' : ConformalNet.Sector D' E'} {M : ConformalNet.Sector F G}
    {M' : ConformalNet.Sector F' G'}
    {U' : H'.space ≃ₗᵢ[ℂ] HilbertTensor H₁'.space H₂'.space}
    {V' : K'.space ≃ₗᵢ[ℂ] HilbertTensor K₁'.space K₂'.space}
    {W' : M'.space ≃ₗᵢ[ℂ] HilbertTensor M₁.space M₂.space}
    {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁} {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂}
    {c : HorizontalFusion S φ ψ H K L} {c₁' : HorizontalFusion S₁ φ₁ ψ₁ H₁' K₁' M₁}
    {c₂' : HorizontalFusion S₂ φ₂ ψ₂ H₂' K₂' M₂} {c' : HorizontalFusion S φ ψ H' K' M}
    (hU : Sector.IsTensor χD χE H₁ H₂ H U) (hw : IsTensorSplit (σ.iso gluingInterval) w)
    {Θ : L.space →L[ℂ] L'.space} (hΘ : IsHorizontalInterchange c₁ c₂ c w U V W Θ)
    {Θ' : M.space →L[ℂ] M'.space} (hΘ' : IsHorizontalInterchange c₁' c₂' c' w U' V' W' Θ')
    {f₁ : Sector.Hom H₁ H₁'} {g₁ : Sector.Hom K₁ K₁'} {h₁ : Sector.Hom L₁ M₁}
    {f₂ : Sector.Hom H₂ H₂'} {g₂ : Sector.Hom K₂ K₂'} {h₂ : Sector.Hom L₂ M₂}
    {f : Sector.Hom H H'} {g : Sector.Hom K K'} {h : Sector.Hom L M} {h' : Sector.Hom L' M'}
    (k₁ : c₁.IsFused c₁' f₁ g₁ h₁) (k₂ : c₂.IsFused c₂' f₂ g₂ h₂) (k : c.IsFused c' f g h)
    (hf : Sector.IsTensorHom U U' f₁ f₂ f) (hg : Sector.IsTensorHom V V' g₁ g₂ g)
    (hh : Sector.IsTensorHom W W' h₁ h₂ h') : Θ' ∘L h.toCLM = h'.toCLM ∘L Θ := by
  refine ext_horizontalFusion_tensor (V := V) hU hw c fun ξ₁ ξ₂ ξ η₁ η₂ hξ => W'.injective ?_
  let ξ₁' := S₁.boundedVectorsComp (X := H₁.firstBimodule) (X' := H₁'.firstBimodule) f₁.toCLM
    (fun _ => f₁.comm_black _ _ _) ξ₁
  let ξ₂' := S₂.boundedVectorsComp (X := H₂.firstBimodule) (X' := H₂'.firstBimodule) f₂.toCLM
    (fun _ => f₂.comm_black _ _ _) ξ₂
  let ξ' := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f.toCLM
    (fun _ => f.comm_black _ _ _) ξ
  have hξ' : ∀ v, U' (ξ'.1 v) = map ξ₁'.1 ξ₂'.1 (w v) := fun v => by
    show U' (f.toCLM (ξ.1 v)) = _
    rw [isTensorHom_iff.1 hf]
    refine ((apply_tensorConj U U' f₁.toCLM f₂.toCLM _).trans
      (congrArg (map f₁.toCLM f₂.toCLM) (hξ v))).trans ?_
    exact (DFunLike.congr_fun (HilbertTensor.map_comp f₁.toCLM ξ₁.1 f₂.toCLM ξ₂.1) (w v)).symm
  have hη : g.toCLM (V.symm (tensorVector η₁ η₂)) =
      V'.symm (tensorVector (g₁.toCLM η₁) (g₂.toCLM η₂)) :=
    V'.injective ((hg η₁ η₂).trans (V'.apply_symm_apply _).symm)
  have hx : h.toCLM (c.iso (c.product.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
      c'.iso (c'.product.tmul ξ' (V'.symm (tensorVector (g₁.toCLM η₁) (g₂.toCLM η₂)))) :=
    c'.iso.symm.injective (((k.map_tmul ξ ξ' _ fun _ => rfl).trans
      (congrArg (c'.product.tmul ξ') hη)).trans (c'.iso.symm_apply_apply _).symm)
  have hx₁ : h₁.toCLM (c₁.iso (c₁.product.tmul ξ₁ η₁)) =
      c₁'.iso (c₁'.product.tmul ξ₁' (g₁.toCLM η₁)) :=
    c₁'.iso.symm.injective
      ((k₁.map_tmul ξ₁ ξ₁' _ fun _ => rfl).trans (c₁'.iso.symm_apply_apply _).symm)
  have hx₂ : h₂.toCLM (c₂.iso (c₂.product.tmul ξ₂ η₂)) =
      c₂'.iso (c₂'.product.tmul ξ₂' (g₂.toCLM η₂)) :=
    c₂'.iso.symm.injective
      ((k₂.map_tmul ξ₂ ξ₂' _ fun _ => rfl).trans (c₂'.iso.symm_apply_apply _).symm)
  show W' (Θ' (h.toCLM _)) = W' (h'.toCLM (Θ _))
  rw [hx, hΘ' _ _ _ _ _ hξ', ← hx₁, ← hx₂, isTensorHom_iff.1 hh, apply_tensorConj,
    hΘ _ _ _ _ _ hξ, map_tensorVector]

end FieldTheoryResults.ConformalNets
