/-
The associator of horizontal fusion and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.HorizontalInterchange

/-!
# The associator of horizontal fusion is compatible with tensor products

For three sectors that are tensor products, and the four horizontal fusions of them identified
with tensor products by interchanges, the associator is the tensor product of the associators of
the factors.

## Main results

* `FieldTheoryResults.ConformalNets.IsTripleAssociator.tensor`: this compatibility.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B C N A' B' C' N' A₀ B₀ C₀ N₀ : FiniteNet}
  {τ : Net.TensorProduct A.net A'.net A₀.net} {σ : Net.TensorProduct B.net B'.net B₀.net}
  {ρ : Net.TensorProduct C.net C'.net C₀.net}
  {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {D₃ E₃ : Defect C N}
  {D₁₂ E₁₂ : Defect A C} {D₂₃ E₂₃ : Defect B N} {P P₂ Q Q₂ : Defect A N}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {a : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {a₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {b : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {b₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {D₃' E₃' : Defect C' N'}
  {D₁₂' E₁₂' : Defect A' C'} {D₂₃' E₂₃' : Defect B' N'} {P' P₂' Q' Q₂' : Defect A' N'}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net D₁₂'.net}
  {φ₂' : BicolouredNet.Fusion E₁'.net E₂'.net E₁₂'.net}
  {ψ' : BicolouredNet.Fusion D₂'.net D₃'.net D₂₃'.net}
  {ψ₂' : BicolouredNet.Fusion E₂'.net E₃'.net E₂₃'.net}
  {a' : BicolouredNet.Fusion D₁₂'.net D₃'.net P'.net}
  {a₂' : BicolouredNet.Fusion E₁₂'.net E₃'.net P₂'.net}
  {b' : BicolouredNet.Fusion D₁'.net D₂₃'.net Q'.net}
  {b₂' : BicolouredNet.Fusion E₁'.net E₂₃'.net Q₂'.net}
  {F₁ G₁ : Defect A₀ B₀} {F₂ G₂ : Defect B₀ C₀} {F₃ G₃ : Defect C₀ N₀}
  {F₁₂ G₁₂ : Defect A₀ C₀} {F₂₃ G₂₃ : Defect B₀ N₀} {P₀ R₀ Q₀ T₀ : Defect A₀ N₀}
  {φ₀ : BicolouredNet.Fusion F₁.net F₂.net F₁₂.net}
  {χ₀ : BicolouredNet.Fusion G₁.net G₂.net G₁₂.net}
  {ψ₀ : BicolouredNet.Fusion F₂.net F₃.net F₂₃.net}
  {ω₀ : BicolouredNet.Fusion G₂.net G₃.net G₂₃.net}
  {a₀ : BicolouredNet.Fusion F₁₂.net F₃.net P₀.net}
  {r₀ : BicolouredNet.Fusion G₁₂.net G₃.net R₀.net}
  {b₀ : BicolouredNet.Fusion F₁.net F₂₃.net Q₀.net}
  {t₀ : BicolouredNet.Fusion G₁.net G₂₃.net T₀.net}
  {χ₁ : BicolouredNet.TensorProduct τ σ D₁.net D₁'.net F₁.net}
  {η₁ : BicolouredNet.TensorProduct τ σ E₁.net E₁'.net G₁.net}
  {χ₂ : BicolouredNet.TensorProduct σ ρ D₂.net D₂'.net F₂.net}
  {η₂ : BicolouredNet.TensorProduct σ ρ E₂.net E₂'.net G₂.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {T' : StandardForm (C'.net.alg gluingInterval).alg}
  {S₀ : StandardForm (B₀.net.alg gluingInterval).alg}
  {T₀' : StandardForm (C₀.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector D₃' E₃'}
  {M₁' : DefectSector D₁₂' E₁₂'} {M₂' : DefectSector D₂₃' E₂₃'} {X' : DefectSector P' P₂'}
  {Y' : DefectSector Q' Q₂'}
  {H₀ : DefectSector F₁ G₁} {K₀ : DefectSector F₂ G₂} {L₀ : DefectSector F₃ G₃}
  {N₁ : DefectSector F₁₂ G₁₂} {N₂ : DefectSector F₂₃ G₂₃} {X₀ : DefectSector P₀ R₀}
  {Y₀ : DefectSector Q₀ T₀}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector}
  {c₁' : HorizontalFusion S' φ' φ₂' H'.sector K'.sector M₁'.sector}
  {c₃' : HorizontalFusion T' a' a₂' M₁'.sector L'.sector X'.sector}
  {c₂' : HorizontalFusion T' ψ' ψ₂' K'.sector L'.sector M₂'.sector}
  {c₄' : HorizontalFusion S' b' b₂' H'.sector M₂'.sector Y'.sector}
  {d₁ : HorizontalFusion S₀ φ₀ χ₀ H₀.sector K₀.sector N₁.sector}
  {d₃ : HorizontalFusion T₀' a₀ r₀ N₁.sector L₀.sector X₀.sector}
  {d₂ : HorizontalFusion T₀' ψ₀ ω₀ K₀.sector L₀.sector N₂.sector}
  {d₄ : HorizontalFusion S₀ b₀ t₀ H₀.sector N₂.sector Y₀.sector}
  {wB : S₀.space ≃ₗᵢ[ℂ] HilbertTensor S.space S'.space}
  {wC : T₀'.space ≃ₗᵢ[ℂ] HilbertTensor T.space T'.space}
  {U : H₀.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
  {V : K₀.sector.space ≃ₗᵢ[ℂ] HilbertTensor K.sector.space K'.sector.space}
  {V' : L₀.sector.space ≃ₗᵢ[ℂ] HilbertTensor L.sector.space L'.sector.space}
  {U₁ : N₁.sector.space ≃ₗᵢ[ℂ] HilbertTensor M₁.sector.space M₁'.sector.space}
  {U₂ : N₂.sector.space ≃ₗᵢ[ℂ] HilbertTensor M₂.sector.space M₂'.sector.space}

/-- **The associator of tensor products is the tensor product of the associators**, read through
interchanges of the four horizontal fusions. -/
theorem IsTripleAssociator.tensor {W : X.sector.space →L[ℂ] Y.sector.space}
    (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W) {W' : X'.sector.space →L[ℂ] Y'.sector.space}
    (hW' : IsTripleAssociator c₁' c₃' c₂' c₄' W') {W₀ : X₀.sector.space →L[ℂ] Y₀.sector.space}
    (hW₀ : IsTripleAssociator d₁ d₃ d₂ d₄ W₀) {Wi : Y₀.sector.space →L[ℂ] X₀.sector.space}
    (hWi : ∀ x, Wi (W₀ x) = x)
    (hU : ConformalNet.Sector.IsTensor χ₁ η₁ H.sector H'.sector H₀.sector U)
    (hV : ConformalNet.Sector.IsTensor χ₂ η₂ K.sector K'.sector K₀.sector V)
    (hwB : IsTensorSplit (σ.iso gluingInterval) wB) (hwC : IsTensorSplit (ρ.iso gluingInterval) wC)
    (h₁ : ∀ (ξ : S.boundedVectors H.sector.firstBimodule)
      (ξ' : S'.boundedVectors H'.sector.firstBimodule)
      (ξ₀ : S₀.boundedVectors H₀.sector.firstBimodule) (k : K.sector.space) (k' : K'.sector.space),
      (∀ v, U (ξ₀.1 v) = map ξ.1 ξ'.1 (wB v)) →
      U₁ (d₁.iso (d₁.product.tmul ξ₀ (V.symm (tensorVector k k')))) =
        tensorVector (c₁.iso (c₁.product.tmul ξ k)) (c₁'.iso (c₁'.product.tmul ξ' k')))
    (h₂ : ∀ (η : T.boundedVectors K.sector.firstBimodule)
      (η' : T'.boundedVectors K'.sector.firstBimodule)
      (η₀ : T₀'.boundedVectors K₀.sector.firstBimodule) (z : L.sector.space) (z' : L'.sector.space),
      (∀ v, V (η₀.1 v) = map η.1 η'.1 (wC v)) →
      U₂ (d₂.iso (d₂.product.tmul η₀ (V'.symm (tensorVector z z')))) =
        tensorVector (c₂.iso (c₂.product.tmul η z)) (c₂'.iso (c₂'.product.tmul η' z')))
    {Z₃ : Type} [NormedAddCommGroup Z₃] [InnerProductSpace ℂ Z₃]
    (W₃ : Z₃ ≃ₗᵢ[ℂ] HilbertTensor X.sector.space X'.sector.space)
    {Θ₃ : X₀.sector.space →L[ℂ] Z₃}
    (h₃ : ∀ (θ : T.boundedVectors M₁.sector.firstBimodule)
      (θ' : T'.boundedVectors M₁'.sector.firstBimodule)
      (θ₀ : T₀'.boundedVectors N₁.sector.firstBimodule) (z : L.sector.space) (z' : L'.sector.space),
      (∀ v, U₁ (θ₀.1 v) = map θ.1 θ'.1 (wC v)) →
      W₃ (Θ₃ (d₃.iso (d₃.product.tmul θ₀ (V'.symm (tensorVector z z'))))) =
        tensorVector (c₃.iso (c₃.product.tmul θ z)) (c₃'.iso (c₃'.product.tmul θ' z')))
    {Z₄ : Type} [NormedAddCommGroup Z₄] [InnerProductSpace ℂ Z₄]
    (W₄ : Z₄ ≃ₗᵢ[ℂ] HilbertTensor Y.sector.space Y'.sector.space)
    {Θ₄ : Y₀.sector.space →L[ℂ] Z₄}
    (h₄ : ∀ (ξ : S.boundedVectors H.sector.firstBimodule)
      (ξ' : S'.boundedVectors H'.sector.firstBimodule)
      (ξ₀ : S₀.boundedVectors H₀.sector.firstBimodule) (u : M₂.sector.space)
      (u' : M₂'.sector.space),
      (∀ v, U (ξ₀.1 v) = map ξ.1 ξ'.1 (wB v)) →
      W₄ (Θ₄ (d₄.iso (d₄.product.tmul ξ₀ (U₂.symm (tensorVector u u'))))) =
        tensorVector (c₄.iso (c₄.product.tmul ξ u)) (c₄'.iso (c₄'.product.tmul ξ' u'))) :
    ∀ x, W₄ (Θ₄ (W₀ x)) = map W W' (W₃ (Θ₃ x)) := by
  let F₃ := W₃.toLinearIsometry.toContinuousLinearMap ∘L Θ₃
  let F₄ := W₄.toLinearIsometry.toContinuousLinearMap ∘L Θ₄
  suffices hd : F₄ = (map W W' ∘L F₃) ∘L Wi from fun x =>
    (DFunLike.congr_fun hd (W₀ x)).trans (congrArg (fun y => map W W' (F₃ y)) (hWi x))
  refine ext_horizontalFusion_tensor (V := U₂) hU hwB d₄ fun ξ ξ' ξ₀ u u' hξ => ?_
  -- the second factors may be taken to be fused products
  have key : ∀ (η : T.boundedVectors K.sector.firstBimodule)
      (η' : T'.boundedVectors K'.sector.firstBimodule) (z : L.sector.space) (z' : L'.sector.space),
      F₄ (d₄.iso (d₄.product.tmul ξ₀ (U₂.symm (tensorVector (c₂.iso (c₂.product.tmul η z))
          (c₂'.iso (c₂'.product.tmul η' z')))))) =
        map W W' (F₃ (Wi (d₄.iso (d₄.product.tmul ξ₀ (U₂.symm (tensorVector
          (c₂.iso (c₂.product.tmul η z)) (c₂'.iso (c₂'.product.tmul η' z')))))))) := by
    intro η η' z z'
    obtain ⟨η₀, hη⟩ := exists_tensor_boundedVector (X₁ := K.sector.firstBimodule)
      (X₂ := K'.sector.firstBimodule) (X := K₀.sector.firstBimodule) (U := V)
      (ρ.bijective gluingInterval) hwC
      (fun q p hq v => (hV.2.1 _ _ _ v).1 _ (ρ.map_left toGluingBlack q p hq))
      (fun q p hq v => (hV.2.1 _ _ _ v).2 _ (ρ.map_right toGluingBlack q p hq)) η η'
    obtain ⟨θ, hθ⟩ := exists_pairVector c₁ ξ η
    obtain ⟨θ', hθ'⟩ := exists_pairVector c₁' ξ' η'
    obtain ⟨θ₀, hθ₀⟩ := exists_pairVector d₁ ξ₀ η₀
    have hU₁ : ∀ v, U₁ (θ₀.1 v) = map θ.1 θ'.1 (wC v) := by
      intro v
      have e : (U₁.toLinearIsometry.toContinuousLinearMap ∘L θ₀.1) ∘L
          wC.symm.toLinearIsometry.toContinuousLinearMap = map θ.1 θ'.1 :=
        HilbertTensor.ext fun s s' => by
          show U₁ (θ₀.1 (wC.symm (tensorVector s s'))) = map θ.1 θ'.1 (tensorVector s s')
          rw [hθ₀, map_tensorVector, hθ, hθ']
          refine (congrArg (fun k => U₁ (d₁.iso (d₁.product.tmul ξ₀ k)))
            (V.injective ((hη _).trans ?_))).trans (h₁ ξ ξ' ξ₀ (η.1 s) (η'.1 s') hξ)
          rw [wC.apply_symm_apply, map_tensorVector, V.apply_symm_apply]
          rfl
      have e' := DFunLike.congr_fun e (wC v)
      change U₁ (θ₀.1 (wC.symm (wC v))) = _ at e'
      rwa [wC.symm_apply_apply] at e'
    have hy : d₄.iso (d₄.product.tmul ξ₀ (U₂.symm (tensorVector (c₂.iso (c₂.product.tmul η z))
          (c₂'.iso (c₂'.product.tmul η' z'))))) =
        W₀ (d₃.iso (d₃.product.tmul θ₀ (V'.symm (tensorVector z z')))) :=
      (congrArg (fun k => d₄.iso (d₄.product.tmul ξ₀ k))
        ((congrArg U₂.symm (h₂ η η' η₀ z z' hη)).symm.trans (U₂.symm_apply_apply _))).trans
          (hW₀ ξ₀ η₀ θ₀ _ hθ₀).symm
    conv_rhs => rw [hy, hWi,
      show F₃ _ = _ from h₃ θ θ' θ₀ z z' hU₁, map_tensorVector,
      hW ξ η θ z hθ, hW' ξ' η' θ' z' hθ']
    exact h₄ ξ ξ' ξ₀ _ _ hξ
  let A₁ : HilbertTensor M₂.sector.space M₂'.sector.space →L[ℂ]
      HilbertTensor Y.sector.space Y'.sector.space :=
    F₄ ∘L d₄.iso.toLinearIsometry.toContinuousLinearMap ∘L d₄.product.creation ξ₀ ∘L
      U₂.symm.toLinearIsometry.toContinuousLinearMap
  let A₂ : HilbertTensor M₂.sector.space M₂'.sector.space →L[ℂ]
      HilbertTensor Y.sector.space Y'.sector.space :=
    ((map W W' ∘L F₃) ∘L Wi) ∘L d₄.iso.toLinearIsometry.toContinuousLinearMap ∘L
      d₄.product.creation ξ₀ ∘L U₂.symm.toLinearIsometry.toContinuousLinearMap
  show A₁ (tensorVector u u') = A₂ (tensorVector u u')
  obtain ⟨t, rfl⟩ := c₂.iso.surjective u
  obtain ⟨t', rfl⟩ := c₂'.iso.surjective u'
  -- linear and continuous in each of the two
  have step : ∀ η' z', A₁ (tensorVector (c₂.iso t) (c₂'.iso (c₂'.product.tmul η' z'))) =
      A₂ (tensorVector (c₂.iso t) (c₂'.iso (c₂'.product.tmul η' z'))) := fun η' z' => by
    let ι : c₂.product.toBimodule.space →L[ℂ]
        HilbertTensor M₂.sector.space M₂'.sector.space :=
      (tensorCLM (H := M₂.sector.space) (K := M₂'.sector.space)).flip
          (c₂'.iso (c₂'.product.tmul η' z')) ∘L c₂.iso.toLinearIsometry.toContinuousLinearMap
    exact DFunLike.congr_fun (c₂.product.ext_tmul (A := A₁ ∘L ι) (B := A₂ ∘L ι)
      fun η z => key η η' z z') t
  let ι' : c₂'.product.toBimodule.space →L[ℂ]
      HilbertTensor M₂.sector.space M₂'.sector.space :=
    tensorCLM (c₂.iso t) ∘L c₂'.iso.toLinearIsometry.toContinuousLinearMap
  exact DFunLike.congr_fun (c₂'.product.ext_tmul (A := A₁ ∘L ι') (B := A₂ ∘L ι')
    fun η' z' => step η' z') t'

end FieldTheoryResults.ConformalNets

end
