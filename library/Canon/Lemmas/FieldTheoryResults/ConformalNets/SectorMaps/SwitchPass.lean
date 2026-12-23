/-
Units of fusions next to associators and slices.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Units next to associators and slices

An associator of three horizontal fusions carries a unit of the outer fusion to the unit of the
inner one, and a slice behind the inverse of a unitor of vertical fusion is its map. These are
the two computations in the compatibility of the switch with the passes through identities.

## Main results

* `FieldTheoryResults.ConformalNets.IsTripleAssociator.apply_secondUnit`,
  `FieldTheoryResults.ConformalNets.IsTripleAssociator.apply_firstUnit`: units behind an associator.
* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.slice_inv`,
  `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit.slice_inv`: slices behind unitors.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Triple

variable {A B C N : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {D₃ E₃ : Defect C N}
  {D₁₂ E₁₂ : Defect A C} {D₂₃ E₂₃ : Defect B N} {P P₂ Q Q₂ : Defect A N}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {a : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {a₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {b : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {b₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector}
  {W : X.sector.space →L[ℂ] Y.sector.space}

/-- **The second unit behind an associator**: it is the second unit of the inner fusion, fused. -/
theorem IsTripleAssociator.apply_secondUnit (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W)
    {V : T.space ≃ₗᵢ[ℂ] L.sector.space} {R : M₁.sector.space ≃ₗᵢ[ℂ] X.sector.space}
    {R' : K.sector.space ≃ₗᵢ[ℂ] M₂.sector.space}
    (hR : IsSecondUnit (X := M₁.sector.firstBimodule) (Y := L.sector.secondBimodule) V c₃.product
      c₃.iso R)
    (hR' : IsSecondUnit (X := K.sector.firstBimodule) (Y := L.sector.secondBimodule) V c₂.product
      c₂.iso R')
    (ξ : S.boundedVectors H.sector.firstBimodule) (y : K.sector.space) :
    W (R (c₁.iso (c₁.product.tmul ξ y))) = c₄.iso (c₄.product.tmul ξ (R' y)) := by
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := T) (X := K.sector.firstBimodule)
    (A := W ∘L (R : M₁.sector.space →L[ℂ] X.sector.space) ∘L
      (c₁.iso : c₁.product.toBimodule.space →L[ℂ] M₁.sector.space) ∘L c₁.product.creation ξ)
    (B := (c₄.iso : c₄.product.toBimodule.space →L[ℂ] Y.sector.space) ∘L c₄.product.creation ξ ∘L
      (R' : K.sector.space →L[ℂ] M₂.sector.space)) fun η v => ?_) y
  obtain ⟨θ, hθ⟩ := exists_pairVector c₁ ξ η
  show W (R (c₁.iso (c₁.product.tmul ξ (η.1 v)))) = c₄.iso (c₄.product.tmul ξ (R' (η.1 v)))
  refine (congrArg W ((congrArg R (hθ v).symm).trans (hR θ v))).trans ?_
  exact (hW ξ η θ (V v) hθ).trans
    (congrArg (fun z => c₄.iso (c₄.product.tmul ξ z)) (hR' η v).symm)

/-- **The first unit behind an associator**: what is fused to the first unit goes to the first
unit of the outer fusion. -/
theorem IsTripleAssociator.apply_firstUnit (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W)
    {U : S.space ≃ₗᵢ[ℂ] H.sector.space}
    (hU : ∀ y v, U ((S.right y).unop v) = (H.sector.firstBimodule.right y).unop (U v))
    {R : K.sector.space ≃ₗᵢ[ℂ] M₁.sector.space} {R' : M₂.sector.space ≃ₗᵢ[ℂ] Y.sector.space}
    (hR : IsFirstUnit (X := H.sector.firstBimodule) (Y := K.sector.secondBimodule) U c₁.product
      c₁.iso R)
    (hR' : IsFirstUnit (X := H.sector.firstBimodule) (Y := M₂.sector.secondBimodule) U c₄.product
      c₄.iso R')
    (η : T.boundedVectors K.sector.firstBimodule) (θ : T.boundedVectors M₁.sector.firstBimodule)
    (hθ : ∀ v, θ.1 v = R (η.1 v)) (ζ : L.sector.space) :
    W (c₃.iso (c₃.product.tmul θ ζ)) = R' (c₂.iso (c₂.product.tmul η ζ)) :=
  (hW (unitVector U hU) η θ ζ fun v => (hθ v).trans (hR.apply hU (η.1 v))).trans
    (hR'.apply hU _).symm

end Triple

namespace Operations

variable {op : Operations} {A B : FiniteNet} {D E : Defect A B} {H : DefectSector D E}

/-- A slice behind the inverse of the upper unitor is its map. -/
theorem IsTopUnit.slice_inv {t} (ht : op.IsTopUnit H t)
    {a : H.sector.space →L[ℂ] (op.vacuum D).sector.space}
    {W : (op.vertical (op.vacuum D) H).sector.space →L[ℂ] (op.vacuum D).sector.space}
    (hW : IsSlice (op.verticalFusion (op.vacuum D) H) (op.vacuumIso D) a W) (η : H.sector.space) :
    W (SectorHom.toCLM t.inv η) = a η := by
  have hr := (op.isBimoduleUnitary_vacuumIso D).2
  obtain ⟨Υ, hΥ, hv⟩ := ht.inv_apply
  refine (congrArg W ((hv η).trans (hΥ.apply hr η))).trans ?_
  exact (hW (unitVector _ hr) η).trans ((op.vacuumIso D).apply_symm_apply _)

/-- The slice by the identity behind the inverse of the lower unitor is the identity. -/
theorem IsBottomUnit.slice_inv {t} (ht : op.IsBottomUnit H t)
    {W : (op.vertical H (op.vacuum E)).sector.space →L[ℂ] H.sector.space}
    (hW : IsSlice (op.verticalFusion H (op.vacuum E)) (op.vacuumIso E)
      (ContinuousLinearMap.id ℂ _) W) (x : H.sector.space) :
    W (SectorHom.toCLM t.inv x) = x := by
  obtain ⟨Υ, hΥ, hv⟩ := ht.inv_apply
  refine (congrArg W (hv x)).trans ?_
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := op.standard E)
    (X := H.sector.toBimodule)
    (A := W ∘L (Υ : H.sector.toBimodule.space →L[ℂ] (op.vertical H (op.vacuum E)).sector.space))
    (B := ContinuousLinearMap.id ℂ H.sector.space) fun ξ v => ?_) x
  exact ((congrArg W (hΥ ξ v)).trans (hW ξ _)).trans
    (congrArg ξ.1 ((op.vacuumIso E).symm_apply_apply v))

end Operations

end FieldTheoryResults.ConformalNets

end
