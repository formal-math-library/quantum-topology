/-
Values of the comparison of vertical composites of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit

/-!
# Values of the comparison of vertical composites

Shorthands for the comparison at sectors with given defects, for product and fused vectors, and
the values of the comparison and of vertical composites on them, the canonical unitary being over
any morphism that is the middle one.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.verticalSplit`: the comparison at sectors with given defects.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.verticalSplit_fusedVector`: its values.
* `FieldTheoryResults.ConformalNets.Operations.verticalValue_apply_over`: the values of a composite.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- A sector with given defects as an object. -/
abbrev DefectSector.toObj {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) : SectorObj :=
  ⟨A, B, D, E, H⟩

/-- The tensor product of two sectors with given defects. -/
abbrev DefectSector.tensor {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
    (H : DefectSector D E) (H' : DefectSector D' E') :=
  (SectorObj.tensor H.toObj H'.toObj).sector

/-- The vector of a tensor product of sectors given by two vectors. -/
abbrev SectorObj.productVector (H K : SectorObj) (ξ : H.sector.sector.space)
    (η : K.sector.sector.space) : (SectorObj.tensor H K).sector.sector.space :=
  (SectorObj.space H K).symm (tensorVector ξ η)

/-- A morphism moves the action of the lower algebra along any morphism that is its lower one. -/
theorem comm_right_of_lower {X Y : SectorObj} (f : X ⟶ Y)
    {δ : lowerFunctor.obj X ⟶ lowerFunctor.obj Y} (h : lowerFunctor.map f = δ)
    (n : (X.lower.net.alg BiInterval.standard).alg.toStarSubalgebra) :
    f.toCLM ∘L (X.sector.sector.toBimodule.right n).unop =
      (Y.sector.sector.toBimodule.right (δ.iso.hom BiInterval.standard n)).unop ∘L f.toCLM := by
  subst h
  exact f.comm_right n

namespace Operations

variable (O : Operations) {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}

/-- The fused vector of a bounded vector and a vector. -/
abbrev fusedVector (H : DefectSector D E) (K : DefectSector E F)
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule) (η : K.sector.space) :
    (O.vertical H K).sector.space :=
  (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)

/-- The comparison at sectors with given defects. -/
abbrev verticalSplit (H : DefectSector D E) (K : DefectSector E F) (H' : DefectSector D' E')
    (K' : DefectSector E' F') : O.tensorVertObj H K H' K' ⟶
      SectorObj.tensor (O.vertical H K).toObj (O.vertical H' K').toObj :=
  (O.exists_splitVert H K H' K').choose

variable {H : DefectSector D E} {K : DefectSector E F} {H' : DefectSector D' E'}
  {K' : DefectSector E' F'}

/-- It lies over the identity of the upper defect. -/
theorem upper_verticalSplit : upperFunctor.map (O.verticalSplit H K H' K') = 𝟙 _ :=
  (O.exists_splitVert H K H' K').choose_spec.1

/-- It lies over the identity of the lower defect. -/
theorem lower_verticalSplit : lowerFunctor.map (O.verticalSplit H K H' K') = 𝟙 _ :=
  (O.exists_splitVert H K H' K').choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_verticalSplit : IsIso (O.verticalSplit H K H' K') :=
  SectorObj.isIso_of_bijective _ (O.exists_splitVert H K H' K').choose_spec.2.2.1

/-- It carries a fused product of tensor products to the tensor product of the fused products. -/
theorem verticalSplit_fusedVector {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {ξ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule}
    (hξ : ∀ v, SectorObj.space H.toObj H'.toObj (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (η₁ : K.sector.space) (η₂ : K'.sector.space) :
    (O.verticalSplit H K H' K').toCLM (O.fusedVector (H.tensor H') (K.tensor K') ξ
        (SectorObj.productVector K.toObj K'.toObj η₁ η₂)) =
      SectorObj.productVector (O.vertical H K).toObj (O.vertical H' K').toObj
        (O.fusedVector H K ξ₁ η₁) (O.fusedVector H' K' ξ₂ η₂) := by
  have h := O.verticalSplit_apply (O.exists_splitVert H K H' K').choose_spec.2.2.2 hξ η₁ η₂
  exact h

variable {A₂ B₂ : FiniteNet} {D₂ E₂ F₂ : Defect A₂ B₂} {H₂ : DefectSector D₂ E₂}
  {K₂ : DefectSector E₂ F₂}

/-- A composite carries a fused vector to the fused vector of the images, over the canonical
unitary of any morphism that is the middle one. -/
theorem verticalValue_apply_over {f : H.toObj ⟶ H₂.toObj} {g : K.toObj ⟶ K₂.toObj}
    {T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H₂ K₂).sector.space}
    (hT : O.IsVerticalValue f g T) {δ : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A₂, B₂, E₂⟩}
    (hg : upperFunctor.map g = δ) {W : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard E₂).space}
    (hW : IsCanonicalUnitary (O.standard E) (O.standard E₂) (δ.iso.hom BiInterval.standard) W)
    {ξ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ' : (O.standard E₂).boundedVectors H₂.sector.toBimodule}
    (h : ∀ v, ξ'.1 (W v) = f.toCLM (ξ.1 v)) (η : K.sector.space) :
    T (O.fusedVector H K ξ η) = O.fusedVector H₂ K₂ ξ' (g.toCLM η) := by
  subst hg
  exact O.verticalValue_apply hT hW ξ ξ' h η

end Operations

end FieldTheoryResults.ConformalNets
