/-
Split fusions made from units and from fused operators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Tensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.BoundedVectors

/-!
# Making split fusions

What the interchange of tensor products needs is supplied here: end maps tensor to end maps, a
fusion with a vacuum sector is split through its units, and a fusion that a fused operator carries
to a split one is split.

## Main results

* `FieldTheoryResults.ConformalNets.IsBlackEndMap.tensor`, `FieldTheoryResults.ConformalNets.IsWhiteEndMap.tensor`:
  tensor products of end maps.
* `FieldTheoryResults.ConformalNets.slicesSplit_of_firstUnit`: a fusion with a vacuum sector on top.
* `FieldTheoryResults.ConformalNets.interchange_of_secondUnit`: a fusion with a vacuum sector below.
* `FieldTheoryResults.ConformalNets.interchange_comp_fused`: a fusion carried to a split one.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

section Ends

variable {A A' P B B' Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {E G : BicolouredNet A B} {E' G' : BicolouredNet A' B'} {F F' : BicolouredNet P Q}
  {φ : BicolouredNet.TensorProduct τ σ E E' F} {ψ : BicolouredNet.TensorProduct τ σ G G' F'}
  {K₁ : ConformalNet.Sector E G} {Z₁ : ConformalNet.Sector E E}
  {K₂ : ConformalNet.Sector E' G'} {Z₂ : ConformalNet.Sector E' E'}
  {K : ConformalNet.Sector F F'} {Z : ConformalNet.Sector F F}
  {eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space}
  {eZ : Z.space ≃ₗᵢ[ℂ] HilbertTensor Z₁.space Z₂.space}
  {a₁ : K₁.space →L[ℂ] Z₁.space} {a₂ : K₂.space →L[ℂ] Z₂.space}

/-- The tensor product of two maps that commute with `[-1, 5/3]` commutes with it. -/
theorem IsBlackEndMap.tensor (hK : Sector.IsTensor φ ψ K₁ K₂ K eK)
    (hZ : Sector.IsTensor φ φ Z₁ Z₂ Z eZ) (h₁ : IsBlackEndMap K₁ Z₁ a₁)
    (h₂ : IsBlackEndMap K₂ Z₂ a₂) : IsBlackEndMap K Z (tensorConj eK eZ a₁ a₂) := fun z =>
  tensorConj_comp (φ.iso _) (φ.bijective _) (K.upper _ isUpper_toBlackEnd_standard)
    (K.upper_normal _ _) (Z.upper _ isUpper_toBlackEnd_standard) (Z.upper_normal _ _) eK eZ
    (fun z x hz => ⟨fun v => (hK.2.2.1 _ _ z v).1 x hz, fun w => (hZ.2.2.1 _ _ z w).1 x hz⟩)
    (fun z y hz => ⟨fun v => (hK.2.2.1 _ _ z v).2 y hz, fun w => (hZ.2.2.1 _ _ z w).2 y hz⟩)
    h₁ h₂ z

/-- The tensor product of two maps that commute with `[-5/3, 1]` commutes with it. -/
theorem IsWhiteEndMap.tensor (hK : Sector.IsTensor φ ψ K₁ K₂ K eK)
    (hZ : Sector.IsTensor φ φ Z₁ Z₂ Z eZ) (h₁ : IsWhiteEndMap K₁ Z₁ a₁)
    (h₂ : IsWhiteEndMap K₂ Z₂ a₂) : IsWhiteEndMap K Z (tensorConj eK eZ a₁ a₂) := fun z =>
  tensorConj_comp (φ.iso _) (φ.bijective _) (K.upper _ isUpper_toWhiteEnd_standard)
    (K.upper_normal _ _) (Z.upper _ isUpper_toWhiteEnd_standard) (Z.upper_normal _ _) eK eZ
    (fun z x hz => ⟨fun v => (hK.2.2.1 _ _ z v).1 x hz, fun w => (hZ.2.2.1 _ _ z w).1 x hz⟩)
    (fun z y hz => ⟨fun v => (hK.2.2.1 _ _ z v).2 y hz, fun w => (hZ.2.2.1 _ _ z w).2 y hz⟩)
    h₁ h₂ z

end Ends

section FirstUnit

variable {A A' P B B' Q : Net} {E G : BicolouredNet A B} {E' G' : BicolouredNet A' B'}
  {F F' : BicolouredNet P Q}
  {S₁ : StandardForm (E.alg standard).alg} {S₂ : StandardForm (E'.alg standard).alg}
  {S : StandardForm (F.alg standard).alg}
  {K₁ : ConformalNet.Sector E G} {V₁ : ConformalNet.Sector E G} {Z₁ : ConformalNet.Sector E E}
  {K₂ : ConformalNet.Sector E' G'} {V₂ : ConformalNet.Sector E' G'}
  {Z₂ : ConformalNet.Sector E' E'}
  {K : ConformalNet.Sector F F'} {V : ConformalNet.Sector F F'} {Z : ConformalNet.Sector F F}
  {c₁ : VerticalFusion S₁ Z₁ K₁ V₁} {c₂ : VerticalFusion S₂ Z₂ K₂ V₂}
  {c : VerticalFusion S Z K V} {u₁ : S₁.space ≃ₗᵢ[ℂ] Z₁.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] Z₂.space}
  {u : S.space ≃ₗᵢ[ℂ] Z.space} {eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space}
  {eV : V.space →L[ℂ] HilbertTensor V₁.space V₂.space}
  {eZ : Z.space ≃ₗᵢ[ℂ] HilbertTensor Z₁.space Z₂.space}

/-- A slice of a fusion with a vacuum sector on top, at the unit, is the map. -/
theorem IsSlice.apply_firstUnit {T : K.space →L[ℂ] Z.space} {W : V.space →L[ℂ] Z.space}
    (h : IsSlice c u T W) (hu : IsBimoduleUnitary S.toBimodule Z.toBimodule u)
    {Υ : K.space ≃ₗᵢ[ℂ] V.space}
    (hΥ : IsFirstUnit (X := Z.toBimodule) (Y := K.toBimodule) u c.product c.iso Υ) (η : K.space) :
    W (Υ η) = T η :=
  (congrArg W (hΥ.apply hu.2 η)).trans ((h _ η).trans (u.apply_symm_apply _))

/-- **A fusion with a vacuum sector on top has slices that split**, when the units split. -/
theorem slicesSplit_of_firstUnit (hu₁ : IsBimoduleUnitary S₁.toBimodule Z₁.toBimodule u₁)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule Z₂.toBimodule u₂)
    (hu : IsBimoduleUnitary S.toBimodule Z.toBimodule u) {Υ₁ : K₁.space ≃ₗᵢ[ℂ] V₁.space}
    (h₁ : IsFirstUnit (X := Z₁.toBimodule) (Y := K₁.toBimodule) u₁ c₁.product c₁.iso Υ₁)
    {Υ₂ : K₂.space ≃ₗᵢ[ℂ] V₂.space}
    (h₂ : IsFirstUnit (X := Z₂.toBimodule) (Y := K₂.toBimodule) u₂ c₂.product c₂.iso Υ₂)
    {Υ : K.space ≃ₗᵢ[ℂ] V.space}
    (h : IsFirstUnit (X := Z.toBimodule) (Y := K.toBimodule) u c.product c.iso Υ)
    (hV : ∀ η, eV (Υ η) = map (Υ₁ : K₁.space →L[ℂ] V₁.space) (Υ₂ : K₂.space →L[ℂ] V₂.space)
      (eK η)) : SlicesSplit c₁ c₂ c u₁ u₂ u eZ eK eV eZ := by
  intro T₁ T₂ T W₁ W₂ W s₁ s₂ s hT v
  obtain ⟨η, rfl⟩ := Υ.surjective v
  refine ((congrArg eZ (s.apply_firstUnit hu h η)).trans (hT η)).trans
    (Eq.trans ?_ (congrArg (map W₁ W₂) (hV η)).symm)
  refine Eq.trans ?_ (DFunLike.congr_fun (HilbertTensor.map_comp W₁ (Υ₁ : K₁.space →L[ℂ] V₁.space)
    W₂ (Υ₂ : K₂.space →L[ℂ] V₂.space)) (eK η))
  exact congrArg (fun R : HilbertTensor K₁.space K₂.space →L[ℂ] _ => R (eK η))
    (congrArg₂ map (ContinuousLinearMap.ext (s₁.apply_firstUnit hu₁ h₁)).symm
      (ContinuousLinearMap.ext (s₂.apply_firstUnit hu₂ h₂)).symm)

end FirstUnit

section Interchanges

variable {M₁ M₂ M M' N₁ N₂ N N' P₁ P₂ P P' : VonNeumannAlgCat.{0}} {S₁ : StandardForm N₁.alg}
  {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg} {S' : StandardForm N'.alg}
  {X₁ : Bimodule M₁.alg N₁.alg} {X₂ : Bimodule M₂.alg N₂.alg} {X : Bimodule M.alg N.alg}
  {X' : Bimodule M'.alg N'.alg} {Y₁ : Bimodule N₁.alg P₁.alg} {Y₂ : Bimodule N₂.alg P₂.alg}
  {Y : Bimodule N.alg P.alg} {Y' : Bimodule N'.alg P'.alg} {L₁ L₂ L L' L'' : Type}
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [NormedAddCommGroup L₂]
  [InnerProductSpace ℂ L₂] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [NormedAddCommGroup L'']
  [InnerProductSpace ℂ L''] {R₁ : RelativeTensorProduct S₁ X₁ Y₁}
  {R₂ : RelativeTensorProduct S₂ X₂ Y₂} {R : RelativeTensorProduct S X Y}
  {R' : RelativeTensorProduct S' X' Y'}
  {i₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] L₁} {i₂ : R₂.toBimodule.space ≃ₗᵢ[ℂ] L₂}
  {i : R.toBimodule.space ≃ₗᵢ[ℂ] L} {i' : R'.toBimodule.space ≃ₗᵢ[ℂ] L''}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {U : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {V : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}

/-- A fusion with a standard space below is split through its units. -/
theorem interchange_of_secondUnit {u₁ : S₁.space ≃ₗᵢ[ℂ] Y₁.space}
    {u₂ : S₂.space ≃ₗᵢ[ℂ] Y₂.space} {u : S.space ≃ₗᵢ[ℂ] Y.space}
    (hu : ∀ v, V (u v) = map (u₁ : S₁.space →L[ℂ] Y₁.space) (u₂ : S₂.space →L[ℂ] Y₂.space) (w v))
    {Υ₁ : X₁.space ≃ₗᵢ[ℂ] L₁} (h₁ : IsSecondUnit u₁ R₁ i₁ Υ₁) {Υ₂ : X₂.space ≃ₗᵢ[ℂ] L₂}
    (h₂ : IsSecondUnit u₂ R₂ i₂ Υ₂) {Υ : X.space ≃ₗᵢ[ℂ] L} (h : IsSecondUnit u R i Υ)
    {W : L ≃ₗᵢ[ℂ] HilbertTensor L₁ L₂}
    (hW : ∀ x, W (Υ x) = map (Υ₁.toContinuousLinearEquiv : X₁.space →L[ℂ] L₁)
      (Υ₂.toContinuousLinearEquiv : X₂.space →L[ℂ] L₂) (U x))
    (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S.boundedVectors X)
    (η₁ : Y₁.space) (η₂ : Y₂.space) (hξ : ∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) :
    W (i (R.tmul ξ (V.symm (tensorVector η₁ η₂)))) =
      tensorVector (i₁ (R₁.tmul ξ₁ η₁)) (i₂ (R₂.tmul ξ₂ η₂)) := by
  obtain ⟨a, rfl⟩ := u₁.surjective η₁
  obtain ⟨b, rfl⟩ := u₂.surjective η₂
  have hη : V.symm (tensorVector (u₁ a) (u₂ b)) = u (w.symm (tensorVector a b)) :=
    (apply_symm_tensorVector (f := (u : S.space →L[ℂ] Y.space))
      (f₁ := (u₁ : S₁.space →L[ℂ] Y₁.space)) (f₂ := (u₂ : S₂.space →L[ℂ] Y₂.space)) hu a b).symm
  refine ((congrArg (fun z => W (i (R.tmul ξ z))) hη).trans
    (congrArg W (h ξ (w.symm (tensorVector a b))).symm)).trans ((hW _).trans ?_)
  refine ((congrArg _ ((hξ _).trans ((congrArg (map ξ₁.1 ξ₂.1) (w.apply_symm_apply _)).trans
    (map_tensorVector _ _ _ _)))).trans (map_tensorVector _ _ _ _)).trans ?_
  exact congrArg₂ tensorVector (h₁ ξ₁ a) (h₂ ξ₂ b)

variable {W₀ : S.space ≃ₗᵢ[ℂ] S'.space} {W : L' ≃ₗᵢ[ℂ] HilbertTensor L₁ L₂} {Θ : L'' →L[ℂ] L'}
  {w' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {U' : X'.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {V' : Y'.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}

/-- **A fusion that a fused operator carries to a split one is split**, by the identifications
that the operators carry to those of the split one. -/
theorem interchange_comp_fused
    (hΘ : ∀ (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S'.boundedVectors X')
      η₁ η₂, (∀ v, U' (ξ.1 v) = map ξ₁.1 ξ₂.1 (w' v)) →
        W (Θ (i' (R'.tmul ξ (V'.symm (tensorVector η₁ η₂))))) =
          tensorVector (i₁ (R₁.tmul ξ₁ η₁)) (i₂ (R₂.tmul ξ₂ η₂)))
    {σ : NormalStarAlgHom N.alg N'.alg} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    {F : L →L[ℂ] L''} (hF : IsFusedOperator σ R R' W₀ f g
      ((i'.symm.toContinuousLinearEquiv : L'' →L[ℂ] R'.toBimodule.space) ∘L
        F ∘L (i.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)))
    (hw : ∀ v, w' (W₀ v) = w v) (hU : ∀ x, U' (f x) = U x) (hV : ∀ y, V' (g y) = V y)
    (ξ₁ : S₁.boundedVectors X₁) (ξ₂ : S₂.boundedVectors X₂) (ξ : S.boundedVectors X)
    (η₁ : Y₁.space) (η₂ : Y₂.space) (hξ : ∀ v, U (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) :
    W (Θ (F (i (R.tmul ξ (V.symm (tensorVector η₁ η₂)))))) =
      tensorVector (i₁ (R₁.tmul ξ₁ η₁)) (i₂ (R₂.tmul ξ₂ η₂)) := by
  obtain ⟨ξ', hξξ'⟩ := hF.exists_boundedVector ξ
  have hη : g (V.symm (tensorVector η₁ η₂)) = V'.symm (tensorVector η₁ η₂) :=
    V'.injective ((hV _).trans ((V.apply_symm_apply _).trans (V'.apply_symm_apply _).symm))
  have hx := i'.symm_apply_eq.1 (hF.map_tmul ξ ξ' (V.symm (tensorVector η₁ η₂)) hξξ')
  rw [hη] at hx
  refine (congrArg (fun z => W (Θ z)) hx).trans (hΘ ξ₁ ξ₂ ξ' η₁ η₂ fun v => ?_)
  obtain ⟨v, rfl⟩ := W₀.surjective v
  exact ((congrArg U' (hξξ' v)).trans (hU _)).trans
    ((hξ v).trans (congrArg (map ξ₁.1 ξ₂.1) (hw v).symm))

end Interchanges

end FieldTheoryResults.ConformalNets

end
