/-
Constraints applied to tensor products of operators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors.Cells

/-!
# Constraints applied to tensor products of operators

An operator between spaces identified with tensor products that is a tensor product of two
operators, carried along maps that exchange the factors, move brackets or remove a line, is the
tensor product with the factors exchanged or the brackets moved, or a multiple of the first
operator. This is how the constraints act on tensor products of bounded vectors.

## Main results

* `FieldTheoryResults.ConformalNets.map_exchanged`, `FieldTheoryResults.ConformalNets.map_reassociated`,
  `FieldTheoryResults.ConformalNets.map_removed`: the three cases.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace FieldTheoryResults.ConformalNets

section Pairs

variable {P P' Q Q' H₁ H₂ K₁ K₂ : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup P'] [InnerProductSpace ℂ P'] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q'] [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂]
  [InnerProductSpace ℂ K₂] {w : P ≃ₗᵢ[ℂ] HilbertTensor H₁ H₂}
  {U : Q ≃ₗᵢ[ℂ] HilbertTensor K₁ K₂} {f : P →L[ℂ] Q} {f₁ : H₁ →L[ℂ] K₁} {f₂ : H₂ →L[ℂ] K₂}

/-- A tensor product of operators on a product of vectors, through identifications. -/
theorem apply_symm_tensorVector (h : ∀ v, U (f v) = map f₁ f₂ (w v)) (a : H₁) (b : H₂) :
    f (w.symm (tensorVector a b)) = U.symm (tensorVector (f₁ a) (f₂ b)) :=
  U.injective <| (h _).trans <| (congrArg (map f₁ f₂) (w.apply_symm_apply _)).trans <|
    (map_tensorVector _ _ _ _).trans (U.apply_symm_apply _).symm

/-- Carried along exchanges, a tensor product of operators is that with the factors exchanged. -/
theorem map_exchanged {w' : P' ≃ₗᵢ[ℂ] HilbertTensor H₂ H₁}
    {U' : Q' ≃ₗᵢ[ℂ] HilbertTensor K₂ K₁} {W : P ≃ₗᵢ[ℂ] P'} {R : Q →L[ℂ] Q'}
    (hW : ∀ a b, W (w.symm (tensorVector a b)) = w'.symm (tensorVector b a))
    (hR : ∀ x y, R (U.symm (tensorVector x y)) = U'.symm (tensorVector y x))
    (h : ∀ v, U (f v) = map f₁ f₂ (w v)) {f' : P' →L[ℂ] Q'} (h' : ∀ v, f' (W v) = R (f v))
    (v : P') : U' (f' v) = map f₂ f₁ (w' v) :=
  DFunLike.congr_fun (SectorObj.operator_ext w'
    (S := U'.toLinearIsometry.toContinuousLinearMap ∘L f')
    (T := map f₂ f₁ ∘L w'.toLinearIsometry.toContinuousLinearMap) fun b a => by
      refine (congrArg (fun v => U' (f' v)) (hW a b)).symm.trans ?_
      exact ((congrArg U' ((h' _).trans ((congrArg R (apply_symm_tensorVector h a b)).trans
        (hR _ _)))).trans (U'.apply_symm_apply _)).trans ((map_tensorVector _ _ _ _).symm.trans
          (congrArg (map f₂ f₁) (w'.apply_symm_apply _).symm))) v

/-- Carried along removals of a line, a tensor product of operators is a multiple of the first. -/
theorem map_removed {W : P ≃ₗᵢ[ℂ] H₁} {R : Q →L[ℂ] K₁} {o : H₂} {φ : K₂ → ℂ}
    (hW : ∀ a, W (w.symm (tensorVector a o)) = a)
    (hR : ∀ x y, R (U.symm (tensorVector x y)) = φ y • x)
    (h : ∀ v, U (f v) = map f₁ f₂ (w v)) {f' : H₁ →L[ℂ] K₁} (h' : ∀ v, f' (W v) = R (f v)) :
    f' = φ (f₂ o) • f₁ :=
  ContinuousLinearMap.ext fun a => (congrArg f' (hW a)).symm.trans <| (h' _).trans <|
    (congrArg R (apply_symm_tensorVector h a o)).trans (hR _ _)

end Pairs

section Triples

variable {P P₁₂ P₂₃ P' Q Q₁₂ Q₂₃ Q' H₁ H₂ H₃ K₁ K₂ K₃ : Type}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup P₁₂] [InnerProductSpace ℂ P₁₂]
  [NormedAddCommGroup P₂₃] [InnerProductSpace ℂ P₂₃]
  [NormedAddCommGroup P'] [InnerProductSpace ℂ P']
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup Q₁₂] [InnerProductSpace ℂ Q₁₂]
  [NormedAddCommGroup Q₂₃] [InnerProductSpace ℂ Q₂₃]
  [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]

/-- Carried along reassociations, a threefold tensor product of operators is that with the brackets
moved. -/
theorem map_reassociated {w₁₂ : P₁₂ ≃ₗᵢ[ℂ] HilbertTensor H₁ H₂}
    {w : P ≃ₗᵢ[ℂ] HilbertTensor P₁₂ H₃} {w₂₃ : P₂₃ ≃ₗᵢ[ℂ] HilbertTensor H₂ H₃}
    {w' : P' ≃ₗᵢ[ℂ] HilbertTensor H₁ P₂₃} {U₁₂ : Q₁₂ ≃ₗᵢ[ℂ] HilbertTensor K₁ K₂}
    {U : Q ≃ₗᵢ[ℂ] HilbertTensor Q₁₂ K₃} {U₂₃ : Q₂₃ ≃ₗᵢ[ℂ] HilbertTensor K₂ K₃}
    {U' : Q' ≃ₗᵢ[ℂ] HilbertTensor K₁ Q₂₃} {W : P ≃ₗᵢ[ℂ] P'} {R : Q →L[ℂ] Q'}
    (hW : ∀ a b d, W (w.symm (tensorVector (w₁₂.symm (tensorVector a b)) d)) =
      w'.symm (tensorVector a (w₂₃.symm (tensorVector b d))))
    (hR : ∀ x y z, R (U.symm (tensorVector (U₁₂.symm (tensorVector x y)) z)) =
      U'.symm (tensorVector x (U₂₃.symm (tensorVector y z))))
    {f₁ : H₁ →L[ℂ] K₁} {f₂ : H₂ →L[ℂ] K₂} {f₃ : H₃ →L[ℂ] K₃} {f₁₂ : P₁₂ →L[ℂ] Q₁₂}
    {f₂₃ : P₂₃ →L[ℂ] Q₂₃} {f : P →L[ℂ] Q} {f' : P' →L[ℂ] Q'}
    (h₁₂ : ∀ v, U₁₂ (f₁₂ v) = map f₁ f₂ (w₁₂ v)) (h₂₃ : ∀ v, U₂₃ (f₂₃ v) = map f₂ f₃ (w₂₃ v))
    (h : ∀ v, U (f v) = map f₁₂ f₃ (w v)) (h' : ∀ v, f' (W v) = R (f v)) (v : P') :
    U' (f' v) = map f₁ f₂₃ (w' v) := by
  obtain ⟨u, rfl⟩ := W.surjective v
  refine DFunLike.congr_fun (ext_threefold (u := w₁₂) (v := w)
    (S := U'.toLinearIsometry.toContinuousLinearMap ∘L f' ∘L
      W.toLinearIsometry.toContinuousLinearMap)
    (S' := map f₁ f₂₃ ∘L w'.toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) fun a b d => ?_) u
  refine (congrArg U' ((h' _).trans ((congrArg R ((apply_symm_tensorVector h _ d).trans
    (congrArg (fun t => U.symm (tensorVector t (f₃ d))) (apply_symm_tensorVector h₁₂ a b)))).trans
      (hR _ _ _)))).trans ((U'.apply_symm_apply _).trans (Eq.symm ?_))
  exact (congrArg (fun v => map f₁ f₂₃ (w' v)) (hW a b d)).trans
    ((congrArg (map f₁ f₂₃) (w'.apply_symm_apply _)).trans ((map_tensorVector _ _ _ _).trans
      (congrArg (tensorVector (f₁ a)) (apply_symm_tensorVector h₂₃ b d))))

end Triples

end FieldTheoryResults.ConformalNets
