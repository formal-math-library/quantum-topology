/-
The projections of a triple product have free functions.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackFree

/-!
# The projections of a triple product have free functions

The functions on `Y × (X × Z)` are free on homogeneous elements over those on `X × Y` and over
those on `Y × Z`, by the projections used in the convolution of kernels.

## Main results

* `GradedRingDiagram.Map.hasFreeFunctions_proj₁₂`, `GradedRingDiagram.Map.hasFreeFunctions_proj₂₃`
-/

open CategoryTheory TensorProduct LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A function of the middle factor times one of the outer factors has the sum of their weights. -/
theorem tmul_tmul_mem_piece (U : {s : Finset ι // s.Nonempty} × P × R) {i j k : ℤ}
    {y : Y.ring U.1} (hy : y ∈ Y.piece U.1 i) {x : X.ring U.2.1} (hx : x ∈ X.piece U.2.1 j)
    {z : Z.ring U.2.2} (hz : z ∈ Z.piece U.2.2 k) :
    (show (Y.prod (X.prod Z)).ring U from y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z)) ∈
      (Y.prod (X.prod Z)).piece U (i + (j + k)) :=
  (mem_piece _).2 (prodCoaction_tmul (X := Y) (Y := X.prod Z) hy
    ((mem_piece _).2 (prodCoaction_tmul hx hz)))

/-- **`Y × (X × Z) ⟶ X × Y` has free functions.** -/
instance hasFreeFunctions_proj₁₂ : (proj₁₂ X Y Z).HasFreeFunctions where
  exists_basis U := by
    classical
    obtain ⟨κ, w, b, hb⟩ := exists_homogeneous_basis Z U.2.2
    let u : κ → (Y.prod (X.prod Z)).ring U := fun i => (1 : Y.ring U.1) ⊗ₜ[ℂ]
      ((1 : X.ring U.2.1) ⊗ₜ[ℂ] b i)
    refine ⟨κ, w, u, fun i => ?_, ?_⟩
    · have h := tmul_tmul_mem_piece X Y Z U (one_mem_piece U.1) (one_mem_piece U.2.1) (hb i)
      rwa [zero_add, zero_add] at h
    · let e : (κ →₀ X.ring U.2.1 ⊗[ℂ] Y.ring U.1) ≃ₗ[ℂ]
          Y.ring U.1 ⊗[ℂ] (X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2) :=
        (TensorProduct.equivFinsuppOfBasisRight b).symm ≪≫ₗ
          TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _) ≪≫ₗ
            TensorProduct.assoc ℂ _ _ _
      have he : (proj₁₂ X Y Z).freeSum u = e.toLinearMap := by
        refine Finsupp.lhom_ext fun i f => ?_
        refine ((proj₁₂ X Y Z).freeSum_single u i f).trans ?_
        suffices key : ∀ t : X.ring U.2.1 ⊗[ℂ] Y.ring U.1,
            (proj₁₂ X Y Z).app U t * u i = e (Finsupp.single i t) from key f
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          exact ((congrArg (· * u i) (map_zero ((proj₁₂ X Y Z).app U))).trans (zero_mul _)).trans
            ((congrArg e (Finsupp.single_zero i)).trans (map_zero e)).symm
        | add f f' hf hf' =>
          refine ((congrArg (· * u i) (map_add ((proj₁₂ X Y Z).app U) f f')).trans
            (add_mul _ _ _)).trans ((congrArg₂ (· + ·) hf hf').trans ?_)
          exact ((congrArg e (Finsupp.single_add i f f')).trans (map_add e _ _)).symm
        | tmul x y =>
          have h1 : e (Finsupp.single i (x ⊗ₜ[ℂ] y)) = y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] b i) := by
            simp only [e, LinearEquiv.trans_apply, equivFinsuppOfBasisRight_symm_apply]
            rw [Finsupp.sum_single_index (by simp)]
            rfl
          refine Eq.trans ?_ h1.symm
          show (proj₁₂ X Y Z).app U (x ⊗ₜ[ℂ] y) * u i = _
          refine (congrArg (· * u i) (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) x y)).trans ?_
          show ((1 : Y.ring U.1) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] (1 : Z.ring U.2.2))) *
            (y ⊗ₜ[ℂ] (1 : X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2)) * _ = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
          rw [mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [he]
      exact e.bijective

/-- **`Y × (X × Z) ⟶ Y × Z` has free functions.** -/
instance hasFreeFunctions_proj₂₃ : (proj₂₃ X Y Z).HasFreeFunctions where
  exists_basis U := by
    classical
    obtain ⟨κ, w, b, hb⟩ := exists_homogeneous_basis X U.2.1
    let u : κ → (Y.prod (X.prod Z)).ring U := fun i => (1 : Y.ring U.1) ⊗ₜ[ℂ]
      (b i ⊗ₜ[ℂ] (1 : Z.ring U.2.2))
    refine ⟨κ, w, u, fun i => ?_, ?_⟩
    · have h := tmul_tmul_mem_piece X Y Z U (one_mem_piece U.1) (hb i) (one_mem_piece U.2.2)
      rwa [zero_add, add_zero] at h
    · let e : (κ →₀ Y.ring U.1 ⊗[ℂ] Z.ring U.2.2) ≃ₗ[ℂ]
          Y.ring U.1 ⊗[ℂ] (X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2) :=
        (TensorProduct.equivFinsuppOfBasisRight b).symm ≪≫ₗ TensorProduct.assoc ℂ _ _ _ ≪≫ₗ
          TensorProduct.congr (LinearEquiv.refl ℂ _) (TensorProduct.comm ℂ _ _)
      have he : (proj₂₃ X Y Z).freeSum u = e.toLinearMap := by
        refine Finsupp.lhom_ext fun i f => ?_
        refine ((proj₂₃ X Y Z).freeSum_single u i f).trans ?_
        suffices key : ∀ t : Y.ring U.1 ⊗[ℂ] Z.ring U.2.2,
            (proj₂₃ X Y Z).app U t * u i = e (Finsupp.single i t) from key f
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          exact ((congrArg (· * u i) (map_zero ((proj₂₃ X Y Z).app U))).trans (zero_mul _)).trans
            ((congrArg e (Finsupp.single_zero i)).trans (map_zero e)).symm
        | add f f' hf hf' =>
          refine ((congrArg (· * u i) (map_add ((proj₂₃ X Y Z).app U) f f')).trans
            (add_mul _ _ _)).trans ((congrArg₂ (· + ·) hf hf').trans ?_)
          exact ((congrArg e (Finsupp.single_add i f f')).trans (map_add e _ _)).symm
        | tmul y z =>
          have h1 : e (Finsupp.single i (y ⊗ₜ[ℂ] z)) = y ⊗ₜ[ℂ] (b i ⊗ₜ[ℂ] z) := by
            simp only [e, LinearEquiv.trans_apply, equivFinsuppOfBasisRight_symm_apply]
            rw [Finsupp.sum_single_index (by simp)]
            rfl
          refine Eq.trans ?_ h1.symm
          show (proj₂₃ X Y Z).app U (y ⊗ₜ[ℂ] z) * u i = _
          refine (congrArg (· * u i) (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) y z)).trans ?_
          show (y ⊗ₜ[ℂ] (1 : X.ring U.2.1 ⊗[ℂ] Z.ring U.2.2)) *
            ((1 : Y.ring U.1) ⊗ₜ[ℂ] ((1 : X.ring U.2.1) ⊗ₜ[ℂ] z)) * _ = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
          rw [mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [he]
      exact e.bijective

end AlgebraicGeometry.GradedRingDiagram.Map

end
