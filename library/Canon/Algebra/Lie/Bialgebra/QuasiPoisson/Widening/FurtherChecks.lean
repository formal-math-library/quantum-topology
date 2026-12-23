import Canon.Algebra.Lie.Bialgebra.QuasiPoisson.Sanity
import Canon.Models.QuantumSl2.DrinfeldCalculus


noncomputable section

universe u w

open TensorProduct

namespace HopfAlgebra.QuasiPoissonFurtherChecks

variable {R : Type u} [CommRing R]

theorem antipode_antipode_of_comm {H : Type*} [CommRing H] [HopfAlgebra R H] (a : H) :
    antipode R (antipode R a) = a := by
  have key : ∀ x : H ⊗[R] H,
      LinearMap.mul' R H (TensorProduct.map (antipode R) (antipode R ∘ₗ antipode R) x) =
        antipode R (LinearMap.mul' R H ((antipode R).lTensor H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        LinearMap.lTensor_tmul, antipode_mul_distrib]
  have h1 : WithConv.toConv (antipode R (A := H)) *
      WithConv.toConv (antipode R ∘ₗ antipode R (A := H)) = 1 := by
    ext b
    rw [LinearMap.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, key,
      mul_antipode_lTensor_comul_apply, LinearMap.convOne_def]
    simp [Algebra.algebraMap_eq_smul_one, antipode_one]
  have h2 := left_inv_eq_right_inv (LinearMap.id_mul_antipode (R := R) (C := H)) h1
  have h3 := LinearMap.congr_fun (WithConv.toConv_injective h2) a
  simpa using h3.symm

variable (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

theorem rightInvariantField_antipode (X : TangentLieAlgebra R G) (h : FunctionAlgebra R G) :
    rightInvariantField G X (antipode R h) = -antipode R (leftInvariantField G X h) := by
  have hS := counitDeriv_antipode (TangentLieAlgebra.toDual R G X) X.2
  have hc := LinearMap.congr_fun
    (DrinfeldCalculus.comul_comp_antipode (k := R) (H := FunctionAlgebra R G)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
  simp only [rightInvariantField, leftInvariantField, coactionField, LinearMap.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  rw [hc]
  clear hc
  induction (Coalgebra.comul (R := R) h) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, neg_add, hx, hy]
  | tmul p q => simp [hS]

theorem leftInvariantField_antipode (X : TangentLieAlgebra R G) (h : FunctionAlgebra R G) :
    leftInvariantField G X (antipode R h) = -antipode R (rightInvariantField G X h) := by
  have hS := counitDeriv_antipode (TangentLieAlgebra.toDual R G X) X.2
  have hc := LinearMap.congr_fun
    (DrinfeldCalculus.comul_comp_antipode (k := R) (H := FunctionAlgebra R G)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
  simp only [rightInvariantField, leftInvariantField, coactionField, LinearMap.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  rw [hc]
  clear hc
  induction (Coalgebra.comul (R := R) h) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, neg_add, hx, hy]
  | tmul p q => simp [hS]

variable {G} {A : Type w} [CommRing A] [Algebra R A]

theorem momentLaw_iff_antipode_law (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (br : A →ₗ[R] A →ₗ[R] A) (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (μ : FunctionAlgebra R G →ₐ[R] A) :
    (∀ h f, br (μ h) f = TensorProduct.lift
      ((LinearMap.mul R A).compl₁₂
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          (μ.toLinearMap ∘ₗ (rightInvariantField G).flip h) +
        (LinearMap.mul R A).compl₁₂ (μ.toLinearMap ∘ₗ (leftInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) r) ↔
    (∀ h f, br ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))) h) f = -TensorProduct.lift
      ((LinearMap.mul R A).compl₁₂
          ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
            (rightInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f) +
        (LinearMap.mul R A).compl₁₂
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
            (leftInvariantField G).flip h)) r) := by
  have key : ∀ (k : FunctionAlgebra R G) (f : A),
      TensorProduct.lift
        ((LinearMap.mul R A).compl₁₂
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
            (μ.toLinearMap ∘ₗ (rightInvariantField G).flip (antipode R k)) +
          (LinearMap.mul R A).compl₁₂
            (μ.toLinearMap ∘ₗ (leftInvariantField G).flip (antipode R k))
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) r =
      -TensorProduct.lift
        ((LinearMap.mul R A).compl₁₂
            ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
              (rightInvariantField G).flip k)
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f) +
          (LinearMap.mul R A).compl₁₂
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
            ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
              (leftInvariantField G).flip k)) r := by
    intro k f
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
    | tmul x y =>
      simp only [TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mul_apply',
        rightInvariantField_antipode, leftInvariantField_antipode, AlgHom.toLinearMap_apply,
        AlgHom.comp_apply, antipodeAlgHom_apply, map_neg, LinearMap.neg_apply]
      ring
  constructor
  · intro hl k f
    rw [AlgHom.comp_apply, antipodeAlgHom_apply, hl, key]
  · intro hr h f
    have := hr (antipode R h) f
    rw [AlgHom.comp_apply, antipodeAlgHom_apply, antipode_antipode_of_comm, ← key,
      antipode_antipode_of_comm] at this
    exact this

theorem isMomentMapOfTensor_iff_antipode_law (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (br : A →ₗ[R] A →ₗ[R] A) (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (μ : FunctionAlgebra R G →ₐ[R] A) :
    IsMomentMapOfTensor ρ br r μ ↔
      (ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
      ∀ h f, br ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))) h) f = -TensorProduct.lift
        ((LinearMap.mul R A).compl₁₂
            ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
              (rightInvariantField G).flip h)
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f) +
          (LinearMap.mul R A).compl₁₂
            ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
            ((μ.comp (antipodeAlgHom R (FunctionAlgebra R G))).toLinearMap ∘ₗ
              (leftInvariantField G).flip h)) r) :=
  and_congr_right fun _ => momentLaw_iff_antipode_law ρ br r μ

theorem antipode_law_eq_sum_dressing {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R (TangentLieAlgebra R G)) (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (ν : FunctionAlgebra R G →ₐ[R] A)
    (h : FunctionAlgebra R G) (f : A) :
    -TensorProduct.lift
      ((LinearMap.mul R A).compl₁₂ (ν.toLinearMap ∘ₗ (rightInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f) +
        (LinearMap.mul R A).compl₁₂
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          (ν.toLinearMap ∘ₗ (leftInvariantField G).flip h)) r =
    ∑ i, ν (rightInvariantField G (TensorProduct.rid R _ ((b.coord i).lTensor _ r)) h +
          leftInvariantField G (TensorProduct.lid R _ ((b.coord i).rTensor _ r)) h) *
        -(coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G (b i)) f) := by
  have hsum : ∀ z : TangentLieAlgebra R G,
      coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G z) f =
        ∑ i, b.repr z i • coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G (b i)) f := by
    intro z
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, neg_add] at hx hy ⊢
    rw [hx, hy]
    abel
  | tmul x y =>
    simp only [TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mul_apply',
      AlgHom.toLinearMap_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.rid_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply]
    rw [hsum x, hsum y, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, LinearMap.smul_apply]
    simp only [Algebra.smul_def]
    ring

theorem isMomentMapOfTensor_id_stsBracket_sub (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)
    (ρ : FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (hρ : ρ.toLinearMap = conjCoaction) (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ht : LieAlgebra.IsClassicalTwist R c t)
    (hAd : IsAdInvariant G c)
    (br : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)
    (hbr : ∀ f g, br f g = stsBracket G c f g -
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
        ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip g)) t) :
    IsMomentMapOfTensor ρ br (t - c) (AlgHom.id R _) := by
  obtain ⟨⟨hcs, hinv, hbij⟩, hts, hcyb⟩ := ht
  have ht' : LieAlgebra.IsClassicalTwist R (-c) t := by
    refine ⟨⟨by rw [map_neg, hcs], fun x => by rw [lie_neg, hinv x, neg_zero], ?_⟩, hts, ?_⟩
    · have hfun : (fun ξ : Module.Dual R (TangentLieAlgebra R G) =>
          TensorProduct.lid R _ (ξ.rTensor _ (-c))) =
          Neg.neg ∘ fun ξ : Module.Dual R (TangentLieAlgebra R G) =>
            TensorProduct.lid R _ (ξ.rTensor _ c) := by
        funext ξ
        simp only [map_neg, Function.comp_apply]
      rw [hfun]
      exact (Function.Involutive.bijective (f := Neg.neg) neg_neg).comp hbij
    · rw [hcyb]
      simp [LieAlgebra.cartanTrivector, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have hAd' : IsAdInvariant G (-c) := fun f h => by rw [map_neg, map_neg, hAd f h]
  have h := isMomentMapOfTensor_id_stsBracket G ρ hρ (-c) t ht' hAd' br (fun f g => by
    rw [hbr, neg_neg])
  rwa [← sub_eq_add_neg] at h

end HopfAlgebra.QuasiPoissonFurtherChecks
