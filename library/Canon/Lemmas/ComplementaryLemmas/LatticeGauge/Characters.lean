/-
Families of characters of a quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hopf.LatticeAlgebra.CharData
import Mathlib.Algebra.Group.AddChar

/-!
# Families of characters of a quasitriangular Hopf algebra

Let `A` be a Hopf algebra over `ℂ` with a universal R-matrix `R` and `χ I`, for `I` in a commutative
group, characters with `χ (I + J) = χ I · χ J`.

## Main results

* `ComplementaryLemmas.LatticeGauge.char_zero`, `ComplementaryLemmas.LatticeGauge.char_neg`: `χ 0` is the counit
  and `χ (-I)` is `χ I ∘ S`.
* `ComplementaryLemmas.LatticeGauge.charForm`: the values `(χ I ⊗ χ J)(R)` are a bicharacter.
* `ComplementaryLemmas.LatticeGauge.charTwist_add`: the twists by the characters compose as the labels add.
-/

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {A ι : Type*} [Ring A] [HopfAlgebra ℂ A]

section Convolution

theorem charMul_toLinearMap (ψ ψ' : A →ₐ[ℂ] ℂ) :
    WithConv.toConv (charMul ψ ψ').toLinearMap =
      WithConv.toConv ψ.toLinearMap * WithConv.toConv ψ'.toLinearMap := by
  rw [LinearMap.convMul_def]
  refine congrArg WithConv.toConv (LinearMap.ext fun a => ?_)
  change charPair ψ ψ' (comul a) = LinearMap.mul' ℂ ℂ (TensorProduct.map _ _ (comul a))
  generalize comul (R := ℂ) a = u
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y => rw [charPair_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]; rfl

theorem char_comp_one (ψ : A →ₐ[ℂ] ℂ) :
    ψ.toLinearMap ∘ₗ (1 : WithConv (A →ₗ[ℂ] A)).ofConv = (1 : WithConv (A →ₗ[ℂ] ℂ)).ofConv :=
  LinearMap.ext fun a => ψ.commutes (counit a)

theorem antipode_mul_char (ψ : A →ₐ[ℂ] ℂ) :
    WithConv.toConv (ψ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) * WithConv.toConv ψ.toLinearMap =
      1 := by
  have h := LinearMap.algHom_comp_convMul_distrib ψ
    (WithConv.toConv (HopfAlgebra.antipode ℂ (A := A))) (WithConv.toConv LinearMap.id)
  rw [LinearMap.antipode_mul_id, char_comp_one] at h
  exact (WithConv.ofConv_injective h).symm

theorem char_mul_antipode (ψ : A →ₐ[ℂ] ℂ) :
    WithConv.toConv ψ.toLinearMap * WithConv.toConv (ψ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) =
      1 := by
  have h := LinearMap.algHom_comp_convMul_distrib ψ (WithConv.toConv LinearMap.id)
    (WithConv.toConv (HopfAlgebra.antipode ℂ (A := A)))
  rw [LinearMap.id_mul_antipode, char_comp_one] at h
  exact (WithConv.ofConv_injective h).symm

end Convolution

/-! ### A family of characters that is additive in the label -/

variable [AddCommGroup ι] {χ : ι → A →ₐ[ℂ] ℂ} (hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J))

include hχ in
/-- The label `0` gives the counit. -/
theorem char_zero : χ 0 = Bialgebra.counitAlgHom ℂ A := by
  have h := charMul_toLinearMap (χ 0) (χ 0)
  rw [← hχ, add_zero] at h
  have h' := congrArg
    (WithConv.toConv ((χ 0).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) * ·) h
  simp only [← mul_assoc, antipode_mul_char, one_mul] at h'
  exact AlgHom.toLinearMap_injective (WithConv.toConv_injective h'.symm)

include hχ in
/-- The label `-I` gives `χ I ∘ S`. -/
theorem char_neg (I : ι) :
    (χ (-I)).toLinearMap = (χ I).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ := by
  have h := charMul_toLinearMap (χ (-I)) (χ I)
  have h1 : WithConv.toConv (Bialgebra.counitAlgHom ℂ A).toLinearMap =
      (1 : WithConv (A →ₗ[ℂ] ℂ)) := rfl
  rw [← hχ, neg_add_cancel, char_zero hχ, h1] at h
  exact WithConv.toConv_injective (left_inv_eq_right_inv h.symm (char_mul_antipode (χ I)))

/-- The twist by the counit is the identity. -/
theorem charTwist_counit : charTwist (Bialgebra.counitAlgHom ℂ A) = AlgHom.id ℂ A := by
  ext a
  change TensorProduct.lid ℂ A ((counit (R := ℂ)).rTensor A (comul a)) = a
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- Two twists compose to the twist by the product of the characters. -/
theorem charTwist_comp (ψ ψ' : A →ₐ[ℂ] ℂ) :
    (charTwist ψ).comp (charTwist ψ') = charTwist (charMul ψ' ψ) := by
  let F : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A :=
    (TensorProduct.lid ℂ A).toLinearMap ∘ₗ TensorProduct.map (charPair ψ' ψ).toLinearMap .id
  have h₁ : ∀ t : A ⊗[ℂ] A, charTwist ψ (TensorProduct.lid ℂ A (TensorProduct.map ψ'.toLinearMap
      .id t)) = F ((TensorProduct.assoc ℂ A A A).symm ((comul (R := ℂ)).lTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      have h₂ : ∀ u : A ⊗[ℂ] A, ψ' x • TensorProduct.lid ℂ A (TensorProduct.map ψ.toLinearMap .id
          u) = F ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ u)) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero, tmul_zero]
        | add x y hx hy => simp only [map_add, smul_add, tmul_add, hx, hy]
        | tmul y z =>
          change ψ' x • ψ y • z = charPair ψ' ψ (x ⊗ₜ y) • z
          rw [charPair_tmul, mul_smul]
      rw [LinearMap.lTensor_tmul, ← h₂, TensorProduct.map_tmul, TensorProduct.lid_tmul]
      exact map_smul (charTwist ψ) (ψ' x) y
  have h₃ : ∀ t : A ⊗[ℂ] A, TensorProduct.lid ℂ A (TensorProduct.map (charMul ψ' ψ).toLinearMap
      .id t) = F ((comul (R := ℂ)).rTensor A t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  ext a
  exact (h₁ (comul a)).trans (.trans (by rw [Coalgebra.coassoc_symm_apply]) (h₃ (comul a)).symm)

include hχ in
/-- The twists by the characters compose as the labels add. -/
theorem charTwist_add (I J : ι) :
    charTwist (χ (I + J)) = (charTwist (χ I)).comp (charTwist (χ J)) := by
  rw [charTwist_comp, ← hχ, add_comm]

section RMatrix

variable {R : A ⊗[ℂ] A} (hR : IsUniversalRMatrix ℂ R)

include hR hχ in
/-- The value on the R-matrix is multiplicative in the first label. -/
theorem charPair_add_left (I I' J : ι) :
    charPair (χ (I + I')) (χ J) R = charPair (χ I) (χ J) R * charPair (χ I') (χ J) R := by
  let F : (A ⊗[ℂ] A) ⊗[ℂ] A →ₐ[ℂ] ℂ :=
    (Algebra.TensorProduct.lmul' ℂ).comp
      (Algebra.TensorProduct.map (charPair (χ I) (χ I')) (χ J))
  have h := congrArg F hR.comul_fst
  rw [map_mul] at h
  have h₁ : ∀ t : A ⊗[ℂ] A, F ((comul (R := ℂ)).rTensor A t) = charPair (χ (I + I')) (χ J) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [charPair_tmul, hχ]
      rfl
  have h₂ : F.comp (leg13 ℂ) = charPair (χ I) (χ J) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    change charPair (χ I) (χ I') (x ⊗ₜ 1) * χ J y = _
    rw [charPair_tmul, charPair_tmul, map_one, mul_one]
  have h₃ : F.comp (leg23 ℂ) = charPair (χ I') (χ J) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    change charPair (χ I) (χ I') (1 ⊗ₜ x) * χ J y = _
    rw [charPair_tmul, charPair_tmul, map_one, one_mul]
  rw [h₁] at h
  rw [h, ← h₂, ← h₃]
  rfl

include hR hχ in
/-- The value on the R-matrix is multiplicative in the second label. -/
theorem charPair_add_right (I J J' : ι) :
    charPair (χ I) (χ (J + J')) R = charPair (χ I) (χ J) R * charPair (χ I) (χ J') R := by
  let F : (A ⊗[ℂ] A) ⊗[ℂ] A →ₐ[ℂ] ℂ :=
    (Algebra.TensorProduct.lmul' ℂ).comp
      (Algebra.TensorProduct.map (charPair (χ I) (χ J')) (χ J))
  have h := congrArg F hR.comul_snd
  rw [map_mul] at h
  have h₁ : ∀ t : A ⊗[ℂ] A, F ((TensorProduct.assoc ℂ A A A).symm ((comul (R := ℂ)).lTensor A t)) =
      charPair (χ I) (χ (J + J')) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [charPair_tmul, add_comm J, hχ, LinearMap.lTensor_tmul]
      change _ = χ I x * charPair (χ J') (χ J) (comul y)
      generalize comul (R := ℂ) y = u
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, tmul_zero]
      | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
      | tmul y z =>
        change charPair (χ I) (χ J') (x ⊗ₜ y) * χ J z = _
        rw [charPair_tmul, charPair_tmul, mul_assoc]
  have h₂ : F.comp (leg13 ℂ) = charPair (χ I) (χ J) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    change charPair (χ I) (χ J') (x ⊗ₜ 1) * χ J y = _
    rw [charPair_tmul, charPair_tmul, map_one, mul_one]
  have h₃ : F.comp (leg12 ℂ) = charPair (χ I) (χ J') := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    change charPair (χ I) (χ J') (x ⊗ₜ y) * χ J 1 = _
    rw [map_one, mul_one]
  rw [h₁] at h
  rw [h, ← h₂, ← h₃]
  rfl

/-- The values `(χ I ⊗ χ J)(R)` of absolute value one as a bicharacter of the labels. -/
def charForm (h1 : ∀ I J, ‖charPair (χ I) (χ J) R‖ = 1) : ι →+ ι →+ Additive Circle :=
  AddMonoidHom.mk' (fun I => AddMonoidHom.mk'
    (fun J => .ofMul ⟨charPair (χ I) (χ J) R, mem_sphere_zero_iff_norm.2 (h1 I J)⟩)
    fun J J' => congrArg Additive.ofMul (Circle.ext (charPair_add_right hχ hR I J J')))
    fun I I' => AddMonoidHom.ext fun J =>
      congrArg Additive.ofMul (Circle.ext (charPair_add_left hχ hR I I' J))

/-- The inclusion of the circle as a character with values in `ℂ`. -/
def circleChar : AddChar (Additive Circle) ℂ where
  toFun p := (p.toMul : Circle)
  map_zero_eq_one' := rfl
  map_add_eq_mul' _ _ := rfl

theorem circleChar_charForm (h1 : ∀ I J, ‖charPair (χ I) (χ J) R‖ = 1) (I J : ι) :
    circleChar (charForm hχ hR h1 I J) = charPair (χ I) (χ J) R :=
  rfl

end RMatrix

end ComplementaryLemmas.LatticeGauge
