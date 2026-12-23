/-
Tests for the hit actions and for the distinguished group-like elements of integrals.
-/
import Canon.Hopf.Modulus
import Canon.Hopf.DistinguishedGroupLike
import Canon.Hopf.DistinguishedGroupLike.Sanity
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.Taft
import Mathlib

/-!
# Tests for hit actions and distinguished group-like elements

* The hit actions are actions of the convolution algebra, on the left and on the right, commute
  with each other, and the counit acts by the identity. On a group algebra each of them scales
  `g` by the value at `g`.
* Distinguished elements are unique over a field, and that of left integrals is the inverse of
  that of right integrals; a group algebra has `(ε, 1)`, the same pair
  that the Drinfeld double gives; the algebra of an infinite group has no distinguished character.
* The Taft algebra of dimension nine tells all conventions apart: `α g = ζ²`, the element of the
  right integrals is `g²`, that of the left ones is `g`, and Radford's formula holds with them.
-/

namespace Hopf

namespace ModulusSanity

open Coalgebra TensorProduct WithConv

section Action

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

/-- The left hit action in Sweedler notation. -/
theorem hitLeft_eq_sum {ι : Type*} (p : A →ₗ[R] R) {x : A} (s : Finset ι) (l r : ι → A)
    (hx : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) : hitLeft R p x = ∑ i ∈ s, p (r i) • l i := by
  simp [hitLeft, ← hx]

/-- The right hit action in Sweedler notation. -/
theorem hitRight_eq_sum {ι : Type*} (p : A →ₗ[R] R) {x : A} (s : Finset ι) (l r : ι → A)
    (hx : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) : hitRight R p x = ∑ i ∈ s, p (l i) • r i := by
  simp [hitRight, ← hx]

/-- Property. The counit acts by the identity in both hit actions. -/
theorem hit_counit (x : A) :
    hitLeft R (counit (R := R) (A := A)) x = x ∧
      hitRight R (counit (R := R) (A := A)) x = x := by
  constructor
  · rw [hitLeft]
    simp [Coalgebra.lTensor_counit_comul]
  · rw [hitRight]
    simp [Coalgebra.rTensor_counit_comul]

/-- Pairing identity: `q (p ⇀ x) = (q * p) x`, the product being convolution. -/
theorem apply_hitLeft (p q : A →ₗ[R] R) (x : A) :
    q (hitLeft R p x) = (toConv q * toConv p).ofConv x := by
  let 𝓡 := ℛ R x
  rw [hitLeft_eq_sum p 𝓡.index 𝓡.left 𝓡.right 𝓡.eq, map_sum,
    LinearMap.convMul_apply, ← 𝓡.eq]
  simp [mul_comm]

/-- Pairing identity: `q (x ↼ p) = (p * q) x`, the product being convolution. -/
theorem apply_hitRight (p q : A →ₗ[R] R) (x : A) :
    q (hitRight R p x) = (toConv p * toConv q).ofConv x := by
  let 𝓡 := ℛ R x
  rw [hitRight_eq_sum p 𝓡.index 𝓡.left 𝓡.right 𝓡.eq, map_sum,
    LinearMap.convMul_apply, ← 𝓡.eq]
  simp

/-- Property. Over a projective module the two hit actions commute, `p ⇀ ·` is a left action
and `· ↼ p` a right action of the convolution algebra. -/
theorem hit_comp [Module.Projective R A] (p q : A →ₗ[R] R) (x : A) :
    hitLeft R (toConv p * toConv q).ofConv x = hitLeft R p (hitLeft R q x) ∧
      hitRight R (toConv p * toConv q).ofConv x = hitRight R q (hitRight R p x) ∧
      hitRight R p (hitLeft R q x) = hitLeft R q (hitRight R p x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine Module.eval_apply_injective R (LinearMap.ext fun r => ?_) <;>
    simp only [Module.Dual.eval_apply, apply_hitLeft, apply_hitRight, toConv_ofConv, mul_assoc]

end Action

section Group

variable {k G : Type*} [Field k] [Group G]

/-- Value. On a group algebra both hit actions multiply a group element by the value at it. -/
theorem hit_single (p : MonoidAlgebra k G →ₗ[k] k) (x : G) :
    hitLeft k p (MonoidAlgebra.single x 1) =
        p (MonoidAlgebra.single x 1) • MonoidAlgebra.single x 1 ∧
      hitRight k p (MonoidAlgebra.single x 1) =
        p (MonoidAlgebra.single x 1) • MonoidAlgebra.single x 1 := by
  constructor
  · simp [hitLeft]
  · simp [hitRight]

/-- Example. The counit is the distinguished character of a finite group algebra. -/
theorem isDistinguishedCharacter_group [Fintype G] :
    IsDistinguishedCharacter k (Bialgebra.counitAlgHom k (MonoidAlgebra k G)) := by
  refine ⟨groupSum k G, fun h => ?_, isLeftIntegral_groupSum, isRightIntegral_groupSum⟩
  have h1 := groupSum_coeff (R := k) (1 : G)
  simp [h] at h1

/-- Non-example. An infinite group algebra has no distinguished character. -/
theorem not_isDistinguishedCharacter_infinite [Infinite G] (α : MonoidAlgebra k G →ₐ[k] k) :
    ¬ IsDistinguishedCharacter k α := fun h => by
  obtain ⟨Λ, h0, hΛ, -⟩ := h
  exact h0 ((isLeftIntegral_groupAlgebra_iff_of_infinite Λ).1 hΛ)

/-- The left hit action of a form supported at the unit is the multiplication of `1` by it. -/
theorem hit_eq_smul_one (φ : MonoidAlgebra k G →ₗ[k] k)
    (hφ : ∀ g : G, g ≠ 1 → φ (MonoidAlgebra.single g 1) = 0) (x : MonoidAlgebra k G) :
    hitLeft k φ x = φ x • 1 ∧ hitRight k φ x = φ x • 1 :=
  ⟨(isLeftIntegralOn_groupAlgebra_iff φ).2 hφ x, (isRightIntegralOn_groupAlgebra_iff φ).2 hφ x⟩

/-- Example. The unit is the distinguished group-like element of a group algebra, from right and
from left integrals. -/
theorem isDistinguishedGroupLike_group :
    IsRightDistinguishedGroupLike k (1 : MonoidAlgebra k G) ∧
      IsLeftDistinguishedGroupLike k (1 : MonoidAlgebra k G) := by
  have h0 : coeffOne k G ≠ 0 := fun h => by
    classical
    have h1 := LinearMap.congr_fun h (MonoidAlgebra.single (1 : G) 1)
    simp [coeffOne_single] at h1
  exact ⟨⟨.one, _, h0, isRightIntegralOn_coeffOne, fun x =>
      (hit_eq_smul_one _ ((isRightIntegralOn_groupAlgebra_iff _).1 isRightIntegralOn_coeffOne) x).1⟩,
    ⟨.one, _, h0, isLeftIntegralOn_coeffOne, fun x =>
      (hit_eq_smul_one _ ((isLeftIntegralOn_groupAlgebra_iff _).1 isLeftIntegralOn_coeffOne) x).2⟩⟩

end Group

section Uniqueness

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Property. The distinguished character of a finite-dimensional Hopf algebra does not depend on
the left integral, so it is unique. -/
theorem isDistinguishedCharacter_unique {α β : H →ₐ[k] k} (ha : IsDistinguishedCharacter k α)
    (hb : IsDistinguishedCharacter k β) : α = β := by
  obtain ⟨Λ, h0, hΛ, hα⟩ := ha
  obtain ⟨Λ', h0', hΛ', hβ⟩ := hb
  exact algHom_leftIntegral_mul_unique h0 h0' hΛ hΛ' hα hβ

/-- Property. On a finite-dimensional Hopf algebra the defining equation of the distinguished
group-like element of right integrals holds with every right integral. -/
theorem hitLeft_eq_of_isRightIntegralOn {a : H} (ha : IsRightDistinguishedGroupLike k a)
    {φ : H →ₗ[k] k} (hφ : IsRightIntegralOn k φ) (x : H) : hitLeft k φ x = φ x • a := by
  obtain ⟨-, ψ, h0, hψ, h⟩ := ha
  obtain ⟨c, rfl⟩ := hψ.exists_eq_smul h0 hφ
  have e : hitLeft k (c • ψ) x = c • hitLeft k ψ x := by simp [hitLeft, LinearMap.lTensor_smul]
  rw [e, h, LinearMap.smul_apply, smul_assoc]

/-- Property. On a finite-dimensional Hopf algebra the defining equation of the distinguished
group-like element of left integrals holds with every left integral. -/
theorem hitRight_eq_of_isLeftIntegralOn {a : H} (ha : IsLeftDistinguishedGroupLike k a)
    {φ : H →ₗ[k] k} (hφ : IsLeftIntegralOn k φ) (x : H) : hitRight k φ x = φ x • a := by
  obtain ⟨-, ψ, h0, hψ, h⟩ := ha
  obtain ⟨c, rfl⟩ := hψ.exists_eq_smul h0 hφ
  have e : hitRight k (c • ψ) x = c • hitRight k ψ x := by simp [hitRight, LinearMap.rTensor_smul]
  rw [e, h, LinearMap.smul_apply, smul_assoc]

/-- Property. The distinguished group-like element of right integrals is unique. -/
theorem isRightDistinguishedGroupLike_unique {a b : H}
    (ha : IsRightDistinguishedGroupLike k a) (hb : IsRightDistinguishedGroupLike k b) :
    a = b := by
  obtain ⟨φ, h0, hφ, h⟩ := ha.2
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hc
    exact h0 (LinearMap.ext fun x => not_not.1 fun hx => hc ⟨x, hx⟩)
  exact smul_right_injective H hx ((h x).symm.trans (hitLeft_eq_of_isRightIntegralOn hb hφ x))

/-- Property. The distinguished group-like element of left integrals is unique. -/
theorem isLeftDistinguishedGroupLike_unique {a b : H}
    (ha : IsLeftDistinguishedGroupLike k a) (hb : IsLeftDistinguishedGroupLike k b) :
    a = b := by
  obtain ⟨φ, h0, hφ, h⟩ := ha.2
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hc
    exact h0 (LinearMap.ext fun x => not_not.1 fun hx => hc ⟨x, hx⟩)
  exact smul_right_injective H hx ((h x).symm.trans (hitRight_eq_of_isLeftIntegralOn hb hφ x))

/-- Property. The distinguished group-like element of left integrals is the inverse of that of
right integrals. -/
theorem isLeftDistinguishedGroupLike_antipode {g : H}
    (h : IsRightDistinguishedGroupLike k g) :
    IsLeftDistinguishedGroupLike k (HopfAlgebra.antipode k g) ∧
      g * HopfAlgebra.antipode k g = 1 := by
  obtain ⟨hg, φ, h0, hφ, hsl⟩ := h
  have hS := antipode_bijective k H
  refine ⟨⟨hg.antipode, φ ∘ₗ HopfAlgebra.antipode k, fun e => h0 (LinearMap.ext fun x => ?_),
    hφ.comp_antipode hS.1, fun x => hS.1 ?_⟩, hg.mul_antipode_cancel⟩
  · obtain ⟨y, rfl⟩ := hS.2 x
    exact LinearMap.congr_fun e y
  · rw [hitRight_eq_sum _ _ _ _ (ℛ k x).eq, map_smul]
    have h1 := hsl (HopfAlgebra.antipode k x)
    rw [hitLeft, LinearMap.comp_apply, LinearMap.comp_apply,
      comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm] at h1
    simp only [map_sum, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul] at h1
    simp only [map_sum, map_smul, LinearMap.comp_apply]
    rw [h1]
    congr 1
    symm
    calc HopfAlgebra.antipode k (HopfAlgebra.antipode k g)
        = g * HopfAlgebra.antipode k g *
            HopfAlgebra.antipode k (HopfAlgebra.antipode k g) := by
          rw [hg.mul_antipode_cancel, one_mul]
      _ = g := by rw [mul_assoc, hg.antipode.mul_antipode_cancel, mul_one]

end Uniqueness

section Link

variable {k G : Type*} [Field k] [Group G] [Fintype G]

/-- Link with the Drinfeld double: on a finite group algebra the pair read off the double
consists of the distinguished group-like element of integrals and the distinguished
character. -/
theorem pair_agrees_group {a : MonoidAlgebra k G} {α : Dual k (MonoidAlgebra k G)}
    (h : IsDistinguishedGroupLikePair k (MonoidAlgebra k G) a α) :
    IsRightDistinguishedGroupLike k a ∧ IsLeftDistinguishedGroupLike k a ∧
      ∃ β : MonoidAlgebra k G →ₐ[k] k,
        IsDistinguishedCharacter k β ∧ ∀ x, β x = α x := by
  classical
  obtain ⟨rfl, rfl⟩ := (DistinguishedGroupLikeSanity.isDistinguishedGroupLikePair_group_iff
    k G a α).1 h
  exact ⟨isDistinguishedGroupLike_group.1, isDistinguishedGroupLike_group.2,
    _, isDistinguishedCharacter_group, fun x => rfl⟩

end Link

section Taft

variable {K : Type*} [Field K] (ζ : {ζ : K // ζ ^ 2 + ζ + 1 = 0})

/-- The character `g ↦ ζ²`, `x ↦ 0` of the Taft algebra. -/
theorem sq_pow_three : ((ζ : K) ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, pow_mul', pow_three_eq_one_of_root ζ.2, one_pow]

/-- Right multiplication acts on `(1 + g + g²) x²` through the character `g ↦ ζ²`, `x ↦ 0`. -/
theorem leftCointegral_mul (a : Taft ζ) :
    Taft.leftCointegral ζ * a =
      Taft.character ζ ((ζ : K) ^ 2) (sq_pow_three ζ) a • Taft.leftCointegral ζ := by
  induction a using Taft.induction_on with
  | hr r => simp [Algebra.algebraMap_eq_smul_one]
  | hg =>
    rw [Taft.character_g]
    ext <;> simp [Taft.leftCointegral, Taft.g, Taft.x, pow_two, mul_assoc]
  | hx =>
    rw [Taft.character_x, zero_smul]
    ext <;> simp [Taft.leftCointegral, Taft.g, Taft.x, pow_two]
  | hadd a b ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | hmul a b ha hb => rw [← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, map_mul]

/-- Value. In the Taft algebra the distinguished character sends `g` to `ζ²` and `x` to `0`. -/
theorem isDistinguishedCharacter_taft :
    IsDistinguishedCharacter K (Taft.character ζ ((ζ : K) ^ 2) (sq_pow_three ζ)) := by
  have h0 : Taft.leftCointegral ζ ≠ 0 := fun h => by
    simpa [h] using Taft.topCoeff_leftCointegral ζ
  exact ⟨_, h0, Taft.mul_leftCointegral ζ, leftCointegral_mul ζ⟩

/-- Value. In the Taft algebra the distinguished group-like element of right integrals is
`g²`. -/
theorem isRightDistinguishedGroupLike_taft :
    IsRightDistinguishedGroupLike K (Taft.g ζ ^ 2) := by
  have hg : IsGroupLikeElem K (Taft.g ζ) := ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩
  have h0 : Taft.topCoeff ζ ≠ 0 := fun h => by
    simpa [h] using Taft.topCoeff_leftCointegral ζ
  refine ⟨hg.pow, _, h0, Taft.lid_rTensor_topCoeff_comul ζ, fun a => ?_⟩
  have e : hitLeft K (Taft.topCoeff ζ) =
      LinearMap.toSpanSingleton K (Taft ζ) (Taft.g ζ ^ 2) ∘ₗ Taft.topCoeff ζ := by
    apply Taft.linearMap_ext <;>
      simp only [hitLeft, LinearEquiv.coe_coe, LinearMap.comp_apply, Bialgebra.comul_mul,
        Bialgebra.comul_one, Taft.comul_g, Taft.comul_x, pow_two, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, map_add, LinearMap.lTensor_tmul, mul_one, one_mul,
        Algebra.TensorProduct.one_def, LinearMap.toSpanSingleton_apply] <;>
      simp [Taft.g, Taft.x]
  exact DFunLike.congr_fun e a

/-- Value. In the Taft algebra the distinguished group-like element of left integrals is
`g`. -/
theorem isLeftDistinguishedGroupLike_taft :
    IsLeftDistinguishedGroupLike K (Taft.g ζ) := by
  have hζ : (ζ : K) ≠ 0 := fun h => by simpa [h] using ζ.2
  have h0 : Taft.topCoeff ζ ∘ₗ LinearMap.mulRight K (Taft.g ζ ^ 2) ≠ 0 := fun h => by
    have h1 : Taft.topCoeff ζ (Taft.g ζ * Taft.x ζ ^ 2 * Taft.g ζ ^ 2) = 0 :=
      LinearMap.congr_fun h _
    rw [Taft.topCoeff_mul_g_sq] at h1
    simp [Taft.g, Taft.x, pow_two, hζ] at h1
  refine ⟨⟨Taft.counit_g ζ, Taft.comul_g ζ⟩,
    _, h0, Taft.rid_lTensor_topCoeff_mulRight_comul ζ, fun a => ?_⟩
  have e : hitRight K (Taft.topCoeff ζ ∘ₗ LinearMap.mulRight K (Taft.g ζ ^ 2)) =
      LinearMap.toSpanSingleton K (Taft ζ) (Taft.g ζ) ∘ₗ
        (Taft.topCoeff ζ ∘ₗ LinearMap.mulRight K (Taft.g ζ ^ 2)) := by
    apply Taft.linearMap_ext <;>
      simp only [hitRight, LinearEquiv.coe_coe, LinearMap.comp_apply, Bialgebra.comul_mul,
        Bialgebra.comul_one, Taft.comul_g, Taft.comul_x, pow_two, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, map_add, LinearMap.rTensor_tmul, mul_one, one_mul,
        Algebra.TensorProduct.one_def, LinearMap.toSpanSingleton_apply,
        LinearMap.mulRight_apply] <;>
      ext <;> simp [Taft.g, Taft.x]
  exact DFunLike.congr_fun e a

/-- Non-example. For `ζ ≠ 1` the unit and the counit are not distinguished in the Taft algebra,
nor is `g` the element of the right integrals. -/
theorem not_distinguished_taft (hζ : (ζ : K) ≠ 1) :
    ¬ IsDistinguishedCharacter K (Bialgebra.counitAlgHom K (Taft ζ)) ∧
      ¬ IsRightDistinguishedGroupLike K (1 : Taft ζ) ∧
      ¬ IsRightDistinguishedGroupLike K (Taft.g ζ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun f : Taft ζ →ₐ[K] K => f (Taft.g ζ))
      (isDistinguishedCharacter_unique h (isDistinguishedCharacter_taft ζ))
    simp only [Bialgebra.counitAlgHom_apply, Taft.counit_g, Taft.character_g] at h1
    apply hζ
    linear_combination pow_three_eq_one_of_root ζ.2 + (ζ : K) * h1
  · have h1 := congrArg (fun a : Taft ζ => a.c0.c0)
      (isRightDistinguishedGroupLike_unique h (isRightDistinguishedGroupLike_taft ζ))
    simp [Taft.g, pow_two] at h1
  · have h1 := congrArg (fun a : Taft ζ => a.c0.c1)
      (isRightDistinguishedGroupLike_unique h (isRightDistinguishedGroupLike_taft ζ))
    simp [Taft.g, pow_two] at h1

/-- Value (Radford's formula in the Taft algebra). With `α g = ζ²` and the element `g²`, the
fourth power of the antipode is `a ↦ g² (α ⇀ a ↼ α ∘ S) g`; `g` is the inverse of `g²`. -/
theorem antipode_iterate_four_taft (a : Taft ζ) :
    (HopfAlgebra.antipode K)^[4] a =
      Taft.g ζ ^ 2 * hitRight K ((Taft.character ζ ((ζ : K) ^ 2) (sq_pow_three ζ)).toLinearMap ∘ₗ
          HopfAlgebra.antipode K)
        (hitLeft K (Taft.character ζ ((ζ : K) ^ 2) (sq_pow_three ζ)).toLinearMap a) *
        Taft.g ζ := by
  rw [Taft.g_sq_mul_mul_g, Taft.character_comp_antipode]
  simp only [hitLeft, hitRight, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Taft.rid_lTensor_character_comul, Taft.lid_rTensor_character_comul,
    Function.iterate_succ_apply', Function.iterate_zero_apply, Taft.antipode_antipode_eq,
    Taft.scaleHom_scaleHom]
  have h := pow_three_eq_one_of_root ζ.2
  refine DFunLike.congr_fun (Taft.scaleHom_congr ζ _ ?_ ?_) a
  · linear_combination (-(ζ : K) ^ 3 - 1) * h
  · linear_combination (-(ζ : K) ^ 2) * h

end Taft

end ModulusSanity

end Hopf
