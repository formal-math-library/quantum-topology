import Canon.Lemmas.TensorCat.GradedProjection
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The homogeneous parts of a central copairing of a connected algebra

Let `γ` be a grading of a linear monoidal category by a finite group `G`, `A` an algebra that
is connected (every morphism from the unit object to `A` is a multiple of the unit `η`) and
`b : 𝟙 ⟶ A ⊗ A` a central copairing with `μ(b) = η`, as for a special Frobenius algebra. Write
`b_j` for the part of `b` whose first factor has degree `j`.

* `Grading.proj_mul_copairing`: `x · μ(b_j) = μ(b_{ij}) · x` for `x` of degree `i`.
* `Grading.card_smul_copairing_proj_whiskerRight_mul`: if the degrees in which `A` has a
  non-zero part generate `G`, then `|G| • μ(b_j) = η` for every `j`; so `|G|` is invertible in
  the field, `μ(b_j) = η / |G|` (`Grading.copairing_proj_whiskerRight_mul`) and `A` has a
  non-zero part in every degree (`Grading.proj_ne_zero_of_copairing`).
* `Grading.copairing_proj_whiskerRight_mul_of_prime`: the same for a group of prime order and
  an algebra with a non-zero part in some degree other than `1`.
* `Grading.copairing_sum_smul_proj_mul`: `μ((χ ⊗ 1)(b)) = (∑ χ / |G|) η` for the endomorphism
  `∑ χ(a) • (part of degree a)` of `A`; it vanishes when `χ` is a non-trivial character.
* `Grading.copairing_proj_one_of_mul_eq_smul`, `Grading.copairing_proj_one`: if the part of
  degree `1` of `A` is the unit object, then `b₁ = (η ⊗ η) / |G|`.
-/

universe w x v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace Grading

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- For a copairing `b` and an endomorphism `q` of the object `A`:
`q(b') · (b'' · x) = (q(b') · b'') · x`. -/
theorem copairing_whiskerRight_mul (b : 𝟙_ C ⟶ A ⊗ A) (q : A ⟶ A) :
    (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ q ▷ A ≫ μ[A] =
      (λ_ A).inv ≫ (b ≫ q ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [MonObj.mul_assoc, whisker_exchange_assoc, associator_naturality_left_assoc]

end Algebra

section Projections

variable {G : Type x} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] (γ : Grading G C)

/-- The part of degree `g` of `X ⊗ Y` after the part of degree `i` of `X` is the tensor
product of the parts of degrees `i` and `i⁻¹ * g`. -/
theorem whiskerRight_proj_comp_proj (i g : G) (X Y : C) :
    γ.proj i X ▷ Y ≫ γ.proj g (X ⊗ Y) = γ.proj i X ⊗ₘ γ.proj (i⁻¹ * g) Y := by
  have h : γ.proj i X ▷ Y = ∑ b ∈ γ.degrees Y, (γ.proj i X ⊗ₘ γ.proj b Y) := by
    rw [← tensor_sum, γ.sum_degrees_proj, tensorHom_id]
  have h2 : ∀ b ∈ γ.degrees Y, (if i * b = g then γ.proj i X ⊗ₘ γ.proj b Y else 0) =
      if b = i⁻¹ * g then γ.proj i X ⊗ₘ γ.proj (i⁻¹ * g) Y else 0 := by
    intro b _
    by_cases hb : b = i⁻¹ * g
    · subst hb
      rw [if_pos (mul_inv_cancel_left i g), if_pos rfl]
    · rw [if_neg hb, if_neg]
      intro h'
      exact hb (by rw [← h', inv_mul_cancel_left])
  rw [h, Preadditive.sum_comp]
  simp only [tensorHom_proj_comp_proj]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [γ.proj_eq_zero_of_notMem_degrees hm, MonoidalPreadditive.tensor_zero]

/-- The part of degree `g` of `X ⊗ Y` after the part of degree `j` of `Y` is the tensor
product of the parts of degrees `g * j⁻¹` and `j`. -/
theorem whiskerLeft_proj_comp_proj (j g : G) (X Y : C) :
    X ◁ γ.proj j Y ≫ γ.proj g (X ⊗ Y) = γ.proj (g * j⁻¹) X ⊗ₘ γ.proj j Y := by
  have h : X ◁ γ.proj j Y = ∑ a ∈ γ.degrees X, (γ.proj a X ⊗ₘ γ.proj j Y) := by
    rw [← sum_tensor, γ.sum_degrees_proj, id_tensorHom]
  have h2 : ∀ a ∈ γ.degrees X, (if a * j = g then γ.proj a X ⊗ₘ γ.proj j Y else 0) =
      if a = g * j⁻¹ then γ.proj (g * j⁻¹) X ⊗ₘ γ.proj j Y else 0 := by
    intro a _
    by_cases ha : a = g * j⁻¹
    · subst ha
      rw [if_pos (inv_mul_cancel_right g j), if_pos rfl]
    · rw [if_neg ha, if_neg]
      intro h'
      exact ha (by rw [← h', mul_inv_cancel_right])
  rw [h, Preadditive.sum_comp]
  simp only [tensorHom_proj_comp_proj]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [γ.proj_eq_zero_of_notMem_degrees hm, MonoidalPreadditive.zero_tensor]

/-- A morphism from the unit object to a tensor product, followed by the projection of the
first factor onto its part of degree `i`, has its second factor in degree `i⁻¹`. -/
theorem comp_whiskerRight_proj (X Y : C) (f : 𝟙_ C ⟶ X ⊗ Y) (i : G) :
    f ≫ γ.proj i X ▷ Y = f ≫ (γ.proj i X ⊗ₘ γ.proj i⁻¹ Y) := by
  have h1 : f ≫ γ.proj 1 (X ⊗ Y) = f := by
    rw [← γ.proj_naturality, γ.proj_one_unit, Category.id_comp]
  calc f ≫ γ.proj i X ▷ Y = (f ≫ γ.proj 1 (X ⊗ Y)) ≫ γ.proj i X ▷ Y := by rw [h1]
    _ = f ≫ γ.proj i X ▷ Y ≫ γ.proj 1 (X ⊗ Y) := by
        rw [Category.assoc, γ.proj_naturality]
    _ = f ≫ (γ.proj i X ⊗ₘ γ.proj i⁻¹ Y) := by
        rw [whiskerRight_proj_comp_proj, _root_.mul_one]

variable {A : C} [MonObj A]

/-- For a copairing `b` of an algebra of a graded category and `x` of degree `i`: the part of
`x · b' ⊗ b''` whose first factor has degree `g` is `x · b' ⊗ b''` for the part of `b` whose
first factor has degree `i⁻¹ * g`. -/
theorem proj_copairing_whiskerLeft_proj (b : 𝟙_ C ⟶ A ⊗ A) (i g : G) :
    γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ γ.proj g A ▷ A =
      γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ (b ≫ γ.proj (i⁻¹ * g) A ▷ A) ≫ (α_ A A A).inv ≫
        μ[A] ▷ A := by
  have h1 : μ[A] ▷ A ≫ γ.proj g A ▷ A = γ.proj g (A ⊗ A) ▷ A ≫ μ[A] ▷ A := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, γ.proj_naturality]
  have h2 : γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ (γ.proj i A ▷ A) ▷ A := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  have h3 : (γ.proj i A ▷ A) ▷ A ≫ γ.proj g (A ⊗ A) ▷ A =
      (γ.proj i A ▷ A) ▷ A ≫ (A ◁ γ.proj (i⁻¹ * g) A) ▷ A := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_proj_comp_proj, tensorHom_def]
  calc γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ γ.proj g A ▷ A
      = (γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv) ≫
          (μ[A] ▷ A ≫ γ.proj g A ▷ A) := by simp only [Category.assoc]
    _ = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫
          ((γ.proj i A ▷ A) ▷ A ≫ γ.proj g (A ⊗ A) ▷ A) ≫ μ[A] ▷ A := by
        rw [h1, h2]
        simp only [Category.assoc]
    _ = (ρ_ A).inv ≫ (A ◁ b ≫ γ.proj i A ▷ (A ⊗ A)) ≫
          A ◁ (γ.proj (i⁻¹ * g) A ▷ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
        rw [h3]
        monoidal
    _ = (ρ_ A).inv ≫ (γ.proj i A ▷ 𝟙_ C ≫ A ◁ b) ≫
          A ◁ (γ.proj (i⁻¹ * g) A ▷ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
        rw [whisker_exchange]
    _ = γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ (b ≫ γ.proj (i⁻¹ * g) A ▷ A) ≫ (α_ A A A).inv ≫
          μ[A] ▷ A := by
        monoidal

/-- For a copairing `b` of an algebra of a graded category and `x` of degree `i`: the part of
`x · b'` of degree `i * j`, times `b''`, is `x · (b'_j · b'')`. -/
theorem proj_copairing_whiskerLeft_mul (b : 𝟙_ C ⟶ A ⊗ A) (i j : G) :
    γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫
        γ.proj (i * j) A ▷ A ≫ μ[A] =
      γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ (b ≫ γ.proj j A ▷ A ≫ μ[A]) ≫ μ[A] := by
  have h := congrArg (· ≫ μ[A]) (γ.proj_copairing_whiskerLeft_proj b i (i * j))
  simp only [Category.assoc, inv_mul_cancel_left] at h
  rw [h, MonObj.mul_assoc]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- For a central copairing `b` of an algebra of a graded category and `x` of degree `i`:
`x · μ(b_j) = μ(b_{ij}) · x`, where `b_j` is the part of `b` whose first factor has degree
`j`. -/
theorem proj_mul_copairing {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) (i j : G) :
    γ.proj i A ≫ (ρ_ A).inv ≫ A ◁ (b ≫ γ.proj j A ▷ A ≫ μ[A]) ≫ μ[A] =
      γ.proj i A ≫ (λ_ A).inv ≫ (b ≫ γ.proj (i * j) A ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  rw [← proj_copairing_whiskerLeft_mul, ← copairing_whiskerRight_mul]
  have := congrArg (fun f => γ.proj i A ≫ f ≫ γ.proj (i * j) A ▷ A ≫ μ[A]) hb
  simpa only [Category.assoc] using this.symm


end Projections

variable {k : Type w} [Field k] {G : Type x} [Group G] [DecidableEq G] [Fintype G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C) {A : C} [MonObj A]

omit [DecidableEq G] [Fintype G] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a connected algebra with non-zero unit every morphism from the unit object is a
multiple of the unit. -/
theorem exists_eq_smul_one_of_finrank_eq_one (A : C) [MonObj A]
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) (hη : η[A] ≠ 0) (u : 𝟙_ C ⟶ A) :
    ∃ c : k, u = c • η[A] := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hη).1 hconn u
  exact ⟨c, hc.symm⟩

omit [DecidableEq G] [Fintype G] [MonoidalLinear k C] in
/-- The unit of a connected algebra is not zero. -/
theorem one_ne_zero_of_finrank_eq_one (A : C) [MonObj A]
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) : η[A] ≠ 0 := by
  intro h0
  have hid : 𝟙 A = 0 := by
    have h := MonObj.one_mul (X := A)
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h
    rw [← cancel_epi (λ_ A).hom, ← h, zero_comp, zero_comp]
  have hsub : Subsingleton (𝟙_ C ⟶ A) :=
    ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, hid, comp_zero, comp_zero]⟩
  rw [Module.finrank_zero_of_subsingleton] at hconn
  exact zero_ne_one hconn

section Connected

variable {b : 𝟙_ C ⟶ A ⊗ A} {c : G → k}

omit [Fintype G] in
/-- If `μ(b_j) = c_j η` for the parts `b_j` of a central copairing, then `c_j x = c_{ij} x` for
`x` of degree `i`. -/
theorem smul_proj_eq_of_copairing
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hc : ∀ j, b ≫ γ.proj j A ▷ A ≫ μ[A] = c j • η[A]) (i j : G) :
    c j • γ.proj i A = c (i * j) • γ.proj i A := by
  have h := γ.proj_mul_copairing hb i j
  rw [hc, hc] at h
  simpa [MonObj.one_mul, MonObj.mul_one] using h

omit [Fintype G] in
/-- If `μ(b_j) = c_j η` for the parts `b_j` of a central copairing of an algebra with a
non-zero part of degree `i`, then `c_j = c_{ij}`. -/
theorem coeff_eq_of_proj_ne_zero
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hc : ∀ j, b ≫ γ.proj j A ▷ A ≫ μ[A] = c j • η[A]) {i : G} (hi : γ.proj i A ≠ 0) (j : G) :
    c j = c (i * j) := by
  have h := γ.smul_proj_eq_of_copairing hb hc i j
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
  exact sub_eq_zero.1 (h.resolve_right hi)

omit [Fintype G] in
/-- If `μ(b_j) = c_j η` for the parts `b_j` of a central copairing of an algebra whose
degrees generate the group, then all the `c_j` are equal. -/
theorem coeff_eq_of_closure
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hc : ∀ j, b ≫ γ.proj j A ▷ A ≫ μ[A] = c j • η[A])
    (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) (j : G) : c j = c 1 := by
  have key : ∀ i : G, ∀ j : G, c j = c (i * j) := by
    intro i
    have hi : i ∈ Subgroup.closure {i : G | γ.proj i A ≠ 0} := by rw [hS]; trivial
    induction hi using Subgroup.closure_induction with
    | mem x hx => exact γ.coeff_eq_of_proj_ne_zero hb hc hx
    | one => intro j; rw [_root_.one_mul]
    | mul x y _ _ hx hy => intro j; rw [hy j, hx (y * j), _root_.mul_assoc]
    | inv x _ hx => intro j; rw [hx (x⁻¹ * j), mul_inv_cancel_left]
  rw [key j⁻¹ j, inv_mul_cancel]

omit [MonoidalLinear k C] in
/-- The coefficients `c_j` of the parts of a copairing `b` with `μ(b) = η ≠ 0` add up
to `1`. -/
theorem sum_coeff_of_copairing (hμ : b ≫ μ[A] = η[A]) (hη : η[A] ≠ 0)
    (hc : ∀ j, b ≫ γ.proj j A ▷ A ≫ μ[A] = c j • η[A]) : ∑ j, c j = 1 := by
  have h : (∑ j, c j) • η[A] = η[A] := by
    rw [Finset.sum_smul]
    simp only [← hc]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, γ.sum_proj,
      id_whiskerRight, Category.id_comp, hμ]
  have h' : (∑ j, c j - 1) • η[A] = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hη)

end Connected

/-- Let `A` be a connected algebra of a category graded by a finite group `G`, with a central
copairing `b` such that `μ(b) = η`. If the degrees in which `A` has a non-zero part generate
`G`, then `|G| • μ(b_j) = η` for the part `b_j` of `b` whose first factor has degree `j`. -/
theorem card_smul_copairing_proj_whiskerRight_mul (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) (j : G) :
    (Nat.card G : k) • (b ≫ γ.proj j A ▷ A ≫ μ[A]) = η[A] := by
  have hη := one_ne_zero_of_finrank_eq_one (k := k) A hconn
  choose c hc using fun j : G =>
    exists_eq_smul_one_of_finrank_eq_one A hconn hη (b ≫ γ.proj j A ▷ A ≫ μ[A])
  have hsum := γ.sum_coeff_of_copairing hμ hη hc
  have hall := γ.coeff_eq_of_closure hb hc hS
  rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  rw [hc, hall j, smul_smul, Nat.card_eq_fintype_card, hsum, one_smul]

/-- In the situation of `card_smul_copairing_proj_whiskerRight_mul` the order of the group is
invertible in the field. -/
theorem card_ne_zero_of_copairing (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) :
    (Nat.card G : k) ≠ 0 := by
  intro h0
  have h := γ.card_smul_copairing_proj_whiskerRight_mul hconn hb hμ hS 1
  rw [h0, zero_smul] at h
  exact one_ne_zero_of_finrank_eq_one (k := k) A hconn h.symm

/-- In the situation of `card_smul_copairing_proj_whiskerRight_mul`: `μ(b_j) = η / |G|`. -/
theorem copairing_proj_whiskerRight_mul (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) (j : G) :
    b ≫ γ.proj j A ▷ A ≫ μ[A] = (Nat.card G : k)⁻¹ • η[A] := by
  rw [← γ.card_smul_copairing_proj_whiskerRight_mul hconn hb hμ hS j, smul_smul,
    inv_mul_cancel₀ (γ.card_ne_zero_of_copairing hconn hb hμ hS), one_smul]

/-- In the situation of `card_smul_copairing_proj_whiskerRight_mul` the algebra has a non-zero
part in every degree. -/
theorem proj_ne_zero_of_copairing (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) (j : G) :
    γ.proj j A ≠ 0 := by
  intro h0
  have h := γ.card_smul_copairing_proj_whiskerRight_mul hconn hb hμ hS j
  rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, smul_zero] at h
  exact one_ne_zero_of_finrank_eq_one (k := k) A hconn h.symm

/-- In the situation of `card_smul_copairing_proj_whiskerRight_mul`, for a family of scalars `χ`:
`μ((q ⊗ 1)(b)) = (∑ χ / |G|) η` for the endomorphism `q = ∑ χ(a) • (part of degree a)` of
the object `A`. -/
theorem copairing_sum_smul_proj_mul (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤) (χ : G → k) :
    b ≫ (∑ a, χ a • γ.proj a A) ▷ A ≫ μ[A] = ((∑ a, χ a) * (Nat.card G : k)⁻¹) • η[A] := by
  rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_mul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    γ.copairing_proj_whiskerRight_mul hconn hb hμ hS a, smul_smul]

omit [Field k] [Linear k C] [MonoidalLinear k C] [Fintype G] [MonoidalPreadditive C] [MonObj A] in
/-- In a group of prime order the degrees of an object with a non-zero part in some degree
other than `1` generate the group. -/
theorem closure_setOf_proj_ne_zero_of_prime [Finite G] (hp : (Nat.card G).Prime) {i : G}
    (hi1 : i ≠ 1) (hi : γ.proj i A ≠ 0) :
    Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤ := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have h := zpowers_eq_top_of_prime_card (G := G) rfl hi1
  rw [eq_top_iff, ← h, Subgroup.zpowers_le]
  exact Subgroup.subset_closure hi


/-- Let `A` be a connected algebra of a category graded by a group `G` of prime order, with a
central copairing `b` such that `μ(b) = η`. If `A` has a non-zero part in some degree other
than `1`, then `μ(b_j) = η / |G|` for the part `b_j` of `b` whose first factor has degree `j`,
the order of `G` is invertible in the field and `A` has a non-zero part in every degree. -/
theorem copairing_proj_whiskerRight_mul_of_prime (hp : (Nat.card G).Prime)
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) {i : G} (hi1 : i ≠ 1) (hi : γ.proj i A ≠ 0) :
    (Nat.card G : k) ≠ 0 ∧ ∀ j : G,
      b ≫ γ.proj j A ▷ A ≫ μ[A] = (Nat.card G : k)⁻¹ • η[A] ∧ γ.proj j A ≠ 0 := by
  have hS := γ.closure_setOf_proj_ne_zero_of_prime hp hi1 hi
  exact ⟨γ.card_ne_zero_of_copairing hconn hb hμ hS, fun j =>
    ⟨γ.copairing_proj_whiskerRight_mul hconn hb hμ hS j,
      γ.proj_ne_zero_of_copairing hconn hb hμ hS j⟩⟩


omit [Fintype G] [MonoidalLinear k C] in
/-- If the part of degree `1` of an algebra of a graded category is the unit object (`ε₀` is a
retraction of `η` and `ε₀ ≫ η` is the projection onto the part of degree `1`) and the part
`b₁` of a copairing has product `c η`, then `b₁ = c (η ⊗ η)`. -/
theorem copairing_proj_one_of_mul_eq_smul {ε₀ : A ⟶ 𝟙_ C} (hε : η[A] ≫ ε₀ = 𝟙 (𝟙_ C))
    (h1 : γ.proj 1 A = ε₀ ≫ η[A]) (b : 𝟙_ C ⟶ A ⊗ A) {c : k}
    (hb : b ≫ γ.proj 1 A ▷ A ≫ μ[A] = c • η[A]) :
    b ≫ γ.proj 1 A ▷ A = c • ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])) := by
  have hηη : (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) ≫ μ[A] = η[A] := by
    rw [tensorHom_def'_assoc, MonObj.one_mul, ← leftUnitor_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hfac : b ≫ γ.proj 1 A ▷ A =
      (b ≫ (ε₀ ⊗ₘ ε₀) ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := by
    rw [γ.comp_whiskerRight_proj, inv_one, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  have ht : (b ≫ (ε₀ ⊗ₘ ε₀) ≫ (λ_ (𝟙_ C)).hom) ≫ η[A] = c • η[A] := by
    have h2 := hb
    rw [← Category.assoc b, hfac] at h2
    rw [← h2]
    simp only [Category.assoc]
    rw [hηη]
  have ht' : b ≫ (ε₀ ⊗ₘ ε₀) ≫ (λ_ (𝟙_ C)).hom = c • 𝟙 (𝟙_ C) := by
    have := congrArg (· ≫ ε₀) ht
    simpa only [Category.assoc, hε, Category.comp_id, Linear.smul_comp] using this
  rw [hfac, ht', Linear.smul_comp, Category.id_comp]

/-- In the situation of `card_smul_copairing_proj_whiskerRight_mul`, if the part of degree `1`
of the algebra is the unit object (`ε₀` is a retraction of `η` and `ε₀ ≫ η` is the projection
onto the part of degree `1`), then the part `b₁` of the copairing is `(η ⊗ η) / |G|`. -/
theorem copairing_proj_one (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) (hS : Subgroup.closure {i : G | γ.proj i A ≠ 0} = ⊤)
    {ε₀ : A ⟶ 𝟙_ C} (hε : η[A] ≫ ε₀ = 𝟙 (𝟙_ C)) (h1 : γ.proj 1 A = ε₀ ≫ η[A]) :
    b ≫ γ.proj 1 A ▷ A = (Nat.card G : k)⁻¹ • ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])) :=
  γ.copairing_proj_one_of_mul_eq_smul hε h1 b (γ.copairing_proj_whiskerRight_mul hconn hb hμ hS 1)

end Grading

end TensorCat
