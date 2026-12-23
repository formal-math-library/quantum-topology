/-
Tests for the complex inner product spaces and their unitary isomorphisms.
-/
import Canon.FiniteGauge.HermitianSpace
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Groupoid
import Mathlib.RingTheory.IntegralDomain

/-!
# Tests for `FiniteGauge.HermitianSpace`

* Examples: the complex numbers with `⟨z, w⟩ = conj z * w`, the plane `ℂ²` with
  `⟨x, y⟩ = conj x₀ * y₀ + conj x₁ * y₁`, and the line spanned by a non-zero vector of a complex
  inner product space, with the induced inner product.
* Objects with other hermitian products, as the source uses them.  The object `λ · E`: the
  vectors of `E`, with the hermitian product multiplied by the positive number `λ`; it is
  isomorphic to `E` by the division by `√λ`, but the identity of vectors is a morphism from `E`
  to `λ · E` only if `λ = 1` or `E = 0`.  The line `(1 / #Γ) · ℂ` for a finite group `Γ`, in
  which the number `1` has norm square `1 / #Γ`.  The central functions `Fcent(Γ)` on a finite
  group `Γ`, with the hermitian product `(f₁, f₂) = (1 / #Γ) ∑ conj (f₁ x) * f₂ x` of formula
  (5.18): the constant function `1` has norm one, the homomorphisms from `Γ` to the circle
  group are orthonormal, and the dimension is the number of conjugacy classes of `Γ`.
* The norm of every object satisfies the parallelogram law: it comes from an inner product,
  whose real part is given by the norm through the polarisation identity.  The plane `ℂ × ℂ`
  with the maximum norm is no object.  An object need not be complete.
* The morphisms are the unitary isomorphisms: the linear bijections that preserve the norm.
  They preserve the inner product and the dimension, the identity is the identity map, and
  morphisms compose as maps; every morphism is invertible.  The multiplication by a complex
  number of modulus one is an automorphism of every object; the multiplication by `2` is a linear
  bijection of `ℂ`, but no morphism; there is no morphism from `ℂ` to `ℂ²`.
* The objects of dimension one are the metrized lines of the source: such an object has a vector
  of norm one, of which every vector is a multiple, any two of them are isomorphic, and the
  automorphisms of one are the multiplications by the complex numbers of modulus one, each by a
  unique one, so that the automorphism group of a metrized line is the circle group.
* The forgetful functor to the complex vector spaces gives the underlying vector space and the
  underlying linear map.
* The invariant section construction of the source: for a functor `F` from a connected groupoid
  to the metrized lines, the invariant sections, the families `v(C)` in `F(C)` that the maps
  `F(ψ)` carry to each other, form a space of dimension at most one, and of dimension one if and
  only if `F` has no holonomy: every automorphism `ψ` acts as the identity.  The inner product
  of two invariant sections does not depend on the object at which it is computed.
-/

namespace FiniteGauge

namespace HermitianSpace

universe u v w

open CategoryTheory

/-- The complex numbers, with `⟨z, w⟩ = conj z * w`. -/
noncomputable abbrev complexLine : HermitianSpace.{0} :=
  ⟨ℂ⟩

/-- The plane `ℂ²`, with `⟨x, y⟩ = conj x₀ * y₀ + conj x₁ * y₁`. -/
noncomputable abbrev complexPlane : HermitianSpace.{0} :=
  ⟨EuclideanSpace ℂ (Fin 2)⟩

/-- The inner product of the object `ℂ` is `⟨z, w⟩ = conj z * w`, the square of its norm is
`(re z)² + (im z)²`, and its dimension is one. -/
theorem inner_complexLine (z w : complexLine) :
    inner ℂ z w = (starRingEnd ℂ) z * w ∧ ‖z‖ ^ 2 = Complex.normSq z ∧
      Module.finrank ℂ complexLine = 1 :=
  ⟨mul_comm _ _, Complex.sq_norm z, Module.finrank_self ℂ⟩

/-- The inner product of the object `ℂ²` is `⟨x, y⟩ = conj x₀ * y₀ + conj x₁ * y₁`, and its
dimension is two. -/
theorem inner_complexPlane (x y : complexPlane) :
    inner ℂ x y = (starRingEnd ℂ) (x 0) * y 0 + (starRingEnd ℂ) (x 1) * y 1 ∧
      Module.finrank ℂ complexPlane = 2 := by
  refine ⟨?_, finrank_euclideanSpace_fin⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

/-- The line spanned by a non-zero vector of a complex inner product space, with the induced
inner product, is an object of dimension one. -/
theorem exists_hermitianSpace_span {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : E} (hv : v ≠ 0) :
    ∃ (V : HermitianSpace.{u}) (e : V ≃ₗ[ℂ] Submodule.span ℂ {v}),
      Module.finrank ℂ V = 1 ∧ ∀ x y : V, inner ℂ x y = inner ℂ (e x : E) (e y : E) :=
  ⟨⟨Submodule.span ℂ {v}⟩, LinearEquiv.refl ℂ _, finrank_span_singleton hv, fun _ _ => rfl⟩

/-- The norm of an object satisfies the parallelogram law: it is the norm of an inner
product. -/
theorem parallelogram_law (V : HermitianSpace.{u}) (v w : V) :
    ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) :=
  parallelogram_law_with_norm ℂ v w

/-- The real part of the inner product is the euclidean inner product of the underlying real
normed space: it is given by the norm through the polarisation identity. -/
theorem re_inner_eq (V : HermitianSpace.{u}) (v w : V) :
    (inner ℂ v w).re = (‖v + w‖ ^ 2 - ‖v‖ ^ 2 - ‖w‖ ^ 2) / 2 := by
  have h := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) v w
  rw [show (inner ℂ v w).re = RCLike.re (inner ℂ v w) from rfl, h]
  ring

/-- The plane `ℂ × ℂ` with the maximum of the two moduli as norm is no hermitian vector space: no
object is linearly isometric to it, because its norm violates the parallelogram law at the
vectors `(1, 0)` and `(0, 1)`. -/
theorem isEmpty_linearIsometryEquiv_prod (V : HermitianSpace.{0}) :
    IsEmpty (V ≃ₗᵢ[ℂ] ℂ × ℂ) :=
  ⟨fun e => by
    have key := parallelogram_law V (e.symm (1, 0)) (e.symm (0, 1))
    have h1 : ‖e.symm ((1, 0) : ℂ × ℂ) + e.symm (0, 1)‖ = 1 := by
      rw [← map_add, LinearIsometryEquiv.norm_map, Prod.mk_add_mk, Prod.norm_mk]
      simp
    have h2 : ‖e.symm ((1, 0) : ℂ × ℂ) - e.symm (0, 1)‖ = 1 := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, Prod.mk_sub_mk, Prod.norm_mk]
      simp
    have h3 : ‖e.symm ((1, 0) : ℂ × ℂ)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, Prod.norm_mk]
      simp
    have h4 : ‖e.symm ((0, 1) : ℂ × ℂ)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, Prod.norm_mk]
      simp
    rw [h1, h2, h3, h4] at key
    norm_num at key⟩

/-- A hermitian vector space need not be complete, nor of finite dimension: the square summable
sequences with finitely many non-zero entries form one that is not. -/
theorem exists_not_completeSpace : ∃ V : HermitianSpace.{0}, ¬ CompleteSpace V := by
  let S : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    { carrier := {x | (Function.support (x : ℕ → ℂ)).Finite}
      add_mem' := fun hx hy => (hx.union hy).subset (Function.support_add _ _)
      zero_mem' := Set.finite_empty.subset fun _ h => h rfl
      smul_mem' := fun c x hx => Set.Finite.subset hx (Function.support_const_smul_subset c _) }
  refine ⟨⟨S⟩, fun h => ?_⟩
  have hc : IsClosed (S : Set (lp (fun _ : ℕ => ℂ) 2)) :=
    (completeSpace_coe_iff_isComplete.1 h).isClosed
  have hg : Memℓp (fun n : ℕ => ((1 / 2 : ℂ) ^ n)) 2 := by
    refine memℓp_gen ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).congr fun n => ?_)
    rw [norm_pow, ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmem : (⟨_, hg⟩ : lp (fun _ : ℕ => ℂ) 2) ∈ S :=
    hc.mem_of_tendsto (lp.hasSum_single (by simp) _)
      (Filter.Eventually.of_forall fun s => S.sum_mem fun i _ =>
        (Set.finite_singleton i).subset fun j hj => by
          by_contra hne
          exact hj (lp.single_apply_ne _ _ _ hne))
  exact Set.infinite_univ (Set.Finite.subset hmem fun n _ => pow_ne_zero n (by norm_num))

/-- The linear map underlying a morphism is the map of vectors of the morphism. -/
theorem toLinearMap_apply {V W : HermitianSpace.{u}} (f : V ⟶ W) (v : V) :
    Hom.toLinearMap f v = ConcreteCategory.hom f v :=
  rfl

/-- The linear map underlying a morphism preserves the norm. -/
theorem norm_toLinearMap_apply {V W : HermitianSpace.{u}} (f : V ⟶ W) (v : V) :
    ‖Hom.toLinearMap f v‖ = ‖v‖ :=
  (ConcreteCategory.hom f).norm_map v

/-- A morphism preserves the norm. -/
theorem norm_hom_apply {V W : HermitianSpace.{u}} (f : V ⟶ W) (v : V) :
    ‖ConcreteCategory.hom f v‖ = ‖v‖ :=
  (ConcreteCategory.hom f).norm_map v

/-- A morphism preserves the inner product. -/
theorem inner_hom_apply {V W : HermitianSpace.{u}} (f : V ⟶ W) (v w : V) :
    inner ℂ (ConcreteCategory.hom f v) (ConcreteCategory.hom f w) = inner ℂ v w :=
  (ConcreteCategory.hom f).inner_map_map v w

/-- A morphism is a linear bijection. -/
theorem bijective_hom {V W : HermitianSpace.{u}} (f : V ⟶ W) :
    Function.Bijective (ConcreteCategory.hom f) ∧
      ∀ (c : ℂ) (v w : V), ConcreteCategory.hom f (c • v + w) =
        c • ConcreteCategory.hom f v + ConcreteCategory.hom f w :=
  ⟨(ConcreteCategory.hom f).bijective, fun c v w => by rw [map_add, map_smul]⟩

/-- Every linear bijection that preserves the norm is a morphism. -/
theorem exists_hom_eq {V W : HermitianSpace.{u}} (e : V ≃ₗ[ℂ] W) (he : ∀ v, ‖e v‖ = ‖v‖) :
    ∃ f : V ⟶ W, ∀ v, ConcreteCategory.hom f v = e v :=
  ⟨(⟨e, he⟩ : V ≃ₗᵢ[ℂ] W), fun _ => rfl⟩

/-- The identity morphism is the identity map. -/
theorem id_apply (V : HermitianSpace.{u}) (v : V) : ConcreteCategory.hom (𝟙 V) v = v :=
  rfl

/-- Morphisms compose as maps: `f ≫ g` is `f` followed by `g`. -/
theorem comp_apply {U V W : HermitianSpace.{u}} (f : U ⟶ V) (g : V ⟶ W) (v : U) :
    ConcreteCategory.hom (f ≫ g) v = ConcreteCategory.hom g (ConcreteCategory.hom f v) :=
  rfl

/-- Every morphism is an isomorphism: the category is a groupoid. -/
theorem isIso_hom {V W : HermitianSpace.{u}} (f : V ⟶ W) : IsIso f :=
  ⟨⟨(ConcreteCategory.hom f).symm, LinearIsometryEquiv.ext fun v => by
      exact (ConcreteCategory.hom f).symm_apply_apply v,
    LinearIsometryEquiv.ext fun w => by exact (ConcreteCategory.hom f).apply_symm_apply w⟩⟩

/-- Isomorphic objects have the same dimension. -/
theorem finrank_eq_of_hom {V W : HermitianSpace.{u}} (f : V ⟶ W) :
    Module.finrank ℂ V = Module.finrank ℂ W :=
  (ConcreteCategory.hom f).toLinearEquiv.finrank_eq

/-- There is no morphism from the line `ℂ` to the plane `ℂ²`. -/
theorem isEmpty_hom_complexLine_complexPlane : IsEmpty (complexLine ⟶ complexPlane) :=
  ⟨fun f => by
    have h := finrank_eq_of_hom f
    rw [(inner_complexLine 0 0).2.2, (inner_complexPlane 0 0).2] at h
    exact absurd h (by decide)⟩

/-- The multiplication by a complex number of modulus one is an automorphism of every object. -/
theorem exists_hom_circle_smul (V : HermitianSpace.{u}) (z : Circle) :
    ∃ f : V ⟶ V, ∀ v : V, ConcreteCategory.hom f v = (z : ℂ) • v := by
  refine ⟨(⟨LinearEquiv.smulOfUnit (Units.mk0 (z : ℂ) z.coe_ne_zero), fun v => ?_⟩ :
    V ≃ₗᵢ[ℂ] V), fun v => rfl⟩
  change ‖(z : ℂ) • v‖ = ‖v‖
  rw [norm_smul, Circle.norm_coe, one_mul]

/-- The multiplication by `2` is not a morphism of the object `ℂ`: it is linear and bijective,
but not unitary. -/
theorem not_exists_hom_two_mul :
    ¬∃ f : complexLine ⟶ complexLine, ∀ z : ℂ, Hom.toLinearMap f z = 2 * z := by
  rintro ⟨f, hf⟩
  have h := norm_toLinearMap_apply f (1 : ℂ)
  rw [hf 1] at h
  norm_num at h

/-- The hermitian product of `E` multiplied by a positive number `c`, as the core of an inner
product on the vectors of `E`. -/
@[instance_reducible]
noncomputable def scaleCore (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) :
    InnerProductSpace.Core ℂ V where
  inner x y := (c : ℂ) * inner ℂ x y
  conj_inner_symm x y := by
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  re_inner_nonneg x := by
    change 0 ≤ ((c : ℂ) * inner ℂ x x).re
    rw [Complex.re_ofReal_mul]
    have h : 0 ≤ (inner ℂ x x).re := inner_self_nonneg (𝕜 := ℂ)
    exact mul_nonneg hc.le h
  add_left x y z := by
    rw [inner_add_left, mul_add]
  smul_left x y r := by
    rw [inner_smul_left, mul_left_comm]
  definite x h := by
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd (Complex.ofReal_eq_zero.1 h0) hc.ne'
    · exact inner_self_eq_zero.1 h0

/-- The object `λ · E` of Freed and Quinn: the vectors of the hermitian vector space `E`, with
the hermitian product of `E` multiplied by the positive number `λ`. -/
noncomputable def scale (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) : HermitianSpace.{u} :=
  @HermitianSpace.mk V (scaleCore c hc V).toNormedAddCommGroup
    (InnerProductSpace.ofCore (scaleCore c hc V).toCore)

/-- The identity of vectors, as a linear bijection from `E` to `λ · E`. -/
noncomputable def toScale (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) :
    V ≃ₗ[ℂ] scale c hc V :=
  LinearEquiv.refl ℂ V

/-- The hermitian product of `λ · E` is `λ` times the hermitian product of `E`, and the square
of its norm is `λ` times the square of the norm of `E`. -/
theorem inner_toScale (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) (x y : V) :
    inner ℂ (toScale c hc V x) (toScale c hc V y) = (c : ℂ) * inner ℂ x y ∧
      ‖toScale c hc V x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  have h1 : ∀ a b : V, inner ℂ (toScale c hc V a) (toScale c hc V b) = (c : ℂ) * inner ℂ a b :=
    fun _ _ => rfl
  refine ⟨h1 x y, ?_⟩
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) (toScale c hc V x)
  rw [h2, h1]
  change ((c : ℂ) * inner ℂ x x).re = _
  rw [Complex.re_ofReal_mul]
  have h3 := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [h3]
  rfl

/-- The objects `E` and `λ · E` are isomorphic: the division by the square root of `λ` is a
unitary isomorphism from `E` to `λ · E`. -/
theorem exists_hom_scale (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) :
    ∃ f : V ⟶ scale c hc V, ∀ v : V,
      ConcreteCategory.hom f v = toScale c hc V ((((√c)⁻¹ : ℝ) : ℂ) • v) := by
  have hs : (((√c)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hc))
  refine exists_hom_eq ((LinearEquiv.smulOfUnit (Units.mk0 _ hs)).trans (toScale c hc V))
    fun v => ?_
  change ‖toScale c hc V ((((√c)⁻¹ : ℝ) : ℂ) • v)‖ = ‖v‖
  have h := (inner_toScale c hc V ((((√c)⁻¹ : ℝ) : ℂ) • v) 0).2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg c)), mul_pow, inv_pow, Real.sq_sqrt hc.le,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The objects `E` and `λ · E` have the same vectors, but different hermitian products: the
identity of vectors is a morphism from `E` to `λ · E` only if `λ = 1` or `E = 0`. -/
theorem exists_hom_toScale_iff (c : ℝ) (hc : 0 < c) (V : HermitianSpace.{u}) :
    (∃ f : V ⟶ scale c hc V, ∀ v : V, ConcreteCategory.hom f v = toScale c hc V v) ↔
      c = 1 ∨ Subsingleton V := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases hV : Subsingleton V
    · exact Or.inr hV
    · left
      obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
        have := not_subsingleton_iff_nontrivial.1 hV
        exact exists_ne 0
      have h1 := norm_hom_apply f v
      rw [hf v] at h1
      have h2 := (inner_toScale c hc V v 0).2
      rw [h1] at h2
      have h3 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
      exact (mul_right_cancel₀ h3 (h2.symm.trans (one_mul _).symm))
  · intro h
    refine exists_hom_eq (toScale c hc V) fun v => ?_
    have h2 := (inner_toScale c hc V v 0).2
    rcases h with rfl | hV
    · rw [one_mul] at h2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    · rw [Subsingleton.elim v 0, map_zero, norm_zero, norm_zero]

/-- The reciprocal of the order of a finite group is positive. -/
theorem one_div_card_pos (Γ : Type u) [Group Γ] [Fintype Γ] :
    (0 : ℝ) < 1 / Fintype.card Γ :=
  one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- The object `(1 / #Γ) · ℂ` for a finite group `Γ`, the form of the inner product space of a
point in the source: it is a line, and the square of the norm of the complex number `z` in it
is `|z|² / #Γ`, so that the number `1` has norm square `1 / #Γ`. -/
theorem norm_sq_toScale_complexLine (Γ : Type u) [Group Γ] [Fintype Γ] (z : ℂ) :
    Module.finrank ℂ (scale (1 / Fintype.card Γ) (one_div_card_pos Γ) complexLine) = 1 ∧
      ‖toScale (1 / Fintype.card Γ) (one_div_card_pos Γ) complexLine z‖ ^ 2 =
        Complex.normSq z / Fintype.card Γ := by
  refine ⟨((toScale _ (one_div_card_pos Γ) complexLine).finrank_eq).symm.trans
    (inner_complexLine 0 0).2.2, ?_⟩
  rw [(inner_toScale _ (one_div_card_pos Γ) complexLine z 0).2, (inner_complexLine z 0).2.1]
  ring

/-- The central functions on a group `Γ`: the complex functions on `Γ` that are constant on the
conjugacy classes. -/
def centralSubmodule (Γ : Type u) [Group Γ] : Submodule ℂ (Γ → ℂ) where
  carrier := {f | ∀ g x : Γ, f (g * x * g⁻¹) = f x}
  add_mem' := fun hf hg a x => by
    rw [Pi.add_apply, Pi.add_apply, hf a x, hg a x]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf a x => by
    rw [Pi.smul_apply, Pi.smul_apply, hf a x]

/-- The sum of `conj (f x) * f x` over a finite type is the sum of the squares of the moduli. -/
theorem sum_conj_mul_self {Γ : Type u} [Fintype Γ] (f : Γ → ℂ) :
    ∑ x, (starRingEnd ℂ) (f x) * f x = ((∑ x, Complex.normSq (f x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_conj_mul_self).symm

/-- The hermitian product (5.18) of Freed and Quinn on the central functions on a finite group
`Γ`, `(f₁, f₂) = (1 / #Γ) ∑ conj (f₁ x) * f₂ x`, as the core of an inner product. -/
@[instance_reducible]
noncomputable def centralCore (Γ : Type u) [Group Γ] [Fintype Γ] :
    InnerProductSpace.Core ℂ (centralSubmodule Γ) where
  inner f₁ f₂ := (Fintype.card Γ : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (f₁.1 x) * f₂.1 x
  conj_inner_symm f₁ f₂ := by
    rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg f := by
    change 0 ≤ ((Fintype.card Γ : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (f.1 x) * f.1 x).re
    rw [sum_conj_mul_self, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)
  add_left f₁ f₂ f₃ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    change (starRingEnd ℂ) (f₁.1 x + f₂.1 x) * f₃.1 x = _
    rw [map_add, add_mul]
  smul_left f₁ f₂ r := by
    have hsum : ∑ x, (starRingEnd ℂ) (r * f₁.1 x) * f₂.1 x =
        (starRingEnd ℂ) r * ∑ x, (starRingEnd ℂ) (f₁.1 x) * f₂.1 x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_mul, mul_assoc]
    change (Fintype.card Γ : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (r * f₁.1 x) * f₂.1 x = _
    rw [hsum, mul_left_comm]
  definite f h := by
    have hcard : (Fintype.card Γ : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h' : (Fintype.card Γ : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (f.1 x) * f.1 x = 0 := h
    have h0 := (mul_eq_zero.1 h').resolve_left hcard
    rw [sum_conj_mul_self, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _] at h0
    exact Subtype.ext (funext fun x => Complex.normSq_eq_zero.1 (h0 x (Finset.mem_univ x)))

/-- The inner product space `Fcent(Γ)` of Freed and Quinn: the central functions on a finite
group `Γ`, with the hermitian product (5.18). -/
noncomputable def centralFunctions (Γ : Type u) [Group Γ] [Fintype Γ] : HermitianSpace.{u} :=
  @HermitianSpace.mk (centralSubmodule Γ) (centralCore Γ).toNormedAddCommGroup
    (InnerProductSpace.ofCore (centralCore Γ).toCore)

/-- A central function, as a vector of `Fcent(Γ)`. -/
noncomputable def toCentral (Γ : Type u) [Group Γ] [Fintype Γ] :
    centralSubmodule Γ ≃ₗ[ℂ] centralFunctions Γ :=
  LinearEquiv.refl ℂ _

/-- The hermitian product of `Fcent(Γ)` is that of formula (5.18):
`(f₁, f₂) = (1 / #Γ) ∑ conj (f₁ x) * f₂ x`. -/
theorem inner_toCentral (Γ : Type u) [Group Γ] [Fintype Γ] (f₁ f₂ : centralSubmodule Γ) :
    inner ℂ (toCentral Γ f₁) (toCentral Γ f₂) =
      (Fintype.card Γ : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (f₁.1 x) * f₂.1 x :=
  rfl

/-- A homomorphism from `Γ` to the circle group, as a central function on `Γ`. -/
noncomputable def circleHom {Γ : Type u} [Group Γ] (χ : Γ →* Circle) : centralSubmodule Γ :=
  ⟨fun x => (χ x : ℂ), fun g x => by
    change (χ (g * x * g⁻¹) : ℂ) = (χ x : ℂ)
    rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]⟩

/-- The homomorphisms from a finite group `Γ` to the circle group are orthonormal in
`Fcent(Γ)`: the product of such a homomorphism with itself is `1`, in particular the constant
function `1` has norm one, and the product of two different ones is `0`. -/
theorem inner_toCentral_circleHom (Γ : Type u) [Group Γ] [Fintype Γ] [DecidableEq (Γ →* Circle)]
    (χ ψ : Γ →* Circle) :
    inner ℂ (toCentral Γ (circleHom χ)) (toCentral Γ (circleHom ψ)) = if χ = ψ then 1 else 0 := by
  rw [inner_toCentral]
  have hsum : ∑ x, (starRingEnd ℂ) ((circleHom χ).1 x) * (circleHom ψ).1 x =
      ∑ x, (Circle.coeHom.comp (χ⁻¹ * ψ)) x :=
    Finset.sum_congr rfl fun x _ => by
      change (starRingEnd ℂ) (χ x : ℂ) * (ψ x : ℂ) = (((χ x)⁻¹ * ψ x : Circle) : ℂ)
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [hsum]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel]
    have : ∀ x : Γ, (Circle.coeHom.comp (1 : Γ →* Circle)) x = 1 := fun x => rfl
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · rw [sum_hom_units_eq_zero, mul_zero]
    intro h1
    apply h
    ext x
    have h2 : (((χ x)⁻¹ * ψ x : Circle) : ℂ) = 1 := DFunLike.congr_fun h1 x
    have h3 : (χ x)⁻¹ * ψ x = 1 := Circle.ext h2
    rw [inv_mul_eq_one] at h3
    rw [h3]

/-- The square of the norm of a central function `f` in `Fcent(Γ)` is the mean value of
`|f x|²` over the group. -/
theorem norm_sq_toCentral (Γ : Type u) [Group Γ] [Fintype Γ] (f : centralSubmodule Γ) :
    ‖toCentral Γ f‖ ^ 2 = (∑ x, Complex.normSq (f.1 x)) / Fintype.card Γ := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (toCentral Γ f)
  rw [h, inner_toCentral, sum_conj_mul_self, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  change ((((Fintype.card Γ : ℝ)⁻¹ : ℝ) : ℂ) * ((∑ x, Complex.normSq (f.1 x) : ℝ) : ℂ)).re = _
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]

/-- The constant function `1` has norm one in `Fcent(Γ)`, thanks to the factor `1 / #Γ` of the
hermitian product (5.18). -/
theorem norm_toCentral_one (Γ : Type u) [Group Γ] [Fintype Γ] :
    ‖toCentral Γ ⟨fun _ => 1, fun _ _ => rfl⟩‖ = 1 := by
  have h := norm_sq_toCentral Γ ⟨fun _ => 1, fun _ _ => rfl⟩
  have h1 : ∑ x : Γ, Complex.normSq ((fun _ => (1 : ℂ)) x) = Fintype.card Γ := by
    rw [Finset.sum_congr rfl fun x _ => Complex.normSq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [h1, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h.trans (one_pow 2).symm)

/-- The dimension of `Fcent(Γ)` is the number of conjugacy classes of `Γ`. -/
theorem finrank_centralFunctions (Γ : Type u) [Group Γ] [Fintype Γ] :
    Module.finrank ℂ (centralFunctions Γ) = Nat.card (ConjClasses Γ) := by
  classical
  let e : centralSubmodule Γ ≃ₗ[ℂ] (ConjClasses Γ → ℂ) :=
    { toFun := fun f c => Quotient.liftOn c f.1 fun a b hab => by
        obtain ⟨g, rfl⟩ := isConj_iff.1 hab
        exact (f.2 g a).symm
      map_add' := fun f₁ f₂ => funext fun c => Quotient.inductionOn c fun _ => rfl
      map_smul' := fun r f => funext fun c => Quotient.inductionOn c fun _ => rfl
      invFun := fun φ => ⟨fun x => φ (ConjClasses.mk x), fun g x =>
        congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g⁻¹, by group⟩))⟩
      left_inv := fun f => Subtype.ext (funext fun x => rfl)
      right_inv := fun φ => funext fun c => Quotient.inductionOn c fun _ => rfl }
  have : Finite (ConjClasses Γ) := Finite.of_surjective _ ConjClasses.mk_surjective
  have : Fintype (ConjClasses Γ) := Fintype.ofFinite _
  rw [← (toCentral Γ).finrank_eq, e.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- A metrized line, an object of dimension one, has a vector of norm one. -/
theorem exists_norm_eq_one (V : HermitianSpace.{u}) (hV : Module.finrank ℂ V = 1) :
    ∃ v : V, ‖v‖ = 1 := by
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hV
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Every vector of a metrized line is a multiple of a given vector of norm one. -/
theorem exists_smul_eq (V : HermitianSpace.{u}) (hV : Module.finrank ℂ V = 1) {v : V}
    (hv : ‖v‖ = 1) (w : V) : ∃ c : ℂ, c • v = w := by
  obtain ⟨v₀, hv₀, h⟩ := finrank_eq_one_iff'.1 hV
  obtain ⟨a, ha⟩ := h v
  obtain ⟨b, hb⟩ := h w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    rw [← ha, norm_zero] at hv
    exact zero_ne_one hv
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hb]

/-- Any two metrized lines are isomorphic: the groupoid of the metrized lines is connected. -/
theorem nonempty_hom (V W : HermitianSpace.{u}) (hV : Module.finrank ℂ V = 1)
    (hW : Module.finrank ℂ W = 1) : Nonempty (V ⟶ W) := by
  obtain ⟨v, hv⟩ := exists_norm_eq_one V hV
  obtain ⟨w, hw⟩ := exists_norm_eq_one W hW
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hv
    exact zero_ne_one hv
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    exact zero_ne_one hw
  have hbij : ∀ (U : HermitianSpace.{u}) (x : U), Module.finrank ℂ U = 1 → ‖x‖ = 1 → x ≠ 0 →
      Function.Bijective (LinearMap.toSpanSingleton ℂ U x) := fun U x hU hx hx0 =>
    ⟨fun a b hab => smul_left_injective ℂ hx0 hab, fun y => exists_smul_eq U hU hx y⟩
  let eV : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofBijective _ (hbij V v hV hv hv0)
  let eW : ℂ ≃ₗ[ℂ] W := LinearEquiv.ofBijective _ (hbij W w hW hw hw0)
  refine ⟨(⟨eV.symm.trans eW, fun x => ?_⟩ : V ≃ₗᵢ[ℂ] W)⟩
  obtain ⟨a, rfl⟩ := eV.surjective x
  change ‖eW (eV.symm (eV a))‖ = ‖eV a‖
  rw [LinearEquiv.symm_apply_apply]
  change ‖a • w‖ = ‖a • v‖
  rw [norm_smul, norm_smul, hv, hw]

/-- An automorphism of a metrized line is the multiplication by a unique complex number of
modulus one: the automorphism group of a metrized line is the circle group. -/
theorem existsUnique_circle_smul {V : HermitianSpace.{u}} (hV : Module.finrank ℂ V = 1)
    (f : V ⟶ V) : ∃! z : Circle, ∀ v : V, ConcreteCategory.hom f v = (z : ℂ) • v := by
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq_one V hV
  obtain ⟨c, hc⟩ := exists_smul_eq V hV hv₀ (ConcreteCategory.hom f v₀)
  have hcn : ‖c‖ = 1 := by
    have h := norm_hom_apply f v₀
    rw [← hc, norm_smul, hv₀, mul_one] at h
    exact h
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hv₀
    exact zero_ne_one hv₀
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hcn⟩, fun v => ?_, fun z hz => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_smul_eq V hV hv₀ v
    rw [map_smul, ← hc, smul_smul, smul_smul, mul_comm]
  · apply Circle.ext
    have h := hz v₀
    rw [← hc] at h
    exact (smul_left_injective ℂ hv₀0 h).symm

/-- The underlying vector space of an object, as given by the forgetful functor. -/
theorem forget₂_obj (V : HermitianSpace.{u}) :
    (forget₂ HermitianSpace (ModuleCat ℂ)).obj V = ModuleCat.of ℂ V :=
  rfl

/-- The forgetful functor sends a morphism to its underlying map. -/
theorem forget₂_map_apply {V W : HermitianSpace.{u}} (f : V ⟶ W) (v : V) :
    ((forget₂ HermitianSpace (ModuleCat ℂ)).map f).hom v = ConcreteCategory.hom f v :=
  rfl

/-- A linear automorphism of a line that fixes a non-zero vector is the identity. -/
theorem hom_eq_id_of_apply_eq {V : HermitianSpace.{u}} (hV : Module.finrank ℂ V = 1)
    (f : V ⟶ V) {v : V} (hv : v ≠ 0) (h : ConcreteCategory.hom f v = v) : f = 𝟙 V := by
  apply LinearIsometryEquiv.ext
  intro w
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hV w
  change ConcreteCategory.hom f (c • v) = c • v
  rw [map_smul, h]

/-- The invariant section construction: the evaluation at an object of a connected groupoid is
injective on the invariant sections of a functor to the inner product spaces. -/
theorem injective_eval_sections {C : Type v} [Category.{w} C] (F : C ⥤ HermitianSpace.{u})
    (hC : ∀ X Y : C, Nonempty (X ⟶ Y)) (X₀ : C) :
    Function.Injective fun s : ModuleCat.sectionsSubmodule
      (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) => s.1 X₀ := by
  intro s t hst
  apply Subtype.ext
  funext Y
  obtain ⟨f⟩ := hC X₀ Y
  have hs := s.2 f
  have ht := t.2 f
  exact hs.symm.trans ((congrArg _ hst).trans ht)

/-- The invariant sections of a functor on a connected groupoid form an inner product space:
the inner product of two invariant sections, computed at an object, does not depend on the
object. -/
theorem inner_sections_eq {C : Type v} [Category.{w} C] (F : C ⥤ HermitianSpace.{u})
    (hC : ∀ X Y : C, Nonempty (X ⟶ Y))
    (s t : ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) (X Y : C) :
    inner (E := F.obj X) ℂ (s.1 X) (t.1 X) = inner (E := F.obj Y) ℂ (s.1 Y) (t.1 Y) := by
  obtain ⟨f⟩ := hC X Y
  rw [← s.2 f, ← t.2 f]
  exact (inner_hom_apply (F.map f) _ _).symm

/-- The invariant section construction of the source: the invariant sections of a functor from a
connected groupoid to the metrized lines form a space of dimension at most one. -/
theorem finrank_sections_le_one {C : Type v} [Category.{w} C] (F : C ⥤ HermitianSpace.{u})
    (hF : ∀ X, Module.finrank ℂ (F.obj X) = 1) (hC : ∀ X Y : C, Nonempty (X ⟶ Y)) :
    Module.finrank ℂ (ModuleCat.sectionsSubmodule
      (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) ≤ 1 := by
  rcases isEmpty_or_nonempty C with hE | ⟨⟨X₀⟩⟩
  · have : Subsingleton (ModuleCat.sectionsSubmodule
        (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) :=
      ⟨fun s t => Subtype.ext (funext fun Y => isEmptyElim Y)⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1
  · have : Module.Finite ℂ (F.obj X₀) := Module.finite_of_finrank_eq_succ (hF X₀)
    let ev : ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) →ₗ[ℂ]
        F.obj X₀ :=
      { toFun := fun s => s.1 X₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := LinearMap.finrank_le_finrank_of_injective (f := ev)
      (injective_eval_sections F hC X₀)
    rwa [hF X₀] at h

/-- The invariant section construction of the source: the invariant sections of a functor `F`
from a connected groupoid to the metrized lines form a space of dimension one if and only if `F`
has no holonomy, that is, every automorphism acts as the identity. -/
theorem finrank_sections_eq_one_iff {C : Type v} [Category.{w} C] [IsGroupoid C] [Nonempty C]
    (F : C ⥤ HermitianSpace.{u}) (hF : ∀ X, Module.finrank ℂ (F.obj X) = 1)
    (hC : ∀ X Y : C, Nonempty (X ⟶ Y)) :
    Module.finrank ℂ (ModuleCat.sectionsSubmodule
        (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) = 1 ↔
      ∀ (X : C) (f : X ⟶ X), F.map f = 𝟙 (F.obj X) := by
  obtain ⟨X₀⟩ := ‹Nonempty C›
  have hfin : Module.Finite ℂ (F.obj X₀) := Module.finite_of_finrank_eq_succ (hF X₀)
  let ev : ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) →ₗ[ℂ]
      F.obj X₀ :=
    { toFun := fun s => s.1 X₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := injective_eval_sections F hC X₀
  have hfinS : Module.Finite ℂ (ModuleCat.sectionsSubmodule
      (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) := Module.Finite.of_injective ev hev
  constructor
  · intro h X f
    obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (h ▸ Nat.one_pos)
    have hsX : s.1 X ≠ 0 := by
      intro h0
      apply hs
      apply Subtype.ext
      funext Y
      obtain ⟨g⟩ := hC X Y
      have hg := s.2 g
      change ConcreteCategory.hom (F.map g) (s.1 X) = s.1 Y at hg
      rw [h0, map_zero] at hg
      exact hg.symm
    exact hom_eq_id_of_apply_eq (hF X) (F.map f) hsX (s.2 f)
  · intro h
    refine le_antisymm (finrank_sections_le_one F hF hC) ?_
    obtain ⟨v₀, hv₀, -⟩ := finrank_eq_one_iff'.1 (hF X₀)
    have hind : ∀ {Y : C} (f g : X₀ ⟶ Y), F.map f = F.map g := by
      intro Y f g
      have h1 := h X₀ (f ≫ inv g)
      rw [F.map_comp] at h1
      have h2 : F.map f = (F.map f ≫ F.map (inv g)) ≫ F.map g := by
        rw [Category.assoc, ← F.map_comp, IsIso.inv_hom_id, F.map_id, Category.comp_id]
      rw [h2, h1, Category.id_comp]
    let s : ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) :=
      ⟨fun Y => ConcreteCategory.hom (F.map (hC X₀ Y).some) v₀, fun {Y Z} g => by
        change ConcreteCategory.hom (F.map g) (ConcreteCategory.hom (F.map (hC X₀ Y).some) v₀) =
          ConcreteCategory.hom (F.map (hC X₀ Z).some) v₀
        rw [← hind ((hC X₀ Y).some ≫ g) (hC X₀ Z).some, F.map_comp]
        rfl⟩
    have hs : s ≠ 0 := by
      intro h0
      have h1 : ConcreteCategory.hom (F.map (hC X₀ X₀).some) v₀ = 0 :=
        congrFun (congrArg Subtype.val h0) X₀
      rw [h X₀ (hC X₀ X₀).some] at h1
      exact hv₀ h1
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.2 ⟨s, hs⟩)

end HermitianSpace

end FiniteGauge
