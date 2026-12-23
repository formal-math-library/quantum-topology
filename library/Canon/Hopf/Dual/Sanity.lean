/-
Tests for the dual of a finite free bialgebra or Hopf algebra.
-/
import Canon.Hopf.Dual
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the dual Hopf algebra

* The dual algebra `Hopf.Dual`: the product is the transpose of the coproduct and the unit is
  the counit; the dual of a monoid algebra is the algebra of functions on the monoid; the dual of
  Sweedler's Hopf algebra is not commutative, which fixes the order of the two factors.
* The pairing of `H* ⊗ H*` with `H ⊗ H`: its value on pure tensors, and bijectivity for finite
  free modules.
* The coproduct `Hopf.Dual.comul`: the formula `⟨Δ f, x ⊗ y⟩ = f (x * y)`, which determines it;
  structure constants; matrix algebras, function algebras, monoid algebras and Sweedler's
  algebra; coassociativity, group-like and primitive elements, compatibility with products.
* The counit `Hopf.Dual.counit`: values, the counit laws, uniqueness, multiplicativity.
* The antipode `Hopf.Dual.antipode`: values on group algebras and on Sweedler's algebra, where
  its square is not the identity; the antipode laws, which determine it; it reverses products
  and coproducts, preserves unit and counit, and is bijective when the antipode of `H` is.
* Biduality: evaluation `H → H**` is a bijection that respects products, units, coproducts,
  counits and antipodes.
-/

namespace Hopf.DualSanity

open TensorProduct

/-! ### The dual algebra -/

section Algebra

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- The dual is Mathlib's convolution algebra of linear forms. -/
theorem dual_eq_withConv : Dual R C = WithConv (C →ₗ[R] R) := rfl

variable [Coalgebra R C]

/-- The product of the dual of a coalgebra is the transpose of the coproduct:
`(f * g) x = ⟨f ⊗ g, Δ x⟩`. No finiteness is needed. -/
theorem mul_apply_eq_dualDistrib_comul (f g : Dual R C) (x : C) :
    (f * g) x = Dual.dualDistrib R C (f ⊗ₜ g) (Coalgebra.comul x) :=
  Dual.mul_apply_eq_dualDistrib f g x

/-- The product of the dual in Sweedler's notation: if `Δ x = ∑ aᵢ ⊗ bᵢ` then
`(f * g) x = ∑ f aᵢ * g bᵢ`, with the factors in this order. -/
theorem mul_apply_of_comul_eq {ι : Type*} (f g : Dual R C) (x : C) (s : Finset ι) (a b : ι → C)
    (hx : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    (f * g) x = ∑ i ∈ s, f (a i) * g (b i) :=
  Dual.mul_apply f g s a b hx

/-- The unit of the dual of a coalgebra is the counit. -/
theorem one_apply_eq_counit (x : C) : (1 : Dual R C) x = Coalgebra.counit (R := R) x := rfl

/-- The scalar `c` of the dual algebra is the form `c • ε`. -/
theorem algebraMap_apply_eq (c : R) (x : C) :
    algebraMap R (Dual R C) c x = c * Coalgebra.counit (R := R) x := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end Algebra

section MonoidAlgebra

variable {R G : Type*} [CommSemiring R]

/-- In the dual of a monoid algebra, products are computed pointwise on the elements of the
monoid, because these are group-like. -/
theorem mul_single (f g : Dual R (MonoidAlgebra R G)) (x : G) :
    (f * g) (MonoidAlgebra.single x 1) =
      f (MonoidAlgebra.single x 1) * g (MonoidAlgebra.single x 1) := by
  rw [Dual.mul_apply f g {()} (fun _ => MonoidAlgebra.single x 1)
    (fun _ => MonoidAlgebra.single x 1) (by simp)]
  simp

/-- The unit of the dual of a monoid algebra takes the value `1` on every element of the
monoid. -/
theorem one_single (x : G) : (1 : Dual R (MonoidAlgebra R G)) (MonoidAlgebra.single x 1) = 1 := by
  rw [Dual.one_apply, MonoidAlgebra.counit_single]
  simp

/-- The dual of the monoid algebra `R[G]` is the algebra of all functions `G → R` with pointwise
operations: a form goes to its values on the elements of `G`. -/
noncomputable def funEquiv (R G : Type*) [CommSemiring R] :
    Dual R (MonoidAlgebra R G) ≃ₐ[R] (G → R) :=
  AlgEquiv.ofLinearEquiv
    ((Dual.linearEquiv R (MonoidAlgebra R G)).trans ((MonoidAlgebra.basis G R).constr R).symm)
    (funext fun x => one_single x) (fun f g => funext fun x => mul_single f g x)

/-- The function of a form on `R[G]` lists its values on `G`. -/
theorem funEquiv_apply (f : Dual R (MonoidAlgebra R G)) (x : G) :
    funEquiv R G f x = f (MonoidAlgebra.single x 1) := rfl

/-- The dual of a monoid algebra is commutative, even if the monoid is not. -/
theorem mul_comm_monoidAlgebra (f g : Dual R (MonoidAlgebra R G)) : f * g = g * f :=
  (funEquiv R G).injective (by rw [map_mul, map_mul, mul_comm])

end MonoidAlgebra

section SweedlerAlgebra

variable {R : Type*} [CommRing R]

/-- In the dual of Sweedler's Hopf algebra, where `Δ x = x ⊗ g + 1 ⊗ x`, the value of a product
at `x` is `f x * f' g + f 1 * f' x`: the first factor meets the first leg of the coproduct. -/
theorem mul_apply_sweedler_x (f f' : Dual R (Sweedler R)) :
    (f * f') Sweedler.x = f Sweedler.x * f' Sweedler.g + f 1 * f' Sweedler.x := by
  rw [Dual.mul_apply f f' Finset.univ ![Sweedler.x, 1] ![Sweedler.g, Sweedler.x]
    (by simp [Fin.sum_univ_two])]
  simp [Fin.sum_univ_two]

/-- The dual of Sweedler's Hopf algebra is not commutative: the coordinate forms along `x` and
along `g` do not commute. -/
theorem mul_sweedler_not_comm [Nontrivial R] :
    (Dual.linearEquiv R (Sweedler R)).symm Sweedler.coeffXLin *
        (Dual.linearEquiv R (Sweedler R)).symm Sweedler.coeffGLin ≠
      (Dual.linearEquiv R (Sweedler R)).symm Sweedler.coeffGLin *
        (Dual.linearEquiv R (Sweedler R)).symm Sweedler.coeffXLin := by
  intro h
  have h2 := congrArg (fun f : Dual R (Sweedler R) => f Sweedler.x) h
  simp only [mul_apply_sweedler_x] at h2
  simp at h2

end SweedlerAlgebra

/-! ### The pairing of `H* ⊗ H*` with `H ⊗ H` -/

section Pairing

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]

/-- The pairing on pure tensors: `⟨f ⊗ g, x ⊗ y⟩ = f x * g y`, first with first. -/
theorem dualDistrib_tmul_tmul (f g : Dual R H) (x y : H) :
    Dual.dualDistrib R H (f ⊗ₜ g) (x ⊗ₜ y) = f x * g y := rfl

/-- The pairing is Mathlib's `TensorProduct.dualDistrib` on the underlying linear forms. -/
theorem dualDistrib_eq_tensorProduct_dualDistrib (f g : Dual R H) :
    Dual.dualDistrib R H (f ⊗ₜ g) =
      TensorProduct.dualDistrib R H H (Dual.linearEquiv R H f ⊗ₜ Dual.linearEquiv R H g) := rfl

/-- For a finite free module the pairing identifies `H* ⊗ H*` with `(H ⊗ H)*`. -/
theorem dualDistrib_bijective [Module.Free R H] [Module.Finite R H] :
    Function.Bijective (Dual.dualDistrib R H) :=
  (Dual.dualDistribEquiv R H).bijective

/-- The isomorphism `H* ⊗ H* ≃ (H ⊗ H)*` used for the coproduct is this pairing. -/
theorem dualDistribEquiv_eq_dualDistrib [Module.Free R H] [Module.Finite R H]
    (t : Dual R H ⊗[R] Dual R H) (u : H ⊗[R] H) :
    Dual.dualDistribEquiv R H t u = Dual.dualDistrib R H t u := rfl

end Pairing

/-! ### The coproduct -/

section Comul

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- The coproduct of the dual is the transpose of the product: `⟨Δ f, x ⊗ y⟩ = f (x * y)`. -/
theorem dualDistrib_comul_tmul (f : Dual R H) (x y : H) :
    Dual.dualDistrib R H (Dual.comul R H f) (x ⊗ₜ y) = f (x * y) :=
  Dual.dualDistrib_comul_tmul R H f x y

/-- The coproduct of `f` is the only element of `H* ⊗ H*` whose pairing with `x ⊗ y` is
`f (x * y)` for all `x` and `y`. -/
theorem comul_eq_iff_forall (f : Dual R H) (t : Dual R H ⊗[R] Dual R H) :
    Dual.comul R H f = t ↔ ∀ x y, Dual.dualDistrib R H t (x ⊗ₜ y) = f (x * y) :=
  Dual.comul_eq_iff R H f t

/-- Sweedler's notation for the dual: if `Δ f = ∑ aᵢ ⊗ bᵢ` then `f (x * y) = ∑ aᵢ x * bᵢ y`. -/
theorem apply_mul_of_comul_eq {ι : Type*} (f : Dual R H) (s : Finset ι) (a b : ι → Dual R H)
    (hf : Dual.comul R H f = ∑ i ∈ s, a i ⊗ₜ[R] b i) (x y : H) :
    f (x * y) = ∑ i ∈ s, a i x * b i y := by
  rw [← Dual.dualDistrib_comul_tmul, hf, map_sum, LinearMap.sum_apply]
  rfl

/-- Structure constants: if `bᵢ * bⱼ = ∑ aᵢⱼₖ bₖ` for a basis `b` of `H`, then the coproduct of
the `k`-th coordinate form is `∑ aᵢⱼₖ bᵢ* ⊗ bⱼ*`. -/
theorem comul_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R H)
    (a : ι → ι → ι → R) (ha : ∀ i j, b i * b j = ∑ k, a i j k • b k) (k : ι) :
    Dual.comul R H ((Dual.linearEquiv R H).symm (b.coord k)) =
      ∑ i, ∑ j, a i j k •
        ((Dual.linearEquiv R H).symm (b.coord i) ⊗ₜ[R]
          (Dual.linearEquiv R H).symm (b.coord j)) := by
  rw [Dual.comul_eq_iff]
  have key : Dual.dualDistrib R H (∑ i, ∑ j, a i j k •
        ((Dual.linearEquiv R H).symm (b.coord i) ⊗ₜ[R]
          (Dual.linearEquiv R H).symm (b.coord j))) =
      b.coord k ∘ₗ LinearMap.mul' R H := by
    refine (b.tensorProduct b).ext fun p => ?_
    obtain ⟨i', j'⟩ := p
    rw [Module.Basis.tensorProduct_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Dual.dualDistrib_tmul, Dual.linearEquiv_symm_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, ha,
      Finsupp.single_apply, smul_eq_mul]
    simp [Finset.sum_ite_eq]
  intro x y
  rw [key]
  rfl

/-- The group-like elements of the dual are the multiplicative forms:
`Δ f = f ⊗ f` exactly when `f (x * y) = f x * f y` for all `x` and `y`. -/
theorem comul_eq_tmul_self_iff (f : Dual R H) :
    Dual.comul R H f = f ⊗ₜ f ↔ ∀ x y, f (x * y) = f x * f y := by
  rw [Dual.comul_eq_iff]
  exact forall₂_congr fun x y => eq_comm

/-- The coproduct of the dual is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc R (Dual R H) (Dual R H) (Dual R H)).toLinearMap ∘ₗ
        (Dual.comul R H).rTensor (Dual R H) ∘ₗ Dual.comul R H =
      (Dual.comul R H).lTensor (Dual R H) ∘ₗ Dual.comul R H :=
  Dual.comul_coassoc R H

/-- The dual of a commutative algebra is cocommutative. -/
theorem comm_comul_of_commSemiring {H : Type*} [CommSemiring H] [Algebra R H] [Module.Free R H]
    [Module.Finite R H] (f : Dual R H) :
    TensorProduct.comm R (Dual R H) (Dual R H) (Dual.comul R H f) = Dual.comul R H f := by
  symm
  rw [Dual.comul_eq_iff]
  intro x y
  rw [Dual.dualDistrib_comm_tmul, Dual.dualDistrib_comul_tmul, mul_comm]

end Comul

section Matrix

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- The dual of the matrix algebra is the matrix coalgebra: the coproduct of the entry form
`eᵢⱼ*` is `∑ₖ eᵢₖ* ⊗ eₖⱼ*`, with the inner index running from left to right. -/
theorem comul_matrix_entry (i j : n) :
    Dual.comul R (Matrix n n R) ((Dual.linearEquiv R _).symm (Matrix.entryLinearMap R R i j)) =
      ∑ k, (Dual.linearEquiv R _).symm (Matrix.entryLinearMap R R i k) ⊗ₜ[R]
        (Dual.linearEquiv R _).symm (Matrix.entryLinearMap R R k j) := by
  rw [Dual.comul_eq_iff]
  intro x y
  simp [Matrix.mul_apply]

/-- The dual of the algebra of rational `2 × 2` matrices is not cocommutative: the flip moves
the coproduct of the entry form `e₀₁*`. -/
theorem comm_comul_matrix_ne :
    TensorProduct.comm ℚ _ _ (Dual.comul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        ((Dual.linearEquiv ℚ _).symm (Matrix.entryLinearMap ℚ ℚ 0 1))) ≠
      Dual.comul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        ((Dual.linearEquiv ℚ _).symm (Matrix.entryLinearMap ℚ ℚ 0 1)) := by
  intro h
  have h2 := congrArg (fun t => Dual.dualDistrib ℚ (Matrix (Fin 2) (Fin 2) ℚ) t
    (Matrix.single 0 0 1 ⊗ₜ Matrix.single 0 1 1)) h
  simp only [Dual.dualDistrib_comm_tmul, Dual.dualDistrib_comul_tmul] at h2
  simp at h2

/-- The counit of the dual of the matrix algebra is the trace of the matrix coalgebra: it is the
sum of the values on the diagonal matrix units, `ε f = ∑ᵢ f eᵢᵢ`, so that `ε eᵢⱼ* = δᵢⱼ`. -/
theorem counit_matrix (f : Dual R (Matrix n n R)) :
    Dual.counit R (Matrix n n R) f = ∑ i, f (Matrix.single i i 1) := by
  rw [Dual.counit_apply, ← map_sum]
  congr 1
  ext a b
  simp [Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply, ite_and]

end Matrix

section Functions

variable {R G : Type*} [CommSemiring R] [Finite G]

/-- In the dual of the algebra of functions on a finite set `G`, evaluation at a point `x` is
group-like: `Δ evₓ = evₓ ⊗ evₓ`. These evaluations are the basis `G` of the monoid algebra. -/
theorem comul_proj (x : G) :
    Dual.comul R (G → R) ((Dual.linearEquiv R _).symm (LinearMap.proj x)) =
      (Dual.linearEquiv R _).symm (LinearMap.proj x) ⊗ₜ[R]
        (Dual.linearEquiv R _).symm (LinearMap.proj x) := by
  rw [Dual.comul_eq_iff]
  intro a b
  simp

omit [Finite G] in
/-- The counit of the dual of a function algebra is `1` on every evaluation. -/
theorem counit_proj (x : G) :
    Dual.counit R (G → R) ((Dual.linearEquiv R _).symm (LinearMap.proj x)) = 1 := by
  simp

end Functions

section MonoidAlgebraCoalgebra

variable {R G : Type*} [CommSemiring R]

/-- On the dual of the monoid algebra of a finite monoid, that is on the functions on the
monoid, the coproduct is `Δ f (x, y) = f (x * y)`. -/
theorem comul_single_tmul_single [Monoid G] [Finite G] (f : Dual R (MonoidAlgebra R G))
    (x y : G) :
    Dual.dualDistrib R _ (Dual.comul R (MonoidAlgebra R G) f)
        (MonoidAlgebra.single x 1 ⊗ₜ MonoidAlgebra.single y 1) =
      f (MonoidAlgebra.single (x * y) 1) := by
  rw [Dual.dualDistrib_comul_tmul, MonoidAlgebra.single_mul_single, mul_one]

/-- On the functions on a monoid the counit is evaluation at the neutral element. -/
theorem counit_monoidAlgebra [Monoid G] (f : Dual R (MonoidAlgebra R G)) :
    Dual.counit R (MonoidAlgebra R G) f = f (MonoidAlgebra.single 1 1) := rfl

end MonoidAlgebraCoalgebra

/-- On the functions on a group the antipode is `(S f) x = f x⁻¹`. -/
theorem antipode_single {R G : Type*} [CommSemiring R] [Group G]
    (f : Dual R (MonoidAlgebra R G)) (x : G) :
    Dual.antipode R (MonoidAlgebra R G) f (MonoidAlgebra.single x 1) =
      f (MonoidAlgebra.single x⁻¹ 1) := by
  rw [Dual.antipode_apply, MonoidAlgebra.antipode_single]
  simp

section SweedlerCoalgebra

variable {R : Type*} [CommRing R]

/-- The coproduct of the coordinate form `x*` of Sweedler's Hopf algebra, read off from the
multiplication table: `Δ x* = 1* ⊗ x* + x* ⊗ 1* + g* ⊗ (g x)* - (g x)* ⊗ g*`. -/
theorem comul_sweedler_coeffX :
    Dual.comul R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffXLin) =
      (Dual.linearEquiv R _).symm Sweedler.coeffOneLin ⊗ₜ[R]
          (Dual.linearEquiv R _).symm Sweedler.coeffXLin +
        (Dual.linearEquiv R _).symm Sweedler.coeffXLin ⊗ₜ[R]
          (Dual.linearEquiv R _).symm Sweedler.coeffOneLin +
        (Dual.linearEquiv R _).symm Sweedler.coeffGLin ⊗ₜ[R]
          (Dual.linearEquiv R _).symm Sweedler.coeffGXLin -
        (Dual.linearEquiv R _).symm Sweedler.coeffGXLin ⊗ₜ[R]
          (Dual.linearEquiv R _).symm Sweedler.coeffGLin := by
  rw [Dual.comul_eq_iff]
  intro a b
  simp [sub_eq_add_neg]

/-- The counit of the dual of Sweedler's Hopf algebra vanishes on the coordinate form `x*`. -/
theorem counit_sweedler_coeffX :
    Dual.counit R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffXLin) = 0 := by
  simp

/-- The counit of the dual of Sweedler's Hopf algebra is `1` on the coordinate form `1*`. -/
theorem counit_sweedler_coeffOne :
    Dual.counit R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffOneLin) = 1 := by
  simp

/-- The antipode of the dual of Sweedler's Hopf algebra sends `x*` to `-(g x)*`, because
`S (g x) = -x`. -/
theorem antipode_sweedler_coeffX :
    Dual.antipode R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffXLin) =
      -(Dual.linearEquiv R _).symm Sweedler.coeffGXLin := by
  refine Dual.ext fun a => ?_
  rw [Dual.antipode_apply]
  simp [Sweedler.antipode_apply]

/-- The antipode of the dual of Sweedler's Hopf algebra sends `(g x)*` to `x*`, because
`S x = g x`. -/
theorem antipode_sweedler_coeffGX :
    Dual.antipode R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffGXLin) =
      (Dual.linearEquiv R _).symm Sweedler.coeffXLin := by
  refine Dual.ext fun a => ?_
  rw [Dual.antipode_apply]
  simp [Sweedler.antipode_apply]

/-- The square of the antipode of the dual of Sweedler's Hopf algebra negates `x*`, so it is not
the identity when `2 ≠ 0`. -/
theorem antipode_antipode_sweedler_coeffX :
    Dual.antipode R (Sweedler R)
        (Dual.antipode R (Sweedler R) ((Dual.linearEquiv R _).symm Sweedler.coeffXLin)) =
      -(Dual.linearEquiv R _).symm Sweedler.coeffXLin := by
  rw [antipode_sweedler_coeffX, map_neg, antipode_sweedler_coeffGX]

end SweedlerCoalgebra

/-! ### The counit -/

section Counit

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- Left counit law: `∑ ε f₁ • f₂ = f`. -/
theorem lid_rTensor_counit_comul (f : Dual R H) :
    TensorProduct.lid R (Dual R H)
      ((Dual.counit R H).rTensor (Dual R H) (Dual.comul R H f)) = f :=
  Dual.lid_rTensor_counit_comul R H f

/-- Right counit law: `∑ ε f₂ • f₁ = f`. -/
theorem rid_lTensor_counit_comul (f : Dual R H) :
    TensorProduct.rid R (Dual R H)
      ((Dual.counit R H).lTensor (Dual R H) (Dual.comul R H f)) = f :=
  Dual.rid_lTensor_counit_comul R H f

/-- The counit is the only linear form on the dual that satisfies the left counit law for the
coproduct. -/
theorem counit_unique (e : Dual R H →ₗ[R] R)
    (he : ∀ f, TensorProduct.lid R (Dual R H) (e.rTensor (Dual R H) (Dual.comul R H f)) = f) :
    e = Dual.counit R H := by
  have key : ∀ t : Dual R H ⊗[R] Dual R H,
      Dual.counit R H (TensorProduct.lid R (Dual R H) (e.rTensor (Dual R H) t)) =
        e (TensorProduct.rid R (Dual R H) ((Dual.counit R H).lTensor (Dual R H) t)) := by
    intro t
    induction t with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine LinearMap.ext fun f => ?_
  have h := key (Dual.comul R H f)
  rw [he, Dual.rid_lTensor_counit_comul] at h
  exact h.symm

end Counit

/-! ### The dual of a bialgebra -/

section Bialgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The counit of the dual of a bialgebra sends the unit to `1`. -/
theorem counit_one : Dual.counit R H 1 = 1 := Dual.counit_one R H

/-- The counit of the dual of a bialgebra is multiplicative. -/
theorem counit_mul (f g : Dual R H) :
    Dual.counit R H (f * g) = Dual.counit R H f * Dual.counit R H g := Dual.counit_mul R H f g

variable [Module.Free R H] [Module.Finite R H]

/-- The coproduct of the dual of a bialgebra sends the unit to `1 ⊗ 1`. -/
theorem comul_one : Dual.comul R H 1 = 1 := Dual.comul_one R H

/-- The coproduct of the dual of a bialgebra is multiplicative. -/
theorem comul_mul (f g : Dual R H) :
    Dual.comul R H (f * g) = Dual.comul R H f * Dual.comul R H g := Dual.comul_mul R H f g

/-- The primitive elements of the dual of a bialgebra are the derivations with respect to the
counit: `Δ f = f ⊗ 1 + 1 ⊗ f` exactly when `f (x * y) = f x * ε y + ε x * f y`. -/
theorem comul_eq_primitive_iff (f : Dual R H) :
    Dual.comul R H f = f ⊗ₜ 1 + 1 ⊗ₜ f ↔
      ∀ x y, f (x * y) =
        f x * Coalgebra.counit (R := R) y + Coalgebra.counit (R := R) x * f y := by
  rw [Dual.comul_eq_iff]
  refine forall₂_congr fun x y => ?_
  rw [map_add, LinearMap.add_apply, Dual.dualDistrib_tmul, Dual.dualDistrib_tmul,
    Dual.one_apply, Dual.one_apply, eq_comm]

end Bialgebra

/-! ### The antipode -/

section HopfAlgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The antipode of the dual is the transpose of the antipode: `(S f) x = f (S x)`. -/
theorem antipode_apply (f : Dual R H) (x : H) :
    Dual.antipode R H f x = f (HopfAlgebra.antipode R x) := rfl

/-- The antipode of the dual fixes the unit. -/
theorem antipode_one : Dual.antipode R H 1 = 1 := by
  refine Dual.ext fun x => ?_
  rw [Dual.antipode_apply, Dual.one_apply, Dual.one_apply, HopfAlgebra.counit_antipode]

variable [Module.Free R H] [Module.Finite R H]

/-- First antipode law: `∑ S f₁ * f₂ = ε f • 1`. -/
theorem mul_antipode_rTensor_comul (f : Dual R H) :
    LinearMap.mul' R (Dual R H) ((Dual.antipode R H).rTensor (Dual R H) (Dual.comul R H f)) =
      Dual.counit R H f • 1 := by
  have h := congrArg (fun φ => φ f) (Dual.mul_antipode_rTensor_comul R H)
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-- Second antipode law: `∑ f₁ * S f₂ = ε f • 1`. -/
theorem mul_antipode_lTensor_comul (f : Dual R H) :
    LinearMap.mul' R (Dual R H) ((Dual.antipode R H).lTensor (Dual R H) (Dual.comul R H f)) =
      Dual.counit R H f • 1 := by
  have h := congrArg (fun φ => φ f) (Dual.mul_antipode_lTensor_comul R H)
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-- The antipode of the dual reverses products. -/
theorem antipode_mul (f g : Dual R H) :
    Dual.antipode R H (f * g) = Dual.antipode R H g * Dual.antipode R H f :=
  HopfAlgebra.antipode_mul_antidistrib (R := R) (A := Dual R H) f g

/-- The antipode of the dual reverses coproducts: `Δ (S f) = ∑ S f₂ ⊗ S f₁`. -/
theorem comul_antipode (f : Dual R H) :
    Dual.comul R H (Dual.antipode R H f) =
      TensorProduct.map (Dual.antipode R H) (Dual.antipode R H)
        (TensorProduct.comm R (Dual R H) (Dual R H) (Dual.comul R H f)) :=
  Hopf.comul_antipode (R := R) (C := Dual R H) f

omit [Module.Free R H] [Module.Finite R H] in
/-- The antipode of the dual preserves the counit: `ε (S f) = ε f`. -/
theorem counit_antipode (f : Dual R H) :
    Dual.counit R H (Dual.antipode R H f) = Dual.counit R H f := by
  rw [Dual.counit_apply, Dual.counit_apply, Dual.antipode_apply, HopfAlgebra.antipode_one]

/-- The antipode of the dual is the only linear map that satisfies the first antipode law:
if `∑ T f₁ * f₂ = ε f • 1` for all `f`, then `T` is the antipode. -/
theorem antipode_unique (T : Dual R H →ₗ[R] Dual R H)
    (hT : ∀ f, LinearMap.mul' R (Dual R H) (T.rTensor (Dual R H) (Dual.comul R H f)) =
      Dual.counit R H f • 1) :
    T = Dual.antipode R H := by
  have h1 : WithConv.toConv T * WithConv.toConv (LinearMap.id : Dual R H →ₗ[R] Dual R H) = 1 := by
    refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
    rw [LinearMap.convMul_def]
    exact (hT f).trans (Algebra.algebraMap_eq_smul_one (Dual.counit R H f)).symm
  exact WithConv.toConv_injective
    (left_inv_eq_right_inv h1 (LinearMap.id_mul_antipode (R := R) (C := Dual R H)))

end HopfAlgebra

/-- The antipode of the dual is bijective as soon as the antipode of `H` is. -/
theorem antipode_bijective {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (h : Function.Bijective (HopfAlgebra.antipode R : H → H)) :
    Function.Bijective (Dual.antipode R H) := by
  refine ⟨fun f g hfg => Dual.ext fun x => ?_, fun g => ?_⟩
  · obtain ⟨y, rfl⟩ := h.2 x
    exact congrArg (fun φ : Dual R H => φ y) hfg
  · refine ⟨(Dual.linearEquiv R H).symm ((Dual.linearEquiv R H g) ∘ₗ
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) h).symm : H →ₗ[R] H)), Dual.ext fun x => ?_⟩
    rw [Dual.antipode_apply]
    exact congrArg g ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) h).symm_apply_apply x)

/-! ### Biduality -/

section Bidual

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- Evaluation at `x`, an element of the dual of the dual. -/
noncomputable def eval (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    [Module.Free R H] [Module.Finite R H] (x : H) : Dual R (Dual R H) :=
  (Dual.linearEquiv R (Dual R H)).symm (LinearMap.applyₗ x ∘ₗ (Dual.linearEquiv R H).toLinearMap)

/-- Evaluation at `x` sends `f` to `f x`. -/
theorem eval_apply (x : H) (f : Dual R H) : eval R x f = f x := rfl

/-- Evaluation at `1` is the unit of the double dual. -/
theorem eval_one : eval R (1 : H) = 1 := rfl

/-- Pairing `evₓ ⊗ ev_y` with `t` is pairing `t` with `x ⊗ y`. -/
theorem dualDistrib_eval_tmul_eval (x y : H) (t : Dual R H ⊗[R] Dual R H) :
    Dual.dualDistrib R (Dual R H) (eval R x ⊗ₜ eval R y) t =
      Dual.dualDistrib R H t (x ⊗ₜ y) := by
  induction t with
  | zero => simp
  | tmul a b => rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Evaluation is multiplicative: the product of the double dual, which is transposed from the
coproduct of the dual, is the product of `H` in the same order. -/
theorem eval_mul (x y : H) : eval R (x * y) = eval R x * eval R y := by
  refine Dual.ext fun f => ?_
  rw [Dual.mul_apply_eq_dualDistrib, dualDistrib_eval_tmul_eval]
  exact (Dual.dualDistrib_comul_tmul R H f x y).symm

/-- Evaluation identifies a finite free algebra with its double dual. -/
theorem eval_bijective : Function.Bijective (eval R : H → Dual R (Dual R H)) := by
  have h : (eval R : H → Dual R (Dual R H)) =
      (Dual.linearEquiv R (Dual R H)).symm ∘ (Dual.linearEquiv R H).dualMap ∘
        Module.Dual.eval R H := by
    funext x
    rfl
  rw [h]
  exact (LinearEquiv.bijective _).comp
    ((LinearEquiv.bijective (Dual.linearEquiv R H).dualMap).comp
      (Module.bijective_dual_eval R H))

/-- The double dual of the rational `2 × 2` matrices is not commutative. -/
theorem bidual_matrix_not_comm :
    eval ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) * eval ℚ (Matrix.single 1 0 1) ≠
      eval ℚ (Matrix.single 1 0 1) * eval ℚ (Matrix.single 0 1 1) := by
  rw [← eval_mul, ← eval_mul]
  intro h
  have h2 := DFunLike.congr_fun h ((Dual.linearEquiv ℚ _).symm (Matrix.entryLinearMap ℚ ℚ 0 0))
  rw [eval_apply, eval_apply] at h2
  simp at h2

end Bidual

section BidualBialgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- The coproduct of the double dual is the coproduct of `H`: if `Δ x = ∑ aᵢ ⊗ bᵢ` then
`Δ evₓ = ∑ ev_{aᵢ} ⊗ ev_{bᵢ}`. -/
theorem comul_eval {ι : Type*} (x : H) (s : Finset ι) (a b : ι → H)
    (hx : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    Dual.comul R (Dual R H) (eval R x) = ∑ i ∈ s, eval R (a i) ⊗ₜ[R] eval R (b i) := by
  rw [Dual.comul_eq_iff]
  intro f g
  rw [map_sum, LinearMap.sum_apply]
  simp only [Dual.dualDistrib_tmul, eval_apply]
  exact (Dual.mul_apply f g s a b hx).symm

/-- The counit of the double dual is the counit of `H`. -/
theorem counit_eval (x : H) :
    Dual.counit R (Dual R H) (eval R x) = Coalgebra.counit (R := R) x := rfl

end BidualBialgebra

/-- The antipode of the double dual is the antipode of `H`. -/
theorem antipode_eval {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [Module.Free R H] [Module.Finite R H] (x : H) :
    Dual.antipode R (Dual R H) (eval R x) = eval R (HopfAlgebra.antipode R x) := rfl

end Hopf.DualSanity
