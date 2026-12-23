/-
Tests of the monoidal structure and the braiding of topologically free modules.
-/
import Canon.Hadic.ModuleCategory
import Canon.Hadic.Bialgebra.Sanity
import Canon.Hadic.Module.Sanity
import Canon.Hadic.Quasitriangular.Sanity
import Canon.Lemmas.Hadic.AffineMonoid
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hadic.FunctionMonoid
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.ModuleRestrict
import Canon.Lemmas.QuantumGroup.UhHopf
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `Canon.Hadic.ModuleCategory`

The constraints of `monoidalStruct` are computed on pure tensors and satisfy the laws of a
monoidal category: naturality, the pentagon and the triangle; the modules over the
Drinfeld–Jimbo algebra `U_h(𝔤)` are an example.  The braiding morphism is computed for a pure
tensor `R`, is natural in both modules, is the exchange of factors for `R = 1` and a
cocommutative coproduct, and vanishes when `R` does not intertwine the coproduct with its
opposite.  For a universal R-matrix the braiding morphisms are isomorphisms, satisfy the two
hexagon identities, so that they are the braiding of a braided monoidal category, and satisfy
the Yang–Baxter equation.  An example with `R ≠ 1`: on the polynomial algebra `k⟦X⟧[T]` with
`T` primitive and `R = exp (h T ⊗̂ T)`, the braiding of the modules of rank one on which `T`
acts by `a` and by `b` is `exp (h a b)` times the exchange of the factors; it is not the
exchange of the factors and it is not a symmetry.  There every element of the completed tensor
square intertwines the coproduct with its opposite, and the braiding morphism of `T ⊗̂ 1` is `a`
times the exchange of the factors in degree `0`, that of `1 ⊗̂ T` is `b` times it: the first
factor of `R` acts on the first module.  The modules of rank one multiply as the
characters do, the first factor of the coproduct acting on the first module; for the
coordinate ring of the monoid of affine maps of the line, whose coproduct is not
cocommutative, the tensor product of two points is their product in the monoid.  Over the
monoid algebra `k⟦X⟧[G]` the elements of `G` act on a tensor product diagonally and on the unit
module by the identity, as the group-like elements of every bialgebra do, and the tensor
product of two characters of `G` is their product.  For bases of `V` and of `W` the pure
tensors of the basis vectors are a topological basis of the module of the tensor product,
which is the completed tensor product of the modules `V[[h]]` and `W[[h]]`.

The functions on a finite monoid `G`, with the coproduct `Δ f = ∑ f (x y) δ_x ⊗̂ δ_y` and the
counit `f ↦ f 1`, are a bialgebra: on a tensor product of two of its modules the indicator
function of `g` acts by the sum of the `δ_x ⊗ δ_y` with `x y = g`, and the tensor product of the
points `g` and `g'` is the point `g g'`.  The functor that forgets the action is a fibre functor:
it is faithful and monoidal, and it carries the tensor product and the unit to those of the
topologically free `k⟦X⟧`-modules.
-/

namespace Hadic.ModuleCategorySanity

open PowerSeries CategoryTheory
open scoped TensorProduct

universe u

/-! ### The monoidal structure -/

section Monoidal

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  (h : IsBialgebra k Δ ε)

/-- The tensor product of two modules is the module `(V ⊗ W)[[h]]` with the action through
the coproduct. -/
theorem monoidalStruct_tensorObj (M N : TopologicallyFreeModule k A) :
    (TopologicallyFreeModule.monoidalStruct h).tensorObj M N =
      TopologicallyFreeModule.tensorObj Δ M N :=
  rfl

/-- In the unit module an element acts by the scalar series that is its counit. -/
theorem coeff_monoidalStruct_tensorUnit_ρ (a : A) (n : ℕ) :
    coeff n (FormalSeries.toPowerSeries
        ((TopologicallyFreeModule.monoidalStruct h).tensorUnit.ρ a)) =
      algebraMap k (Module.End k k) (coeff n (ε a)) := by
  change coeff n (FormalSeries.toPowerSeries
    (algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (ε a))) = _
  rw [FormalSeries.algebraMap_apply, coeff_map]

/-- The tensor product `id ⊗ f` of morphisms: in each degree the coefficient of `f` acts on
the second factor. -/
theorem monoidalStruct_whiskerLeft_apply (M : TopologicallyFreeModule k A)
    {N N' : TopologicallyFreeModule k A} (f : N ⟶ N') (n : ℕ) (v : M.V) (w : N.V) :
    ((TopologicallyFreeModule.monoidalStruct h).whiskerLeft M f).1 n (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] f.1 n w :=
  rfl

/-- The tensor product `f ⊗ id` of morphisms: in each degree the coefficient of `f` acts on
the first factor. -/
theorem monoidalStruct_whiskerRight_apply {M M' : TopologicallyFreeModule k A} (f : M ⟶ M')
    (N : TopologicallyFreeModule k A) (n : ℕ) (v : M.V) (w : N.V) :
    ((TopologicallyFreeModule.monoidalStruct h).whiskerRight f N).1 n (v ⊗ₜ[k] w) =
      f.1 n v ⊗ₜ[k] w :=
  rfl

/-- The associativity constraint sends `(u ⊗ v) ⊗ w` to `u ⊗ (v ⊗ w)`, in degree `0`. -/
theorem monoidalStruct_associator_hom_apply (M N P : TopologicallyFreeModule k A) (u : M.V)
    (v : N.V) (w : P.V) :
    ((TopologicallyFreeModule.monoidalStruct h).associator M N P).hom.1 0
        ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = u ⊗ₜ[k] (v ⊗ₜ[k] w) :=
  rfl

/-- The associativity constraint has no terms of positive degree. -/
theorem monoidalStruct_associator_hom_succ (M N P : TopologicallyFreeModule k A) (n : ℕ) :
    ((TopologicallyFreeModule.monoidalStruct h).associator M N P).hom.1 (n + 1) = 0 :=
  rfl

/-- The left unit constraint sends `c ⊗ v` to `c v`, in degree `0`. -/
theorem monoidalStruct_leftUnitor_hom_apply (M : TopologicallyFreeModule k A) (c : k)
    (v : M.V) :
    ((TopologicallyFreeModule.monoidalStruct h).leftUnitor M).hom.1 0 (c ⊗ₜ[k] v) = c • v :=
  rfl

/-- The right unit constraint sends `v ⊗ c` to `c v`, in degree `0`. -/
theorem monoidalStruct_rightUnitor_hom_apply (M : TopologicallyFreeModule k A) (c : k)
    (v : M.V) :
    ((TopologicallyFreeModule.monoidalStruct h).rightUnitor M).hom.1 0 (v ⊗ₜ[k] c) = c • v :=
  rfl

/-- For a bialgebra the tensor product, the unit and the constraints of `monoidalStruct` satisfy
the laws of a monoidal category: the pentagon and triangle identities and the naturality of the
constraints. -/
theorem exists_monoidalCategory :
    ∃ M : MonoidalCategory (TopologicallyFreeModule k A),
      M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct h :=
  ⟨TopologicallyFreeModule.monoidalCategory h, rfl⟩

/-- The pentagon identity. -/
theorem monoidalStruct_pentagon (M N P Q : TopologicallyFreeModule k A) :
    (TopologicallyFreeModule.monoidalStruct h).whiskerRight
          ((TopologicallyFreeModule.monoidalStruct h).associator M N P).hom Q ≫
        ((TopologicallyFreeModule.monoidalStruct h).associator M
            ((TopologicallyFreeModule.monoidalStruct h).tensorObj N P) Q).hom ≫
          (TopologicallyFreeModule.monoidalStruct h).whiskerLeft M
            ((TopologicallyFreeModule.monoidalStruct h).associator N P Q).hom =
      ((TopologicallyFreeModule.monoidalStruct h).associator
            ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N) P Q).hom ≫
        ((TopologicallyFreeModule.monoidalStruct h).associator M N
          ((TopologicallyFreeModule.monoidalStruct h).tensorObj P Q)).hom :=
  TopologicallyFreeModule.monoidalStruct_pentagon h M N P Q

/-- The triangle identity. -/
theorem monoidalStruct_triangle (M N : TopologicallyFreeModule k A) :
    ((TopologicallyFreeModule.monoidalStruct h).associator M
          (TopologicallyFreeModule.monoidalStruct h).tensorUnit N).hom ≫
        (TopologicallyFreeModule.monoidalStruct h).whiskerLeft M
          ((TopologicallyFreeModule.monoidalStruct h).leftUnitor N).hom =
      (TopologicallyFreeModule.monoidalStruct h).whiskerRight
        ((TopologicallyFreeModule.monoidalStruct h).rightUnitor M).hom N :=
  TopologicallyFreeModule.monoidalStruct_triangle h M N

/-- The topologically free modules over the Drinfeld–Jimbo algebra `U_h(𝔤)`, with the tensor
product through its coproduct, the unit through its counit and the constraints of `k`-modules,
form a monoidal category. -/
theorem exists_monoidalCategory_uh {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type*}
    (C : QuantumGroup.CartanDatum I) (t : k⟦X⟧) :
    ∃ M : MonoidalCategory (TopologicallyFreeModule k (QuantumGroup.UhB k C t)),
      M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct
        (QuantumGroup.UhB.isBialgebra k C t) :=
  ⟨TopologicallyFreeModule.monoidalCategory _, rfl⟩

end Monoidal

/-! ### The braiding -/

section Braiding

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- The braiding morphism of a pure tensor `R = b ⊗̂ c` that intertwines the coproduct with
the opposite coproduct: in degree `n` it sends `v ⊗ w` to the sum of the `cⱼ w ⊗ bᵢ v` with
`i + j = n`, so the first factor of `R` acts on the first module, the second factor on the
second module, and the two factors are then exchanged. -/
theorem braidHom_tmul_apply (M N : TopologicallyFreeModule k A) {b c : A}
    (hR : ∀ a : A, tmul k b c * Δ a = completedTensorComm k A A (Δ a) * tmul k b c) (n : ℕ)
    (v : M.V) (w : N.V) :
    (TopologicallyFreeModule.braidHom Δ (tmul k b c) M N).1 n (v ⊗ₜ[k] w) =
      ∑ p ∈ Finset.antidiagonal n,
        coeff p.2 (FormalSeries.toPowerSeries (N.ρ c)) w ⊗ₜ[k]
          coeff p.1 (FormalSeries.toPowerSeries (M.ρ b)) v := by
  change (FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
    (FormalHom.ofSeries (FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction M N
      (TopologicallyFreeModule.braidElement Δ (tmul k b c)))))) n (v ⊗ₜ[k] w) = _
  rw [TopologicallyFreeModule.braidElement_of_forall Δ hR, FormalHom.const_comp,
    TopologicallyFreeModule.tensorAction_tmul, map_mul, FormalSeries.toPowerSeries_map,
    FormalSeries.toPowerSeries_map]
  simp only [LinearMap.comp_apply, FormalHom.ofSeries_apply, PowerSeries.coeff_mul, coeff_map,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rfl

/-- When `R Δ(a) = Δᵒᵖ(a) R` fails for some `a`, the braiding morphism of `R` is zero. -/
theorem braidHom_of_not_forall (R : completedTensor k A A) (M N : TopologicallyFreeModule k A)
    (hR : ¬ ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R) :
    (TopologicallyFreeModule.braidHom Δ R M N).1 = 0 := by
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
    (FormalHom.ofSeries (FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction M N
      (TopologicallyFreeModule.braidElement Δ R)))) = 0
  rw [TopologicallyFreeModule.braidElement, if_neg hR, map_zero, map_zero,
    FormalHom.ofSeries_zero, FormalHom.comp_zero]

/-- For a cocommutative coproduct the braiding morphism of `R = 1` is the exchange of the two
factors. -/
theorem braidHom_one (hΔ : ∀ a : A, completedTensorComm k A A (Δ a) = Δ a)
    (M N : TopologicallyFreeModule k A) :
    (TopologicallyFreeModule.braidHom Δ 1 M N).1 =
      FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap := by
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
    (FormalHom.ofSeries (FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction M N
      (TopologicallyFreeModule.braidElement Δ 1)))) = _
  rw [TopologicallyFreeModule.braidElement_of_forall Δ (fun a => by rw [one_mul, mul_one, hΔ]),
    map_one, map_one, FormalHom.ofSeries_one, FormalHom.comp_const_id]

/-- The braiding morphism is natural in the first module. -/
theorem braidHom_naturality_left (R : completedTensor k A A) {M M' : TopologicallyFreeModule k A}
    (f : M ⟶ M') (N : TopologicallyFreeModule k A) :
    TopologicallyFreeModule.rTensorHom Δ f N ≫ TopologicallyFreeModule.braidHom Δ R M' N =
      TopologicallyFreeModule.braidHom Δ R M N ≫ TopologicallyFreeModule.lTensorHom Δ N f :=
  TopologicallyFreeModule.braidHom_naturality_left Δ R f N

/-- The braiding morphism is natural in the second module. -/
theorem braidHom_naturality_right (R : completedTensor k A A) (M : TopologicallyFreeModule k A)
    {N N' : TopologicallyFreeModule k A} (f : N ⟶ N') :
    TopologicallyFreeModule.lTensorHom Δ M f ≫ TopologicallyFreeModule.braidHom Δ R M N' =
      TopologicallyFreeModule.braidHom Δ R M N ≫ TopologicallyFreeModule.rTensorHom Δ f M :=
  TopologicallyFreeModule.braidHom_naturality_right Δ R M f

variable {Δ} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}

/-- The braiding morphism of a universal R-matrix is an isomorphism: its inverse is the exchange
of the factors followed by the action of `R⁻¹`. -/
theorem isIso_braidHom (hR : IsUniversalRMatrix k Δ R) (M N : TopologicallyFreeModule k A) :
    IsIso (TopologicallyFreeModule.braidHom Δ R M N) :=
  (TopologicallyFreeModule.braidIso hR M N).isIso_hom

/-- For a bialgebra with a universal R-matrix `R` the braiding morphisms of `R` are the braiding
of a braided monoidal category on `monoidalStruct`: they are natural isomorphisms and satisfy
the two hexagon identities, which come from `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem exists_braidedCategory (hΔ : IsBialgebra k Δ ε) (hR : IsUniversalRMatrix k Δ R) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k A))
      (B : @BraidedCategory (TopologicallyFreeModule k A) _ M),
      M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct hΔ ∧
        ∀ X Y : TopologicallyFreeModule k A,
          HEq (@BraidedCategory.braiding (TopologicallyFreeModule k A) _ M B X Y).hom
            (TopologicallyFreeModule.braidHom Δ R X Y) :=
  TopologicallyFreeModule.exists_braidedCategory hΔ hR

/-- The Yang–Baxter equation for the braiding morphisms of a universal R-matrix, on a triple
tensor product: exchanging `X` and `Y`, then `X` and `Z`, then `Y` and `Z` is exchanging `Y`
and `Z`, then `X` and `Z`, then `X` and `Y`. -/
theorem yang_baxter_braidHom (hΔ : IsBialgebra k Δ ε) (hR : IsUniversalRMatrix k Δ R)
    (X Y Z : TopologicallyFreeModule k A) :
    ((TopologicallyFreeModule.monoidalStruct hΔ).associator X Y Z).inv ≫
        TopologicallyFreeModule.rTensorHom Δ (TopologicallyFreeModule.braidHom Δ R X Y) Z ≫
        ((TopologicallyFreeModule.monoidalStruct hΔ).associator Y X Z).hom ≫
        TopologicallyFreeModule.lTensorHom Δ Y (TopologicallyFreeModule.braidHom Δ R X Z) ≫
        ((TopologicallyFreeModule.monoidalStruct hΔ).associator Y Z X).inv ≫
        TopologicallyFreeModule.rTensorHom Δ (TopologicallyFreeModule.braidHom Δ R Y Z) X ≫
        ((TopologicallyFreeModule.monoidalStruct hΔ).associator Z Y X).hom =
      TopologicallyFreeModule.lTensorHom Δ X (TopologicallyFreeModule.braidHom Δ R Y Z) ≫
        ((TopologicallyFreeModule.monoidalStruct hΔ).associator X Z Y).inv ≫
        TopologicallyFreeModule.rTensorHom Δ (TopologicallyFreeModule.braidHom Δ R X Z) Y ≫
        ((TopologicallyFreeModule.monoidalStruct hΔ).associator Z X Y).hom ≫
        TopologicallyFreeModule.lTensorHom Δ Z (TopologicallyFreeModule.braidHom Δ R X Y) :=
  @BraidedCategory.yang_baxter (TopologicallyFreeModule k A) _
    (TopologicallyFreeModule.monoidalCategory hΔ)
    (TopologicallyFreeModule.braidedCategory hΔ hR) X Y Z

end Braiding

/-! ### A quasitriangular example with `R ≠ 1` -/

section Exponential

variable (k : Type u) [CommRing k]

/-- The coproduct of the polynomial algebra `k⟦X⟧[T]` for which `T` is primitive. -/
noncomputable def polynomialComul :
    Polynomial k⟦X⟧ →ₐ[k⟦X⟧] completedTensor k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) :=
  (toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
    (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
      (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))

/-- The coproduct of `k⟦X⟧[T]` sends `T` to `T ⊗̂ 1 + 1 ⊗̂ T`. -/
theorem polynomialComul_X :
    polynomialComul k Polynomial.X =
      tmul k (Polynomial.X : Polynomial k⟦X⟧) 1 + tmul k 1 (Polynomial.X : Polynomial k⟦X⟧) :=
  comul_polynomial_X k

/-- The polynomial algebra `k⟦X⟧[T]` with `T` primitive and the counit `T ↦ 0` satisfies the
bialgebra axioms. -/
theorem isBialgebra_polynomial :
    IsBialgebra k (polynomialComul k) (Polynomial.aeval (0 : k⟦X⟧)) := by
  let _ : Bialgebra k⟦X⟧ (Polynomial k⟦X⟧) := Bialgebra.ofAlgHom
    (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
      (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))
    (Polynomial.aeval (0 : k⟦X⟧))
    (Polynomial.algHom_ext (by
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel))
    (Polynomial.algHom_ext (by simp))
    (Polynomial.algHom_ext (by simp))
  exact BialgebraSanity.isBialgebra_bialgebra (k := k) (H := Polynomial k⟦X⟧)

/-- The module of rank one over the polynomial algebra `k⟦X⟧[T]` on which `T` acts by the
scalar `a` of `k`. -/
noncomputable def weightModule (a : k) : TopologicallyFreeModule k (Polynomial k⟦X⟧) where
  V := k
  ρ := (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))).comp
    (Polynomial.aeval (C a : k⟦X⟧))

/-- In the module of weight `a` the variable `T` acts by the constant series `a`. -/
theorem weightModule_ρ_X (a : k) :
    (weightModule k a).ρ Polynomial.X =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (C a) := by
  change algebraMap k⟦X⟧ (FormalSeries (Module.End k k))
    (Polynomial.aeval (C a : k⟦X⟧) Polynomial.X) = _
  rw [Polynomial.aeval_X]

/-- When `x` acts on `V[[h]]` by the scalar `s` and `y` acts on `W[[h]]` by the scalar `t`, the
element `x ⊗̂ y` acts on `(V ⊗ W)[[h]]` by the scalar `s t`. -/
theorem tensorAction_tmul_of_algebraMap {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (M N : TopologicallyFreeModule k A) {x y : A} {s t : k⟦X⟧}
    (hx : M.ρ x = algebraMap k⟦X⟧ (FormalSeries (Module.End k M.V)) s)
    (hy : N.ρ y = algebraMap k⟦X⟧ (FormalSeries (Module.End k N.V)) t) :
    TopologicallyFreeModule.tensorAction M N (tmul k x y) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V))) (s * t) := by
  rw [TopologicallyFreeModule.tensorAction_tmul, hx, hy, AlgHom.commutes, AlgHom.commutes,
    ← map_mul]

/-- On the tensor product of the modules of weights `a` and `b`, the element `T ⊗̂ T` acts by
the scalar `a b`. -/
theorem tensorAction_weightModule_tmul_X (a b : k) :
    TopologicallyFreeModule.tensorAction (weightModule k a) (weightModule k b)
        (tmul k Polynomial.X Polynomial.X) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (C (a * b)) :=
  (tensorAction_tmul_of_algebraMap k (weightModule k a) (weightModule k b)
    (weightModule_ρ_X k a) (weightModule_ρ_X k b)).trans (by rw [← map_mul]; rfl)

variable [Algebra ℚ k]

/-- In `k⟦X⟧` the exponential of `X c` is the series `∑ cⁿ Xⁿ / n!`. -/
theorem exp_X_smul_C (c : k) :
    exp k ((X : k⟦X⟧) • (C c : k⟦X⟧)) =
      PowerSeries.mk fun n => algebraMap ℚ k (n.factorial : ℚ)⁻¹ * c ^ n := by
  rw [exp, ← tsum_C_smul_X_pow]
  congr 1
  funext m
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_pow, ← map_pow, map_mul]
  ring

/-- When an element `z` of `A ⊗̂ A` acts on `(V ⊗ W)[[h]]` by the scalar `s`, the exponential of
`h z` acts by the scalar `exp (h s)`. -/
theorem tensorAction_exp_smul_of_algebraMap {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (M N : TopologicallyFreeModule k A) {z : completedTensor k A A} {s : k⟦X⟧}
    (hz : TopologicallyFreeModule.tensorAction M N z =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V))) s) :
    TopologicallyFreeModule.tensorAction M N (exp k ((X : k⟦X⟧) • z)) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V)))
        (exp k ((X : k⟦X⟧) • s)) := by
  rw [map_exp_smul k (TopologicallyFreeModule.tensorAction M N) z, hz]
  exact (map_exp_smul k (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V)))) s).symm

omit [Algebra ℚ k] in
/-- When `R` intertwines the coproduct with its opposite and acts on `(V ⊗ W)[[h]]` by a scalar
`s`, the braiding morphism of `R` is `s` times the exchange of the two factors. -/
theorem braidHom_apply_of_algebraMap {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) {R : completedTensor k A A}
    (hR : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R)
    (M N : TopologicallyFreeModule k A) {s : k⟦X⟧}
    (hs : TopologicallyFreeModule.tensorAction M N R =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V))) s) (n : ℕ) (v : M.V)
    (w : N.V) :
    (TopologicallyFreeModule.braidHom Δ R M N).1 n (v ⊗ₜ[k] w) = coeff n s • (w ⊗ₜ[k] v) := by
  change (FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
    (FormalHom.ofSeries (FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction M N
      (TopologicallyFreeModule.braidElement Δ R))))) n (v ⊗ₜ[k] w) = _
  rw [TopologicallyFreeModule.braidElement_of_forall Δ hR, hs, FormalHom.const_comp,
    FormalSeries.algebraMap_apply, LinearMap.comp_apply, FormalHom.ofSeries_apply, coeff_map,
    Module.algebraMap_end_apply, map_smul]
  rfl

/-- A quasitriangular example with `R ≠ 1`: on the polynomial algebra `k⟦X⟧[T]` with `T`
primitive and the universal R-matrix `exp (h T ⊗̂ T)`, the braiding morphism of the modules of
weights `a` and `b` is the series `exp (h a b)` times the exchange of the two factors. -/
theorem braidHom_exp_polynomial_apply (a b : k) (n : ℕ) (x y : k) :
    (TopologicallyFreeModule.braidHom (polynomialComul k)
        (exp k ((X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) Polynomial.X))
        (weightModule k a) (weightModule k b)).1 n (x ⊗ₜ[k] y) =
      (algebraMap ℚ k (n.factorial : ℚ)⁻¹ * (a * b) ^ n) • (y ⊗ₜ[k] x) := by
  have h := braidHom_apply_of_algebraMap k (polynomialComul k)
    (isUniversalRMatrix_exp_polynomial k).mul_comul (weightModule k a) (weightModule k b)
    (tensorAction_exp_smul_of_algebraMap k (weightModule k a) (weightModule k b)
      (tensorAction_weightModule_tmul_X k a b)) n x y
  rw [exp_X_smul_C, coeff_mk] at h
  exact h

omit [Algebra ℚ k] in
/-- When `R` intertwines the coproduct with its opposite and acts on `(V ⊗ W)[[h]]` by a scalar
`s` and on `(W ⊗ V)[[h]]` by a scalar `s'`, the composite of the braiding morphisms
`V ⊗ W → W ⊗ V → V ⊗ W` of `R` is the multiplication by the scalar `s' s`. -/
theorem braidHom_comp_braidHom_apply_of_algebraMap {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) {R : completedTensor k A A}
    (hR : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R)
    (M N : TopologicallyFreeModule k A) {s s' : k⟦X⟧}
    (hs : TopologicallyFreeModule.tensorAction M N R =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (M.V ⊗[k] N.V))) s)
    (hs' : TopologicallyFreeModule.tensorAction N M R =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (N.V ⊗[k] M.V))) s') (n : ℕ) (v : M.V)
    (w : N.V) :
    (TopologicallyFreeModule.braidHom Δ R M N ≫ TopologicallyFreeModule.braidHom Δ R N M).1 n
        (v ⊗ₜ[k] w) = coeff n (s' * s) • (v ⊗ₜ[k] w) := by
  have key : ∀ (f : ℕ → (M.V ⊗[k] N.V →ₗ[k] N.V ⊗[k] M.V))
      (g : ℕ → (N.V ⊗[k] M.V →ₗ[k] M.V ⊗[k] N.V)),
      FormalHom.comp g f n (v ⊗ₜ[k] w) =
        ∑ p ∈ Finset.antidiagonal n, g p.1 (f p.2 (v ⊗ₜ[k] w)) := by
    intro f g
    rw [FormalHom.comp_apply, LinearMap.sum_apply]
    rfl
  refine (key (TopologicallyFreeModule.braidHom Δ R M N).1
    (TopologicallyFreeModule.braidHom Δ R N M).1).trans ?_
  rw [coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (congrArg ((TopologicallyFreeModule.braidHom Δ R N M).1 p.1)
    (braidHom_apply_of_algebraMap k Δ hR M N hs p.2 v w)).trans ?_
  refine (((TopologicallyFreeModule.braidHom Δ R N M).1 p.1).map_smul _ _).trans ?_
  refine (congrArg (fun z : M.V ⊗[k] N.V => coeff p.2 s • z)
    (braidHom_apply_of_algebraMap k Δ hR N M hs' p.1 w v)).trans ?_
  rw [smul_smul, mul_comm]

/-- The braiding of `exp (h T ⊗̂ T)` is not the exchange of the two factors: on the module of
weight `1` over `ℚ` its coefficient of `h` is the exchange, not zero. -/
theorem braidHom_exp_polynomial_ne_comm :
    (TopologicallyFreeModule.braidHom (polynomialComul ℚ)
        (exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X))
        (weightModule ℚ 1) (weightModule ℚ 1)).1 ≠
      FormalHom.const (TensorProduct.comm ℚ ℚ ℚ).toLinearMap := by
  intro h
  have h1 := braidHom_exp_polynomial_apply ℚ 1 1 1 1 1
  rw [h, FormalHom.const_of_ne _ one_ne_zero] at h1
  have h2 : (0 : ℚ ⊗[ℚ] ℚ) = (algebraMap ℚ ℚ ((Nat.factorial 1 : ℕ) : ℚ)⁻¹ * (1 * 1) ^ 1) •
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := h1
  have h3 := congrArg (TensorProduct.lid ℚ ℚ) h2
  simp at h3

/-- The braiding of `exp (h T ⊗̂ T)` is not a symmetry: on the module of weight `1` over `ℚ`
the square of the braiding morphism is not the identity, its coefficient of `h` is twice the
identity. -/
theorem braidHom_exp_polynomial_comp_ne_id :
    TopologicallyFreeModule.braidHom (polynomialComul ℚ)
        (exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X))
        (weightModule ℚ 1) (weightModule ℚ 1) ≫
      TopologicallyFreeModule.braidHom (polynomialComul ℚ)
        (exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X))
        (weightModule ℚ 1) (weightModule ℚ 1) ≠ 𝟙 _ := by
  intro h
  have hs := tensorAction_exp_smul_of_algebraMap ℚ (weightModule ℚ 1) (weightModule ℚ 1)
    (tensorAction_weightModule_tmul_X ℚ 1 1)
  have h1 := braidHom_comp_braidHom_apply_of_algebraMap ℚ (polynomialComul ℚ)
    (isUniversalRMatrix_exp_polynomial ℚ).mul_comul (weightModule ℚ 1) (weightModule ℚ 1)
    hs hs 1 (1 : ℚ) (1 : ℚ)
  have h2 : (TopologicallyFreeModule.braidHom (polynomialComul ℚ)
        (exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X))
        (weightModule ℚ 1) (weightModule ℚ 1) ≫
      TopologicallyFreeModule.braidHom (polynomialComul ℚ)
        (exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X))
        (weightModule ℚ 1) (weightModule ℚ 1)).1 1 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    rw [h]
    rfl
  have h3 : coeff 1 (exp ℚ ((X : ℚ⟦X⟧) • (C (1 * 1) : ℚ⟦X⟧)) *
      exp ℚ ((X : ℚ⟦X⟧) • (C (1 * 1) : ℚ⟦X⟧))) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 :=
    h1.symm.trans h2
  rw [exp_X_smul_C, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mk, coeff_mk] at h3
  have h4 := congrArg (TensorProduct.lid ℚ ℚ) h3
  norm_num at h4

omit [Algebra ℚ k] in
/-- The coproduct of `k⟦X⟧[T]` is cocommutative: the exchange of the two factors of the
completed tensor square fixes its values. -/
theorem completedTensorComm_polynomialComul (p : Polynomial k⟦X⟧) :
    completedTensorComm k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) (polynomialComul k p) =
      polynomialComul k p := by
  have hcomm : ((Algebra.TensorProduct.comm k⟦X⟧ (Polynomial k⟦X⟧)
        (Polynomial k⟦X⟧)).toAlgHom).comp
      (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
        (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧))) =
      Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
        (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)) := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, Polynomial.aeval_X, map_add]
    exact add_comm _ _
  exact (completedTensorComm_toCompletion k _).trans
    (congrArg (toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧))
      (AlgHom.congr_fun hcomm p))

omit [Algebra ℚ k] in
/-- Every element of the completed tensor square of `k⟦X⟧[T]` intertwines the coproduct with
the opposite coproduct: the algebra is commutative and the coproduct cocommutative. -/
theorem mul_polynomialComul (R : completedTensor k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧))
    (p : Polynomial k⟦X⟧) :
    R * polynomialComul k p =
      completedTensorComm k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) (polynomialComul k p) * R :=
  (completion_mul_comm k (fun a b => mul_comm a b) _ _).trans
    (congrArg (· * R) (completedTensorComm_polynomialComul k p).symm)

omit [Algebra ℚ k] in
/-- A value at an element that is not symmetric: in degree `0` the braiding morphism of
`T ⊗̂ 1` sends `x ⊗ y`, in the tensor product of the modules of weights `a` and `b` over
`k⟦X⟧[T]`, to `a (y ⊗ x)`.  The first factor of `R` acts on the first module; if it acted on
the second one the value would be `b (y ⊗ x)`. -/
theorem braidHom_tmul_X_one_polynomial_apply (a b x y : k) :
    (TopologicallyFreeModule.braidHom (polynomialComul k)
        (tmul k (Polynomial.X : Polynomial k⟦X⟧) 1)
        (weightModule k a) (weightModule k b)).1 0 (x ⊗ₜ[k] y) = a • (y ⊗ₜ[k] x) := by
  have hb : (weightModule k b).ρ 1 = algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) 1 :=
    (map_one _).trans (map_one _).symm
  have h := braidHom_apply_of_algebraMap k (polynomialComul k)
    (mul_polynomialComul k _) (weightModule k a) (weightModule k b)
    (tensorAction_tmul_of_algebraMap k (weightModule k a) (weightModule k b)
      (weightModule_ρ_X k a) hb) 0 x y
  rw [mul_one, coeff_zero_C] at h
  exact h

omit [Algebra ℚ k] in
/-- The mirror value: in degree `0` the braiding morphism of `1 ⊗̂ T` sends `x ⊗ y`, in the
tensor product of the modules of weights `a` and `b` over `k⟦X⟧[T]`, to `b (y ⊗ x)`: the
second factor of `R` acts on the second module. -/
theorem braidHom_tmul_one_X_polynomial_apply (a b x y : k) :
    (TopologicallyFreeModule.braidHom (polynomialComul k)
        (tmul k 1 (Polynomial.X : Polynomial k⟦X⟧))
        (weightModule k a) (weightModule k b)).1 0 (x ⊗ₜ[k] y) = b • (y ⊗ₜ[k] x) := by
  have ha : (weightModule k a).ρ 1 = algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) 1 :=
    (map_one _).trans (map_one _).symm
  have h := braidHom_apply_of_algebraMap k (polynomialComul k)
    (mul_polynomialComul k _) (weightModule k a) (weightModule k b)
    (tensorAction_tmul_of_algebraMap k (weightModule k a) (weightModule k b)
      ha (weightModule_ρ_X k b)) 0 x y
  rw [one_mul, coeff_zero_C] at h
  exact h

/-- The modules over the polynomial algebra `k⟦X⟧[T]` with `T` primitive form a braided
monoidal category whose braiding is the braiding morphism of `exp (h T ⊗̂ T)`. -/
theorem exists_braidedCategory_polynomial :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k (Polynomial k⟦X⟧)))
      (B : @BraidedCategory (TopologicallyFreeModule k (Polynomial k⟦X⟧)) _ M),
      M.toMonoidalCategoryStruct =
          TopologicallyFreeModule.monoidalStruct (isBialgebra_polynomial k) ∧
        ∀ V W : TopologicallyFreeModule k (Polynomial k⟦X⟧),
          HEq (@BraidedCategory.braiding (TopologicallyFreeModule k (Polynomial k⟦X⟧)) _ M B
              V W).hom
            (TopologicallyFreeModule.braidHom (polynomialComul k)
              (exp k ((X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) Polynomial.X)) V W) :=
  exists_braidedCategory (isBialgebra_polynomial k) (isUniversalRMatrix_exp_polynomial k)

end Exponential

/-! ### Modules of rank one, and a coproduct that is not cocommutative -/

section Characters

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  (h : IsBialgebra k Δ ε)

/-- The modules of rank one multiply as the characters of `A` do.  A character `χ`, an algebra
map from `A` to `k⟦X⟧`, gives the module `k[[h]]` on which `a` acts by the scalar `χ a`; when
`Δ a = b ⊗̂ c + b' ⊗̂ c'`, the element `a` acts on the tensor product of the modules of `χ` and
of `ψ`, in this order, by the scalar `χ b * ψ c + χ b' * ψ c'`: the first factor of the
coproduct acts on the first module and the second factor on the second module. -/
theorem monoidalStruct_tensorObj_unit_ρ (χ ψ : A →ₐ[k⟦X⟧] k⟦X⟧) {a b c b' c' : A}
    (ha : Δ a = tmul k b c + tmul k b' c') :
    ((TopologicallyFreeModule.monoidalStruct h).tensorObj (TopologicallyFreeModule.unit χ)
        (TopologicallyFreeModule.unit ψ)).ρ a =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k)))
        (χ b * ψ c + χ b' * ψ c') := by
  change TopologicallyFreeModule.tensorAction (TopologicallyFreeModule.unit χ)
    (TopologicallyFreeModule.unit ψ) (Δ a) = _
  rw [ha, map_add,
    tensorAction_tmul_of_algebraMap k (TopologicallyFreeModule.unit χ)
      (TopologicallyFreeModule.unit ψ) (x := b) (y := c) rfl rfl,
    tensorAction_tmul_of_algebraMap k (TopologicallyFreeModule.unit χ)
      (TopologicallyFreeModule.unit ψ) (x := b') (y := c') rfl rfl, ← map_add]
  rfl

variable (k)

/-- The coproduct of the coordinate ring `k⟦X⟧[x, y]` of the monoid of affine maps
`t ↦ x t + y` of the line, read in the completed tensor square: the coproduct of the functions
on a monoid, `Δ x = x ⊗̂ x` and `Δ y = x ⊗̂ y + y ⊗̂ 1`, which is not cocommutative. -/
noncomputable def affineComul :
    MvPolynomial (Fin 2) k⟦X⟧ →ₐ[k⟦X⟧]
      completedTensor k (MvPolynomial (Fin 2) k⟦X⟧) (MvPolynomial (Fin 2) k⟦X⟧) :=
  (toCompletion k (MvPolynomial (Fin 2) k⟦X⟧ ⊗[k⟦X⟧] MvPolynomial (Fin 2) k⟦X⟧)).comp
    (AffineMonoid.comul k⟦X⟧)

/-- The coproduct of the affine monoid sends `x` to `x ⊗̂ x`. -/
theorem affineComul_X_zero :
    affineComul k (MvPolynomial.X 0) = tmul k (MvPolynomial.X 0) (MvPolynomial.X 0) := by
  rw [affineComul, AlgHom.comp_apply, AffineMonoid.comul_X_zero]
  rfl

/-- The coproduct of the affine monoid sends `y` to `x ⊗̂ y + y ⊗̂ 1`. -/
theorem affineComul_X_one :
    affineComul k (MvPolynomial.X 1) =
      tmul k (MvPolynomial.X 0) (MvPolynomial.X 1) + tmul k (MvPolynomial.X 1) 1 := by
  rw [affineComul, AlgHom.comp_apply, AffineMonoid.comul_X_one, map_add]
  rfl

/-- The coordinate ring of the monoid of affine maps of the line, with the counit given by the
value at the identity map `(1, 0)`, satisfies the bialgebra axioms. -/
theorem isBialgebra_affine :
    IsBialgebra k (affineComul k) (AffineMonoid.counit k⟦X⟧) := by
  let _ : Bialgebra k⟦X⟧ (MvPolynomial (Fin 2) k⟦X⟧) := AffineMonoid.bialgebra k⟦X⟧
  exact BialgebraSanity.isBialgebra_bialgebra (k := k) (H := MvPolynomial (Fin 2) k⟦X⟧)

/-- The point `(p, q)` of the affine monoid, the map `t ↦ p t + q`, as a module of rank one
over its coordinate ring: `x` acts by `p` and `y` by `q`. -/
noncomputable def pointModule (p q : k⟦X⟧) :
    TopologicallyFreeModule k (MvPolynomial (Fin 2) k⟦X⟧) :=
  TopologicallyFreeModule.unit (MvPolynomial.aeval ![p, q])

/-- The tensor product of the points `(p, q)` and `(p', q')` of the affine monoid is their
product `(p p', p q' + q)`, the composition of the two affine maps in this order: on it `x`
acts by `p p'` and `y` by `p q' + q`.  The second scalar changes when the two points are
exchanged: the tensor product over a coproduct that is not cocommutative depends on the order
of the factors. -/
theorem monoidalStruct_tensorObj_pointModule_ρ (p q p' q' : k⟦X⟧) :
    ((TopologicallyFreeModule.monoidalStruct (isBialgebra_affine k)).tensorObj
          (pointModule k p q) (pointModule k p' q')).ρ (MvPolynomial.X 0) =
        algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (p * p') ∧
      ((TopologicallyFreeModule.monoidalStruct (isBialgebra_affine k)).tensorObj
          (pointModule k p q) (pointModule k p' q')).ρ (MvPolynomial.X 1) =
        algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (p * q' + q) := by
  constructor
  · refine (monoidalStruct_tensorObj_unit_ρ (isBialgebra_affine k) (MvPolynomial.aeval ![p, q])
      (MvPolynomial.aeval ![p', q']) (b := MvPolynomial.X 0) (c := MvPolynomial.X 0) (b' := 0)
      (c' := 0) ((affineComul_X_zero k).trans (by rw [tmul_zero, add_zero]))).trans ?_
    congr 1
    simp
  · refine (monoidalStruct_tensorObj_unit_ρ (isBialgebra_affine k) (MvPolynomial.aeval ![p, q])
      (MvPolynomial.aeval ![p', q']) (affineComul_X_one k)).trans ?_
    congr 1
    simp

end Characters

/-! ### Group-like elements and the monoid algebra -/

section GroupAlgebra

variable {k : Type u} [CommRing k]

/-- Over a bialgebra `H` over `k⟦X⟧`, in Mathlib's sense, a group-like element `g` acts on the
tensor product of two modules diagonally, by `g` on both factors. -/
theorem monoidalStruct_tensorObj_ρ_of_isGroupLikeElem {H : Type*} [Ring H] [Bialgebra k⟦X⟧ H]
    (M N : TopologicallyFreeModule k H) {g : H} (hg : IsGroupLikeElem k⟦X⟧ g) :
    ((TopologicallyFreeModule.monoidalStruct
        (BialgebraSanity.isBialgebra_bialgebra (k := k) (H := H))).tensorObj M N).ρ g =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ g) *
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ g) :=
  ModuleSanity.tensorObj_ρ_of_groupLike _ M N (by
    change toCompletion k (H ⊗[k⟦X⟧] H) (Coalgebra.comul g) = tmul k g g
    rw [hg.comul_eq_tmul_self]
    rfl)

/-- Over a bialgebra `H` over `k⟦X⟧`, in Mathlib's sense, a group-like element acts on the unit
module by the identity. -/
theorem monoidalStruct_tensorUnit_ρ_of_isGroupLikeElem {H : Type*} [Ring H] [Bialgebra k⟦X⟧ H]
    {g : H} (hg : IsGroupLikeElem k⟦X⟧ g) :
    (TopologicallyFreeModule.monoidalStruct
        (BialgebraSanity.isBialgebra_bialgebra (k := k) (H := H))).tensorUnit.ρ g = 1 := by
  change algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (Coalgebra.counit g) = 1
  rw [hg.counit_eq_one, map_one]

/-- The monoid algebra `k⟦X⟧[G]`, with `Δ g = g ⊗ g` and `ε g = 1`: an element `g` of `G` acts
on the tensor product of two modules by `g` on both factors. -/
theorem monoidalStruct_monoidAlgebra_tensorObj_ρ_of {G : Type*} [Monoid G]
    (M N : TopologicallyFreeModule k (MonoidAlgebra k⟦X⟧ G)) (g : G) :
    ((TopologicallyFreeModule.monoidalStruct (BialgebraSanity.isBialgebra_bialgebra (k := k)
        (H := MonoidAlgebra k⟦X⟧ G))).tensorObj M N).ρ (MonoidAlgebra.of k⟦X⟧ G g) =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V)
          (M.ρ (MonoidAlgebra.of k⟦X⟧ G g)) *
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V)
          (N.ρ (MonoidAlgebra.of k⟦X⟧ G g)) :=
  monoidalStruct_tensorObj_ρ_of_isGroupLikeElem M N (MonoidAlgebra.isGroupLikeElem_of g)

/-- Over the monoid algebra `k⟦X⟧[G]` the unit module is the trivial character: every element
of `G` acts on it by the identity. -/
theorem monoidalStruct_monoidAlgebra_tensorUnit_ρ_of {G : Type*} [Monoid G] (g : G) :
    (TopologicallyFreeModule.monoidalStruct (BialgebraSanity.isBialgebra_bialgebra (k := k)
        (H := MonoidAlgebra k⟦X⟧ G))).tensorUnit.ρ (MonoidAlgebra.of k⟦X⟧ G g) = 1 :=
  monoidalStruct_tensorUnit_ρ_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of g)

/-- Over the monoid algebra `k⟦X⟧[G]` the tensor product of the characters `χ` and `ψ` of `G`,
two multiplicative maps from `G` to `k⟦X⟧`, is their product: an element `g` of `G` acts on
the tensor product of the two modules of rank one by the scalar `χ g * ψ g`. -/
theorem monoidalStruct_monoidAlgebra_tensorObj_unit_ρ_of {G : Type*} [Monoid G]
    (χ ψ : G →* k⟦X⟧) (g : G) :
    ((TopologicallyFreeModule.monoidalStruct (BialgebraSanity.isBialgebra_bialgebra (k := k)
        (H := MonoidAlgebra k⟦X⟧ G))).tensorObj
          (TopologicallyFreeModule.unit (MonoidAlgebra.lift k⟦X⟧ k⟦X⟧ G χ))
          (TopologicallyFreeModule.unit (MonoidAlgebra.lift k⟦X⟧ k⟦X⟧ G ψ))).ρ
        (MonoidAlgebra.of k⟦X⟧ G g) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (χ g * ψ g) := by
  have hΔ : (toCompletion k (MonoidAlgebra k⟦X⟧ G ⊗[k⟦X⟧] MonoidAlgebra k⟦X⟧ G)).comp
      (Bialgebra.comulAlgHom k⟦X⟧ (MonoidAlgebra k⟦X⟧ G)) (MonoidAlgebra.of k⟦X⟧ G g) =
      tmul k (MonoidAlgebra.of k⟦X⟧ G g) (MonoidAlgebra.of k⟦X⟧ G g) + tmul k 0 0 := by
    rw [tmul_zero, add_zero]
    change toCompletion k (MonoidAlgebra k⟦X⟧ G ⊗[k⟦X⟧] MonoidAlgebra k⟦X⟧ G)
      (Coalgebra.comul (MonoidAlgebra.of k⟦X⟧ G g)) = _
    rw [(MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self]
    rfl
  refine (monoidalStruct_tensorObj_unit_ρ (BialgebraSanity.isBialgebra_bialgebra (k := k)
    (H := MonoidAlgebra k⟦X⟧ G)) (MonoidAlgebra.lift k⟦X⟧ k⟦X⟧ G χ)
    (MonoidAlgebra.lift k⟦X⟧ k⟦X⟧ G ψ) hΔ).trans ?_
  congr 1
  simp

end GroupAlgebra

/-! ### The basis of a tensor product -/

section Basis

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  (h : IsBialgebra k Δ ε)

/-- For bases `b` of `V` and `b'` of `W`, the constant series of the vectors `b i ⊗ b' j` are a
topological basis of the module of the tensor product of the two objects. -/
theorem monoidalStruct_tensorObj_isTopologicalBasis {ι ι' : Type*}
    (M N : TopologicallyFreeModule k A) (b : Module.Basis ι k M.V) (b' : Module.Basis ι' k N.V) :
    IsTopologicalBasis k fun p : ι × ι' =>
      (FormalHom.Series.mk (Pi.single 0 (b p.1 ⊗ₜ[k] b' p.2)) :
        FormalHom.Series ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N).V) := by
  have e : IsTopologicalBasis k fun p : ι × ι' =>
      (FormalHom.Series.mk (Pi.single 0 (b.tensorProduct b' p)) :
        FormalHom.Series (M.V ⊗[k] N.V)) :=
    ModuleSanity.isTopologicalBasis_series (TopologicallyFreeModule.tensorObj Δ M N)
      (b.tensorProduct b')
  have e' : (fun p : ι × ι' => (FormalHom.Series.mk (Pi.single 0 (b.tensorProduct b' p)) :
        FormalHom.Series (M.V ⊗[k] N.V))) =
      fun p => FormalHom.Series.mk (Pi.single 0 (b p.1 ⊗ₜ[k] b' p.2)) := by
    funext p
    rw [Module.Basis.tensorProduct_apply']
  rw [e'] at e
  exact e

/-- The module of the tensor product of two objects is the completed tensor product over
`k⟦X⟧` of their modules `V[[h]]` and `W[[h]]`: the linear map that sends the image of `v ⊗ w`
to the tensor product of the formal vectors `v` and `w` is bijective. -/
theorem exists_bijective_moduleCompletedTensor_monoidalStruct_tensorObj
    (M N : TopologicallyFreeModule k A) :
    ∃ φ : moduleCompletedTensor k (FormalHom.Series M.V) (FormalHom.Series N.V) →ₗ[k⟦X⟧]
        FormalHom.Series ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N).V,
      Function.Bijective φ ∧ ∀ (v : FormalHom.Series M.V) (w : FormalHom.Series N.V),
        φ (toModuleCompletion k (FormalHom.Series M.V ⊗[k⟦X⟧] FormalHom.Series N.V)
          (v ⊗ₜ[k⟦X⟧] w)) = FormalHom.Series.tmul k v w :=
  ModuleSanity.exists_bijective_moduleCompletedTensor_tensorObj Δ M N

end Basis

/-! ### The functions on a finite monoid -/

section Functions

variable (k : Type u) [CommRing k] (G : Type*) [Monoid G] [Fintype G] [DecidableEq G]

/-- The coproduct of the algebra of functions on a finite monoid `G` with values in `k⟦X⟧`,
read in the completed tensor square: `Δ f = ∑ f (x y) δ_x ⊗̂ δ_y`, the function
`(x, y) ↦ f (x y)` of two variables. -/
noncomputable def functionComul :
    (G → k⟦X⟧) →ₐ[k⟦X⟧] completedTensor k (G → k⟦X⟧) (G → k⟦X⟧) :=
  (toCompletion k ((G → k⟦X⟧) ⊗[k⟦X⟧] (G → k⟦X⟧))).comp (FunctionMonoid.comul k⟦X⟧ G)

/-- The coproduct of a function `f` on a finite monoid is the function `(x, y) ↦ f (x y)` of
two variables: in the basis of the indicator functions, `Δ f = ∑ f (x y) δ_x ⊗̂ δ_y`. -/
theorem functionComul_apply (f : G → k⟦X⟧) :
    functionComul k G f =
      ∑ x : G, ∑ y : G,
        f (x * y) • tmul k (Pi.single x 1 : G → k⟦X⟧) (Pi.single y 1 : G → k⟦X⟧) := by
  change toCompletion k _ (FunctionMonoid.comul k⟦X⟧ G f) = _
  rw [FunctionMonoid.comul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul]
  rfl

/-- The coproduct of the indicator function of `g`: the sum of the `δ_x ⊗̂ δ_y` over the pairs
with `x y = g`. -/
theorem functionComul_single (g : G) :
    functionComul k G (Pi.single g 1) =
      ∑ x : G, ∑ y : G, if x * y = g then
        tmul k (Pi.single x 1 : G → k⟦X⟧) (Pi.single y 1 : G → k⟦X⟧) else 0 := by
  rw [functionComul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.single_apply]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The algebra of functions on a finite monoid `G`, with the coproduct
`Δ f = ∑ f (x y) δ_x ⊗̂ δ_y` and the counit `f ↦ f 1`, satisfies the bialgebra axioms. -/
theorem isBialgebra_function :
    IsBialgebra k (functionComul k G) (Pi.evalAlgHom k⟦X⟧ (fun _ : G => k⟦X⟧) 1) := by
  let _ : Bialgebra k⟦X⟧ (G → k⟦X⟧) := FunctionMonoid.bialgebra k⟦X⟧ G
  exact BialgebraSanity.isBialgebra_bialgebra (k := k) (H := G → k⟦X⟧)

/-- In the tensor product of two modules over the functions on a finite monoid `G` the
indicator function of `g` acts by the sum of the `δ_x ⊗ δ_y` over the pairs with `x y = g`.
When `δ_x` is read as the projection to the part of degree `x` of a `G`-graded module, this is
the rule for the tensor product of comodules over the monoid algebra of `G`: the part of degree
`g` of a tensor product is the sum of the tensor products of the parts of degrees `x` and `y`
with `x y = g`. -/
theorem monoidalStruct_function_tensorObj_ρ_single
    (M N : TopologicallyFreeModule k (G → k⟦X⟧)) (g : G) :
    ((TopologicallyFreeModule.monoidalStruct (isBialgebra_function k G)).tensorObj M N).ρ
        (Pi.single g 1) =
      ∑ x : G, ∑ y : G, if x * y = g then
        FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ (Pi.single x 1)) *
          FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ (Pi.single y 1))
        else 0 := by
  change TopologicallyFreeModule.tensorAction M N (functionComul k G (Pi.single g 1)) = _
  rw [functionComul_single, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [TopologicallyFreeModule.tensorAction_tmul]
  · rw [map_zero]

/-- In the unit module over the functions on a finite monoid a function acts by its value at
the unit of the monoid: the unit module is the module of rank one in degree `1`. -/
theorem monoidalStruct_function_tensorUnit_ρ (f : G → k⟦X⟧) :
    (TopologicallyFreeModule.monoidalStruct (isBialgebra_function k G)).tensorUnit.ρ f =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (f 1) :=
  rfl

/-- The point `g` of a finite monoid as a module of rank one over the functions on the monoid:
a function acts by its value at `g`. -/
noncomputable def functionPointModule (g : G) : TopologicallyFreeModule k (G → k⟦X⟧) :=
  TopologicallyFreeModule.unit (Pi.evalAlgHom k⟦X⟧ (fun _ : G => k⟦X⟧) g)

omit [Monoid G] [Fintype G] [DecidableEq G] in
/-- On the tensor product of the points `g` and `g'` the pure tensor `a ⊗̂ b` of two functions
acts by the scalar `a g * b g'`. -/
theorem tensorAction_functionPointModule_tmul (g g' : G) (a b : G → k⟦X⟧) :
    TopologicallyFreeModule.tensorAction (functionPointModule k G g)
        (functionPointModule k G g') (tmul k a b) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (a g * b g') :=
  tensorAction_tmul_of_algebraMap k (functionPointModule k G g)
    (functionPointModule k G g') (x := a) (y := b) (s := a g) (t := b g') rfl rfl

omit [Monoid G] [Fintype G] [DecidableEq G] in
/-- On the tensor product of the points `g` and `g'` a tensor `t` of functions acts by the
scalar that is its value at the pair `(g, g')`. -/
theorem tensorAction_functionPointModule_toCompletion (g g' : G)
    (t : (G → k⟦X⟧) ⊗[k⟦X⟧] (G → k⟦X⟧)) :
    TopologicallyFreeModule.tensorAction (functionPointModule k G g)
        (functionPointModule k G g') (toCompletion k _ t) =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k)))
        (Algebra.TensorProduct.lift (Pi.evalAlgHom k⟦X⟧ (fun _ : G => k⟦X⟧) g)
          (Pi.evalAlgHom k⟦X⟧ (fun _ : G => k⟦X⟧) g') (fun _ _ => Commute.all _ _) t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, map_zero]
    rfl
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul]
    exact tensorAction_functionPointModule_tmul k G g g' a b
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]
    rfl

/-- The tensor product of the points `g` and `g'` of a finite monoid, as modules over the
functions on the monoid, is their product `g g'`: on it a function `f` acts by its value
`f (g g')`.  The tensor product of the two points in the other order is the point `g' g`. -/
theorem monoidalStruct_tensorObj_functionPointModule_ρ (g g' : G) (f : G → k⟦X⟧) :
    ((TopologicallyFreeModule.monoidalStruct (isBialgebra_function k G)).tensorObj
        (functionPointModule k G g) (functionPointModule k G g')).ρ f =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))) (f (g * g')) :=
  (tensorAction_functionPointModule_toCompletion k G g g'
    (FunctionMonoid.comul k⟦X⟧ G f)).trans
    (congrArg (algebraMap k⟦X⟧ (FormalSeries (Module.End k (k ⊗[k] k))))
      (FunctionMonoid.lift_eval_comul f g g'))

end Functions

/-! ### The forgetful functor -/

section Forget

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {B : Type*} [Ring B]
  [Algebra k⟦X⟧ B] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}
  (h : IsBialgebra k Δ ε) (h' : IsBialgebra k Δ' ε')

/-- Restriction of scalars along an algebra map is faithful: a morphism of modules is its series
of linear maps, which restriction keeps. -/
theorem faithful_restrict (ψ : B →ₐ[k⟦X⟧] A) : (TopologicallyFreeModule.restrict ψ).Faithful :=
  ⟨fun {_ _} f g hfg => Subtype.ext (by
    have e := congrArg Subtype.val hfg
    exact e)⟩

/-- Restriction of scalars along a homomorphism of bialgebras `ψ : B → A`, an algebra map that
preserves the coproduct, carries the tensor product of two `A`-modules to the tensor product of
the restricted modules. -/
theorem restrict_monoidalStruct_tensorObj (ψ : B →ₐ[k⟦X⟧] A)
    (hψ : ∀ b : B, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (M N : TopologicallyFreeModule k A) :
    (TopologicallyFreeModule.restrict ψ).obj
        ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N) =
      (TopologicallyFreeModule.monoidalStruct h').tensorObj
        ((TopologicallyFreeModule.restrict ψ).obj M)
        ((TopologicallyFreeModule.restrict ψ).obj N) := by
  have hρ : ((TopologicallyFreeModule.tensorAction M N).comp Δ).comp ψ =
      (TopologicallyFreeModule.tensorAction ((TopologicallyFreeModule.restrict ψ).obj M)
        ((TopologicallyFreeModule.restrict ψ).obj N)).comp Δ' :=
    AlgHom.ext fun b => by
      rw [TopologicallyFreeModule.tensorAction_restrict_eq]
      exact congrArg (TopologicallyFreeModule.tensorAction M N) (hψ b).symm
  exact congrArg (fun ρ => ({ V := M.V ⊗[k] N.V, ρ := ρ } : TopologicallyFreeModule k B)) hρ

/-- Restriction of scalars along a homomorphism of bialgebras, an algebra map that preserves
the counit, carries the unit module to the unit module. -/
theorem restrict_monoidalStruct_tensorUnit (ψ : B →ₐ[k⟦X⟧] A) (hψ : ∀ b : B, ε (ψ b) = ε' b) :
    (TopologicallyFreeModule.restrict ψ).obj
        (TopologicallyFreeModule.monoidalStruct h).tensorUnit =
      (TopologicallyFreeModule.monoidalStruct h').tensorUnit := by
  have hρ : ((Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))).comp ε).comp ψ =
      (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))).comp ε' :=
    AlgHom.ext fun b => congrArg (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))) (hψ b)
  exact congrArg (fun ρ => ({ V := k, ρ := ρ } : TopologicallyFreeModule k B)) hρ

/-- Restriction of scalars along a homomorphism of bialgebras `ψ : B → A`, an algebra map that
preserves the coproduct and the counit, is a monoidal functor from the `A`-modules to the
`B`-modules, for the monoidal categories of `monoidalStruct`: the comparison isomorphisms are
the identities of `(V ⊗ W)[[h]]` and of `k[[h]]`, and their compatibility with the
associativity and unit constraints holds because these constraints are those of `k`-modules on
both sides. -/
theorem exists_monoidal_restrict (ψ : B →ₐ[k⟦X⟧] A)
    (hψΔ : ∀ b : B, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hψε : ∀ b : B, ε (ψ b) = ε' b) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k A))
      (M' : MonoidalCategory (TopologicallyFreeModule k B)),
      M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct h ∧
        M'.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct h' ∧
        Nonempty (@Functor.Monoidal _ _ M _ _ M' (TopologicallyFreeModule.restrict ψ)) :=
  ⟨TopologicallyFreeModule.monoidalCategory h, TopologicallyFreeModule.monoidalCategory h',
    rfl, rfl,
    ⟨@Functor.CoreMonoidal.toMonoidal _ _ (TopologicallyFreeModule.monoidalCategory h) _ _
      (TopologicallyFreeModule.monoidalCategory h') (TopologicallyFreeModule.restrict ψ)
      (@Functor.CoreMonoidal.mk _ _ (TopologicallyFreeModule.monoidalCategory h) _ _
        (TopologicallyFreeModule.monoidalCategory h') (TopologicallyFreeModule.restrict ψ)
        (TopologicallyFreeModule.restrictUnitIso ψ hψε)
        (TopologicallyFreeModule.restrictTensorIso ψ hψΔ)
        (fun f X' => TopologicallyFreeModule.rTensorHom_comp_restrictTensorIso ψ hψΔ f X')
        (fun X' f => TopologicallyFreeModule.lTensorHom_comp_restrictTensorIso ψ hψΔ X' f)
        (fun X Y Z =>
          TopologicallyFreeModule.restrictTensorIso_associativity ψ hψΔ X Y Z _ rfl _ rfl)
        (fun X =>
          TopologicallyFreeModule.restrictTensorIso_left_unitality ψ hψΔ hψε X _ rfl _ rfl)
        (fun X =>
          TopologicallyFreeModule.restrictTensorIso_right_unitality ψ hψΔ hψε X _ rfl _ rfl))⟩⟩

/-- The functor that forgets the action of `A` lands in the topologically free modules over
`k⟦X⟧` itself, which carry no more structure than their constant terms: a series `r` of `k⟦X⟧`
acts on the restricted module as the scalar `r`. -/
theorem restrict_ofId_obj_ρ (M : TopologicallyFreeModule k A) (r : k⟦X⟧) :
    ((TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).obj M).ρ r =
      algebraMap k⟦X⟧ (FormalSeries (Module.End k M.V)) r :=
  M.ρ.commutes r

/-- The functor that forgets the action of a bialgebra `A` carries the tensor product of two
`A`-modules and the unit `A`-module to the tensor product and the unit of the topologically free
`k⟦X⟧`-modules, those of the bialgebra `k⟦X⟧` itself. -/
theorem forget_monoidalStruct :
    (∀ M N : TopologicallyFreeModule k A,
        (TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).obj
            ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N) =
          (TopologicallyFreeModule.monoidalStruct (isBialgebra_self k)).tensorObj
            ((TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).obj M)
            ((TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).obj N)) ∧
      (TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).obj
          (TopologicallyFreeModule.monoidalStruct h).tensorUnit =
        (TopologicallyFreeModule.monoidalStruct (isBialgebra_self k)).tensorUnit :=
  ⟨restrict_monoidalStruct_tensorObj h (isBialgebra_self k) (Algebra.ofId k⟦X⟧ A) fun r =>
      ((completedTensorMap k (Algebra.ofId k⟦X⟧ A) (Algebra.ofId k⟦X⟧ A)).commutes r).trans
        (Δ.commutes r).symm,
    restrict_monoidalStruct_tensorUnit h (isBialgebra_self k) (Algebra.ofId k⟦X⟧ A) fun r =>
      ε.commutes r⟩

/-- **The forgetful functor is a fibre functor.** Restriction of scalars to `k⟦X⟧`, the
functor that forgets the action of a bialgebra `A`, is faithful and is a monoidal functor from
the topologically free `A`-modules to the topologically free `k⟦X⟧`-modules, both with the
monoidal structure of `monoidalStruct`. -/
theorem exists_monoidal_forget :
    (TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A)).Faithful ∧
      ∃ (M : MonoidalCategory (TopologicallyFreeModule k A))
        (M' : MonoidalCategory (TopologicallyFreeModule k k⟦X⟧)),
        M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct h ∧
          M'.toMonoidalCategoryStruct =
            TopologicallyFreeModule.monoidalStruct (isBialgebra_self k) ∧
          Nonempty (@Functor.Monoidal _ _ M _ _ M'
            (TopologicallyFreeModule.restrict (Algebra.ofId k⟦X⟧ A))) :=
  ⟨faithful_restrict (Algebra.ofId k⟦X⟧ A),
    exists_monoidal_restrict h (isBialgebra_self k) (Algebra.ofId k⟦X⟧ A)
      (fun r =>
        ((completedTensorMap k (Algebra.ofId k⟦X⟧ A) (Algebra.ofId k⟦X⟧ A)).commutes r).trans
          (Δ.commutes r).symm)
      fun r => ε.commutes r⟩

end Forget

end Hadic.ModuleCategorySanity
