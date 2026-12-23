/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.TensorCat.PreMetricGroupOf

/-!
# The Gauss sums of a pointed pre-modular category

A pointed braided fusion category has a pre-metric group `(A, q)`: the group of its simple objects
with the self-braiding.  For a ribbon structure the simple object `X` of class `a` has dimension
`d(X) = ±1` and twist `d(X) q(a)`.  When all the dimensions are `1`, the Gauss sums of the category,
in the sense of `TensorCat.gaussSum`, are the classical Gauss sums of `(A, q)`
(Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Example 8.15.2).

## Main results

* `Checks.twistScalar_eq_mul_ribbonScalarDim`: the twist of an invertible object.
* `Checks.gaussSum_eq_sum_of_isGroupOfSimples`: the Gauss sums for any ribbon structure.
* `Checks.gaussSum_eq_gaussSum_of_isPreMetricGroupOf`: the example.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u x

namespace Checks

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- An invertible object of a pre-modular category has dimension `1` or `-1`. -/
theorem ribbonScalarDim_sq_eq_one {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {X : C}
    (hX : IsInvertible X) : ribbonScalarDim k θ X ^ 2 = 1 := by
  have := hC.1
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  obtain ⟨Y, _, hε, -⟩ := hX
  have h1 : ribbonScalarDim k θ (Y ⊗ X) = 1 := by
    rw [ribbonScalarDim_eq_of_iso k θ (asIso (ε_ X Y))]
    exact hC.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hU)
  rw [hC.2.1.ribbonScalarDim_tensor k hU] at h1
  have h2 : ribbonScalarDim k θ Y = ribbonScalarDim k θ X :=
    congrArg (endScalar k) (ribbonDim_eq_of_exactPairing hC.2 X Y)
  rw [sq, ← h1, h2]

variable [IsAlgClosed k]

/-- If the braiding of an invertible object `X` with itself is the scalar `c`, then the twist of
`X` is `c` times the dimension of `X`. -/
theorem twistScalar_eq_mul_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {X : C}
    (hX : IsInvertible X) {c : k} (hc : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    twistScalar k θ X = c * ribbonScalarDim k θ X := by
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hs' : Simple (𝟙_ C ⊗ X) := hX.simple_tensor_right k (𝟙_ C)
  have hs : Simple X := Simple.of_iso (λ_ X).symm
  have hsXX : Simple (X ⊗ X) := hX.simple_tensor_left k X
  have hb := IsLocallyFinite.bijective_algebraMap_end k X
  let a : X ⟶ X := θ.hom.app X
  let a' : X ⟶ X := θ.inv.app X
  have ht : endScalar k a • 𝟙 X = a := endScalar_smul_id_eq hb a
  have ht' : endScalar k a' • 𝟙 X = a' := endScalar_smul_id_eq hb a'
  have hi := endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (X ⊗ X)) (β_ X X).inv
  change twistScalar k θ X • 𝟙 X = _ at ht
  set t := twistScalar k θ X
  set t' := endScalar k a'
  set c' := endScalar k (β_ X X).inv
  have htt : t * t' = 1 := by
    have h : a ≫ a' = 𝟙 X := θ.hom_inv_id_app X
    rw [← ht, ← ht', Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id] at h
    exact smul_id_injective k (id_nonzero X) (h.trans (one_smul k _).symm)
  have hcc : c * c' = 1 := by
    have h := (β_ X X).hom_inv_id
    rw [hc, ← hi, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id] at h
    exact smul_id_injective k (id_nonzero (X ⊗ X)) (h.trans (one_smul k _).symm)
  -- the inverse braiding and the inverse twist have the same trace
  have htr : endScalar k (ribbonTrace θ (β_ X X).inv) = endScalar k (ribbonTrace θ a') :=
    congrArg (endScalar k) (hC.2.ribbonTrace_braiding_inv_self X)
  rw [← hi, ← ht', ribbonTrace_smul, ribbonTrace_smul, endScalar_smul hU, endScalar_smul hU] at htr
  change c' * ribbonScalarDim k θ (X ⊗ X) = t' * ribbonScalarDim k θ X at htr
  rw [hC.2.1.ribbonScalarDim_tensor k hU, ← sq, ribbonScalarDim_sq_eq_one k hC hX] at htr
  linear_combination c * t * htr - t * hcc + c * ribbonScalarDim k θ X * htt

/-- The Gauss sums of a pointed pre-modular category with pre-metric group `(A, q)`: the sum of
`d(a) q(a)` for `τ⁺` and of `d(a) q(a)⁻¹` for `τ⁻`, where `d(a)` is the dimension of the simple
object of class `a`. -/
theorem gaussSum_eq_sum_of_isGroupOfSimples {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {A : Type x}
    [Group A] [Fintype A] {f : A → C} (hf : IsGroupOfSimples f) {q : A → kˣ}
    (hq : ∀ a, (β_ (f a) (f a)).hom = (q a : k) • 𝟙 (f a ⊗ f a)) (ε : ℤˣ) :
    gaussSum k θ ε = ∑ a, ((q a ^ (ε : ℤ) : kˣ) : k) * ribbonScalarDim k θ (f a) := by
  have := hf.simple
  rw [hC.gaussSum_eq_sum_of_complete k f (fun _ _ ⟨e⟩ => hf.eq_of_iso e) hf.exists_iso]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd := ribbonScalarDim_sq_eq_one k hC (hf.isPointed (f a) (hf.simple a))
  rw [twistScalar_eq_mul_ribbonScalarDim k hC (hf.isPointed (f a) (hf.simple a)) (hq a), hd,
    mul_one, mul_zpow, Units.val_zpow_eq_zpow_val]
  congr 1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simpa using inv_eq_of_mul_eq_one_left ((sq _).symm.trans hd)

/-- The Gauss sums of a pointed pre-modular category in which every simple object has dimension `1`
are the classical Gauss sums of its pre-metric group. -/
theorem gaussSum_eq_gaussSum_of_isPreMetricGroupOf {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    (hd : ∀ a : SimpleClass C, ribbonScalarDim k θ a.out = 1) {P : PreMetricGroup.{x} kˣ}
    (hP : IsPreMetricGroupOf k C P) (ε : ℤˣ) : gaussSum k θ ε = P.gaussSum ε := by
  obtain ⟨f, hf, hq⟩ := hP
  let _ := Fintype.ofFinite P.carrier
  rw [gaussSum_eq_sum_of_isGroupOfSimples k hC hf
    (q := fun a => Additive.toMul (P.form a.toAdd)) (fun a => hq a (f a) ⟨Iso.refl _⟩) ε,
    PreMetricGroup.gaussSum, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun a => ?_
  have := hf.simple a
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (f a)
  rw [← ribbonScalarDim_eq_of_iso k θ e, hd, mul_one]

end Checks
