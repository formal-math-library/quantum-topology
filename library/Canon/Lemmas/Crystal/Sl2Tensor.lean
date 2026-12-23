/-
Kashiwara's tensor product rule for quantum `sl₂`.
-/
import Canon.Lemmas.Crystal.Loop.Sl2Lattice
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The tensor product rule for quantum `sl₂`

Let `M₁`, `M₂` be integrable modules of quantum `sl₂` over `ℚ(q)` at a parameter `v` in `q A₀`
(for instance `v = q ^ d`, `d ≥ 1`), and let `E`, `F`, `T` act on `M₁ ⊗ M₂` by
`Crystal.tensorRaise`, `Crystal.tensorLower`, `Crystal.tensorTorus`.  For `u` in `M₁` and `w` in
`M₂` killed by `E`, of weights `m₁` and `m₂`, put `t (a, b) = F^(a) u ⊗ F^(b) w`.  Kashiwara's
rule says that, modulo `q` times the `A₀`-span of the `t (a, b)`, the operator `f̃` sends
`t (a, b)` to `t (a + 1, b)` if `a + b < m₁` and to `t (a, b + 1)` otherwise, and `ẽ` sends it
to `t (a - 1, b)` if `a + b ≤ m₁` and to `t (a, b - 1)` otherwise.

## Main results

* `Crystal.IsSl2.tensor`: the tensor product of two integrable modules of quantum `sl₂` is one,
  for the operators `E ⊗ T⁻¹ + 1 ⊗ E`, `F ⊗ 1 + T ⊗ F`, `T ⊗ T`.
* `Crystal.IsHeadPair`: the hypotheses of the rule.  `Crystal.IsHeadPair.lowerTilde_tmul_sub_mem`
  and `Crystal.IsHeadPair.raiseTilde_tmul_sub_mem` are the rule for `f̃` and for `ẽ`;
  `Crystal.IsHeadPair.lowerTilde_mem` and `Crystal.IsHeadPair.raiseTilde_mem` say that the
  `A₀`-span of the `t (a, b)` is stable under `f̃` and `ẽ`.

## Contents

* The relations `T E = v² E T`, `T F = v⁻² F T`, `(v - v⁻¹) T (E F - F E) = T² - 1` on all
  vectors of an integrable module of quantum `sl₂`, and the converse `Crystal.IsSl2.of_relations`.
* `Crystal.tensorString`: the vectors `t (a, b)`; `Crystal.tensorHead`: the vectors
  `h s = ∑ a ≤ s, c a • t (a, s - a)` killed by `E`, of weight `m₁ + m₂ - 2 s`.
* `Crystal.tmul_tensorLower`: the product of two contravariant forms is contravariant.
* `Crystal.IsPolarizedPair`: the setting of the rule for modules that carry symmetric
  contravariant forms for which `u` and `w` have norm in `1 + q A₀`.  In this setting:
  `IsPolarizedPair.exists_coeff` (the vector `F^(k) (h s)` is congruent to one vector `t (a, b)`
  modulo `q`), `IsPolarizedPair.tensorStringLattice_eq_span_head` (the vectors `F^(k) (h s)` span
  the lattice), and the rule.
* The standard module of highest weight `m` (`Crystal.stdRaise`, `Crystal.stdLower`,
  `Crystal.stdTorus`, `Crystal.stdForm`, `Crystal.isSl2_std`) with its contravariant form, and
  the map `Crystal.stdMap` from it to any integrable module with a vector killed by `E` of
  weight `m`; `Crystal.map_tensorRaise`, `Crystal.map_tensorLower`, `Crystal.map_tensorTorus`:
  tensor products of maps commuting with the operators commute with the operators.

The proof follows Kashiwara.  With forms: the vectors `t (a, b)` are pairwise orthogonal with
norms in `1 + q A₀`, the vectors `F^(k) (h s)` have norm in `1 + q A₀`, and one coefficient of
`F^(k) (h s)` in the `t (a, b)` is seen to lie in `1 + q A₀` by induction on `k`; a sum of
squares argument then puts all the other coefficients in `q A₀`, and Nakayama's lemma shows
that the vectors `F^(k) (h s)` span the lattice.  In general the rule is transported from the
tensor product of two standard modules, which carry forms.
-/

namespace Crystal

open QuantumGroup
open scoped TensorProduct

section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- Two linear maps on an integrable module of quantum `sl₂` that agree on the weight vectors
are equal. -/
theorem IsSl2.linearMap_ext {W : Type*} [AddCommGroup W] [Module K W] (h : IsSl2 v E F T)
    {f g : V →ₗ[K] W}
    (hfg : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → f x = g x) : f = g := by
  have hle : (⊤ : Submodule K V) ≤ LinearMap.eqLocus f g := by
    rw [← h.span_weight]
    refine iSup_le fun m x hx => ?_
    exact hfg m x (Module.End.mem_eigenspace_iff.mp hx)
  exact LinearMap.ext fun x => hle (Submodule.mem_top (x := x))

/-- `T E = v² E T` on an integrable module of quantum `sl₂`. -/
theorem IsSl2.torus_raise (h : IsSl2 v E F T) (x : V) :
    T (E x) = ((v ^ (2 : ℤ) : Kˣ) : K) • E (T x) := by
  have key : T ∘ₗ E = ((v ^ (2 : ℤ) : Kˣ) : K) • (E ∘ₗ T) := by
    refine h.linearMap_ext fun m x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hx, map_smul,
      h.weight_raise m x hx, smul_smul, zpow_add, Units.val_mul, mul_comm]
  exact LinearMap.congr_fun key x

/-- `(v - v⁻¹) T (E F - F E) = T² - 1` on an integrable module of quantum `sl₂`. -/
theorem IsSl2.torus_comm (h : IsSl2 v E F T) (x : V) :
    ((v : K) - ((v⁻¹ : Kˣ) : K)) • T (E (F x) - F (E x)) = T (T x) - x := by
  have key : ((v : K) - ((v⁻¹ : Kˣ) : K)) • (T ∘ₗ (E ∘ₗ F - F ∘ₗ E)) = T ∘ₗ T - LinearMap.id := by
    refine h.linearMap_ext fun m x hx => ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, h.comm m x hx, map_smul, hx, smul_smul, smul_smul,
      LinearMap.sub_apply, LinearMap.comp_apply, hx, map_smul, hx, smul_smul,
      LinearMap.id_apply]
    have h1 := sub_inv_mul_qInt v m
    have h2 := val_zpow_mul_neg v m
    have h3 : ((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v m * ((v ^ m : Kˣ) : K) =
        ((v ^ m : Kˣ) : K) * ((v ^ m : Kˣ) : K) - 1 := by
      linear_combination ((v ^ m : Kˣ) : K) * h1 - h2
    rw [h3, sub_smul, one_smul]
  exact LinearMap.congr_fun key x

/-- `E T⁻¹ = v² T⁻¹ E` on an integrable module of quantum `sl₂`, for an inverse `T'` of `T`. -/
theorem IsSl2.raise_torusInv (h : IsSl2 v E F T) {T' : Module.End K V}
    (hl : ∀ y, T' (T y) = y) (hr : ∀ y, T (T' y) = y) (y : V) :
    E (T' y) = ((v ^ (2 : ℤ) : Kˣ) : K) • T' (E y) := by
  have h1 := h.torus_raise (T' y)
  rw [hr] at h1
  have h2 := congrArg T' h1
  rwa [hl, map_smul] at h2

/-- `F T⁻¹ = v⁻² T⁻¹ F` on an integrable module of quantum `sl₂`, for an inverse `T'` of
`T`. -/
theorem IsSl2.lower_torusInv (h : IsSl2 v E F T) {T' : Module.End K V}
    (hl : ∀ y, T' (T y) = y) (hr : ∀ y, T (T' y) = y) (y : V) :
    F (T' y) = ((v ^ (-2 : ℤ) : Kˣ) : K) • T' (F y) := by
  have h1 := h.torus_lower (T' y)
  rw [hr] at h1
  have h2 := congrArg T' h1
  rwa [hl, map_smul] at h2

/-- Operators `E`, `F`, `T` with `T E = v² E T`, `T F = v⁻² F T` and
`(v - v⁻¹) T (E F - F E) = T² - 1`, with `E` and `F` locally nilpotent and `T` diagonalisable
with eigenvalues the powers of `v`, make an integrable module of quantum `sl₂`. -/
theorem IsSl2.of_relations (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTE : ∀ x, T (E x) = ((v ^ (2 : ℤ) : Kˣ) : K) • E (T x))
    (hTF : ∀ x, T (F x) = ((v ^ (-2 : ℤ) : Kˣ) : K) • F (T x))
    (hC : ∀ x, ((v : K) - ((v⁻¹ : Kˣ) : K)) • T (E (F x) - F (E x)) = T (T x) - x)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    (hspan : ⨆ m : ℤ, Module.End.eigenspace T ((v ^ m : Kˣ) : K) = ⊤) : IsSl2 v E F T where
  not_root := hv
  weight_raise := by
    intro m z hz
    rw [hTE, hz, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, add_comm]
  weight_lower := by
    intro m z hz
    rw [hTF, hz, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, add_comm, sub_eq_add_neg]
  comm := by
    intro m z hz
    have hC' := hC z
    have hw : T (E (F z) - F (E z)) = ((v ^ m : Kˣ) : K) • (E (F z) - F (E z)) := by
      rw [map_sub, hTE, hTF, hTF, hTE, hz]
      simp only [map_smul, smul_smul, ← Units.val_mul, ← zpow_add, smul_sub]
      congr 3 <;> ring_nf
    rw [hw, hz, map_smul, hz, smul_smul, smul_smul] at hC'
    have h1 := sub_inv_mul_qInt v m
    have h2 := val_zpow_mul_neg v m
    have hne : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact sub_inv_ne_zero_of_not_root hv
    have hne' : ((v : K) - ((v⁻¹ : Kˣ) : K)) * ((v ^ m : Kˣ) : K) ≠ 0 :=
      mul_ne_zero hne (Units.ne_zero _)
    have h3 : (((v : K) - ((v⁻¹ : Kˣ) : K)) * ((v ^ m : Kˣ) : K)) • (E (F z) - F (E z)) =
        (((v : K) - ((v⁻¹ : Kˣ) : K)) * ((v ^ m : Kˣ) : K)) • (qInt v m • z) := by
      rw [hC', smul_smul]
      have h4 : ((v : K) - ((v⁻¹ : Kˣ) : K)) * ((v ^ m : Kˣ) : K) * qInt v m =
          ((v ^ m : Kˣ) : K) * ((v ^ m : Kˣ) : K) - 1 := by
        linear_combination ((v ^ m : Kˣ) : K) * h1 - h2
      rw [h4, sub_smul, one_smul]
    exact smul_right_injective _ hne' h3
  nilpotent_raise := hE
  nilpotent_lower := hF
  span_weight := hspan

/-- If `E ^ N` kills `x`, so does every higher power. -/
theorem pow_apply_eq_zero_of_le {f : Module.End K V} {x : V} {N N' : ℕ} (hN : (f ^ N) x = 0)
    (hNN' : N ≤ N') : (f ^ N') x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  rw [add_comm, pow_add, Module.End.mul_apply, hN, map_zero]

/-- In a module of quantum `sl₂`, `F^(a) u` has weight `m - 2 a` when `u` has weight `m`. -/
theorem torus_dividedPowerInt {V : Type*} [AddCommGroup V] [Module K V] {v : Kˣ}
    {E F T : Module.End K V} (h : IsSl2 v E F T) {m : ℤ} {u : V}
    (hu : T u = ((v ^ m : Kˣ) : K) • u) (a : ℕ) :
    T (dividedPowerInt v F a u) = ((v ^ (m - 2 * a) : Kˣ) : K) • dividedPowerInt v F a u := by
  rw [dividedPowerInt_natCast, LinearMap.smul_apply, map_smul,
    weight_pow_lower h.weight_lower hu a, smul_comm]

end Operators

section Tensor

variable {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂]
variable {v : Kˣ} {E₁ F₁ T₁ : Module.End K M₁} {E₂ F₂ T₂ T₂' : Module.End K M₂}

/-- The tensor product of a vector of weight `m` and a vector of weight `m'` has weight
`m + m'`. -/
theorem tensorTorus_tmul_of_eigen {v : Kˣ} {T₁ : Module.End K M₁} {T₂ : Module.End K M₂}
    {m m' : ℤ} {x : M₁} {y : M₂} (hx : T₁ x = ((v ^ m : Kˣ) : K) • x)
    (hy : T₂ y = ((v ^ m' : Kˣ) : K) • y) :
    tensorTorus T₁ T₂ (x ⊗ₜ[K] y) = ((v ^ (m + m') : Kˣ) : K) • (x ⊗ₜ[K] y) := by
  rw [tensorTorus_tmul, hx, hy, TensorProduct.smul_tmul_smul, zpow_add, Units.val_mul]

/-- `T E = v² E T` for the operators of a tensor product. -/
theorem IsSl2.tensorTorus_tensorRaise (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y) (z : M₁ ⊗[K] M₂) :
    tensorTorus T₁ T₂ (tensorRaise E₁ T₂' E₂ z) =
      ((v ^ (2 : ℤ) : Kˣ) : K) • tensorRaise E₁ T₂' E₂ (tensorTorus T₁ T₂ z) := by
  have key : tensorTorus T₁ T₂ ∘ₗ tensorRaise E₁ T₂' E₂ =
      ((v ^ (2 : ℤ) : Kˣ) : K) • (tensorRaise E₁ T₂' E₂ ∘ₗ tensorTorus T₁ T₂) := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorRaise_tmul, tensorTorus_tmul,
      map_add, hl, hr, h₁.torus_raise x, h₂.torus_raise y, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]
  exact LinearMap.congr_fun key z

/-- `T F = v⁻² F T` for the operators of a tensor product. -/
theorem IsSl2.tensorTorus_tensorLower (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (z : M₁ ⊗[K] M₂) :
    tensorTorus T₁ T₂ (tensorLower F₁ T₁ F₂ z) =
      ((v ^ (-2 : ℤ) : Kˣ) : K) • tensorLower F₁ T₁ F₂ (tensorTorus T₁ T₂ z) := by
  have key : tensorTorus T₁ T₂ ∘ₗ tensorLower F₁ T₁ F₂ =
      ((v ^ (-2 : ℤ) : Kˣ) : K) • (tensorLower F₁ T₁ F₂ ∘ₗ tensorTorus T₁ T₂) := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorLower_tmul, tensorTorus_tmul,
      map_add, h₁.torus_lower x, h₂.torus_lower y, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]
  exact LinearMap.congr_fun key z

/-- `(v - v⁻¹) T (E F - F E) = T² - 1` for the operators of a tensor product. -/
theorem IsSl2.tensorTorus_comm (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y) (z : M₁ ⊗[K] M₂) :
    ((v : K) - ((v⁻¹ : Kˣ) : K)) • tensorTorus T₁ T₂
        (tensorRaise E₁ T₂' E₂ (tensorLower F₁ T₁ F₂ z) -
          tensorLower F₁ T₁ F₂ (tensorRaise E₁ T₂' E₂ z)) =
      tensorTorus T₁ T₂ (tensorTorus T₁ T₂ z) - z := by
  have key : ((v : K) - ((v⁻¹ : Kˣ) : K)) • (tensorTorus T₁ T₂ ∘ₗ
        (tensorRaise E₁ T₂' E₂ ∘ₗ tensorLower F₁ T₁ F₂ -
          tensorLower F₁ T₁ F₂ ∘ₗ tensorRaise E₁ T₂' E₂)) =
      tensorTorus T₁ T₂ ∘ₗ tensorTorus T₁ T₂ - LinearMap.id := by
    refine TensorProduct.ext' fun x y => ?_
    have e1 : tensorRaise E₁ T₂' E₂ (tensorLower F₁ T₁ F₂ (x ⊗ₜ[K] y)) -
        tensorLower F₁ T₁ F₂ (tensorRaise E₁ T₂' E₂ (x ⊗ₜ[K] y)) =
        (E₁ (F₁ x) - F₁ (E₁ x)) ⊗ₜ[K] T₂' y + T₁ x ⊗ₜ[K] (E₂ (F₂ y) - F₂ (E₂ y)) := by
      have h3 : T₁ (E₁ x) ⊗ₜ[K] F₂ (T₂' y) = E₁ (T₁ x) ⊗ₜ[K] T₂' (F₂ y) := by
        rw [h₁.torus_raise x, h₂.lower_torusInv hl hr y, TensorProduct.smul_tmul_smul,
          ← Units.val_mul, ← zpow_add]
        simp
      simp only [tensorLower_tmul, tensorRaise_tmul, map_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, h3]
      abel
    have e2 := h₁.torus_comm x
    have e3 := h₂.torus_comm y
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, e1, map_add, tensorTorus_tmul, hr, smul_add]
    rw [TensorProduct.smul_tmul', e2, ← TensorProduct.tmul_smul, e3,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  exact LinearMap.congr_fun key z

/-- If `E ^ N` kills `y`, it kills `T⁻¹ y`. -/
theorem IsSl2.raise_pow_torusInv_eq_zero (h : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y) {N : ℕ} {y : M₂}
    (hy : (E₂ ^ N) y = 0) : (E₂ ^ N) (T₂' y) = 0 := by
  induction N generalizing y with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hy
    rw [hy, map_zero, map_zero]
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply] at hy ⊢
    rw [h.raise_torusInv hl hr, map_smul, ih hy, smul_zero]

/-- If `F ^ N` kills `x`, it kills `T x`. -/
theorem IsSl2.lower_pow_torus_eq_zero (h : IsSl2 v E₁ F₁ T₁) {N : ℕ} {x : M₁}
    (hx : (F₁ ^ N) x = 0) : (F₁ ^ N) (T₁ x) = 0 := by
  induction N generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hx
    rw [hx, map_zero, map_zero]
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply] at hx ⊢
    have h1 : F₁ (T₁ x) = ((v ^ (2 : ℤ) : Kˣ) : K) • T₁ (F₁ x) := by
      rw [h.torus_lower, smul_smul, ← Units.val_mul, ← zpow_add]
      simp
    rw [h1, map_smul, ih hx, smul_zero]

/-- The operator `E` of a tensor product is nilpotent on pure tensors. -/
theorem IsSl2.tensorRaise_pow_tmul_eq_zero (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y) (n : ℕ) :
    ∀ (N₁ N₂ : ℕ) (x : M₁) (y : M₂), N₁ + N₂ ≤ n + 1 → (E₁ ^ N₁) x = 0 → (E₂ ^ N₂) y = 0 →
      (tensorRaise E₁ T₂' E₂ ^ n) (x ⊗ₜ[K] y) = 0 := by
  induction n with
  | zero =>
    intro N₁ N₂ x y hN hx hy
    rcases Nat.eq_zero_or_pos N₁ with rfl | h1
    · rw [pow_zero, Module.End.one_apply] at hx
      rw [hx, TensorProduct.zero_tmul, map_zero]
    · obtain rfl : N₂ = 0 := by omega
      rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, TensorProduct.tmul_zero, map_zero]
  | succ n ih =>
    intro N₁ N₂ x y hN hx hy
    rcases Nat.eq_zero_or_pos N₁ with rfl | h1
    · rw [pow_zero, Module.End.one_apply] at hx
      rw [hx, TensorProduct.zero_tmul, map_zero]
    rcases Nat.eq_zero_or_pos N₂ with rfl | h2
    · rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, TensorProduct.tmul_zero, map_zero]
    obtain ⟨N₁, rfl⟩ : ∃ k, N₁ = k + 1 := ⟨N₁ - 1, by omega⟩
    obtain ⟨N₂, rfl⟩ : ∃ k, N₂ = k + 1 := ⟨N₂ - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply] at hx hy
    rw [pow_succ, Module.End.mul_apply, tensorRaise_tmul, map_add,
      ih N₁ (N₂ + 1) (E₁ x) (T₂' y) (by omega) hx
        (h₂.raise_pow_torusInv_eq_zero hl hr (by rw [pow_succ, Module.End.mul_apply, hy])),
      ih (N₁ + 1) N₂ x (E₂ y) (by omega) (by rw [pow_succ, Module.End.mul_apply, hx]) hy,
      add_zero]

/-- The operator `F` of a tensor product is nilpotent on pure tensors. -/
theorem IsSl2.tensorLower_pow_tmul_eq_zero (h₁ : IsSl2 v E₁ F₁ T₁) (n : ℕ) :
    ∀ (N₁ N₂ : ℕ) (x : M₁) (y : M₂), N₁ + N₂ ≤ n + 1 → (F₁ ^ N₁) x = 0 → (F₂ ^ N₂) y = 0 →
      (tensorLower F₁ T₁ F₂ ^ n) (x ⊗ₜ[K] y) = 0 := by
  induction n with
  | zero =>
    intro N₁ N₂ x y hN hx hy
    rcases Nat.eq_zero_or_pos N₁ with rfl | h1
    · rw [pow_zero, Module.End.one_apply] at hx
      rw [hx, TensorProduct.zero_tmul, map_zero]
    · obtain rfl : N₂ = 0 := by omega
      rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, TensorProduct.tmul_zero, map_zero]
  | succ n ih =>
    intro N₁ N₂ x y hN hx hy
    rcases Nat.eq_zero_or_pos N₁ with rfl | h1
    · rw [pow_zero, Module.End.one_apply] at hx
      rw [hx, TensorProduct.zero_tmul, map_zero]
    rcases Nat.eq_zero_or_pos N₂ with rfl | h2
    · rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, TensorProduct.tmul_zero, map_zero]
    obtain ⟨N₁, rfl⟩ : ∃ k, N₁ = k + 1 := ⟨N₁ - 1, by omega⟩
    obtain ⟨N₂, rfl⟩ : ∃ k, N₂ = k + 1 := ⟨N₂ - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply] at hx hy
    rw [pow_succ, Module.End.mul_apply, tensorLower_tmul, map_add,
      ih N₁ (N₂ + 1) (F₁ x) y (by omega) hx (by rw [pow_succ, Module.End.mul_apply, hy]),
      ih (N₁ + 1) N₂ (T₁ x) (F₂ y) (by omega)
        (h₁.lower_pow_torus_eq_zero (by rw [pow_succ, Module.End.mul_apply, hx])) hy,
      add_zero]

/-- A locally nilpotent operator on the pure tensors is locally nilpotent. -/
theorem exists_pow_apply_eq_zero_of_tmul {f : Module.End K (M₁ ⊗[K] M₂)}
    (hf : ∀ (x : M₁) (y : M₂), ∃ N : ℕ, (f ^ N) (x ⊗ₜ[K] y) = 0) (z : M₁ ⊗[K] M₂) :
    ∃ N : ℕ, (f ^ N) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y => exact hf x y
  | add a b ha hb =>
    obtain ⟨Na, hNa⟩ := ha
    obtain ⟨Nb, hNb⟩ := hb
    refine ⟨max Na Nb, ?_⟩
    rw [map_add, pow_apply_eq_zero_of_le hNa (le_max_left _ _),
      pow_apply_eq_zero_of_le hNb (le_max_right _ _), add_zero]

/-- The tensor product of two integrable modules of quantum `sl₂` is spanned by its weight
vectors. -/
theorem IsSl2.iSup_eigenspace_tensorTorus (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂) :
    ⨆ m : ℤ, Module.End.eigenspace (tensorTorus T₁ T₂) ((v ^ m : Kˣ) : K) = ⊤ := by
  suffices key : ∀ z : M₁ ⊗[K] M₂,
      z ∈ ⨆ m : ℤ, Module.End.eigenspace (tensorTorus T₁ T₂) ((v ^ m : Kˣ) : K) from
    eq_top_iff.mpr fun z _ => key z
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul x y =>
    have hx : x ∈ ⨆ m : ℤ, Module.End.eigenspace T₁ ((v ^ m : Kˣ) : K) := by
      rw [h₁.span_weight]
      trivial
    have hy : y ∈ ⨆ m : ℤ, Module.End.eigenspace T₂ ((v ^ m : Kˣ) : K) := by
      rw [h₂.span_weight]
      trivial
    refine Submodule.iSup_induction _ (motive := fun x => x ⊗ₜ[K] y ∈
      ⨆ m : ℤ, Module.End.eigenspace (tensorTorus T₁ T₂) ((v ^ m : Kˣ) : K)) hx ?_ ?_ ?_
    · intro m x hx
      refine Submodule.iSup_induction _ (motive := fun y => x ⊗ₜ[K] y ∈
        ⨆ m : ℤ, Module.End.eigenspace (tensorTorus T₁ T₂) ((v ^ m : Kˣ) : K)) hy ?_ ?_ ?_
      · intro m' y hy
        refine Submodule.mem_iSup_of_mem (m + m') ?_
        rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
        exact tensorTorus_tmul_of_eigen hx hy
      · rw [TensorProduct.tmul_zero]
        exact zero_mem _
      · intro a b ha hb
        rw [TensorProduct.tmul_add]
        exact add_mem ha hb
    · rw [TensorProduct.zero_tmul]
      exact zero_mem _
    · intro a b ha hb
      rw [TensorProduct.add_tmul]
      exact add_mem ha hb

/-- The tensor product of two integrable modules of quantum `sl₂` is an integrable module of
quantum `sl₂` for the operators `E ⊗ T⁻¹ + 1 ⊗ E`, `F ⊗ 1 + T ⊗ F` and `T ⊗ T`. -/
theorem IsSl2.tensor (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y) :
    IsSl2 v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) := by
  refine IsSl2.of_relations h₁.not_root (h₁.tensorTorus_tensorRaise h₂ hl hr)
    (h₁.tensorTorus_tensorLower h₂) (h₁.tensorTorus_comm h₂ hl hr)
    (exists_pow_apply_eq_zero_of_tmul fun x y => ?_)
    (exists_pow_apply_eq_zero_of_tmul fun x y => ?_) (h₁.iSup_eigenspace_tensorTorus h₂)
  · obtain ⟨N₁, hN₁⟩ := h₁.nilpotent_raise x
    obtain ⟨N₂, hN₂⟩ := h₂.nilpotent_raise y
    exact ⟨N₁ + N₂, h₂.tensorRaise_pow_tmul_eq_zero hl hr (N₁ + N₂) N₁ N₂ x y (by omega)
      hN₁ hN₂⟩
  · obtain ⟨N₁, hN₁⟩ := h₁.nilpotent_lower x
    obtain ⟨N₂, hN₂⟩ := h₂.nilpotent_lower y
    exact ⟨N₁ + N₂, h₁.tensorLower_pow_tmul_eq_zero (N₁ + N₂) N₁ N₂ x y (by omega) hN₁ hN₂⟩

end Tensor

section DividedPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- `F F^(a) = [a + 1] F^(a+1)` when `v` is not a root of unity. -/
theorem lower_dividedPowerInt (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (F : Module.End K V) (a : ℕ)
    (x : V) :
    F (dividedPowerInt v F a x) =
      qInt v ((a : ℤ) + 1) • dividedPowerInt v F ((a + 1 : ℕ) : ℤ) x := by
  have h1 : qInt v ((a : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hv (by omega)
  have h2 : qFactorial v a ≠ 0 := qFactorial_ne_zero_of_not_root hv a
  rw [dividedPowerInt_natCast, dividedPowerInt_natCast, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, smul_smul, qFactorial_succ, pow_succ', Module.End.mul_apply]
  congr 1
  field_simp

/-- `E F^(a+1) u = [m - a] F^(a) u` for `u` killed by `E` of weight `m`. -/
theorem IsSl2.raise_dividedPowerInt_succ (h : IsSl2 v E F T) {m : ℤ} {u : V}
    (hu : E u = 0) (hT : T u = ((v ^ m : Kˣ) : K) • u) (a : ℕ) :
    E (dividedPowerInt v F ((a + 1 : ℕ) : ℤ) u) = qInt v (m - a) • dividedPowerInt v F a u := by
  have h1 : qInt v ((a : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root h.not_root (by omega)
  have h2 : qFactorial v a ≠ 0 := qFactorial_ne_zero_of_not_root h.not_root a
  rw [dividedPowerInt_natCast, dividedPowerInt_natCast, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, raise_pow_lower_succ h.weight_lower h.comm hT a, hu,
    map_zero, zero_add, smul_smul, smul_smul, qFactorial_succ]
  congr 1
  field_simp

/-- `F^(a) u = 0` for `a > m` when `u` is killed by `E` and has weight `m`. -/
theorem IsSl2.dividedPowerInt_eq_zero_of_lt (h : IsSl2 v E F T) {m : ℕ} {u : V}
    (hu : E u = 0) (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) {a : ℕ} (ha : m < a) :
    dividedPowerInt v F a u = 0 := by
  rw [dividedPowerInt_natCast, LinearMap.smul_apply,
    pow_apply_eq_zero_of_le
      (lower_pow_succ_eq_zero h.not_root h.weight_lower h.comm h.nilpotent_lower hT hu) ha,
    smul_zero]

/-- In a module of quantum `sl₂`, `T⁻¹ F^(a) u = v ^ (-(m - 2 a)) F^(a) u` when `u` has
weight `m`. -/
theorem torusInv_dividedPowerInt (h : IsSl2 v E F T) {T' : Module.End K V}
    (hl : ∀ y, T' (T y) = y) {m : ℤ} {u : V}
    (hu : T u = ((v ^ m : Kˣ) : K) • u) (a : ℕ) :
    T' (dividedPowerInt v F a u) =
      ((v ^ (-(m - 2 * a)) : Kˣ) : K) • dividedPowerInt v F a u := by
  have h4 := congrArg T' (torus_dividedPowerInt h hu a)
  rw [hl, map_smul] at h4
  have h5 := congrArg (fun y => ((v ^ (-(m - 2 * a)) : Kˣ) : K) • y) h4
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at h5
  exact h5.symm

end DividedPower

section TensorString

variable {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂]
variable {v : Kˣ} {E₁ F₁ T₁ : Module.End K M₁} {E₂ F₂ T₂ T₂' : Module.End K M₂}

/-- The product of two contravariant forms, the first of which is symmetric for `T`, is
contravariant for the operators of the tensor product: if `(F a, b) = (a, c T E b)` on both
factors, the same holds on the tensor product. -/
theorem tmul_tensorLower (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂) (c : K)
    (hB₁ : ∀ a b, B₁ (F₁ a) b = B₁ a (c • T₁ (E₁ b)))
    (hT₁ : ∀ a b, B₁ (T₁ a) b = B₁ a (T₁ b))
    (hB₂ : ∀ a b, B₂ (F₂ a) b = B₂ a (c • T₂ (E₂ b))) (hr : ∀ y, T₂ (T₂' y) = y)
    (z z' : M₁ ⊗[K] M₂) :
    (B₁.tmul B₂) (tensorLower F₁ T₁ F₂ z) z' =
      (B₁.tmul B₂) z (c • tensorTorus T₁ T₂ (tensorRaise E₁ T₂' E₂ z')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul x' y' =>
      simp only [tensorLower_tmul, tensorRaise_tmul, tensorTorus_tmul, map_add, map_smul,
        LinearMap.add_apply, LinearMap.BilinForm.tensorDistrib_tmul, hB₁, hB₂, hT₁, hr,
        smul_eq_mul]
      ring

/-- The vectors `F^(a) u ⊗ F^(b) w` of a tensor product, indexed by the pairs `(a, b)`. -/
noncomputable def tensorString (v : Kˣ) (F₁ : Module.End K M₁) (F₂ : Module.End K M₂) (u : M₁)
    (w : M₂) (p : ℕ × ℕ) : M₁ ⊗[K] M₂ :=
  dividedPowerInt v F₁ p.1 u ⊗ₜ[K] dividedPowerInt v F₂ p.2 w

/-- `F (t (a, b)) = [a + 1] t (a + 1, b) + v ^ (m₁ - 2 a) [b + 1] t (a, b + 1)` for the
vectors `t (a, b) = F^(a) u ⊗ F^(b) w`, when `u` has weight `m₁`. -/
theorem tensorLower_tensorString (h₁ : IsSl2 v E₁ F₁ T₁) {m₁ : ℤ} {u : M₁}
    (hTu : T₁ u = ((v ^ m₁ : Kˣ) : K) • u) (w : M₂) (p : ℕ × ℕ) :
    tensorLower F₁ T₁ F₂ (tensorString v F₁ F₂ u w p) =
      qInt v ((p.1 : ℤ) + 1) • tensorString v F₁ F₂ u w (p.1 + 1, p.2) +
        (((v ^ (m₁ - 2 * p.1) : Kˣ) : K) * qInt v ((p.2 : ℤ) + 1)) •
          tensorString v F₁ F₂ u w (p.1, p.2 + 1) := by
  unfold tensorString
  rw [tensorLower_tmul, lower_dividedPowerInt h₁.not_root, lower_dividedPowerInt h₁.not_root,
    torus_dividedPowerInt h₁ hTu, TensorProduct.smul_tmul', TensorProduct.smul_tmul_smul]

/-- The vector `t (a, b) = F^(a) u ⊗ F^(b) w` has weight `m₁ + m₂ - 2 (a + b)`. -/
theorem tensorTorus_tensorString (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂) {m₁ m₂ : ℤ}
    {u : M₁} {w : M₂} (hTu : T₁ u = ((v ^ m₁ : Kˣ) : K) • u)
    (hTw : T₂ w = ((v ^ m₂ : Kˣ) : K) • w) (p : ℕ × ℕ) :
    tensorTorus T₁ T₂ (tensorString v F₁ F₂ u w p) =
      ((v ^ (m₁ + m₂ - 2 * (p.1 + p.2 : ℕ)) : Kˣ) : K) • tensorString v F₁ F₂ u w p := by
  unfold tensorString
  rw [tensorTorus_tmul_of_eigen (torus_dividedPowerInt h₁ hTu p.1)
    (torus_dividedPowerInt h₂ hTw p.2)]
  congr 3
  push_cast
  ring

/-- The vector `t (a, b) = F^(a) u ⊗ F^(b) w` vanishes for `a > m₁` or `b > m₂`. -/
theorem tensorString_eq_zero (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂) {m₁ m₂ : ℕ}
    {u : M₁} {w : M₂} (hu : E₁ u = 0) (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u)
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) {p : ℕ × ℕ}
    (hp : m₁ < p.1 ∨ m₂ < p.2) : tensorString v F₁ F₂ u w p = 0 := by
  unfold tensorString
  rcases hp with hp | hp
  · rw [h₁.dividedPowerInt_eq_zero_of_lt hu hTu hp, TensorProduct.zero_tmul]
  · rw [h₂.dividedPowerInt_eq_zero_of_lt hw hTw hp, TensorProduct.tmul_zero]

/-- The part `E ⊗ T⁻¹` of the operator `E` of a tensor product, on the vectors
`t (a + 1, b)`. -/
theorem map_raise_torusInv_tensorString_succ (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) {m₁ m₂ : ℤ} {u : M₁} {w : M₂} (hu : E₁ u = 0)
    (hTu : T₁ u = ((v ^ m₁ : Kˣ) : K) • u) (hTw : T₂ w = ((v ^ m₂ : Kˣ) : K) • w) (a b : ℕ) :
    TensorProduct.map E₁ T₂' (tensorString v F₁ F₂ u w (a + 1, b)) =
      (qInt v (m₁ - a) * ((v ^ (-(m₂ - 2 * b)) : Kˣ) : K)) • tensorString v F₁ F₂ u w (a, b) := by
  unfold tensorString
  rw [TensorProduct.map_tmul, h₁.raise_dividedPowerInt_succ hu hTu a,
    torusInv_dividedPowerInt h₂ hl hTw b, TensorProduct.smul_tmul_smul]

/-- The part `E ⊗ T⁻¹` of the operator `E` of a tensor product kills the vectors `t (0, b)`. -/
theorem map_raise_torusInv_tensorString_zero {u : M₁} (w : M₂) (hu : E₁ u = 0) (b : ℕ) :
    TensorProduct.map E₁ T₂' (tensorString v F₁ F₂ u w (0, b)) = 0 := by
  unfold tensorString
  rw [TensorProduct.map_tmul, Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, hu,
    TensorProduct.zero_tmul]

/-- The part `1 ⊗ E` of the operator `E` of a tensor product, on the vectors `t (a, b + 1)`. -/
theorem map_id_raise_tensorString_succ (h₂ : IsSl2 v E₂ F₂ T₂) {m₂ : ℤ} (u : M₁) {w : M₂}
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ m₂ : Kˣ) : K) • w) (a b : ℕ) :
    TensorProduct.map LinearMap.id E₂ (tensorString v F₁ F₂ u w (a, b + 1)) =
      qInt v (m₂ - b) • tensorString v F₁ F₂ u w (a, b) := by
  unfold tensorString
  rw [TensorProduct.map_tmul, h₂.raise_dividedPowerInt_succ hw hTw b, LinearMap.id_apply,
    TensorProduct.tmul_smul]

/-- The part `1 ⊗ E` of the operator `E` of a tensor product kills the vectors `t (a, 0)`. -/
theorem map_id_raise_tensorString_zero (u : M₁) {w : M₂} (hw : E₂ w = 0) (a : ℕ) :
    TensorProduct.map LinearMap.id E₂ (tensorString v F₁ F₂ u w (a, 0)) = 0 := by
  unfold tensorString
  rw [TensorProduct.map_tmul, Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, hw,
    TensorProduct.tmul_zero]

/-- The coefficients `c a` of the vector `∑ a ≤ s, c a • t (a, s - a)` killed by `E` in a
tensor product: `c 0 = 1` and
`c (a + 1) = - v ^ (m₂ - 2 s + 2 a + 2) [m₂ - s + a + 1] / [m₁ - a] c a`. -/
noncomputable def headCoeff (v : Kˣ) (m₁ m₂ s : ℕ) : ℕ → K
  | 0 => 1
  | a + 1 => -(((v ^ ((m₂ : ℤ) - 2 * s + 2 * a + 2) : Kˣ) : K) *
      qInt v ((m₂ : ℤ) - s + a + 1) / qInt v ((m₁ : ℤ) - a)) * headCoeff v m₁ m₂ s a

/-- The first coefficient is `1`. -/
theorem headCoeff_zero (v : Kˣ) (m₁ m₂ s : ℕ) : headCoeff v m₁ m₂ s 0 = 1 := rfl

/-- The recursion of the coefficients. -/
theorem headCoeff_succ (v : Kˣ) (m₁ m₂ s a : ℕ) :
    headCoeff v m₁ m₂ s (a + 1) = -(((v ^ ((m₂ : ℤ) - 2 * s + 2 * a + 2) : Kˣ) : K) *
      qInt v ((m₂ : ℤ) - s + a + 1) / qInt v ((m₁ : ℤ) - a)) * headCoeff v m₁ m₂ s a := rfl

/-- The vector `h s = ∑ a ≤ s, c a • t (a, s - a)` of a tensor product, which is killed by `E`
and has weight `m₁ + m₂ - 2 s`. -/
noncomputable def tensorHead (v : Kˣ) (F₁ : Module.End K M₁) (F₂ : Module.End K M₂) (u : M₁)
    (w : M₂) (m₁ m₂ s : ℕ) : M₁ ⊗[K] M₂ :=
  ∑ a ∈ Finset.range (s + 1), headCoeff v m₁ m₂ s a • tensorString v F₁ F₂ u w (a, s - a)

/-- The vector `h s` is killed by the operator `E` of the tensor product, for `s ≤ m₁`. -/
theorem tensorRaise_tensorHead (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) {m₁ m₂ s : ℕ} (hs : s ≤ m₁) {u : M₁} {w : M₂} (hu : E₁ u = 0)
    (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u) (hw : E₂ w = 0)
    (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) :
    tensorRaise E₁ T₂' E₂ (tensorHead v F₁ F₂ u w m₁ m₂ s) = 0 := by
  unfold tensorHead tensorRaise
  rw [LinearMap.add_apply, map_sum, map_sum, Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [map_smul]
  rw [Nat.sub_zero, map_raise_torusInv_tensorString_zero w hu, smul_zero, add_zero, Nat.sub_self,
    map_id_raise_tensorString_zero u hw, smul_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_range] at ha
  have e : s - a = (s - (a + 1)) + 1 := by omega
  have hne : qInt v ((m₁ : ℤ) - a) ≠ 0 := qInt_ne_zero_of_not_root h₁.not_root (by omega)
  have hc : ((s - (a + 1) : ℕ) : ℤ) = (s : ℤ) - a - 1 := by omega
  rw [e, map_raise_torusInv_tensorString_succ h₁ h₂ hl hu hTu hTw,
    map_id_raise_tensorString_succ h₂ u hw hTw, smul_smul, smul_smul, ← add_smul, hc,
    headCoeff_succ]
  have h3 := val_zpow_mul_neg v ((m₂ : ℤ) - 2 * s + 2 * a + 2)
  rw [show -((m₂ : ℤ) - 2 * ((s : ℤ) - a - 1)) = -((m₂ : ℤ) - 2 * s + 2 * a + 2) by ring,
    show (m₂ : ℤ) - ((s : ℤ) - a - 1) = (m₂ : ℤ) - s + a + 1 by ring]
  convert zero_smul K _ using 2
  field_simp
  linear_combination (-qInt v ((m₂ : ℤ) - s + a + 1) * headCoeff v m₁ m₂ s a) * h3

/-- The vector `h s` has weight `m₁ + m₂ - 2 s`. -/
theorem tensorTorus_tensorHead (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂) {m₁ m₂ s : ℕ}
    {u : M₁} {w : M₂} (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u)
    (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) :
    tensorTorus T₁ T₂ (tensorHead v F₁ F₂ u w m₁ m₂ s) =
      ((v ^ ((m₁ : ℤ) + m₂ - 2 * s) : Kˣ) : K) • tensorHead v F₁ F₂ u w m₁ m₂ s := by
  unfold tensorHead
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [map_smul, tensorTorus_tensorString h₁ h₂ hTu hTw, smul_comm]
  congr 4
  simp only
  omega

end TensorString

section Valuation

variable {v : (RatFunc ℚ)ˣ}

/-- For `v` in `q A₀` and `e + b = a + d`, the quotient `v ^ e [a + 1] / [b + 1]` is `v ^ d`
times an element of `1 + q A₀`. -/
theorem exists_zpow_mul_qInt_div (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {e : ℤ} {a b d : ℕ} (h : e + b = a + d) :
    ∃ c : RatFunc ℚ, evalZero c = 1 ∧
      ((v ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qInt v ((a : ℤ) + 1) / qInt v ((b : ℤ) + 1) =
        (v : RatFunc ℚ) ^ d * c := by
  have ha := evalZero_pow_mul_qInt hv hv0 a
  have hb := evalZero_pow_mul_qInt hv hv0 b
  refine ⟨((v : RatFunc ℚ) ^ a * qInt v ((a : ℤ) + 1)) *
    ((v : RatFunc ℚ) ^ b * qInt v ((b : ℤ) + 1))⁻¹,
    evalZero_mul_eq_one ha (evalZero_inv_eq_one hb), ?_⟩
  have hne : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
  have hb0 : qInt v ((b : ℤ) + 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, evalZero_zero] at hb
    exact zero_ne_one hb
  have he : ((v ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * (v : RatFunc ℚ) ^ b =
      (v : RatFunc ℚ) ^ d * (v : RatFunc ℚ) ^ a := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ hne, ← zpow_add₀ hne]
    congr 1
    omega
  field_simp
  linear_combination qInt v ((a : ℤ) + 1) * he

/-- For `v` in `q A₀`, `e + b = a + d` and `x` regular at `0`, the product
`v ^ e [a + 1] / [b + 1] x` is regular at `0`; its value at `0` is that of `x` if `d = 0` and
`0` otherwise. -/
theorem evalZero_zpow_mul_qInt_div_mul (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {e : ℤ} {a b d : ℕ} (h : e + b = a + d)
    {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    ((v ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qInt v ((a : ℤ) + 1) / qInt v ((b : ℤ) + 1) * x ∈
        regularAtZero ∧
      evalZero (((v ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qInt v ((a : ℤ) + 1) /
        qInt v ((b : ℤ) + 1) * x) = if d = 0 then evalZero x else 0 := by
  obtain ⟨c, hc, hec⟩ := exists_zpow_mul_qInt_div hv hv0 h
  have hcm := mem_regularAtZero_of_evalZero_eq_one hc
  rw [hec]
  refine ⟨mul_mem (mul_mem (pow_mem hv d) hcm) hx, ?_⟩
  rw [evalZero_mul (mul_mem (pow_mem hv d) hcm) hx, evalZero_mul (pow_mem hv d) hcm, hc,
    evalZero_pow hv, hv0, mul_one]
  split_ifs with hd
  · rw [hd, pow_zero, one_mul]
  · rw [zero_pow hd, zero_mul]

end Valuation

/-- A sum over `range (n + 1)` may be shifted by one when the first and the last terms
vanish. -/
theorem sum_range_succ_shift {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ℕ → M) (h0 : f 0 = 0)
    (hn : f (n + 1) = 0) :
    ∑ a ∈ Finset.range (n + 1), f (a + 1) = ∑ a ∈ Finset.range (n + 1), f a := by
  rw [Finset.sum_range_succ, hn, add_zero, Finset.sum_range_succ', h0, add_zero]

section BoxSum

variable {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂]
variable {v : Kˣ} {E₁ F₁ T₁ : Module.End K M₁} {E₂ F₂ T₂ T₂' : Module.End K M₂}

/-- The operator `F` of a tensor product on a combination of the vectors `t (a, b)` with
`a ≤ m₁` and `b ≤ m₂`: the coefficient of `t (a, b)` in the image is
`[a] x (a - 1, b) + v ^ (m₁ - 2 a) [b] x (a, b - 1)`. -/
theorem tensorLower_sum_tensorString (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hu : E₁ u = 0) (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u)
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) (x : ℕ × ℕ → K) :
    tensorLower F₁ T₁ F₂ (∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
        x p • tensorString v F₁ F₂ u w p) =
      ∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
        (qInt v (p.1 : ℤ) * x (p.1 - 1, p.2) +
          ((v ^ ((m₁ : ℤ) - 2 * p.1) : Kˣ) : K) * qInt v (p.2 : ℤ) * x (p.1, p.2 - 1)) •
          tensorString v F₁ F₂ u w p := by
  rw [map_sum]
  simp only [map_smul, tensorLower_tensorString h₁ hTu, smul_add, add_smul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_product_right, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 := sum_range_succ_shift (n := m₁)
      (fun a => (qInt v (a : ℤ) * x (a - 1, b)) • tensorString v F₁ F₂ u w (a, b))
      (by simp)
      (by rw [tensorString_eq_zero h₁ h₂ hu hTu hw hTw (Or.inl (Nat.lt_succ_self m₁)),
        smul_zero])
    rw [← h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_smul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_comm]
  · rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := sum_range_succ_shift (n := m₂)
      (fun b => (((v ^ ((m₁ : ℤ) - 2 * a) : Kˣ) : K) * qInt v (b : ℤ) * x (a, b - 1)) •
        tensorString v F₁ F₂ u w (a, b))
      (by simp)
      (by rw [tensorString_eq_zero h₁ h₂ hu hTu hw hTw (Or.inr (Nat.lt_succ_self m₂)),
        smul_zero])
    rw [← h3]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [smul_smul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- The vector `h s` as a combination of the vectors `t (a, b)` with `a ≤ m₁` and `b ≤ m₂`. -/
theorem tensorHead_eq_sum (v : Kˣ) (F₁ : Module.End K M₁) (F₂ : Module.End K M₂) (u : M₁)
    (w : M₂) {m₁ m₂ s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) :
    tensorHead v F₁ F₂ u w m₁ m₂ s =
      ∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
        (if p.1 + p.2 = s then headCoeff v m₁ m₂ s p.1 else 0) • tensorString v F₁ F₂ u w p := by
  unfold tensorHead
  have hfil : (Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)).filter
      (fun p => p.1 + p.2 = s) = Finset.HasAntidiagonal.antidiagonal s := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter, hfil, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- For the product of two symmetric contravariant forms, the vectors `t (a, b)` are pairwise
orthogonal. -/
theorem tmul_tensorString_of_ne (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    (hsymm₁ : ∀ a b, B₁ a b = B₁ b a) (hsymm₂ : ∀ a b, B₂ a b = B₂ b a)
    (hB₁ : ∀ a b, B₁ (F₁ a) b = B₁ a ((v : K)⁻¹ • T₁ (E₁ b)))
    (hB₂ : ∀ a b, B₂ (F₂ a) b = B₂ a ((v : K)⁻¹ • T₂ (E₂ b)))
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hu : E₁ u = 0) (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u)
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) {p p' : ℕ × ℕ} (hp : p ≠ p') :
    (B₁.tmul B₂) (tensorString v F₁ F₂ u w p) (tensorString v F₁ F₂ u w p') = 0 := by
  unfold tensorString
  rw [LinearMap.BilinForm.tensorDistrib_tmul]
  have hu' := mem_stringHead (v := v) (Nat.zero_le m₁) hu hTu
  have hw' := mem_stringHead (v := v) (Nat.zero_le m₂) hw hTw
  by_cases h1 : p.1 = p'.1
  · have h2 : p.2 ≠ p'.2 := fun h2 => hp (Prod.ext h1 h2)
    rw [h₂.form_dividedPower_of_ne B₂ hsymm₂ hB₂ hw' hw' h2, zero_smul]
  · rw [h₁.form_dividedPower_of_ne B₁ hsymm₁ hB₁ hu' hu' h1, smul_zero]

/-- For the product of two contravariant forms, the norm of the vector `t (a, b)`. -/
theorem tmul_tensorString_self (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    (hB₁ : ∀ a b, B₁ (F₁ a) b = B₁ a ((v : K)⁻¹ • T₁ (E₁ b)))
    (hB₂ : ∀ a b, B₂ (F₂ a) b = B₂ a ((v : K)⁻¹ • T₂ (E₂ b)))
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hu : E₁ u = 0) (hTu : T₁ u = ((v ^ (m₁ : ℤ) : Kˣ) : K) • u)
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ (m₂ : ℤ) : Kˣ) : K) • w) (p : ℕ × ℕ) :
    (B₁.tmul B₂) (tensorString v F₁ F₂ u w p) (tensorString v F₁ F₂ u w p) =
      stringNorm v m₁ p.1 * stringNorm v m₂ p.2 * (B₁ u u * B₂ w w) := by
  unfold tensorString
  rw [LinearMap.BilinForm.tensorDistrib_tmul, h₁.form_dividedPower B₁ hB₁ hTu hu,
    h₂.form_dividedPower B₂ hB₂ hTw hw, smul_eq_mul]
  ring

end BoxSum

section LatticeMap

open scoped Pointwise

variable {V V' : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [AddCommGroup V']
  [Module (RatFunc ℚ) V']

/-- A linear map over `ℚ(q)` that sends a set into an `A₀`-submodule sends its `A₀`-span into
that submodule. -/
theorem map_mem_of_mem_span (f : V →ₗ[RatFunc ℚ] V') {S : Set V}
    {L' : Submodule regularAtZero V'} (hf : ∀ x ∈ S, f x ∈ L') {x : V}
    (hx : x ∈ Submodule.span regularAtZero S) : f x ∈ L' := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hf x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact L'.smul_mem a hx

/-- A linear map over `ℚ(q)` that sends an `A₀`-submodule `L` into `L'` sends `q L` into
`q L'`. -/
theorem map_mem_X_smul (f : V →ₗ[RatFunc ℚ] V') {L : Submodule regularAtZero V}
    {L' : Submodule regularAtZero V'} (hf : ∀ x ∈ L, f x ∈ L') {x : V}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • L) : f x ∈ (RatFunc.X : RatFunc ℚ) • L' := by
  rw [mem_X_smul_iff] at hx ⊢
  rw [← map_smul]
  exact hf _ hx

end LatticeMap

section Rule

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (RatFunc ℚ) M₁] [AddCommGroup M₂]
  [Module (RatFunc ℚ) M₂]
variable {v : (RatFunc ℚ)ˣ} {E₁ F₁ T₁ : Module.End (RatFunc ℚ) M₁}
  {E₂ F₂ T₂ T₂' : Module.End (RatFunc ℚ) M₂} {B₁ : LinearMap.BilinForm (RatFunc ℚ) M₁}
  {B₂ : LinearMap.BilinForm (RatFunc ℚ) M₂} {m₁ m₂ : ℕ} {u : M₁} {w : M₂}

/-- The coefficients `c a` of the vector `h s` are regular at `0`, and they lie in `q A₀` for
`a ≥ 1`, when `s ≤ m₁`, `s ≤ m₂` and `v` lies in `q A₀`. -/
theorem evalZero_headCoeff (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) {a : ℕ}
    (ha : a ≤ s) :
    headCoeff v m₁ m₂ s a ∈ regularAtZero ∧
      evalZero (headCoeff v m₁ m₂ s a) = if a = 0 then 1 else 0 := by
  induction a with
  | zero => exact ⟨one_mem _, by rw [headCoeff_zero, evalZero_one, if_pos rfl]⟩
  | succ a ih =>
    have h3 : ((m₂ : ℤ) - 2 * s + 2 * a + 2) + ((m₁ - a - 1 : ℕ) : ℤ) =
        ((m₂ - s + a : ℕ) : ℤ) + ((m₁ - s + 1 : ℕ) : ℤ) := by omega
    have h4 := evalZero_zpow_mul_qInt_div_mul hv hv0 h3 (ih (by omega)).1
    rw [if_neg (by omega)] at h4
    have e1 : ((m₂ - s + a : ℕ) : ℤ) + 1 = (m₂ : ℤ) - s + a + 1 := by omega
    have e2 : ((m₁ - a - 1 : ℕ) : ℤ) + 1 = (m₁ : ℤ) - a := by omega
    rw [e1, e2] at h4
    rw [headCoeff_succ, neg_mul, evalZero_neg, h4.2, neg_zero, if_neg (Nat.succ_ne_zero a)]
    exact ⟨neg_mem h4.1, rfl⟩

/-- The coefficients of the vector `h s` in the vectors `t (a, b)` other than `t (0, s)` lie
in `q A₀`. -/
theorem evalZero_headCoeff_of_ne (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) {p : ℕ × ℕ}
    (hne : p ≠ (0, s)) :
    (if p.1 + p.2 = s then headCoeff v m₁ m₂ s p.1 else 0) ∈ regularAtZero ∧
      evalZero (if p.1 + p.2 = s then headCoeff v m₁ m₂ s p.1 else 0) = 0 := by
  by_cases h : p.1 + p.2 = s
  · simp only [if_pos h]
    have h5 := evalZero_headCoeff hv hv0 hs₁ hs₂ (a := p.1) (by omega)
    have h6 : p.1 ≠ 0 := by
      intro h0
      apply hne
      ext
      · exact h0
      · simp only
        omega
    rw [if_neg h6] at h5
    exact h5
  · simp only [if_neg h]
    exact ⟨zero_mem _, evalZero_zero⟩

/-- The data of the tensor product rule: two integrable modules of quantum `sl₂` over `ℚ(q)`
at a parameter `v` in `q A₀`, and vectors `u`, `w` killed by `E`, of weights `m₁`, `m₂`. -/
structure IsHeadPair (v : (RatFunc ℚ)ˣ) (E₁ F₁ T₁ : Module.End (RatFunc ℚ) M₁)
    (E₂ F₂ T₂ T₂' : Module.End (RatFunc ℚ) M₂) (m₁ m₂ : ℕ) (u : M₁) (w : M₂) : Prop where
  /-- The parameter is regular at `0`. -/
  mem : (v : RatFunc ℚ) ∈ regularAtZero
  /-- The parameter vanishes at `0`. -/
  evalZero_eq : evalZero (v : RatFunc ℚ) = 0
  /-- The first module is integrable. -/
  left : IsSl2 v E₁ F₁ T₁
  /-- The second module is integrable. -/
  right : IsSl2 v E₂ F₂ T₂
  /-- `T₂'` is a left inverse of `T₂`. -/
  inv_left : ∀ y, T₂' (T₂ y) = y
  /-- `T₂'` is a right inverse of `T₂`. -/
  inv_right : ∀ y, T₂ (T₂' y) = y
  /-- `u` is killed by `E`. -/
  raise_left : E₁ u = 0
  /-- `u` has weight `m₁`. -/
  weight_left : T₁ u = ((v ^ (m₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u
  /-- `w` is killed by `E`. -/
  raise_right : E₂ w = 0
  /-- `w` has weight `m₂`. -/
  weight_right : T₂ w = ((v ^ (m₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w

namespace IsHeadPair

variable (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
include hH

/-- The tensor product is an integrable module of quantum `sl₂`. -/
theorem isSl2 : IsSl2 v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) :=
  hH.left.tensor hH.right hH.inv_left hH.inv_right

end IsHeadPair

/-- The setting of the tensor product rule, with forms: two integrable modules of quantum
`sl₂` over `ℚ(q)` at a parameter `v` in `q A₀` and vectors `u`, `w` killed by `E`, of weights
`m₁`, `m₂`, together with a symmetric contravariant form on each module (for which `T` is
symmetric on the first module) such that `u` and `w` have norm in `1 + q A₀`. -/
structure IsPolarizedPair (v : (RatFunc ℚ)ˣ) (E₁ F₁ T₁ : Module.End (RatFunc ℚ) M₁)
    (E₂ F₂ T₂ T₂' : Module.End (RatFunc ℚ) M₂) (B₁ : LinearMap.BilinForm (RatFunc ℚ) M₁)
    (B₂ : LinearMap.BilinForm (RatFunc ℚ) M₂) (m₁ m₂ : ℕ) (u : M₁) (w : M₂) : Prop
    extends IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w where
  /-- The first form is symmetric. -/
  symm_left : ∀ a b, B₁ a b = B₁ b a
  /-- The second form is symmetric. -/
  symm_right : ∀ a b, B₂ a b = B₂ b a
  /-- The first form is contravariant. -/
  contra_left : ∀ a b, B₁ (F₁ a) b = B₁ a ((v : RatFunc ℚ)⁻¹ • T₁ (E₁ b))
  /-- `T` is symmetric for the first form. -/
  torus_left : ∀ a b, B₁ (T₁ a) b = B₁ a (T₁ b)
  /-- The second form is contravariant. -/
  contra_right : ∀ a b, B₂ (F₂ a) b = B₂ a ((v : RatFunc ℚ)⁻¹ • T₂ (E₂ b))
  /-- The norm of `u` lies in `1 + q A₀`. -/
  norm_left : evalZero (B₁ u u) = 1
  /-- The norm of `w` lies in `1 + q A₀`. -/
  norm_right : evalZero (B₂ w w) = 1

namespace IsPolarizedPair

variable (hS : IsPolarizedPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' B₁ B₂ m₁ m₂ u w)
include hS

/-- The product form is contravariant. -/
theorem contra (z z' : M₁ ⊗[RatFunc ℚ] M₂) :
    (B₁.tmul B₂) (tensorLower F₁ T₁ F₂ z) z' =
      (B₁.tmul B₂) z ((v : RatFunc ℚ)⁻¹ • tensorTorus T₁ T₂ (tensorRaise E₁ T₂' E₂ z')) :=
  tmul_tensorLower B₁ B₂ _ hS.contra_left hS.torus_left hS.contra_right hS.inv_right z z'

/-- The vectors `t (a, b)` are pairwise orthogonal. -/
theorem orthogonal {p p' : ℕ × ℕ} (hp : p ≠ p') :
    (B₁.tmul B₂) (tensorString v F₁ F₂ u w p) (tensorString v F₁ F₂ u w p') = 0 :=
  tmul_tensorString_of_ne hS.left hS.right B₁ B₂ hS.symm_left hS.symm_right hS.contra_left
    hS.contra_right hS.raise_left hS.weight_left hS.raise_right hS.weight_right hp

/-- The norms of the vectors `t (a, b)`, `a ≤ m₁`, `b ≤ m₂`, lie in `1 + q A₀`. -/
theorem evalZero_norm {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)) :
    evalZero ((B₁.tmul B₂) (tensorString v F₁ F₂ u w p) (tensorString v F₁ F₂ u w p)) = 1 := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  rw [tmul_tensorString_self hS.left hS.right B₁ B₂ hS.contra_left hS.contra_right
    hS.raise_left hS.weight_left hS.raise_right hS.weight_right]
  exact evalZero_mul_eq_one
    (evalZero_mul_eq_one (evalZero_stringNorm hS.mem hS.evalZero_eq (by omega))
      (evalZero_stringNorm hS.mem hS.evalZero_eq (by omega)))
    (evalZero_mul_eq_one hS.norm_left hS.norm_right)

/-- The norm of a combination of the vectors `t (a, b)`, `a ≤ m₁`, `b ≤ m₂`, with one
coefficient in `1 + q A₀` and the others in `q A₀`, lies in `1 + q A₀`. -/
theorem evalZero_norm_sum (x : ℕ × ℕ → RatFunc ℚ) {p₀ : ℕ × ℕ}
    (hp₀ : p₀ ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)) (hx₀ : evalZero (x p₀) = 1)
    (hx : ∀ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), p ≠ p₀ →
      x p ∈ regularAtZero ∧ evalZero (x p) = 0) :
    evalZero ((B₁.tmul B₂)
      (∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), x p • tensorString v F₁ F₂ u w p)
      (∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), x p • tensorString v F₁ F₂ u w p))
      = 1 := by
  have hxm : ∀ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), x p ∈ regularAtZero := by
    intro p hp
    by_cases h : p = p₀
    · rw [h]
      exact mem_regularAtZero_of_evalZero_eq_one hx₀
    · exact (hx p hp h).1
  have hnm : ∀ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
      (B₁.tmul B₂) (tensorString v F₁ F₂ u w p) (tensorString v F₁ F₂ u w p) ∈ regularAtZero :=
    fun p hp => mem_regularAtZero_of_evalZero_eq_one (hS.evalZero_norm hp)
  rw [bilin_sum_smul_self _ _ _ _ (fun j _ k _ hjk => hS.orthogonal hjk),
    evalZero_sum _ _ (fun p hp => mul_mem (hnm p hp) (pow_mem (hxm p hp) 2)),
    Finset.sum_eq_single p₀]
  · rw [evalZero_mul (hnm p₀ hp₀) (pow_mem (hxm p₀ hp₀) 2), hS.evalZero_norm hp₀,
      evalZero_pow (hxm p₀ hp₀), hx₀, one_pow, one_mul]
  · intro p hp hne
    rw [evalZero_mul (hnm p hp) (pow_mem (hxm p hp) 2), evalZero_pow (hxm p hp),
      (hx p hp hne).2]
    simp
  · intro h
    exact absurd hp₀ h

end IsPolarizedPair

/-- The index reached from `(0, s)` by `k` steps of the tensor product rule: `(k, s)` as long
as `k ≤ m₁ - s`, then `(m₁ - s, k + 2 s - m₁)`. -/
def stringTarget (m₁ s k : ℕ) : ℕ × ℕ :=
  if k ≤ m₁ - s then (k, s) else (m₁ - s, k + 2 * s - m₁)

/-- The index `stringTarget m₁ s k` lies in the box `a ≤ m₁`, `b ≤ m₂`. -/
theorem stringTarget_mem {s k : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) (hk : k ≤ m₁ + m₂ - 2 * s) :
    stringTarget m₁ s k ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) := by
  unfold stringTarget
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  split_ifs <;> constructor <;> simp only <;> omega

namespace IsPolarizedPair

variable (hS : IsPolarizedPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' B₁ B₂ m₁ m₂ u w)
include hS

/-- The norm of the vector `h s` lies in `1 + q A₀`. -/
theorem evalZero_norm_tensorHead {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) :
    evalZero ((B₁.tmul B₂) (tensorHead v F₁ F₂ u w m₁ m₂ s)
      (tensorHead v F₁ F₂ u w m₁ m₂ s)) = 1 := by
  rw [tensorHead_eq_sum v F₁ F₂ u w hs₁ hs₂]
  refine hS.evalZero_norm_sum _ (p₀ := (0, s)) ?_ ?_ ?_
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor <;> simp only <;> omega
  · simp [headCoeff_zero]
  · intro p _ hne
    exact evalZero_headCoeff_of_ne hS.mem hS.evalZero_eq hs₁ hs₂ hne

/-- The vector `F^(k) (h s)` of the tensor product is a combination of the vectors `t (a, b)`,
`a ≤ m₁`, `b ≤ m₂`, in which the coefficient of the vector of index `stringTarget m₁ s k` lies
in `1 + q A₀` and all the others lie in `q A₀`. -/
theorem exists_coeff {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) (k : ℕ)
    (hk : k ≤ m₁ + m₂ - 2 * s) :
    ∃ x : ℕ × ℕ → RatFunc ℚ,
      dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) =
        ∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
          x p • tensorString v F₁ F₂ u w p ∧
      evalZero (x (stringTarget m₁ s k)) = 1 ∧
      ∀ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), p ≠ stringTarget m₁ s k →
        x p ∈ regularAtZero ∧ evalZero (x p) = 0 := by
  induction k with
  | zero =>
    have ht : stringTarget m₁ s 0 = (0, s) := if_pos (Nat.zero_le _)
    refine ⟨fun p => if p.1 + p.2 = s then headCoeff v m₁ m₂ s p.1 else 0, ?_, ?_, ?_⟩
    · rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply]
      exact tensorHead_eq_sum v F₁ F₂ u w hs₁ hs₂
    · rw [ht]
      simp [headCoeff_zero]
    · intro p _ hne
      rw [ht] at hne
      exact evalZero_headCoeff_of_ne hS.mem hS.evalZero_eq hs₁ hs₂ hne
  | succ k ih =>
    obtain ⟨x, hx, hx1, hx2⟩ := ih (by omega)
    have hxm : ∀ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1), x p ∈ regularAtZero := by
      intro p hp
      by_cases h : p = stringTarget m₁ s k
      · rw [h]
        exact mem_regularAtZero_of_evalZero_eq_one hx1
      · exact (hx2 p hp h).1
    have hq : qInt v ((k : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hS.left.not_root (by omega)
    set x' : ℕ × ℕ → RatFunc ℚ := fun p => (qInt v (p.1 : ℤ) * x (p.1 - 1, p.2) +
      ((v ^ ((m₁ : ℤ) - 2 * p.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qInt v (p.2 : ℤ) *
        x (p.1, p.2 - 1)) / qInt v ((k : ℤ) + 1) with hx'
    have hg : dividedPowerInt v (tensorLower F₁ T₁ F₂) ((k + 1 : ℕ) : ℤ)
        (tensorHead v F₁ F₂ u w m₁ m₂ s) =
        ∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
          x' p • tensorString v F₁ F₂ u w p := by
      have h7 := lower_dividedPowerInt hS.left.not_root (tensorLower F₁ T₁ F₂) k
        (tensorHead v F₁ F₂ u w m₁ m₂ s)
      rw [hx, tensorLower_sum_tensorString hS.left hS.right hS.raise_left hS.weight_left
        hS.raise_right hS.weight_right] at h7
      have h8 := congrArg (fun y => (qInt v ((k : ℤ) + 1))⁻¹ • y) h7
      simp only [smul_smul, inv_mul_cancel₀ hq, one_smul, Finset.smul_sum] at h8
      rw [← h8]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp only [hx']
      field_simp
    have hx'1 : evalZero (x' (stringTarget m₁ s (k + 1))) = 1 := by
      by_cases hc : k + 1 ≤ m₁ - s
      · have ht : stringTarget m₁ s (k + 1) = (k + 1, s) := if_pos hc
        have ht' : stringTarget m₁ s k = (k, s) := if_pos (by omega)
        rw [ht'] at hx1 hx2
        rw [ht]
        have e : x' (k + 1, s) = x (k, s) +
            ((v ^ ((m₁ : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
              qInt v (s : ℤ) / qInt v ((k : ℤ) + 1) * x (k + 1, s - 1) := by
          simp only [hx', Nat.add_sub_cancel]
          push_cast
          field_simp
        rw [e]
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · simp [hx1]
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          have hmem : (k + 1, s') ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) := by
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            constructor <;> simp only <;> omega
          have hne : (k + 1, s') ≠ (k, s' + 1) := by
            intro h
            rw [Prod.mk.injEq] at h
            omega
          have h9 := hx2 _ hmem hne
          have h10 : ((m₁ : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) + (k : ℕ) =
              (s' : ℕ) + ((m₁ - (k + 1) - (s' + 1) : ℕ) : ℤ) := by omega
          have h11 := evalZero_zpow_mul_qInt_div_mul hS.mem hS.evalZero_eq h10 h9.1
          rw [h9.2, ite_self] at h11
          rw [Nat.add_sub_cancel, show ((s' + 1 : ℕ) : ℤ) = (s' : ℤ) + 1 by push_cast; ring,
            evalZero_add (mem_regularAtZero_of_evalZero_eq_one hx1) h11.1, hx1, h11.2, add_zero]
      · obtain ⟨A, hA⟩ : ∃ A, m₁ = A + s := ⟨m₁ - s, by omega⟩
        obtain ⟨B', hB'⟩ : ∃ B', k + 2 * s = B' + m₁ := ⟨k + 2 * s - m₁, by omega⟩
        have ht : stringTarget m₁ s (k + 1) = (A, B' + 1) := by
          unfold stringTarget
          rw [if_neg hc]
          ext <;> simp only <;> omega
        have ht' : stringTarget m₁ s k = (A, B') := by
          unfold stringTarget
          split_ifs <;> ext <;> simp only <;> omega
        rw [ht'] at hx1 hx2
        rw [ht]
        have e : x' (A, B' + 1) =
            ((v ^ (0 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qInt v (A : ℤ) / qInt v ((k : ℤ) + 1) *
              x (A - 1, B' + 1) +
            ((v ^ ((m₁ : ℤ) - 2 * (A : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
              qInt v ((B' : ℤ) + 1) / qInt v ((k : ℤ) + 1) * x (A, B') := by
          simp only [hx', Nat.add_sub_cancel, zpow_zero, Units.val_one, one_mul]
          push_cast
          field_simp
        rw [e]
        have h10 : ((m₁ : ℤ) - 2 * (A : ℤ)) + (k : ℕ) = (B' : ℕ) + ((0 : ℕ) : ℤ) := by omega
        have h11 := evalZero_zpow_mul_qInt_div_mul hS.mem hS.evalZero_eq h10
          (mem_regularAtZero_of_evalZero_eq_one hx1)
        rw [if_pos rfl, hx1] at h11
        rcases Nat.eq_zero_or_pos A with rfl | hApos
        · simp only [Nat.cast_zero, qInt_zero, mul_zero, zero_div, zero_mul, zero_add]
          simpa using h11.2
        · obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
          have hmem : (A', B' + 1) ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) := by
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            constructor <;> simp only <;> omega
          have h12 : (0 : ℤ) + (k : ℕ) = (A' : ℕ) + ((k - A' : ℕ) : ℤ) := by omega
          have h13 := evalZero_zpow_mul_qInt_div_mul hS.mem hS.evalZero_eq h12 (hxm _ hmem)
          rw [if_neg (by omega)] at h13
          have hcast : ((A' + 1 : ℕ) : ℤ) = (A' : ℤ) + 1 := by push_cast; ring
          rw [hcast] at h11
          rw [Nat.add_sub_cancel, hcast, evalZero_add h13.1 h11.1, h13.2, h11.2, zero_add]
    refine ⟨x', hg, hx'1, ?_⟩
    have hT := stringTarget_mem hs₁ hs₂ hk
    have hM : tensorTorus T₁ T₂ (tensorHead v F₁ F₂ u w m₁ m₂ s) =
        ((v ^ ((m₁ + m₂ - 2 * s : ℕ) : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          tensorHead v F₁ F₂ u w m₁ m₂ s := by
      rw [tensorTorus_tensorHead hS.left hS.right hS.weight_left hS.weight_right]
      congr 3
      omega
    have hE := tensorRaise_tensorHead hS.left hS.right hS.inv_left hs₁ hS.raise_left
      hS.weight_left hS.raise_right hS.weight_right
    have hnorm : evalZero ((B₁.tmul B₂)
        (∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
          x' p • tensorString v F₁ F₂ u w p)
        (∑ p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
          x' p • tensorString v F₁ F₂ u w p)) = 1 := by
      rw [← hg, hS.isSl2.form_dividedPower (B₁.tmul B₂) hS.contra hM hE]
      exact evalZero_mul_eq_one (evalZero_stringNorm hS.mem hS.evalZero_eq hk)
        (hS.evalZero_norm_tensorHead hs₁ hs₂)
    have h14 := exists_eq_X_mul_of_bilin_self _ (B₁.tmul B₂) _ x'
      (fun j _ k _ hjk => hS.orthogonal hjk) (fun p hp => hS.evalZero_norm hp) hnorm hT
      (by rw [hx'1, one_pow])
    intro p hp hne
    obtain ⟨y, hy, hxy⟩ := h14 p hp hne
    rw [hxy]
    exact ⟨mul_mem X_mem_regularAtZero hy, evalZero_X_mul hy⟩

end IsPolarizedPair

/-- Every index of the box `a ≤ m₁`, `b ≤ m₂` is reached by the tensor product rule from a
unique `(0, s)`. -/
theorem exists_stringTarget_eq {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)) :
    ∃ s k, s ≤ m₁ ∧ s ≤ m₂ ∧ k ≤ m₁ + m₂ - 2 * s ∧ stringTarget m₁ s k = p := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  unfold stringTarget
  by_cases h : p.1 + p.2 ≤ m₁
  · refine ⟨p.2, p.1, by omega, by omega, by omega, ?_⟩
    rw [if_pos (by omega)]
  · refine ⟨m₁ - p.1, p.2 + 2 * p.1 - m₁, by omega, by omega, by omega, ?_⟩
    rw [if_neg (by omega)]
    ext <;> simp only <;> omega

/-- One step of the tensor product rule for `f̃`. -/
theorem stringTarget_succ {s : ℕ} (hs₁ : s ≤ m₁) (k : ℕ) :
    stringTarget m₁ s (k + 1) =
      if (stringTarget m₁ s k).1 + (stringTarget m₁ s k).2 < m₁ then
        ((stringTarget m₁ s k).1 + 1, (stringTarget m₁ s k).2)
      else ((stringTarget m₁ s k).1, (stringTarget m₁ s k).2 + 1) := by
  unfold stringTarget
  split_ifs <;> first | omega | (ext <;> simp only <;> omega)

section Lattice

open scoped Pointwise

/-- The lattice spanned by the vectors `t (a, b)` is spanned by those with `a ≤ m₁` and
`b ≤ m₂`. -/
theorem tensorStringLattice_eq_span_image (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hu : E₁ u = 0) (hTu : T₁ u = ((v ^ (m₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : E₂ w = 0) (hTw : T₂ w = ((v ^ (m₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w) :
    tensorStringLattice v F₁ F₂ u w = Submodule.span regularAtZero
      (tensorString v F₁ F₂ u w ''
        ((Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)
    · exact Submodule.subset_span ⟨p, hp, rfl⟩
    · have h3 : tensorString v F₁ F₂ u w p = 0 := by
        refine tensorString_eq_zero h₁ h₂ hu hTu hw hTw ?_
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        omega
      change tensorString v F₁ F₂ u w p ∈ _
      rw [h3]
      exact zero_mem _
  · rintro _ ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩

end Lattice

namespace IsPolarizedPair

open scoped Pointwise

variable (hS : IsPolarizedPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' B₁ B₂ m₁ m₂ u w)
include hS

/-- The vector `h s` has weight `m₁ + m₂ - 2 s`. -/
theorem torus_tensorHead {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) :
    tensorTorus T₁ T₂ (tensorHead v F₁ F₂ u w m₁ m₂ s) =
      ((v ^ ((m₁ + m₂ - 2 * s : ℕ) : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        tensorHead v F₁ F₂ u w m₁ m₂ s := by
  rw [tensorTorus_tensorHead hS.left hS.right hS.weight_left hS.weight_right]
  congr 3
  omega

/-- The vector `h s` is killed by `E`. -/
theorem raise_tensorHead {s : ℕ} (hs₁ : s ≤ m₁) :
    tensorRaise E₁ T₂' E₂ (tensorHead v F₁ F₂ u w m₁ m₂ s) = 0 :=
  tensorRaise_tensorHead hS.left hS.right hS.inv_left hs₁ hS.raise_left hS.weight_left
    hS.raise_right hS.weight_right

/-- Modulo `q` times the lattice spanned by the vectors `t (a, b)`, the vector `F^(k) (h s)`
is the vector `t` of index `stringTarget m₁ s k`. -/
theorem dividedPowerInt_tensorHead_sub_mem {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) (k : ℕ) :
    dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) -
        tensorString v F₁ F₂ u w (stringTarget m₁ s k) ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  by_cases hk : k ≤ m₁ + m₂ - 2 * s
  · obtain ⟨x, hx, hx1, hx2⟩ := hS.exists_coeff hs₁ hs₂ k hk
    have hT := stringTarget_mem hs₁ hs₂ hk
    have h3 := sub_mem_X_smul_span_of_bilin_self _ (B₁.tmul B₂) _ x
      (fun j _ k _ hjk => hS.orthogonal hjk) (fun p hp => hS.evalZero_norm hp)
      (hS.evalZero_norm_sum x hT hx1 hx2) hT hx1
    rw [hx, tensorStringLattice_eq_span_image hS.left hS.right hS.raise_left hS.weight_left
      hS.raise_right hS.weight_right]
    exact h3
  · have h3 : dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) = 0 :=
      hS.isSl2.dividedPowerInt_eq_zero_of_lt (hS.raise_tensorHead hs₁)
        (hS.torus_tensorHead hs₁ hs₂) (by omega)
    have h4 : tensorString v F₁ F₂ u w (stringTarget m₁ s k) = 0 := by
      refine tensorString_eq_zero hS.left hS.right hS.raise_left hS.weight_left hS.raise_right
        hS.weight_right ?_
      unfold stringTarget
      rw [if_neg (by omega)]
      right
      simp only
      omega
    rw [h3, h4, sub_zero]
    exact zero_mem _

/-- The vectors `F^(k) (h s)` lie in the lattice spanned by the vectors `t (a, b)`. -/
theorem dividedPowerInt_tensorHead_mem {s : ℕ} (hs₁ : s ≤ m₁) (hs₂ : s ≤ m₂) (k : ℕ) :
    dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) ∈
      tensorStringLattice v F₁ F₂ u w := by
  have h3 := X_smul_le _ (hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ k)
  have h4 := add_mem h3 (Submodule.subset_span ⟨stringTarget m₁ s k, rfl⟩ :
    tensorString v F₁ F₂ u w (stringTarget m₁ s k) ∈ tensorStringLattice v F₁ F₂ u w)
  rwa [sub_add_cancel] at h4

/-- The lattice spanned by the vectors `t (a, b)` is spanned by the vectors `F^(k) (h s)`. -/
theorem tensorStringLattice_eq_span_head :
    tensorStringLattice v F₁ F₂ u w = Submodule.span regularAtZero
      {y | ∃ s k : ℕ, s ≤ m₁ ∧ s ≤ m₂ ∧ y = dividedPowerInt v (tensorLower F₁ T₁ F₂) k
        (tensorHead v F₁ F₂ u w m₁ m₂ s)} := by
  have himg := tensorStringLattice_eq_span_image hS.left hS.right hS.raise_left hS.weight_left
    hS.raise_right hS.weight_right
  refine (eq_of_le_of_le_sup_X_smul ?_ (Submodule.span_le.mpr ?_) ?_).symm
  · rw [himg]
    exact Submodule.fg_span (Set.Finite.image _ (Finset.finite_toSet _))
  · rintro _ ⟨s, k, hs₁, hs₂, rfl⟩
    exact hS.dividedPowerInt_tensorHead_mem hs₁ hs₂ k
  · have h3 : Submodule.span regularAtZero (tensorString v F₁ F₂ u w ''
        ((Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) ≤
        Submodule.span regularAtZero
          {y | ∃ s k : ℕ, s ≤ m₁ ∧ s ≤ m₂ ∧ y = dividedPowerInt v (tensorLower F₁ T₁ F₂) k
            (tensorHead v F₁ F₂ u w m₁ m₂ s)} ⊔
          (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨s, k, hs₁, hs₂, _, rfl⟩ := exists_stringTarget_eq (Finset.mem_coe.mp hp)
      have h4 : tensorString v F₁ F₂ u w (stringTarget m₁ s k) =
          dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) -
            (dividedPowerInt v (tensorLower F₁ T₁ F₂) k (tensorHead v F₁ F₂ u w m₁ m₂ s) -
              tensorString v F₁ F₂ u w (stringTarget m₁ s k)) := by abel
      rw [SetLike.mem_coe, h4]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨s, k, hs₁, hs₂, rfl⟩))
        (Submodule.mem_sup_right (hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ k))
    exact (le_of_eq himg).trans h3

/-- The lattice spanned by the vectors `t (a, b)` is stable under `f̃`. -/
theorem lowerTilde_mem {x : M₁ ⊗[RatFunc ℚ] M₂} (hx : x ∈ tensorStringLattice v F₁ F₂ u w) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) x ∈
      tensorStringLattice v F₁ F₂ u w := by
  rw [hS.tensorStringLattice_eq_span_head] at hx
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨s, k, hs₁, hs₂, rfl⟩
  by_cases hk : k ≤ m₁ + m₂ - 2 * s
  · rw [lowerTilde_dividedPower hS.isSl2 hk (hS.raise_tensorHead hs₁)
      (hS.torus_tensorHead hs₁ hs₂)]
    exact_mod_cast hS.dividedPowerInt_tensorHead_mem hs₁ hs₂ (k + 1)
  · rw [hS.isSl2.dividedPowerInt_eq_zero_of_lt (hS.raise_tensorHead hs₁)
      (hS.torus_tensorHead hs₁ hs₂) (by omega), map_zero]
    exact zero_mem _

/-- The lattice spanned by the vectors `t (a, b)` is stable under `ẽ`. -/
theorem raiseTilde_mem {x : M₁ ⊗[RatFunc ℚ] M₂} (hx : x ∈ tensorStringLattice v F₁ F₂ u w) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) x ∈
      tensorStringLattice v F₁ F₂ u w := by
  rw [hS.tensorStringLattice_eq_span_head] at hx
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨s, k, hs₁, hs₂, rfl⟩
  by_cases hk : k ≤ m₁ + m₂ - 2 * s
  · rw [raiseTilde_dividedPower hS.isSl2 hk (hS.raise_tensorHead hs₁)
      (hS.torus_tensorHead hs₁ hs₂)]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply]
      exact zero_mem _
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h3 := hS.dividedPowerInt_tensorHead_mem hs₁ hs₂ j
      rwa [show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring]
  · rw [hS.isSl2.dividedPowerInt_eq_zero_of_lt (hS.raise_tensorHead hs₁)
      (hS.torus_tensorHead hs₁ hs₂) (by omega), map_zero]
    exact zero_mem _

/-- **The tensor product rule for `f̃`**, for modules with forms: modulo `q` times the lattice
spanned by the vectors `t (a, b) = F^(a) u ⊗ F^(b) w`, the operator `f̃` sends `t (a, b)` to
`t (a + 1, b)` if `a + b < m₁` and to `t (a, b + 1)` otherwise. -/
theorem lowerTilde_tensorString_sub_mem {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (tensorString v F₁ F₂ u w p) -
      tensorString v F₁ F₂ u w (if p.1 + p.2 < m₁ then (p.1 + 1, p.2) else (p.1, p.2 + 1)) ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  obtain ⟨s, k, hs₁, hs₂, hk, rfl⟩ := exists_stringTarget_eq hp
  rw [← stringTarget_succ hs₁ k]
  have h3 := hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ k
  have h4 := hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ (k + 1)
  have h5 := map_mem_X_smul
    (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂))
    (fun x hx => hS.lowerTilde_mem hx) h3
  rw [map_sub, lowerTilde_dividedPower hS.isSl2 hk (hS.raise_tensorHead hs₁)
    (hS.torus_tensorHead hs₁ hs₂)] at h5
  rw [Nat.cast_add, Nat.cast_one] at h4
  have h6 := sub_mem h4 h5
  rwa [sub_sub_sub_cancel_left] at h6

/-- **The tensor product rule for `ẽ`**, for modules with forms: modulo `q` times the lattice
spanned by the vectors `t (a, b) = F^(a) u ⊗ F^(b) w`, the operator `ẽ` sends `t (a, b)` to
`t (a - 1, b)` if `a + b ≤ m₁` and to `t (a, b - 1)` otherwise. -/
theorem raiseTilde_tensorString_sub_mem {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (tensorString v F₁ F₂ u w p) -
      (if p.1 + p.2 ≤ m₁ then
        dividedPowerInt v F₁ ((p.1 : ℤ) - 1) u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ p.2 w
      else dividedPowerInt v F₁ p.1 u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ ((p.2 : ℤ) - 1) w) ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  obtain ⟨s, k, hs₁, hs₂, hk, rfl⟩ := exists_stringTarget_eq hp
  have h3 := hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ k
  have h5 := map_mem_X_smul
    (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂))
    (fun x hx => hS.raiseTilde_mem hx) h3
  rw [map_sub, raiseTilde_dividedPower hS.isSl2 hk (hS.raise_tensorHead hs₁)
    (hS.torus_tensorHead hs₁ hs₂)] at h5
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have ht : stringTarget m₁ s 0 = (0, s) := if_pos (Nat.zero_le _)
    rw [dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply, zero_sub] at h5
    rw [ht] at h5 ⊢
    rw [if_pos (by simp only; omega), Nat.cast_zero, zero_sub,
      dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply, TensorProduct.zero_tmul,
      sub_zero]
    exact (Submodule.neg_mem_iff _).mp h5
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h4 := hS.dividedPowerInt_tensorHead_sub_mem hs₁ hs₂ j
    have hvec : (if (stringTarget m₁ s (j + 1)).1 + (stringTarget m₁ s (j + 1)).2 ≤ m₁ then
          dividedPowerInt v F₁ (((stringTarget m₁ s (j + 1)).1 : ℤ) - 1) u ⊗ₜ[RatFunc ℚ]
            dividedPowerInt v F₂ (stringTarget m₁ s (j + 1)).2 w
        else dividedPowerInt v F₁ (stringTarget m₁ s (j + 1)).1 u ⊗ₜ[RatFunc ℚ]
          dividedPowerInt v F₂ (((stringTarget m₁ s (j + 1)).2 : ℤ) - 1) w) =
        tensorString v F₁ F₂ u w (stringTarget m₁ s j) := by
      unfold stringTarget tensorString
      split_ifs <;> first | omega | (simp only; congr 3 <;> omega)
    rw [hvec]
    rw [show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring] at h5
    have h6 := sub_mem h4 h5
    rwa [sub_sub_sub_cancel_left] at h6

end IsPolarizedPair

end Rule

section Standard

variable {K : Type*} [Field K] (v : Kˣ) (m : ℕ)

/-- The operator `E` of the standard module of quantum `sl₂` of highest weight `m`, on the
space with basis `e 0, e 1, …`: `E (e a) = [m + 1 - a] e (a - 1)` for `1 ≤ a ≤ m`, and `E`
kills `e 0` and the vectors `e a` with `a > m`, on which the action is trivial. -/
noncomputable def stdRaise : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a : ℕ =>
    (if 1 ≤ a ∧ a ≤ m then qInt v ((m : ℤ) + 1 - a) else 0) • Finsupp.single (a - 1) (1 : K)

/-- The operator `F` of the standard module of quantum `sl₂` of highest weight `m`:
`F (e a) = [a + 1] e (a + 1)` for `a < m`, and `F` kills the vectors `e a` with `a ≥ m`. -/
noncomputable def stdLower : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a : ℕ =>
    (if a < m then qInt v ((a : ℤ) + 1) else 0) • Finsupp.single (a + 1) (1 : K)

/-- The operator `T` of the standard module of quantum `sl₂` of highest weight `m`:
`T (e a) = v ^ (m - 2 a) e a` for `a ≤ m`, and `T` fixes the vectors `e a` with `a > m`. -/
noncomputable def stdTorus : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a : ℕ =>
    (if a ≤ m then ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) else 1) • Finsupp.single a (1 : K)

/-- The inverse of the operator `T` of the standard module. -/
noncomputable def stdTorusInv : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a : ℕ =>
    (if a ≤ m then ((v ^ (-((m : ℤ) - 2 * a)) : Kˣ) : K) else 1) • Finsupp.single a (1 : K)

/-- The contravariant form of the standard module of highest weight `m`: the vectors `e a` are
pairwise orthogonal and `e a` has norm `v ^ (a (m - a)) [m choose a]`. -/
noncomputable def stdForm : LinearMap.BilinForm K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun a : ℕ => stringNorm v m a • Finsupp.lapply a

@[simp]
theorem stdRaise_single (a : ℕ) :
    stdRaise v m (Finsupp.single a 1) =
      (if 1 ≤ a ∧ a ≤ m then qInt v ((m : ℤ) + 1 - a) else 0) • Finsupp.single (a - 1) (1 : K) := by
  rw [stdRaise, Finsupp.linearCombination_single, one_smul]

@[simp]
theorem stdLower_single (a : ℕ) :
    stdLower v m (Finsupp.single a 1) =
      (if a < m then qInt v ((a : ℤ) + 1) else 0) • Finsupp.single (a + 1) (1 : K) := by
  rw [stdLower, Finsupp.linearCombination_single, one_smul]

@[simp]
theorem stdTorus_single (a : ℕ) :
    stdTorus v m (Finsupp.single a 1) =
      (if a ≤ m then ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) else 1) • Finsupp.single a (1 : K) := by
  rw [stdTorus, Finsupp.linearCombination_single, one_smul]

@[simp]
theorem stdTorusInv_single (a : ℕ) :
    stdTorusInv v m (Finsupp.single a 1) =
      (if a ≤ m then ((v ^ (-((m : ℤ) - 2 * a)) : Kˣ) : K) else 1) •
        Finsupp.single a (1 : K) := by
  rw [stdTorusInv, Finsupp.linearCombination_single, one_smul]

@[simp]
theorem stdForm_single (a b : ℕ) :
    stdForm v m (Finsupp.single a 1) (Finsupp.single b 1) =
      if a = b then stringNorm v m a else 0 := by
  rw [stdForm, Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply,
    Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

/-- Two linear maps on the space with basis `e 0, e 1, …` that agree on the basis are equal. -/
theorem std_ext {W : Type*} [AddCommGroup W] [Module K W] {f g : (ℕ →₀ K) →ₗ[K] W}
    (h : ∀ a : ℕ, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)

/-- `T⁻¹ T = 1` on the standard module. -/
theorem stdTorusInv_stdTorus (x : ℕ →₀ K) : stdTorusInv v m (stdTorus v m x) = x := by
  have key : stdTorusInv v m ∘ₗ stdTorus v m = LinearMap.id := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, stdTorus_single, map_smul, stdTorusInv_single, smul_smul,
      LinearMap.id_apply]
    split_ifs
    · rw [val_zpow_mul_neg, one_smul]
    · rw [one_mul, one_smul]
  exact LinearMap.congr_fun key x

/-- `T T⁻¹ = 1` on the standard module. -/
theorem stdTorus_stdTorusInv (x : ℕ →₀ K) : stdTorus v m (stdTorusInv v m x) = x := by
  have key : stdTorus v m ∘ₗ stdTorusInv v m = LinearMap.id := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, stdTorusInv_single, map_smul, stdTorus_single, smul_smul,
      LinearMap.id_apply]
    split_ifs
    · rw [mul_comm, val_zpow_mul_neg, one_smul]
    · rw [one_mul, one_smul]
  exact LinearMap.congr_fun key x

/-- `T E = v² E T` on the standard module. -/
theorem stdTorus_stdRaise (x : ℕ →₀ K) :
    stdTorus v m (stdRaise v m x) = ((v ^ (2 : ℤ) : Kˣ) : K) • stdRaise v m (stdTorus v m x) := by
  have key : stdTorus v m ∘ₗ stdRaise v m =
      ((v ^ (2 : ℤ) : Kˣ) : K) • (stdRaise v m ∘ₗ stdTorus v m) := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, stdRaise_single,
      stdTorus_single, map_smul, map_smul, stdTorus_single, stdRaise_single, smul_smul,
      smul_smul, smul_smul]
    congr 1
    by_cases h : 1 ≤ a ∧ a ≤ m
    · rw [if_pos h, if_pos h.2, if_pos (by omega : a - 1 ≤ m), ← val_zpow_add, mul_comm]
      congr 3
      omega
    · rw [if_neg h, zero_mul, mul_zero]
  exact LinearMap.congr_fun key x

/-- `T F = v⁻² F T` on the standard module. -/
theorem stdTorus_stdLower (x : ℕ →₀ K) :
    stdTorus v m (stdLower v m x) =
      ((v ^ (-2 : ℤ) : Kˣ) : K) • stdLower v m (stdTorus v m x) := by
  have key : stdTorus v m ∘ₗ stdLower v m =
      ((v ^ (-2 : ℤ) : Kˣ) : K) • (stdLower v m ∘ₗ stdTorus v m) := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, stdLower_single,
      stdTorus_single, map_smul, map_smul, stdTorus_single, stdLower_single, smul_smul,
      smul_smul, smul_smul]
    congr 1
    by_cases h : a < m
    · rw [if_pos h, if_pos (by omega : a ≤ m), if_pos (by omega : a + 1 ≤ m), ← val_zpow_add,
        mul_comm]
      congr 3
      push_cast
      ring
    · rw [if_neg h, zero_mul, mul_zero]
  exact LinearMap.congr_fun key x

/-- The scalar by which `E F - F E` acts on the vector `e a`, `a ≤ m`, of the standard
module. -/
theorem std_comm_coeff (a : ℕ) (ha : a ≤ m) :
    (if a < m then qInt v ((a : ℤ) + 1) else 0) *
        (if 1 ≤ a + 1 ∧ a + 1 ≤ m then qInt v ((m : ℤ) + 1 - (a + 1 : ℕ)) else 0) -
      (if 1 ≤ a ∧ a ≤ m then qInt v ((m : ℤ) + 1 - a) else 0) *
        (if a - 1 < m then qInt v (((a - 1 : ℕ) : ℤ) + 1) else 0) =
      qInt v ((m : ℤ) - 2 * a) := by
  rcases Nat.lt_or_ge a m with h | h
  · rw [if_pos h, if_pos ⟨by omega, by omega⟩, if_pos (by omega : a - 1 < m)]
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [if_neg (by omega)]
      simp
    · obtain ⟨a, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [if_pos ⟨by omega, by omega⟩]
      have hc := qInt_mul_qInt_sub_cyclic v ((a : ℤ) + 2) ((m : ℤ) - a) 1
      rw [show (1 : ℤ) - ((a : ℤ) + 2) = -((a : ℤ) + 1) by ring,
        show (a : ℤ) + 2 - ((m : ℤ) - a) = -((m : ℤ) - 2 * (a + 1)) by ring, qInt_neg, qInt_neg,
        qInt_one] at hc
      rw [Nat.add_sub_cancel]
      push_cast
      rw [show (a : ℤ) + 1 + 1 = (a : ℤ) + 2 by ring,
        show (m : ℤ) + 1 - ((a : ℤ) + 2) = (m : ℤ) - a - 1 by ring,
        show (m : ℤ) + 1 - ((a : ℤ) + 1) = (m : ℤ) - a by ring]
      linear_combination hc
  · obtain rfl : a = m := by omega
    rw [if_neg (lt_irrefl a), zero_mul, zero_sub]
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [if_neg (by omega)]
      simp
    · obtain ⟨a, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [if_pos ⟨by omega, le_refl _⟩, if_pos (by omega), Nat.add_sub_cancel,
        show ((a + 1 : ℕ) : ℤ) + 1 - ((a + 1 : ℕ) : ℤ) = 1 by ring, qInt_one, one_mul,
        show ((a + 1 : ℕ) : ℤ) - 2 * ((a + 1 : ℕ) : ℤ) = -((a : ℤ) + 1) by push_cast; ring,
        qInt_neg]

/-- `(v - v⁻¹) T (E F - F E) = T² - 1` on the standard module. -/
theorem stdTorus_comm (x : ℕ →₀ K) :
    ((v : K) - ((v⁻¹ : Kˣ) : K)) •
        stdTorus v m (stdRaise v m (stdLower v m x) - stdLower v m (stdRaise v m x)) =
      stdTorus v m (stdTorus v m x) - x := by
  have key : ((v : K) - ((v⁻¹ : Kˣ) : K)) • (stdTorus v m ∘ₗ
        (stdRaise v m ∘ₗ stdLower v m - stdLower v m ∘ₗ stdRaise v m)) =
      stdTorus v m ∘ₗ stdTorus v m - LinearMap.id := by
    refine std_ext fun a => ?_
    have e1 : stdRaise v m (stdLower v m (Finsupp.single a 1)) -
        stdLower v m (stdRaise v m (Finsupp.single a 1)) =
        ((if a < m then qInt v ((a : ℤ) + 1) else 0) *
            (if 1 ≤ a + 1 ∧ a + 1 ≤ m then qInt v ((m : ℤ) + 1 - (a + 1 : ℕ)) else 0) -
          (if 1 ≤ a ∧ a ≤ m then qInt v ((m : ℤ) + 1 - a) else 0) *
            (if a - 1 < m then qInt v (((a - 1 : ℕ) : ℤ) + 1) else 0)) •
          Finsupp.single a (1 : K) := by
      rw [stdLower_single, map_smul, stdRaise_single, stdRaise_single, map_smul,
        stdLower_single, smul_smul, smul_smul, Nat.add_sub_cancel, sub_smul]
      congr 1
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · rw [if_neg (by omega), zero_mul, zero_smul, zero_smul]
      · rw [Nat.sub_add_cancel hpos]
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, e1, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_smul, stdTorus_single, map_smul, stdTorus_single, smul_smul, smul_smul, smul_smul]
    rcases Nat.lt_or_ge m a with h | h
    · simp only [if_neg (by omega : ¬a < m), if_neg (by omega : ¬(1 ≤ a ∧ a ≤ m)),
        if_neg (by omega : ¬a ≤ m), zero_mul, mul_zero, zero_smul, mul_one, one_smul, sub_self]
    · rw [std_comm_coeff v m a h, if_pos h]
      have h1 := sub_inv_mul_qInt v ((m : ℤ) - 2 * a)
      have h2 := val_zpow_mul_neg v ((m : ℤ) - 2 * a)
      have h3 : ((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v ((m : ℤ) - 2 * a) *
          ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) =
          ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) * ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) - 1 := by
        linear_combination ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) * h1 - h2
      rw [h3, sub_smul, one_smul]
  exact LinearMap.congr_fun key x

/-- `E ^ (a + 1)` kills the vector `e a` of the standard module. -/
theorem stdRaise_pow_single (a : ℕ) : (stdRaise v m ^ (a + 1)) (Finsupp.single a (1 : K)) = 0 := by
  induction a with
  | zero => rw [zero_add, pow_one, stdRaise_single, if_neg (by omega), zero_smul]
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, stdRaise_single, map_smul, Nat.add_sub_cancel, ih,
      smul_zero]

/-- `F ^ (k + 1)` kills the vector `e a` of the standard module when `m ≤ a + k`. -/
theorem stdLower_pow_single (k : ℕ) :
    ∀ a : ℕ, m ≤ a + k → (stdLower v m ^ (k + 1)) (Finsupp.single a (1 : K)) = 0 := by
  induction k with
  | zero =>
    intro a ha
    rw [zero_add, pow_one, stdLower_single, if_neg (by omega), zero_smul]
  | succ k ih =>
    intro a ha
    rw [pow_succ, Module.End.mul_apply, stdLower_single, map_smul, ih (a + 1) (by omega),
      smul_zero]

/-- A linear operator on the space with basis `e 0, e 1, …` that is nilpotent on every basis
vector is locally nilpotent. -/
theorem std_exists_pow_eq_zero {f : Module.End K (ℕ →₀ K)}
    (hf : ∀ a : ℕ, ∃ N : ℕ, (f ^ N) (Finsupp.single a 1) = 0) (x : ℕ →₀ K) :
    ∃ N : ℕ, (f ^ N) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨Nx, hNx⟩ := hx
    obtain ⟨Ny, hNy⟩ := hy
    refine ⟨max Nx Ny, ?_⟩
    rw [map_add, pow_apply_eq_zero_of_le hNx (le_max_left _ _),
      pow_apply_eq_zero_of_le hNy (le_max_right _ _), add_zero]
  | single a b =>
    obtain ⟨N, hN⟩ := hf a
    refine ⟨N, ?_⟩
    rw [← Finsupp.smul_single_one, map_smul, hN, smul_zero]

/-- The standard module of highest weight `m` is an integrable module of quantum `sl₂`. -/
theorem isSl2_std (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsSl2 v (stdRaise v m) (stdLower v m) (stdTorus v m) := by
  refine IsSl2.of_relations hv (stdTorus_stdRaise v m) (stdTorus_stdLower v m)
    (stdTorus_comm v m) (std_exists_pow_eq_zero fun a => ⟨a + 1, stdRaise_pow_single v m a⟩)
    (std_exists_pow_eq_zero fun a => ⟨m + 1, stdLower_pow_single v m m a (by omega)⟩) ?_
  suffices key : ∀ x : ℕ →₀ K,
      x ∈ ⨆ n : ℤ, Module.End.eigenspace (stdTorus v m) ((v ^ n : Kˣ) : K) from
    eq_top_iff.mpr fun x _ => key x
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single a b =>
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem _ _ ?_
    by_cases h : a ≤ m
    · refine Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * a) ?_
      rw [Module.End.mem_eigenspace_iff, stdTorus_single, if_pos h]
    · refine Submodule.mem_iSup_of_mem 0 ?_
      rw [Module.End.mem_eigenspace_iff, stdTorus_single, if_neg h, zpow_zero, Units.val_one]

/-- The vector `e 0` of the standard module is killed by `E`. -/
theorem stdRaise_single_zero : stdRaise v m (Finsupp.single 0 (1 : K)) = 0 := by
  rw [stdRaise_single, if_neg (by omega), zero_smul]

/-- The vector `e 0` of the standard module has weight `m`. -/
theorem stdTorus_single_zero :
    stdTorus v m (Finsupp.single 0 (1 : K)) =
      ((v ^ (m : ℤ) : Kˣ) : K) • Finsupp.single 0 (1 : K) := by
  rw [stdTorus_single, if_pos (Nat.zero_le m), Nat.cast_zero, mul_zero, sub_zero]

/-- Two bilinear forms on the space with basis `e 0, e 1, …` that agree on the basis are
equal. -/
theorem std_ext₂ {B B' : LinearMap.BilinForm K (ℕ →₀ K)}
    (h : ∀ a b : ℕ, B (Finsupp.single a 1) (Finsupp.single b 1) =
      B' (Finsupp.single a 1) (Finsupp.single b 1)) : B = B' :=
  std_ext fun a => std_ext fun b => h a b

/-- The recursion of the norms along a string:
`[a + 1] N (a + 1) = v ^ (m - 2 a - 1) [m - a] N a`. -/
theorem qInt_mul_stringNorm_succ (a : ℕ) :
    qInt v ((a : ℤ) + 1) * stringNorm v m (a + 1) =
      ((v ^ ((m : ℤ) - 2 * a - 1) : Kˣ) : K) * qInt v ((m : ℤ) - a) * stringNorm v m a := by
  unfold stringNorm
  have h1 := qInt_mul_qBinomial_succ v m a
  have h2 : ((v ^ (((a + 1 : ℕ) : ℤ) * ((m : ℤ) - (a + 1 : ℕ))) : Kˣ) : K) =
      ((v ^ ((m : ℤ) - 2 * a - 1) : Kˣ) : K) * ((v ^ ((a : ℤ) * ((m : ℤ) - a)) : Kˣ) : K) := by
    rw [← val_zpow_add]
    congr 3
    push_cast
    ring
  rw [h2]
  linear_combination ((v ^ ((m : ℤ) - 2 * a - 1) : Kˣ) : K) *
    ((v ^ ((a : ℤ) * ((m : ℤ) - a)) : Kˣ) : K) * h1

/-- The form of the standard module is symmetric. -/
theorem stdForm_symm (x y : ℕ →₀ K) : stdForm v m x y = stdForm v m y x := by
  have key : stdForm v m = (stdForm v m).flip := by
    refine std_ext₂ fun a b => ?_
    change stdForm v m (Finsupp.single a 1) (Finsupp.single b 1) =
      stdForm v m (Finsupp.single b 1) (Finsupp.single a 1)
    rw [stdForm_single, stdForm_single]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  exact LinearMap.congr_fun₂ key x y

/-- The operator `T` of the standard module is symmetric for its form. -/
theorem stdForm_stdTorus (x y : ℕ →₀ K) :
    stdForm v m (stdTorus v m x) y = stdForm v m x (stdTorus v m y) := by
  have key : (stdForm v m).compl₁₂ (stdTorus v m) LinearMap.id =
      (stdForm v m).compl₁₂ LinearMap.id (stdTorus v m) := by
    refine std_ext₂ fun a b => ?_
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
      LinearMap.id_apply, stdTorus_single, stdTorus_single, map_smul, map_smul,
      LinearMap.smul_apply, stdForm_single]
    by_cases h : a = b
    · rw [h]
    · rw [if_neg h, smul_zero, smul_zero]
  exact LinearMap.congr_fun₂ key x y

/-- The form of the standard module is contravariant: `(F x, y) = (x, v⁻¹ T E y)`. -/
theorem stdForm_stdLower (x y : ℕ →₀ K) :
    stdForm v m (stdLower v m x) y =
      stdForm v m x ((v : K)⁻¹ • stdTorus v m (stdRaise v m y)) := by
  have key : (stdForm v m).compl₁₂ (stdLower v m) LinearMap.id =
      (stdForm v m).compl₁₂ LinearMap.id ((v : K)⁻¹ • (stdTorus v m ∘ₗ stdRaise v m)) := by
    refine std_ext₂ fun a b => ?_
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, stdLower_single,
      stdRaise_single, map_smul, LinearMap.smul_apply, stdForm_single, map_smul, map_smul,
      stdTorus_single, map_smul, map_smul, stdForm_single, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    by_cases hb : b = a + 1
    · rw [hb, Nat.add_sub_cancel, if_pos rfl, if_pos rfl]
      by_cases ha : a < m
      · rw [if_pos ha, if_pos ⟨by omega, by omega⟩, if_pos (by omega : a ≤ m),
          qInt_mul_stringNorm_succ]
        have h3 : ((v ^ ((m : ℤ) - 2 * a - 1) : Kˣ) : K) =
            (v : K)⁻¹ * ((v ^ ((m : ℤ) - 2 * a) : Kˣ) : K) := by
          rw [← Units.val_inv_eq_inv_val, val_inv_mul_val_zpow]
        rw [h3]
        push_cast
        ring_nf
      · rw [if_neg ha, if_neg (by omega), zero_mul, zero_mul, mul_zero]
    · rw [if_neg (show ¬a + 1 = b from fun h => hb h.symm), mul_zero]
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · rw [if_neg (show ¬(1 ≤ 0 ∧ 0 ≤ m) by omega), zero_mul, mul_zero]
      · rw [if_neg (show ¬a = b - 1 by omega), mul_zero, mul_zero, mul_zero]
  exact LinearMap.congr_fun₂ key x y

/-- The vector `e 0` of the standard module has norm `1`. -/
theorem stdForm_single_zero :
    stdForm v m (Finsupp.single 0 (1 : K)) (Finsupp.single 0 1) = 1 := by
  rw [stdForm_single, if_pos rfl, stringNorm_zero_right]

end Standard

section StdMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T T' : Module.End K V}

/-- The linear map from the space with basis `e 0, e 1, …` to a module with an operator `F`
that sends `e a` to `F^(a) u`. -/
noncomputable def stdMap (v : Kˣ) (F : Module.End K V) (u : V) : (ℕ →₀ K) →ₗ[K] V :=
  Finsupp.linearCombination K fun a : ℕ => dividedPowerInt v F a u

@[simp]
theorem stdMap_single (v : Kˣ) (F : Module.End K V) (u : V) (a : ℕ) :
    stdMap v F u (Finsupp.single a 1) = dividedPowerInt v F a u := by
  rw [stdMap, Finsupp.linearCombination_single, one_smul]

/-- The map `e a ↦ F^(a) u` sends `e 0` to `u`. -/
theorem stdMap_single_zero (v : Kˣ) (F : Module.End K V) (u : V) :
    stdMap v F u (Finsupp.single 0 1) = u := by
  rw [stdMap_single, Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply]

/-- For `u` killed by `E` of weight `m`, the map `e a ↦ F^(a) u` from the standard module of
highest weight `m` commutes with `F`. -/
theorem stdMap_stdLower (h : IsSl2 v E F T) {m : ℕ} {u : V} (hu : E u = 0)
    (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) (x : ℕ →₀ K) :
    stdMap v F u (stdLower v m x) = F (stdMap v F u x) := by
  have key : stdMap v F u ∘ₗ stdLower v m = F ∘ₗ stdMap v F u := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, stdLower_single, map_smul, stdMap_single,
      stdMap_single, lower_dividedPowerInt h.not_root]
    by_cases ha : a < m
    · rw [if_pos ha]
    · rw [h.dividedPowerInt_eq_zero_of_lt hu hT (by omega : m < a + 1), smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

/-- For `u` killed by `E` of weight `m`, the map `e a ↦ F^(a) u` from the standard module of
highest weight `m` commutes with `E`. -/
theorem stdMap_stdRaise (h : IsSl2 v E F T) {m : ℕ} {u : V} (hu : E u = 0)
    (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) (x : ℕ →₀ K) :
    stdMap v F u (stdRaise v m x) = E (stdMap v F u x) := by
  have key : stdMap v F u ∘ₗ stdRaise v m = E ∘ₗ stdMap v F u := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, stdRaise_single, map_smul, stdMap_single,
      stdMap_single]
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [if_neg (by omega), zero_smul, Nat.cast_zero, dividedPowerInt_zero,
        Module.End.one_apply, hu]
    · obtain ⟨a, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, h.raise_dividedPowerInt_succ hu hT a]
      rcases Nat.lt_trichotomy a m with ha | rfl | ha
      · rw [if_pos ⟨by omega, by omega⟩]
        congr 2
        push_cast
        ring
      · rw [if_neg (by omega), sub_self, qInt_zero]
      · rw [if_neg (by omega), h.dividedPowerInt_eq_zero_of_lt hu hT ha, smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

/-- For `u` of weight `m` killed by `E`, the map `e a ↦ F^(a) u` from the standard module of
highest weight `m` commutes with `T`. -/
theorem stdMap_stdTorus (h : IsSl2 v E F T) {m : ℕ} {u : V} (hu : E u = 0)
    (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) (x : ℕ →₀ K) :
    stdMap v F u (stdTorus v m x) = T (stdMap v F u x) := by
  have key : stdMap v F u ∘ₗ stdTorus v m = T ∘ₗ stdMap v F u := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, stdTorus_single, map_smul, stdMap_single,
      torus_dividedPowerInt h hT]
    by_cases ha : a ≤ m
    · rw [if_pos ha]
    · rw [h.dividedPowerInt_eq_zero_of_lt hu hT (by omega : m < a), smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

/-- For `u` of weight `m` killed by `E`, the map `e a ↦ F^(a) u` from the standard module of
highest weight `m` commutes with the inverse of `T`. -/
theorem stdMap_stdTorusInv (h : IsSl2 v E F T) (hl : ∀ y, T' (T y) = y) {m : ℕ} {u : V}
    (hu : E u = 0) (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) (x : ℕ →₀ K) :
    stdMap v F u (stdTorusInv v m x) = T' (stdMap v F u x) := by
  have key : stdMap v F u ∘ₗ stdTorusInv v m = T' ∘ₗ stdMap v F u := by
    refine std_ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, stdTorusInv_single, map_smul,
      stdMap_single, torusInv_dividedPowerInt h hl hT]
    by_cases ha : a ≤ m
    · rw [if_pos ha]
    · rw [h.dividedPowerInt_eq_zero_of_lt hu hT (by omega : m < a), smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

end StdMap

section MapTensor

variable {K S₁ S₂ M₁ M₂ : Type*} [Field K] [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂]
  [Module K S₂] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
variable {E₁' F₁' T₁' : Module.End K S₁} {E₂' F₂' T₂' T₂'' : Module.End K S₂}
  {E₁ F₁ T₁ : Module.End K M₁} {E₂ F₂ T₂ T₂i : Module.End K M₂}

/-- The tensor product of two linear maps that commute with `E` and with the inverse of `T`
commutes with the operator `E` of the tensor products. -/
theorem map_tensorRaise (φ₁ : S₁ →ₗ[K] M₁) (φ₂ : S₂ →ₗ[K] M₂)
    (hE₁ : ∀ x, φ₁ (E₁' x) = E₁ (φ₁ x)) (hT₂ : ∀ y, φ₂ (T₂'' y) = T₂i (φ₂ y))
    (hE₂ : ∀ y, φ₂ (E₂' y) = E₂ (φ₂ y)) (z : S₁ ⊗[K] S₂) :
    TensorProduct.map φ₁ φ₂ (tensorRaise E₁' T₂'' E₂' z) =
      tensorRaise E₁ T₂i E₂ (TensorProduct.map φ₁ φ₂ z) := by
  have key : TensorProduct.map φ₁ φ₂ ∘ₗ tensorRaise E₁' T₂'' E₂' =
      tensorRaise E₁ T₂i E₂ ∘ₗ TensorProduct.map φ₁ φ₂ := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tensorRaise_tmul, map_add, TensorProduct.map_tmul, hE₁,
      hT₂, hE₂]
  exact LinearMap.congr_fun key z

/-- The tensor product of two linear maps that commute with `F` and `T` commutes with the
operator `F` of the tensor products. -/
theorem map_tensorLower (φ₁ : S₁ →ₗ[K] M₁) (φ₂ : S₂ →ₗ[K] M₂)
    (hF₁ : ∀ x, φ₁ (F₁' x) = F₁ (φ₁ x)) (hT₁ : ∀ x, φ₁ (T₁' x) = T₁ (φ₁ x))
    (hF₂ : ∀ y, φ₂ (F₂' y) = F₂ (φ₂ y)) (z : S₁ ⊗[K] S₂) :
    TensorProduct.map φ₁ φ₂ (tensorLower F₁' T₁' F₂' z) =
      tensorLower F₁ T₁ F₂ (TensorProduct.map φ₁ φ₂ z) := by
  have key : TensorProduct.map φ₁ φ₂ ∘ₗ tensorLower F₁' T₁' F₂' =
      tensorLower F₁ T₁ F₂ ∘ₗ TensorProduct.map φ₁ φ₂ := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tensorLower_tmul, map_add, TensorProduct.map_tmul, hF₁,
      hT₁, hF₂]
  exact LinearMap.congr_fun key z

/-- The tensor product of two linear maps that commute with `T` commutes with the operator `T`
of the tensor products. -/
theorem map_tensorTorus (φ₁ : S₁ →ₗ[K] M₁) (φ₂ : S₂ →ₗ[K] M₂)
    (hT₁ : ∀ x, φ₁ (T₁' x) = T₁ (φ₁ x)) (hT₂ : ∀ y, φ₂ (T₂' y) = T₂ (φ₂ y))
    (z : S₁ ⊗[K] S₂) :
    TensorProduct.map φ₁ φ₂ (tensorTorus T₁' T₂' z) =
      tensorTorus T₁ T₂ (TensorProduct.map φ₁ φ₂ z) := by
  have key : TensorProduct.map φ₁ φ₂ ∘ₗ tensorTorus T₁' T₂' =
      tensorTorus T₁ T₂ ∘ₗ TensorProduct.map φ₁ φ₂ := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tensorTorus_tmul, TensorProduct.map_tmul, hT₁, hT₂]
  exact LinearMap.congr_fun key z

end MapTensor

section Transport

open scoped Pointwise

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (RatFunc ℚ) M₁] [AddCommGroup M₂]
  [Module (RatFunc ℚ) M₂]
variable {v : (RatFunc ℚ)ˣ} {E₁ F₁ T₁ : Module.End (RatFunc ℚ) M₁}
  {E₂ F₂ T₂ T₂' : Module.End (RatFunc ℚ) M₂} {m₁ m₂ : ℕ} {u : M₁} {w : M₂}

/-- Two standard modules at a parameter `v` in `q A₀`, with their forms and their vectors
`e 0`, are in the setting of the tensor product rule with forms. -/
theorem isPolarizedPair_std (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (hroot : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (m₁ m₂ : ℕ) :
    IsPolarizedPair v (stdRaise v m₁) (stdLower v m₁) (stdTorus v m₁) (stdRaise v m₂)
      (stdLower v m₂) (stdTorus v m₂) (stdTorusInv v m₂) (stdForm v m₁) (stdForm v m₂) m₁ m₂
      (Finsupp.single 0 1) (Finsupp.single 0 1) where
  mem := hv
  evalZero_eq := hv0
  left := isSl2_std v m₁ hroot
  right := isSl2_std v m₂ hroot
  inv_left := stdTorusInv_stdTorus v m₂
  inv_right := stdTorus_stdTorusInv v m₂
  symm_left := stdForm_symm v m₁
  symm_right := stdForm_symm v m₂
  contra_left := stdForm_stdLower v m₁
  torus_left := stdForm_stdTorus v m₁
  contra_right := stdForm_stdLower v m₂
  raise_left := stdRaise_single_zero v m₁
  weight_left := stdTorus_single_zero v m₁
  raise_right := stdRaise_single_zero v m₂
  weight_right := stdTorus_single_zero v m₂
  norm_left := by rw [stdForm_single_zero, evalZero_one]
  norm_right := by rw [stdForm_single_zero, evalZero_one]

namespace IsHeadPair

variable (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
include hH

/-- The standard modules of highest weights `m₁` and `m₂` are in the setting of the tensor
product rule with forms. -/
theorem std :
    IsPolarizedPair v (stdRaise v m₁) (stdLower v m₁) (stdTorus v m₁) (stdRaise v m₂)
      (stdLower v m₂) (stdTorus v m₂) (stdTorusInv v m₂) (stdForm v m₁) (stdForm v m₂) m₁ m₂
      (Finsupp.single 0 1) (Finsupp.single 0 1) :=
  isPolarizedPair_std hH.mem hH.evalZero_eq hH.left.not_root m₁ m₂

/-- The map from the tensor product of the standard modules sends the vectors `t (a, b)` to
the vectors `t (a, b)`. -/
theorem map_tensorString (p : ℕ × ℕ) :
    TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w)
        (tensorString v (stdLower v m₁) (stdLower v m₂) (Finsupp.single 0 1)
          (Finsupp.single 0 1) p) = tensorString v F₁ F₂ u w p := by
  unfold tensorString
  rw [TensorProduct.map_tmul,
    map_dividedPowerInt v _ (stdMap_stdLower hH.left hH.raise_left hH.weight_left),
    map_dividedPowerInt v _ (stdMap_stdLower hH.right hH.raise_right hH.weight_right),
    stdMap_single_zero, stdMap_single_zero]

/-- The map from the tensor product of the standard modules sends the lattice spanned by the
vectors `t (a, b)` into the lattice spanned by the vectors `t (a, b)`. -/
theorem map_mem_tensorStringLattice {x : (ℕ →₀ RatFunc ℚ) ⊗[RatFunc ℚ] (ℕ →₀ RatFunc ℚ)}
    (hx : x ∈ tensorStringLattice v (stdLower v m₁) (stdLower v m₂) (Finsupp.single 0 1)
      (Finsupp.single 0 1)) :
    TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w) x ∈ tensorStringLattice v F₁ F₂ u w := by
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨p, rfl⟩
  exact (hH.map_tensorString p).symm ▸ Submodule.subset_span ⟨p, rfl⟩

/-- The map from the tensor product of the standard modules commutes with the shifts along
the strings. -/
theorem map_stringShift (d : ℤ) (x : (ℕ →₀ RatFunc ℚ) ⊗[RatFunc ℚ] (ℕ →₀ RatFunc ℚ)) :
    TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w)
        (stringShift v (stringHead v (tensorRaise (stdRaise v m₁) (stdTorusInv v m₂)
          (stdRaise v m₂)) (tensorTorus (stdTorus v m₁) (stdTorus v m₂)))
          (tensorLower (stdLower v m₁) (stdTorus v m₁) (stdLower v m₂)) d x) =
      stringShift v (stringHead v (tensorRaise E₁ T₂' E₂) (tensorTorus T₁ T₂))
        (tensorLower F₁ T₁ F₂) d (TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w) x) :=
  hH.std.isSl2.map_stringShift hH.isSl2 _
    (map_tensorRaise _ _ (stdMap_stdRaise hH.left hH.raise_left hH.weight_left)
      (stdMap_stdTorusInv hH.right hH.inv_left hH.raise_right hH.weight_right)
      (stdMap_stdRaise hH.right hH.raise_right hH.weight_right))
    (map_tensorLower _ _ (stdMap_stdLower hH.left hH.raise_left hH.weight_left)
      (stdMap_stdTorus hH.left hH.raise_left hH.weight_left)
      (stdMap_stdLower hH.right hH.raise_right hH.weight_right))
    (map_tensorTorus _ _ (stdMap_stdTorus hH.left hH.raise_left hH.weight_left)
      (stdMap_stdTorus hH.right hH.raise_right hH.weight_right)) d x

/-- The lattice spanned by the vectors `F^(a) u ⊗ F^(b) w` is stable under `f̃`. -/
theorem lowerTilde_mem {x : M₁ ⊗[RatFunc ℚ] M₂} (hx : x ∈ tensorStringLattice v F₁ F₂ u w) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) x ∈
      tensorStringLattice v F₁ F₂ u w := by
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨p, rfl⟩
  have h3 := hH.map_mem_tensorStringLattice (hH.std.lowerTilde_mem
    (x := tensorString v (stdLower v m₁) (stdLower v m₂) (Finsupp.single 0 1)
      (Finsupp.single 0 1) p) (Submodule.subset_span ⟨p, rfl⟩))
  rw [lowerTilde, hH.map_stringShift, hH.map_tensorString] at h3
  exact h3

/-- The lattice spanned by the vectors `F^(a) u ⊗ F^(b) w` is stable under `ẽ`. -/
theorem raiseTilde_mem {x : M₁ ⊗[RatFunc ℚ] M₂} (hx : x ∈ tensorStringLattice v F₁ F₂ u w) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) x ∈
      tensorStringLattice v F₁ F₂ u w := by
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨p, rfl⟩
  have h3 := hH.map_mem_tensorStringLattice (hH.std.raiseTilde_mem
    (x := tensorString v (stdLower v m₁) (stdLower v m₂) (Finsupp.single 0 1)
      (Finsupp.single 0 1) p) (Submodule.subset_span ⟨p, rfl⟩))
  rw [raiseTilde, hH.map_stringShift, hH.map_tensorString] at h3
  exact h3

/-- **Kashiwara's tensor product rule for `f̃`** in a tensor product of two integrable modules
of quantum `sl₂`: for `u` and `w` killed by `E` of weights `m₁` and `m₂`, modulo `q` times the
lattice spanned by the vectors `F^(a) u ⊗ F^(b) w`, the operator `f̃` sends `F^(a) u ⊗ F^(b) w`
to `F^(a+1) u ⊗ F^(b) w` if `a + b < m₁` and to `F^(a) u ⊗ F^(b+1) w` otherwise. -/
theorem lowerTilde_tmul_sub_mem (a b : ℕ) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
      (if a + b < m₁ then
        dividedPowerInt v F₁ ((a + 1 : ℕ) : ℤ) u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w
      else dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ ((b + 1 : ℕ) : ℤ) w) ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  have hvec : (if a + b < m₁ then
        dividedPowerInt v F₁ ((a + 1 : ℕ) : ℤ) u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w
      else dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ ((b + 1 : ℕ) : ℤ) w) =
      tensorString v F₁ F₂ u w (if a + b < m₁ then (a + 1, b) else (a, b + 1)) := by
    split_ifs <;> rfl
  rw [hvec]
  change lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
    (tensorString v F₁ F₂ u w (a, b)) - _ ∈ _
  by_cases hp : (a, b) ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)
  · have h3 := map_mem_X_smul (TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w))
      (fun x hx => hH.map_mem_tensorStringLattice hx)
      (hH.std.lowerTilde_tensorString_sub_mem hp)
    rw [map_sub, lowerTilde, hH.map_stringShift, hH.map_tensorString,
      hH.map_tensorString] at h3
    exact h3
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [tensorString_eq_zero hH.left hH.right hH.raise_left hH.weight_left hH.raise_right
        hH.weight_right (p := (a, b)) (by simp only; omega),
      tensorString_eq_zero hH.left hH.right hH.raise_left hH.weight_left hH.raise_right
        hH.weight_right (p := if a + b < m₁ then (a + 1, b) else (a, b + 1))
        (by split_ifs <;> simp only <;> omega), map_zero, sub_zero]
    exact zero_mem _

/-- **Kashiwara's tensor product rule for `ẽ`** in a tensor product of two integrable modules
of quantum `sl₂`: for `u` and `w` killed by `E` of weights `m₁` and `m₂`, and `a ≤ m₁`,
`b ≤ m₂`, modulo `q` times the lattice spanned by the vectors `F^(a) u ⊗ F^(b) w`, the operator
`ẽ` sends `F^(a) u ⊗ F^(b) w` to `F^(a-1) u ⊗ F^(b) w` if `a + b ≤ m₁` and to
`F^(a) u ⊗ F^(b-1) w` otherwise; a divided power with exponent `-1` is zero. -/
theorem raiseTilde_tmul_sub_mem {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
      (if a + b ≤ m₁ then
        dividedPowerInt v F₁ ((a : ℤ) - 1) u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w
      else dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ ((b : ℤ) - 1) w) ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  have hp : (a, b) ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor <;> simp only <;> omega
  have h3 := map_mem_X_smul (TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w))
    (fun x hx => hH.map_mem_tensorStringLattice hx)
    (hH.std.raiseTilde_tensorString_sub_mem hp)
  rw [map_sub, raiseTilde, hH.map_stringShift, hH.map_tensorString, apply_ite
    (TensorProduct.map (stdMap v F₁ u) (stdMap v F₂ w)), TensorProduct.map_tmul,
    TensorProduct.map_tmul,
    map_dividedPowerInt v _ (stdMap_stdLower hH.left hH.raise_left hH.weight_left),
    map_dividedPowerInt v _ (stdMap_stdLower hH.right hH.raise_right hH.weight_right),
    map_dividedPowerInt v _ (stdMap_stdLower hH.left hH.raise_left hH.weight_left),
    map_dividedPowerInt v _ (stdMap_stdLower hH.right hH.raise_right hH.weight_right),
    stdMap_single_zero, stdMap_single_zero] at h3
  exact h3

end IsHeadPair

end Transport

end Crystal
