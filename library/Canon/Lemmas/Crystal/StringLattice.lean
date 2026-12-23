/-
Integrable modules of quantum `sl₂` with a lattice: the setting of Kashiwara's tensor product rule.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.StringShift
import Canon.Lemmas.Crystal.StringShift
import Canon.Lemmas.Crystal.Sl2String
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Integrable modules of quantum `sl₂` and their tensor products

This file fixes the vocabulary used in the proof of Kashiwara's theorem on crystal bases.

* `Crystal.IsSl2 v E F T`: the operators `E`, `F`, `T` make a vector space an integrable module of
  quantum `sl₂` at the parameter `v`, so that the decomposition into strings holds.
* `Crystal.raiseTilde v E F T`, `Crystal.lowerTilde v E F T`: the operators `ẽ`, `f̃` of Kashiwara.
* `Crystal.tensorRaise`, `Crystal.tensorLower`, `Crystal.tensorTorus`: the action of `E`, `F`, `T`
  on a tensor product for the comultiplication `Δ E = E ⊗ T⁻¹ + 1 ⊗ E`, `Δ F = F ⊗ 1 + T ⊗ F`,
  `Δ T = T ⊗ T`.
* `Crystal.tensorStringLattice v F₁ F₂ u w`: the `A₀`-span of the vectors `F^(a) u ⊗ F^(b) w`.
-/

namespace Crystal

open QuantumGroup
open scoped TensorProduct

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The operators `E`, `F`, `T` make `V` an integrable module of quantum `sl₂` at the parameter
`v`, which is not a root of unity: `V` is spanned by the vectors of integral weight (`T x = v^m x`),
`E` raises the weight by `2`, `F` lowers it by `2`, `E F - F E` is multiplication by `[m]_v` on
the vectors of weight `m`, and `E`, `F` are locally nilpotent. -/
structure IsSl2 (v : Kˣ) (E F T : Module.End K V) : Prop where
  /-- `v` is not a root of unity. -/
  not_root : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1
  /-- `E` raises weights by `2`. -/
  weight_raise : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
    T (E x) = ((v ^ (m + 2) : Kˣ) : K) • E x
  /-- `F` lowers weights by `2`. -/
  weight_lower : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
    T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x
  /-- The commutator of `E` and `F` on a vector of weight `m`. -/
  comm : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x
  /-- `E` is locally nilpotent. -/
  nilpotent_raise : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0
  /-- `F` is locally nilpotent. -/
  nilpotent_lower : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0
  /-- `V` is spanned by its weight vectors. -/
  span_weight : ⨆ m : ℤ, Module.End.eigenspace T ((v ^ m : Kˣ) : K) = ⊤

/-- The decomposition into strings of an integrable module of quantum `sl₂`. -/
theorem IsSl2.bijective {v : Kˣ} {E F T : Module.End K V} (h : IsSl2 v E F T) :
    Function.Bijective (stringSum v (stringHead v E T) F 0) :=
  stringSum_bijective h.not_root h.weight_raise h.weight_lower h.comm h.nilpotent_raise
    h.nilpotent_lower h.span_weight

/-- Kashiwara's operator `ẽ` of a module of quantum `sl₂`: the shift by `-1` along the strings. -/
noncomputable def raiseTilde (v : Kˣ) (E F T : Module.End K V) : Module.End K V :=
  stringShift v (stringHead v E T) F (-1)

/-- Kashiwara's operator `f̃` of a module of quantum `sl₂`: the shift by `1` along the strings. -/
noncomputable def lowerTilde (v : Kˣ) (E F T : Module.End K V) : Module.End K V :=
  stringShift v (stringHead v E T) F 1

/-- A vector killed by `E` of weight `m ≥ n` is the head of a string of length at least `n`. -/
theorem mem_stringHead {v : Kˣ} {E T : Module.End K V} {n m : ℕ} (hnm : n ≤ m) {u : V}
    (hu : E u = 0) (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) : u ∈ stringHead v E T n := by
  refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hnm ⟨hu, ?_⟩)
  change u ∈ Module.End.eigenspace T ((v : K) ^ m)
  rw [Module.End.mem_eigenspace_iff, hT, Units.val_zpow_eq_zpow_val, zpow_natCast]

/-- `f̃` sends `F^(a) u` to `F^(a+1) u` when `u` is killed by `E` and of weight `m ≥ a`. -/
theorem lowerTilde_dividedPower {v : Kˣ} {E F T : Module.End K V} (h : IsSl2 v E F T) {a m : ℕ}
    (ham : a ≤ m) {u : V} (hu : E u = 0) (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) :
    lowerTilde v E F T (dividedPowerInt v F a u) = dividedPowerInt v F (a + 1) u :=
  stringShift_apply v _ F h.bijective 1 a (mem_stringHead ham hu hT)

/-- `ẽ` sends `F^(a) u` to `F^(a-1) u` when `u` is killed by `E` and of weight `m ≥ a`. -/
theorem raiseTilde_dividedPower {v : Kˣ} {E F T : Module.End K V} (h : IsSl2 v E F T) {a m : ℕ}
    (ham : a ≤ m) {u : V} (hu : E u = 0) (hT : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) :
    raiseTilde v E F T (dividedPowerInt v F a u) = dividedPowerInt v F (a + -1) u :=
  stringShift_apply v _ F h.bijective (-1) a (mem_stringHead ham hu hT)

/-- A linear map that commutes with `E` and `T` maps heads of strings to heads of strings. -/
theorem map_mem_stringHead {V' : Type*} [AddCommGroup V'] [Module K V'] {v : Kˣ}
    {E T : Module.End K V} {E' T' : Module.End K V'} (φ : V →ₗ[K] V')
    (hE : ∀ x, φ (E x) = E' (φ x)) (hT : ∀ x, φ (T x) = T' (φ x)) {n : ℕ} {u : V}
    (hu : u ∈ stringHead v E T n) : φ u ∈ stringHead v E' T' n := by
  have hle : stringHead v E T n ≤ (stringHead v E' T' n).comap φ := by
    refine iSup_le fun m => iSup_le fun hm => ?_
    rintro x ⟨hx1, hx2⟩
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨?_, ?_⟩)
    · change E' (φ x) = 0
      rw [← hE, show E x = 0 from hx1, map_zero]
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx2 ⊢
      rw [← hT, hx2, map_smul]
  exact hle hu

/-- A linear map that commutes with `F` commutes with its divided powers. -/
theorem map_dividedPowerInt {V' : Type*} [AddCommGroup V'] [Module K V'] (v : Kˣ)
    {F : Module.End K V} {F' : Module.End K V'} (φ : V →ₗ[K] V')
    (hF : ∀ x, φ (F x) = F' (φ x)) (m : ℤ) (x : V) :
    φ (dividedPowerInt v F m x) = dividedPowerInt v F' m (φ x) := by
  have hpow : ∀ (k : ℕ) (y : V), φ ((F ^ k) y) = (F' ^ k) (φ y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ, Module.End.mul_apply, ih, hF, pow_succ,
        Module.End.mul_apply]
  unfold dividedPowerInt
  split_ifs
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow]
  · simp

/-- A linear map between integrable modules of quantum `sl₂` that commutes with `E`, `F`, `T`
commutes with the shifts along the strings, in particular with `ẽ` and `f̃`. -/
theorem IsSl2.map_stringShift {V' : Type*} [AddCommGroup V'] [Module K V'] {v : Kˣ}
    {E F T : Module.End K V} {E' F' T' : Module.End K V'} (h : IsSl2 v E F T)
    (h' : IsSl2 v E' F' T') (φ : V →ₗ[K] V') (hE : ∀ x, φ (E x) = E' (φ x))
    (hF : ∀ x, φ (F x) = F' (φ x)) (hT : ∀ x, φ (T x) = T' (φ x)) (d : ℤ) (x : V) :
    φ (stringShift v (stringHead v E T) F d x) =
      stringShift v (stringHead v E' T') F' d (φ x) := by
  refine string_induction v (stringHead v E T) F h.bijective.2
    (P := fun x => φ (stringShift v (stringHead v E T) F d x) =
      stringShift v (stringHead v E' T') F' d (φ x)) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro n u hu
    rw [stringShift_apply v _ F h.bijective d n hu, map_dividedPowerInt v φ hF,
      map_dividedPowerInt v φ hF,
      stringShift_apply v _ F' h'.bijective d n (map_mem_stringHead φ hE hT hu)]

end General

section Tensor

variable {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂]

/-- The action of `E` on a tensor product: `E ⊗ T⁻¹ + 1 ⊗ E`, where `T₂'` stands for the inverse
of `T` on the second factor. -/
noncomputable def tensorRaise (E₁ : Module.End K M₁) (T₂' E₂ : Module.End K M₂) :
    Module.End K (M₁ ⊗[K] M₂) :=
  TensorProduct.map E₁ T₂' + TensorProduct.map LinearMap.id E₂

/-- The action of `F` on a tensor product: `F ⊗ 1 + T ⊗ F`. -/
noncomputable def tensorLower (F₁ T₁ : Module.End K M₁) (F₂ : Module.End K M₂) :
    Module.End K (M₁ ⊗[K] M₂) :=
  TensorProduct.map F₁ LinearMap.id + TensorProduct.map T₁ F₂

/-- The action of `T` on a tensor product: `T ⊗ T`. -/
noncomputable def tensorTorus (T₁ : Module.End K M₁) (T₂ : Module.End K M₂) :
    Module.End K (M₁ ⊗[K] M₂) :=
  TensorProduct.map T₁ T₂

@[simp]
theorem tensorRaise_tmul (E₁ : Module.End K M₁) (T₂' E₂ : Module.End K M₂) (x : M₁) (y : M₂) :
    tensorRaise E₁ T₂' E₂ (x ⊗ₜ[K] y) = E₁ x ⊗ₜ[K] T₂' y + x ⊗ₜ[K] E₂ y := by
  simp [tensorRaise]

@[simp]
theorem tensorLower_tmul (F₁ T₁ : Module.End K M₁) (F₂ : Module.End K M₂) (x : M₁) (y : M₂) :
    tensorLower F₁ T₁ F₂ (x ⊗ₜ[K] y) = F₁ x ⊗ₜ[K] y + T₁ x ⊗ₜ[K] F₂ y := by
  simp [tensorLower]

@[simp]
theorem tensorTorus_tmul (T₁ : Module.End K M₁) (T₂ : Module.End K M₂) (x : M₁) (y : M₂) :
    tensorTorus T₁ T₂ (x ⊗ₜ[K] y) = T₁ x ⊗ₜ[K] T₂ y := by
  simp [tensorTorus]

end Tensor

section Lattice

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (RatFunc ℚ) M₁] [AddCommGroup M₂]
  [Module (RatFunc ℚ) M₂]

/-- The `A₀`-span of the vectors `F^(a) u ⊗ F^(b) w` in a tensor product. -/
noncomputable def tensorStringLattice (v : (RatFunc ℚ)ˣ) (F₁ : Module.End (RatFunc ℚ) M₁)
    (F₂ : Module.End (RatFunc ℚ) M₂) (u : M₁) (w : M₂) :
    Submodule regularAtZero (M₁ ⊗[RatFunc ℚ] M₂) :=
  Submodule.span regularAtZero
    (Set.range fun p : ℕ × ℕ =>
      dividedPowerInt v F₁ p.1 u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ p.2 w)

/-- The vectors `F^(a) u ⊗ F^(b) w` belong to the lattice they span. -/
theorem tmul_mem_tensorStringLattice (v : (RatFunc ℚ)ˣ) (F₁ : Module.End (RatFunc ℚ) M₁)
    (F₂ : Module.End (RatFunc ℚ) M₂) (u : M₁) (w : M₂) (a b : ℕ) :
    dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w ∈
      tensorStringLattice v F₁ F₂ u w :=
  Submodule.subset_span ⟨(a, b), rfl⟩

end Lattice

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- For every `i`, the operators `E_i`, `F_i`, `K_i` make `V(λ)` an integrable module of quantum
`sl₂` at the parameter `q_i = q ^ d i`. -/
theorem isSl2 (i : I) :
    Crystal.IsSl2 (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i)
      (opF C n i) (opK C n i) where
  not_root := LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i
  weight_raise := opK_opE_of_eigen C n i
  weight_lower := opK_opF_of_eigen C n i
  comm := fun _ _ hx => opE_opF_sub C n i hx
  nilpotent_raise := exists_opE_pow_eq_zero C n i
  nilpotent_lower := exists_opF_pow_eq_zero C n i
  span_weight := iSup_eigenspace_opK C n i

end IntegrableModule.RootForm

end QuantumGroup
