/-
Kashiwara's grand loop: the tensor product of two crystal lattices in low heights.
-/
import Canon.Lemmas.Crystal.Loop.TensorGraded
import Canon.Lemmas.Crystal.Loop.MonomialString

/-!
# The tensor product of two crystal lattices in low heights

Consequences, for the lattice `L(λ) ⊗ L(μ)` of `V(λ) ⊗ V(μ)`, of the statements of Kashiwara's
grand loop in heights at most `l` for the two factors.

## The generic core

For a module `M` of quantum `sl₂` over `ℚ(q)` and an `A₀`-lattice `L` of `M`:

* `Crystal.stringPart v E F T L`: the part of `L` made of complete strings, spanned by the
  vectors `F^(a) u` with `u` killed by `E`, of some weight, and all `F^(b) u` in `L`;
* `Crystal.lowerTilde_tmul_mem`, `Crystal.raiseTilde_tmul_mem`: `f̃` and `ẽ` map `x ⊗ y`, for
  `x`, `y` in the string parts of `L₁`, `L₂`, into every lattice containing `L₁ ⊗ L₂`;
* `Crystal.lowerTilde_tmul_sub_mem`, `Crystal.raiseTilde_tmul_sub_mem`: the tensor product rule
  modulo `q` for `x ≡ F^(a) u`, `y ≡ F^(b) w` modulo `q` times the string parts.

## The modules `V(λ) ⊗ V(μ)`

* `mem_stringPart_crystalLattice` (**Str**): if `ẽ_i` maps the vectors of `L(λ)` of height at
  most `l` into `L(λ)`, these vectors lie in the string part of `L(λ)` for the index `i`;
* `tensorKashiwaraF_tmul_sub_mem_of_sub_mem`, `tensorKashiwaraE_tmul_sub_mem_of_sub_mem` and
  `tensorKashiwaraF_mono_tmul_mono`: the rule for tensors of vectors congruent to vectors of
  strings, in particular for tensors of monomials;
* `mem_span_mono_tmul_mono`: a vector of `L(λ) ⊗ L(μ)` of weight `λ + μ - η` is a combination
  of tensors of monomials of that weight;
* `tensorMap_mem_tensorLattice` (**C**): `Φ` maps the vectors of `L(λ + μ)` of height at most
  `l + 1` into `L(λ) ⊗ L(μ)`;
* `tensorMap_mono_mem_or_sub_mem` (**C̄**): for `|w| ≤ l + 1`, `Φ (m_w)` is congruent modulo
  `q (L(λ) ⊗ L(μ))` to zero or to a tensor of two monomials.

## The tensor step under the induction hypothesis

For `h : LoopInv C l`, the statements used in the step of the grand loop:

* `LoopInv.smul_tensorKashiwara_mem`: stability of `L(λ) ⊗ L(μ)` under `ẽ_i` and `f̃_i` on
  tensors of weight vectors of heights at most `l + 1`, with scalars;
* `LoopInv.tensorMap_mem`, `LoopInv.tensorMap_mono`: the statements **C** and **C̄** with
  values in the part of `L(λ) ⊗ L(μ)` of the given weight;
* `LoopInv.tensorKashiwaraE_mono`: `ẽ_i` of a tensor of two monomials is zero or a tensor of
  two monomials modulo `q`;
* `LoopInv.tensorKashiwaraF_tensorKashiwaraE_mono`: `f̃_i ẽ_i` fixes modulo `q` the tensors of
  monomials that `ẽ_i` does not kill modulo `q`;
* `LoopInv.exists_tensorKashiwaraF_sub_mem`: a tensor of two monomials whose first factor is
  not `v_λ` is `f̃_i` of a vector of the lattice modulo `q`.
-/

namespace Crystal

open QuantumGroup
open scoped TensorProduct Pointwise

section StringPart

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- The part of an `A₀`-lattice `L` of a module of quantum `sl₂` that is made of complete strings:
the `A₀`-span of the vectors `F^(a) u`, where `u` is killed by `E`, has a weight `m` and all the
vectors `F^(b) u` lie in `L`. -/
noncomputable def stringPart (v : (RatFunc ℚ)ˣ) (E F T : Module.End (RatFunc ℚ) M)
    (L : Submodule regularAtZero M) : Submodule regularAtZero M :=
  Submodule.span regularAtZero
    {z | ∃ (u : M) (m a : ℕ), E u = 0 ∧ T u = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∧
      (∀ b : ℕ, dividedPowerInt v F b u ∈ L) ∧ z = dividedPowerInt v F a u}

variable {v : (RatFunc ℚ)ˣ} {E F T : Module.End (RatFunc ℚ) M} {L : Submodule regularAtZero M}

/-- The string part of a lattice is contained in the lattice. -/
theorem stringPart_le : stringPart v E F T L ≤ L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, m, a, -, -, hL, rfl⟩
  exact hL a

/-- The vectors of a complete string contained in `L` belong to the string part of `L`. -/
theorem dividedPowerInt_mem_stringPart {u : M} {m : ℕ} (hu : E u = 0)
    (hT : T u = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hL : ∀ b : ℕ, dividedPowerInt v F b u ∈ L) (a : ℕ) :
    dividedPowerInt v F a u ∈ stringPart v E F T L :=
  Submodule.subset_span ⟨u, m, a, hu, hT, hL, rfl⟩

/-- The string part of a lattice is stable under `f̃`. -/
theorem lowerTilde_mem_stringPart (h : IsSl2 v E F T) {x : M} (hx : x ∈ stringPart v E F T L) :
    lowerTilde v E F T x ∈ stringPart v E F T L := by
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨u, m, a, hu, hT, hL, rfl⟩
  by_cases ham : a ≤ m
  · rw [lowerTilde_dividedPower h ham hu hT]
    exact_mod_cast dividedPowerInt_mem_stringPart hu hT hL (a + 1)
  · rw [h.dividedPowerInt_eq_zero_of_lt hu hT (by omega), map_zero]
    exact zero_mem _

/-- The string part of a lattice is stable under `ẽ`. -/
theorem raiseTilde_mem_stringPart (h : IsSl2 v E F T) {x : M} (hx : x ∈ stringPart v E F T L) :
    raiseTilde v E F T x ∈ stringPart v E F T L := by
  refine map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨u, m, a, hu, hT, hL, rfl⟩
  by_cases ham : a ≤ m
  · rw [raiseTilde_dividedPower h ham hu hT]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply]
      exact zero_mem _
    · obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring]
      exact dividedPowerInt_mem_stringPart hu hT hL j
  · rw [h.dividedPowerInt_eq_zero_of_lt hu hT (by omega), map_zero]
    exact zero_mem _

end StringPart

section Perturbation

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module (RatFunc ℚ) V₁] [AddCommGroup V₂]
  [Module (RatFunc ℚ) V₂] [AddCommGroup V₃] [Module (RatFunc ℚ) V₃]

/-- A bilinear map over `ℚ(q)` that sends `S₁ × S₂` into an `A₀`-submodule sends the product of
the `A₀`-spans into it. -/
theorem bilin_mem_of_mem_span (D : V₁ →ₗ[RatFunc ℚ] V₂ →ₗ[RatFunc ℚ] V₃) {S₁ : Set V₁}
    {S₂ : Set V₂} {L : Submodule regularAtZero V₃} (h : ∀ x ∈ S₁, ∀ y ∈ S₂, D x y ∈ L)
    {x : V₁} (hx : x ∈ Submodule.span regularAtZero S₁) {y : V₂}
    (hy : y ∈ Submodule.span regularAtZero S₂) : D x y ∈ L := by
  refine map_mem_of_mem_span (D.flip y) (fun x' hx' => ?_) hx
  rw [LinearMap.flip_apply]
  exact map_mem_of_mem_span (D x') (fun y' hy' => h x' hx' y' hy') hy

/-- A bilinear map over `ℚ(q)` that sends `P₁ × P₂` into `L` sends `q P₁ × P₂` into `q L`. -/
theorem bilin_mem_X_smul_left (D : V₁ →ₗ[RatFunc ℚ] V₂ →ₗ[RatFunc ℚ] V₃)
    {P₁ : Submodule regularAtZero V₁} {P₂ : Submodule regularAtZero V₂}
    {L : Submodule regularAtZero V₃} (h : ∀ x ∈ P₁, ∀ y ∈ P₂, D x y ∈ L) {x : V₁}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • P₁) {y : V₂} (hy : y ∈ P₂) :
    D x y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  rw [mem_X_smul_iff] at hx ⊢
  rw [← LinearMap.smul_apply, ← map_smul]
  exact h _ hx _ hy

/-- A bilinear map over `ℚ(q)` that sends `P₁ × P₂` into `L` sends `P₁ × q P₂` into `q L`. -/
theorem bilin_mem_X_smul_right (D : V₁ →ₗ[RatFunc ℚ] V₂ →ₗ[RatFunc ℚ] V₃)
    {P₁ : Submodule regularAtZero V₁} {P₂ : Submodule regularAtZero V₂}
    {L : Submodule regularAtZero V₃} (h : ∀ x ∈ P₁, ∀ y ∈ P₂, D x y ∈ L) {x : V₁}
    (hx : x ∈ P₁) {y : V₂} (hy : y ∈ (RatFunc.X : RatFunc ℚ) • P₂) :
    D x y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  rw [mem_X_smul_iff] at hy ⊢
  rw [← map_smul]
  exact h _ hx _ hy

/-- Congruences modulo `q` can be multiplied: if a bilinear map `D` sends `P₁ × P₂` into `L` and
`D a b` lies in `q L` for some `a ∈ P₁`, `b ∈ P₂`, then `D x y` lies in `q L` whenever
`x ≡ a` modulo `q P₁` and `y ≡ b` modulo `q P₂`. -/
theorem bilin_mem_X_smul_of_sub_mem (D : V₁ →ₗ[RatFunc ℚ] V₂ →ₗ[RatFunc ℚ] V₃)
    {P₁ : Submodule regularAtZero V₁} {P₂ : Submodule regularAtZero V₂}
    {L : Submodule regularAtZero V₃} (h : ∀ x ∈ P₁, ∀ y ∈ P₂, D x y ∈ L) {a x : V₁} {b y : V₂}
    (ha : a ∈ P₁) (hb : b ∈ P₂) (hab : D a b ∈ (RatFunc.X : RatFunc ℚ) • L)
    (hx : x - a ∈ (RatFunc.X : RatFunc ℚ) • P₁) (hy : y - b ∈ (RatFunc.X : RatFunc ℚ) • P₂) :
    D x y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have e : D x y = D a b + D a (y - b) + D (x - a) b + D (x - a) (y - b) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e]
  exact add_mem (add_mem (add_mem hab (bilin_mem_X_smul_right D h ha hy))
    (bilin_mem_X_smul_left D h hx hb)) (bilin_mem_X_smul_left D h hx (X_smul_le _ hy))

end Perturbation

section Tensor

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (RatFunc ℚ) M₁] [AddCommGroup M₂]
  [Module (RatFunc ℚ) M₂] {v : (RatFunc ℚ)ˣ}
  {E₁ F₁ T₁ : Module.End (RatFunc ℚ) M₁} {E₂ F₂ T₂ T₂' : Module.End (RatFunc ℚ) M₂}
  {L₁ : Submodule regularAtZero M₁} {L₂ : Submodule regularAtZero M₂}
  {L : Submodule regularAtZero (M₁ ⊗[RatFunc ℚ] M₂)}

/-- The lattice spanned by the vectors `F^(a) u ⊗ F^(b) w` is contained in every lattice that
contains the tensors `x ⊗ y` with `x ∈ L₁`, `y ∈ L₂`, when the strings of `u` and `w` lie in
`L₁` and `L₂`. -/
theorem tensorStringLattice_le (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L) {u : M₁} {w : M₂}
    (hu : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁) (hw : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) :
    tensorStringLattice v F₁ F₂ u w ≤ L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hL _ (hu p.1) _ (hw p.2)

/-- Multiplication by `q` is monotone on lattices. -/
theorem X_smul_mono {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    {P P' : Submodule regularAtZero V} (h : P ≤ P') :
    (RatFunc.X : RatFunc ℚ) • P ≤ (RatFunc.X : RatFunc ℚ) • P' := fun _ hz =>
  (mem_X_smul_iff _ _).mpr (h ((mem_X_smul_iff _ _).mp hz))

/-- **Stability of a tensor product of lattices under `f̃`.**  Let `v` lie in `q A₀` and let `L`
contain the tensors `x ⊗ y` with `x ∈ L₁`, `y ∈ L₂`.  Then `f̃ (x ⊗ y)` lies in `L` for `x`, `y`
in the string parts of `L₁`, `L₂`. -/
theorem lowerTilde_tmul_mem (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y)
    (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L) {x : M₁} {y : M₂}
    (hx : x ∈ stringPart v E₁ F₁ T₁ L₁) (hy : y ∈ stringPart v E₂ F₂ T₂ L₂) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
      (x ⊗ₜ[RatFunc ℚ] y) ∈ L := by
  refine bilin_mem_of_mem_span ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
    (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)))
    ?_ hx hy
  rintro _ ⟨u, m₁, a, hu, hu', huL, rfl⟩ _ ⟨w, m₂, b, hw, hw', hwL, rfl⟩
  have hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w :=
    ⟨hv, hv0, h₁, h₂, hl, hr, hu, hu', hw, hw'⟩
  exact tensorStringLattice_le hL huL hwL
    (hH.lowerTilde_mem (tmul_mem_tensorStringLattice v F₁ F₂ u w a b))

/-- **Stability of a tensor product of lattices under `ẽ`.**  Let `v` lie in `q A₀` and let `L`
contain the tensors `x ⊗ y` with `x ∈ L₁`, `y ∈ L₂`.  Then `ẽ (x ⊗ y)` lies in `L` for `x`, `y`
in the string parts of `L₁`, `L₂`. -/
theorem raiseTilde_tmul_mem (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y)
    (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L) {x : M₁} {y : M₂}
    (hx : x ∈ stringPart v E₁ F₁ T₁ L₁) (hy : y ∈ stringPart v E₂ F₂ T₂ L₂) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
      (x ⊗ₜ[RatFunc ℚ] y) ∈ L := by
  refine bilin_mem_of_mem_span ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
    (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)))
    ?_ hx hy
  rintro _ ⟨u, m₁, a, hu, hu', huL, rfl⟩ _ ⟨w, m₂, b, hw, hw', hwL, rfl⟩
  have hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w :=
    ⟨hv, hv0, h₁, h₂, hl, hr, hu, hu', hw, hw'⟩
  exact tensorStringLattice_le hL huL hwL
    (hH.raiseTilde_mem (tmul_mem_tensorStringLattice v F₁ F₂ u w a b))

/-- **The tensor product rule for `f̃` modulo `q`.**  Let `u`, `w` be killed by `E`, of weights
`m₁`, `m₂`, with their strings in the lattices `L₁`, `L₂`, and let `x ≡ F^(a) u`, `y ≡ F^(b) w`
modulo `q` times the string parts of `L₁`, `L₂`, with `a ≤ m₁`, `b ≤ m₂`.  Then, modulo `q L`,
`f̃ (x ⊗ y)` is `f̃ x ⊗ y` if `a + b < m₁` and `x ⊗ f̃ y` otherwise. -/
theorem lowerTilde_tmul_sub_mem (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
    (huL : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁)
    (hwL : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂)
    {x : M₁} {y : M₂}
    (hx : x - dividedPowerInt v F₁ a u ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₁ F₁ T₁ L₁)
    (hy : y - dividedPowerInt v F₂ b w ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₂ F₂ T₂ L₂) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (x ⊗ₜ[RatFunc ℚ] y) -
      (if a + b < m₁ then lowerTilde v E₁ F₁ T₁ x ⊗ₜ[RatFunc ℚ] y
      else x ⊗ₜ[RatFunc ℚ] lowerTilde v E₂ F₂ T₂ y) ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hrule := X_smul_mono (tensorStringLattice_le hL huL hwL) (hH.lowerTilde_tmul_sub_mem a b)
  have hA := dividedPowerInt_mem_stringPart hH.raise_left hH.weight_left huL a
  have hB := dividedPowerInt_mem_stringPart hH.raise_right hH.weight_right hwL b
  have hstab : ∀ p ∈ stringPart v E₁ F₁ T₁ L₁, ∀ r ∈ stringPart v E₂ F₂ T₂ L₂,
      lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (p ⊗ₜ[RatFunc ℚ] r) ∈ L := fun p hp r hr =>
    lowerTilde_tmul_mem hH.mem hH.evalZero_eq hH.left hH.right hH.inv_left hH.inv_right hL hp hr
  split_ifs with hab
  · rw [if_pos hab] at hrule
    refine bilin_mem_X_smul_of_sub_mem
      ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
          (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)) -
        (TensorProduct.mk (RatFunc ℚ) M₁ M₂) ∘ₗ lowerTilde v E₁ F₁ T₁)
      (fun p hp r hr => ?_) hA hB ?_ hx hy
    · exact sub_mem (hstab p hp r hr)
        (hL _ (stringPart_le (lowerTilde_mem_stringPart hH.left hp)) _ (stringPart_le hr))
    · change lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
        lowerTilde v E₁ F₁ T₁ (dividedPowerInt v F₁ a u) ⊗ₜ[RatFunc ℚ]
          dividedPowerInt v F₂ b w ∈ _
      rw [lowerTilde_dividedPower hH.left ha hH.raise_left hH.weight_left]
      exact_mod_cast hrule
  · rw [if_neg hab] at hrule
    refine bilin_mem_X_smul_of_sub_mem
      ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
          (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)) -
        (TensorProduct.mk (RatFunc ℚ) M₁ M₂).compl₂ (lowerTilde v E₂ F₂ T₂))
      (fun p hp r hr => ?_) hA hB ?_ hx hy
    · exact sub_mem (hstab p hp r hr)
        (hL _ (stringPart_le hp) _ (stringPart_le (lowerTilde_mem_stringPart hH.right hr)))
    · change lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
        dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ]
          lowerTilde v E₂ F₂ T₂ (dividedPowerInt v F₂ b w) ∈ _
      rw [lowerTilde_dividedPower hH.right hb hH.raise_right hH.weight_right]
      exact_mod_cast hrule

/-- **The tensor product rule for `ẽ` modulo `q`.**  Let `u`, `w` be killed by `E`, of weights
`m₁`, `m₂`, with their strings in the lattices `L₁`, `L₂`, and let `x ≡ F^(a) u`, `y ≡ F^(b) w`
modulo `q` times the string parts of `L₁`, `L₂`, with `a ≤ m₁`, `b ≤ m₂`.  Then, modulo `q L`,
`ẽ (x ⊗ y)` is `ẽ x ⊗ y` if `a + b ≤ m₁` and `x ⊗ ẽ y` otherwise. -/
theorem raiseTilde_tmul_sub_mem (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
    (huL : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁)
    (hwL : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂)
    {x : M₁} {y : M₂}
    (hx : x - dividedPowerInt v F₁ a u ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₁ F₁ T₁ L₁)
    (hy : y - dividedPowerInt v F₂ b w ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₂ F₂ T₂ L₂) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (x ⊗ₜ[RatFunc ℚ] y) -
      (if a + b ≤ m₁ then raiseTilde v E₁ F₁ T₁ x ⊗ₜ[RatFunc ℚ] y
      else x ⊗ₜ[RatFunc ℚ] raiseTilde v E₂ F₂ T₂ y) ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hrule := X_smul_mono (tensorStringLattice_le hL huL hwL)
    (hH.raiseTilde_tmul_sub_mem ha hb)
  have hA := dividedPowerInt_mem_stringPart hH.raise_left hH.weight_left huL a
  have hB := dividedPowerInt_mem_stringPart hH.raise_right hH.weight_right hwL b
  have hstab : ∀ p ∈ stringPart v E₁ F₁ T₁ L₁, ∀ r ∈ stringPart v E₂ F₂ T₂ L₂,
      raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (p ⊗ₜ[RatFunc ℚ] r) ∈ L := fun p hp r hr =>
    raiseTilde_tmul_mem hH.mem hH.evalZero_eq hH.left hH.right hH.inv_left hH.inv_right hL hp hr
  split_ifs with hab
  · rw [if_pos hab] at hrule
    refine bilin_mem_X_smul_of_sub_mem
      ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
          (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)) -
        (TensorProduct.mk (RatFunc ℚ) M₁ M₂) ∘ₗ raiseTilde v E₁ F₁ T₁)
      (fun p hp r hr => ?_) hA hB ?_ hx hy
    · exact sub_mem (hstab p hp r hr)
        (hL _ (stringPart_le (raiseTilde_mem_stringPart hH.left hp)) _ (stringPart_le hr))
    · change raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
        raiseTilde v E₁ F₁ T₁ (dividedPowerInt v F₁ a u) ⊗ₜ[RatFunc ℚ]
          dividedPowerInt v F₂ b w ∈ _
      rw [raiseTilde_dividedPower hH.left ha hH.raise_left hH.weight_left, ← sub_eq_add_neg]
      exact hrule
  · rw [if_neg hab] at hrule
    refine bilin_mem_X_smul_of_sub_mem
      ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
          (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)) -
        (TensorProduct.mk (RatFunc ℚ) M₁ M₂).compl₂ (raiseTilde v E₂ F₂ T₂))
      (fun p hp r hr => ?_) hA hB ?_ hx hy
    · exact sub_mem (hstab p hp r hr)
        (hL _ (stringPart_le hp) _ (stringPart_le (raiseTilde_mem_stringPart hH.right hr)))
    · change raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w) -
        dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ]
          raiseTilde v E₂ F₂ T₂ (dividedPowerInt v F₂ b w) ∈ _
      rw [raiseTilde_dividedPower hH.right hb hH.raise_right hH.weight_right, ← sub_eq_add_neg]
      exact hrule

/-- In the setting of the tensor product rule, `f̃ ẽ` fixes modulo `q` the vectors
`F^(a) u ⊗ F^(b) w`, `a ≤ m₁`, `b ≤ m₂`, that `ẽ` does not kill modulo `q`: those with `a ≥ 1` or
`b > m₁`. -/
theorem IsHeadPair.lowerTilde_raiseTilde_tmul_sub_mem {m₁ m₂ : ℕ} {u : M₁} {w : M₂}
    (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w) {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂)
    (hab : 1 ≤ a ∨ m₁ < b) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w)) -
      dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w ∈
      (RatFunc.X : RatFunc ℚ) • tensorStringLattice v F₁ F₂ u w := by
  have h1 := map_mem_X_smul
    (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂))
    (fun x hx => hH.lowerTilde_mem hx) (hH.raiseTilde_tmul_sub_mem ha hb)
  rw [map_sub] at h1
  by_cases hle : a + b ≤ m₁
  · obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [if_pos hle, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring] at h1
    have h2 := hH.lowerTilde_tmul_sub_mem j b
    rw [if_pos (by omega)] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3
  · obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [if_neg hle, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring] at h1
    have h2 := hH.lowerTilde_tmul_sub_mem a j
    rw [if_neg (by omega)] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- **Stability of a tensor product of lattices under `f̃ ẽ`.**  Let `v` lie in `q A₀` and let `L`
contain the tensors `x ⊗ y` with `x ∈ L₁`, `y ∈ L₂`.  Then `f̃ (ẽ (x ⊗ y))` lies in `L` for `x`,
`y` in the string parts of `L₁`, `L₂`. -/
theorem lowerTilde_raiseTilde_tmul_mem (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (h₁ : IsSl2 v E₁ F₁ T₁) (h₂ : IsSl2 v E₂ F₂ T₂)
    (hl : ∀ y, T₂' (T₂ y) = y) (hr : ∀ y, T₂ (T₂' y) = y)
    (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L) {x : M₁} {y : M₂}
    (hx : x ∈ stringPart v E₁ F₁ T₁ L₁) (hy : y ∈ stringPart v E₂ F₂ T₂ L₂) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
      (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (x ⊗ₜ[RatFunc ℚ] y)) ∈ L := by
  refine bilin_mem_of_mem_span ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
    (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) ∘ₗ
      raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)))
    ?_ hx hy
  rintro _ ⟨u, m₁, a, hu, hu', huL, rfl⟩ _ ⟨w, m₂, b, hw, hw', hwL, rfl⟩
  have hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w :=
    ⟨hv, hv0, h₁, h₂, hl, hr, hu, hu', hw, hw'⟩
  exact tensorStringLattice_le hL huL hwL
    (hH.lowerTilde_mem (hH.raiseTilde_mem (tmul_mem_tensorStringLattice v F₁ F₂ u w a b)))

/-- **`f̃ ẽ` modulo `q` on a tensor product.**  Let `u`, `w` be killed by `E`, of weights `m₁`,
`m₂`, with their strings in the lattices `L₁`, `L₂`, and let `x ≡ F^(a) u`, `y ≡ F^(b) w` modulo
`q` times the string parts of `L₁`, `L₂`, with `a ≤ m₁`, `b ≤ m₂`.  If `a ≥ 1` or `b > m₁`, then
`f̃ (ẽ (x ⊗ y)) ≡ x ⊗ y` modulo `q L`. -/
theorem lowerTilde_raiseTilde_tmul_sub_mem (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
    (huL : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁)
    (hwL : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂)
    (hab : 1 ≤ a ∨ m₁ < b) {x : M₁} {y : M₂}
    (hx : x - dividedPowerInt v F₁ a u ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₁ F₁ T₁ L₁)
    (hy : y - dividedPowerInt v F₂ b w ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₂ F₂ T₂ L₂) :
    lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (x ⊗ₜ[RatFunc ℚ] y)) - x ⊗ₜ[RatFunc ℚ] y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hA := dividedPowerInt_mem_stringPart hH.raise_left hH.weight_left huL a
  have hB := dividedPowerInt_mem_stringPart hH.raise_right hH.weight_right hwL b
  refine bilin_mem_X_smul_of_sub_mem
    ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compr₂
        (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂) ∘ₗ
          raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)) -
      TensorProduct.mk (RatFunc ℚ) M₁ M₂)
    (fun p hp r hr => ?_) hA hB ?_ hx hy
  · exact sub_mem (lowerTilde_raiseTilde_tmul_mem hH.mem hH.evalZero_eq hH.left hH.right
      hH.inv_left hH.inv_right hL hp hr) (hL _ (stringPart_le hp) _ (stringPart_le hr))
  · exact X_smul_mono (tensorStringLattice_le hL huL hwL)
      (hH.lowerTilde_raiseTilde_tmul_sub_mem ha hb hab)

/-- **Vectors killed by `ẽ` modulo `q` in a tensor product.**  Let `u`, `w` be killed by `E`, of
weights `m₁`, `m₂`, with their strings in the lattices `L₁`, `L₂`, and let `x ≡ u`,
`y ≡ F^(b) w` modulo `q` times the string parts of `L₁`, `L₂`, with `b ≤ m₁` and `b ≤ m₂`.  Then
`ẽ (x ⊗ y)` lies in `q L`. -/
theorem raiseTilde_tmul_mem_X_smul (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
    (huL : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁)
    (hwL : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) {b : ℕ} (hb₁ : b ≤ m₁) (hb : b ≤ m₂)
    {x : M₁} {y : M₂}
    (hx : x - dividedPowerInt v F₁ ((0 : ℕ) : ℤ) u ∈
      (RatFunc.X : RatFunc ℚ) • stringPart v E₁ F₁ T₁ L₁)
    (hy : y - dividedPowerInt v F₂ b w ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₂ F₂ T₂ L₂) :
    raiseTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
      (x ⊗ₜ[RatFunc ℚ] y) ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hrule := raiseTilde_tmul_sub_mem hL hH huL hwL (Nat.zero_le m₁) hb hx hy
  rw [if_pos (by omega)] at hrule
  have hB := dividedPowerInt_mem_stringPart hH.raise_right hH.weight_right hwL b
  have hy' : y ∈ stringPart v E₂ F₂ T₂ L₂ := by
    have := add_mem (X_smul_le _ hy) hB
    rwa [sub_add_cancel] at this
  have hx' : raiseTilde v E₁ F₁ T₁ x ∈ (RatFunc.X : RatFunc ℚ) • L₁ := by
    have h1 := map_mem_X_smul (raiseTilde v E₁ F₁ T₁)
      (fun p hp => stringPart_le (raiseTilde_mem_stringPart hH.left hp)) hx
    rwa [map_sub, raiseTilde_dividedPower hH.left (Nat.zero_le m₁) hH.raise_left hH.weight_left,
      dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply, sub_zero] at h1
  have h2 : raiseTilde v E₁ F₁ T₁ x ⊗ₜ[RatFunc ℚ] y ∈ (RatFunc.X : RatFunc ℚ) • L := by
    rw [mem_X_smul_iff] at hx' ⊢
    rw [TensorProduct.smul_tmul']
    exact hL _ hx' _ (stringPart_le hy')
  have h3 := add_mem hrule h2
  rwa [sub_add_cancel] at h3

/-- **A preimage under `f̃` modulo `q` in a tensor product.**  Let `u`, `w` be killed by `E`, of
weights `m₁`, `m₂`, with their strings in the lattices `L₁`, `L₂`, and let `x ≡ F^(a) u`,
`y ≡ F^(b) w` modulo `q` times the string parts of `L₁`, `L₂`, with `a ≤ m₁`, `b ≤ m₂` and
`a + b > m₁`.  Then `x ⊗ y ≡ f̃ (x ⊗ ẽ y)` modulo `q L`. -/
theorem tmul_sub_lowerTilde_tmul_raiseTilde_mem (hL : ∀ x ∈ L₁, ∀ y ∈ L₂, x ⊗ₜ[RatFunc ℚ] y ∈ L)
    {m₁ m₂ : ℕ} {u : M₁} {w : M₂} (hH : IsHeadPair v E₁ F₁ T₁ E₂ F₂ T₂ T₂' m₁ m₂ u w)
    (huL : ∀ a : ℕ, dividedPowerInt v F₁ a u ∈ L₁)
    (hwL : ∀ b : ℕ, dividedPowerInt v F₂ b w ∈ L₂) {a b : ℕ} (ha : a ≤ m₁) (hb : b ≤ m₂)
    (hab : m₁ < a + b) {x : M₁} {y : M₂}
    (hx : x - dividedPowerInt v F₁ a u ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₁ F₁ T₁ L₁)
    (hy : y - dividedPowerInt v F₂ b w ∈ (RatFunc.X : RatFunc ℚ) • stringPart v E₂ F₂ T₂ L₂) :
    x ⊗ₜ[RatFunc ℚ] y -
      lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
        (x ⊗ₜ[RatFunc ℚ] raiseTilde v E₂ F₂ T₂ y) ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hA := dividedPowerInt_mem_stringPart hH.raise_left hH.weight_left huL a
  have hB := dividedPowerInt_mem_stringPart hH.raise_right hH.weight_right hwL b
  refine bilin_mem_X_smul_of_sub_mem
    (TensorProduct.mk (RatFunc ℚ) M₁ M₂ -
      ((TensorProduct.mk (RatFunc ℚ) M₁ M₂).compl₂ (raiseTilde v E₂ F₂ T₂)).compr₂
        (lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)))
    (fun p hp r hr => ?_) hA hB ?_ hx hy
  · exact sub_mem (hL _ (stringPart_le hp) _ (stringPart_le hr))
      (lowerTilde_tmul_mem hH.mem hH.evalZero_eq hH.left hH.right hH.inv_left hH.inv_right hL hp
        (raiseTilde_mem_stringPart hH.right hr))
  · change dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ] dividedPowerInt v F₂ b w -
        lowerTilde v (tensorRaise E₁ T₂' E₂) (tensorLower F₁ T₁ F₂) (tensorTorus T₁ T₂)
          (dividedPowerInt v F₁ a u ⊗ₜ[RatFunc ℚ]
            raiseTilde v E₂ F₂ T₂ (dividedPowerInt v F₂ b w)) ∈ _
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [raiseTilde_dividedPower hH.right hb hH.raise_right hH.weight_right,
      show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring]
    have h2 := X_smul_mono (tensorStringLattice_le hL huL hwL) (hH.lowerTilde_tmul_sub_mem a j)
    rw [if_neg (by omega)] at h2
    have h3 := neg_mem h2
    rwa [neg_sub] at h3

end Tensor

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open Crystal (regularAtZero evalZero)

open scoped TensorProduct Pointwise

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-! ### Strings in the crystal lattice -/

/-- **Strings of the lattice.**  Assume that `ẽ_i` maps the vectors of `L(λ)` of weight `λ - ξ`,
`|ξ| ≤ l`, into `L(λ)`.  Then every such vector lies in the part of `L(λ)` made of complete
`i`-strings: its string components `F_i^(k) u_k` have `F_i^(b) u_k ∈ L(λ)` for all `b`. -/
theorem mem_stringPart_crystalLattice (i : I) {l : ℕ}
    (hA : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n)
    (hxW : x ∈ weightSpace C n ξ) :
    x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  classical
  have h := isSl2 C n i
  obtain ⟨s, rfl⟩ := h.bijective.2 x
  have hdeg : ∀ j : ℕ, (ξ - Finsupp.single i j).degree ≤ l := fun j =>
    (Finsupp.degree_mono (tsub_le_self : ξ - Finsupp.single i j ≤ ξ)).trans hξ
  have hsingle : ∀ j : ℕ, j + 1 ≤ ξ i →
      ξ - Finsupp.single i j = ξ - Finsupp.single i (j + 1) + Finsupp.single i 1 := by
    intro j hj
    ext a
    by_cases ha : a = i
    · subst ha
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne ha]
  let Lj : ℕ → AddSubgroup (IntegrableModule.RootForm C n) := fun j =>
    if j ≤ ξ i then (crystalLattice C n ⊓
      (weightSpace C n (ξ - Finsupp.single i j)).restrictScalars regularAtZero).toAddSubgroup
    else ⊥
  have hLj : ∀ j, j ≤ ξ i → ∀ y, y ∈ Lj j ↔
      y ∈ crystalLattice C n ∧ y ∈ weightSpace C n (ξ - Finsupp.single i j) := by
    intro j hj y
    simp only [Lj, if_pos hj]
    rfl
  have hLj' : ∀ j, ¬ j ≤ ξ i → ∀ y, y ∈ Lj j → y = 0 := by
    intro j hj y hy
    simp only [Lj, if_neg hj] at hy
    exact (AddSubgroup.mem_bot).mp hy
  have he : ∀ j, 0 ≤ j → ∀ y ∈ Lj j,
      Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) y ∈ Lj (j + 1) := by
    intro j _ y hy
    rw [IntegrableModule.RootForm.raiseTilde_eq]
    by_cases hj : j ≤ ξ i
    · obtain ⟨hy1, hy2⟩ := (hLj j hj y).mp hy
      by_cases hj' : j + 1 ≤ ξ i
      · rw [hLj (j + 1) hj']
        refine ⟨hA _ (hdeg j) y hy1 hy2, ?_⟩
        rw [hsingle j hj'] at hy2
        exact kashiwaraE_mem_weightSpace C n i hy2
      · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hy2 (by
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega)]
        exact zero_mem _
    · rw [hLj' j hj y hy, map_zero]
      exact zero_mem _
  have hf : ∀ j, ∀ y ∈ Lj (j + 1),
      Crystal.lowerTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) y ∈ Lj j := by
    intro j y hy
    rw [IntegrableModule.RootForm.lowerTilde_eq]
    by_cases hj' : j + 1 ≤ ξ i
    · obtain ⟨hy1, hy2⟩ := (hLj (j + 1) hj' y).mp hy
      rw [hLj j (by omega)]
      refine ⟨kashiwaraF_mem_crystalLattice C n i hy1, ?_⟩
      rw [hsingle j hj']
      exact kashiwaraF_mem_weightSpace C n i hy2
    · rw [hLj' (j + 1) hj' y hy, map_zero]
      exact zero_mem _
  have hl : (Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) ^ 0) (Crystal.stringSum
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i)) (opF C n i) 0 s) ∈ Lj 0 := by
    rw [pow_zero, Module.End.one_apply, hLj 0 (Nat.zero_le _), Finsupp.single_zero, tsub_zero]
    exact ⟨hx, hxW⟩
  have hcomp := fun k => h.component_mem_of_stable Lj 0 he hf s hl (n := k) (j := k)
    (Nat.zero_le k) le_rfl
  have hT := h.torus_component s (opK_eq_val_zpow_of_mem_weightSpace C n i hxW)
  have hsum : Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i)) (opF C n i) 0 s =
      ∑ k ∈ DFinsupp.support s, Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) k
        ((s k : Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i) k) : IntegrableModule.RootForm C n) := by
    conv_lhs => rw [← DirectSum.sum_support_of s]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Crystal.stringSum_of, add_zero]
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases h0 : ((s k : Crystal.stringHead
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) (opK C n i) k) :
      IntegrableModule.RootForm C n) = 0
  · rw [h0, map_zero]
    exact zero_mem _
  have hk : k ≤ ξ i := by
    by_contra hk
    have := hLj' k hk _ (hcomp k)
    rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at this
    exact h0 this
  have huL := ((hLj k hk _).mp (hcomp k)).1
  rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at huL
  have hE := Crystal.raise_eq_zero_of_mem_stringHead (s k).2
  have hw : (k : ℤ) ≤ (n i : ℤ) - (ξ.sum fun j r => (r : ℤ) * C.cartan i j) + 2 * k := by
    by_contra hlt
    exact h0 (Crystal.eq_zero_of_mem_stringHead_of_weight_lt h.not_root (s k).2 (hT k)
      (not_le.mp hlt))
  obtain ⟨mk, hmk⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg k) hw)
  have hT' := hT k
  rw [hmk] at hT'
  exact Crystal.dividedPowerInt_mem_stringPart hE hT'
    (dividedPowerInt_mem_crystalLattice C n i huL hE hT') k

/-- A vector of `q L(λ)` of weight `λ - ξ`, `|ξ| ≤ l`, lies in `q` times the part of `L(λ)` made
of complete `i`-strings, when `ẽ_i` maps the vectors of `L(λ)` of height at most `l` into
`L(λ)`. -/
theorem mem_X_smul_stringPart_crystalLattice (i : I) {l : ℕ}
    (hA : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    x ∈ (RatFunc.X : RatFunc ℚ) •
      Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  exact mem_stringPart_crystalLattice C n i hA hξ hx (Submodule.smul_mem _ _ hxW)

/-! ### Tensor products of strings -/

/-- **TS, stability under `f̃_i`.**  `f̃_i (x ⊗ y)` lies in `L(λ) ⊗ L(μ)` for `x`, `y` in the
parts of `L(λ)`, `L(μ)` made of complete `i`-strings. -/
theorem tensorKashiwaraF_tmul_mem_of_mem_stringPart (i : I) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m}
    (hx : x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraF C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈ tensorLattice C n m :=
  Crystal.lowerTilde_tmul_mem (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').1
    (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').2 (isSl2 C n i) (isSl2 C m i)
    (opKInv_opK C m i) (opK_opKInv C m i) (fun _ hp _ hr => tmul_mem_tensorLattice hp hr) hx hy

/-- **TS, stability under `ẽ_i`.**  `ẽ_i (x ⊗ y)` lies in `L(λ) ⊗ L(μ)` for `x`, `y` in the
parts of `L(λ)`, `L(μ)` made of complete `i`-strings. -/
theorem tensorKashiwaraE_tmul_mem_of_mem_stringPart (i : I) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m}
    (hx : x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈ tensorLattice C n m :=
  Crystal.raiseTilde_tmul_mem (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').1
    (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').2 (isSl2 C n i) (isSl2 C m i)
    (opKInv_opK C m i) (opK_opKInv C m i) (fun _ hp _ hr => tmul_mem_tensorLattice hp hr) hx hy

/-- **TS, the rule for `f̃_i`.**  Let `u ∈ L(λ)`, `w ∈ L(μ)` be killed by `E_i`, with `K_i`
acting as `q_i ^ k₁`, `q_i ^ k₂`, and let `x ≡ F_i^(a) u`, `y ≡ F_i^(b) w` modulo `q` times the
parts of `L(λ)`, `L(μ)` made of complete `i`-strings, with `a ≤ k₁`, `b ≤ k₂`.  Then, modulo
`q (L(λ) ⊗ L(μ))`, `f̃_i (x ⊗ y)` is `f̃_i x ⊗ y` if `a + b < k₁` and `x ⊗ f̃_i y` otherwise. -/
theorem tensorKashiwaraF_tmul_sub_mem_of_sub_mem (i : I) {k₁ k₂ : ℕ} {u : IntegrableModule.RootForm C n}
    {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n) (huE : opE C n i u = 0)
    (huK : opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hwE : opE C m i w = 0)
    (hwK : opK C m i w = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w)
    {a b : ℕ} (ha : a ≤ k₁) (hb : b ≤ k₂) {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) a u ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C m i) b w ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraF C n m i (x ⊗ₜ[RatFunc ℚ] y) -
      (if a + b < k₁ then kashiwaraF C n i x ⊗ₜ[RatFunc ℚ] y
      else x ⊗ₜ[RatFunc ℚ] kashiwaraF C m i y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  rw [← IntegrableModule.RootForm.lowerTilde_eq C n i, ← IntegrableModule.RootForm.lowerTilde_eq C m i]
  exact Crystal.lowerTilde_tmul_sub_mem (fun _ hp _ hr => tmul_mem_tensorLattice hp hr)
    ⟨(Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').1,
      (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').2, isSl2 C n i, isSl2 C m i,
      opKInv_opK C m i, opK_opKInv C m i, huE, huK, hwE, hwK⟩
    (dividedPowerInt_mem_crystalLattice C n i hu huE huK)
    (dividedPowerInt_mem_crystalLattice C m i hw hwE hwK) ha hb hx hy

/-- **TS, the rule for `ẽ_i`.**  Let `u ∈ L(λ)`, `w ∈ L(μ)` be killed by `E_i`, with `K_i`
acting as `q_i ^ k₁`, `q_i ^ k₂`, and let `x ≡ F_i^(a) u`, `y ≡ F_i^(b) w` modulo `q` times the
parts of `L(λ)`, `L(μ)` made of complete `i`-strings, with `a ≤ k₁`, `b ≤ k₂`.  Then, modulo
`q (L(λ) ⊗ L(μ))`, `ẽ_i (x ⊗ y)` is `ẽ_i x ⊗ y` if `a + b ≤ k₁` and `x ⊗ ẽ_i y` otherwise. -/
theorem tensorKashiwaraE_tmul_sub_mem_of_sub_mem (i : I) {k₁ k₂ : ℕ} {u : IntegrableModule.RootForm C n}
    {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n) (huE : opE C n i u = 0)
    (huK : opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hwE : opE C m i w = 0)
    (hwK : opK C m i w = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w)
    {a b : ℕ} (ha : a ≤ k₁) (hb : b ≤ k₂) {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) a u ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C m i) b w ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) -
      (if a + b ≤ k₁ then kashiwaraE C n i x ⊗ₜ[RatFunc ℚ] y
      else x ⊗ₜ[RatFunc ℚ] kashiwaraE C m i y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  rw [← IntegrableModule.RootForm.raiseTilde_eq C n i, ← IntegrableModule.RootForm.raiseTilde_eq C m i]
  exact Crystal.raiseTilde_tmul_sub_mem (fun _ hp _ hr => tmul_mem_tensorLattice hp hr)
    ⟨(Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').1,
      (Crystal.evalZero_mk0_X_pow (C.d_pos i).ne').2, isSl2 C n i, isSl2 C m i,
      opKInv_opK C m i, opK_opKInv C m i, huE, huK, hwE, hwK⟩
    (dividedPowerInt_mem_crystalLattice C n i hu huE huK)
    (dividedPowerInt_mem_crystalLattice C m i hw hwE hwK) ha hb hx hy

/-! ### The weight components of the tensor product -/

/-- The projection of `V(λ)` onto its weight space of weight `λ - ξ`, along the other weight
spaces. -/
noncomputable def weightComponent (ξ : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) := by
  classical exact diag C n (Pi.single ξ 1)

/-- The projection onto the weight space of weight `λ - ξ` fixes the vectors of that weight. -/
theorem weightComponent_of_mem {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) : weightComponent C n ξ x = x := by
  classical
  rw [weightComponent, diag_of_mem C n _ hx, Pi.single_eq_same, one_smul]

/-- The projection onto the weight space of weight `λ - ξ` kills the vectors of the other
weights. -/
theorem weightComponent_of_mem_of_ne {ξ ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (h : ν ≠ ξ) : weightComponent C n ξ x = 0 := by
  classical
  rw [weightComponent, diag_of_mem C n _ hx, Pi.single_eq_of_ne h, zero_smul]

/-- The projection of `V(λ) ⊗ V(μ)` onto its part of weight `λ + μ - η`: the sum of the
projections onto the parts of weight `(λ - ξ', μ - ξ'')` with `ξ' + ξ'' = η`. -/
noncomputable def tensorComponent (η : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) := by
  classical exact ∑ p ∈ Finset.HasAntidiagonal.antidiagonal η,
    TensorProduct.map (weightComponent C n p.1) (weightComponent C m p.2)

/-- On a tensor `x ⊗ y` of weight vectors of weights `λ - ξ'`, `μ - ξ''`, the projection onto the
part of weight `λ + μ - η` is the identity if `ξ' + ξ'' = η`. -/
theorem tensorComponent_tmul_of_add_eq {ξ' ξ'' η : I →₀ ℕ} (h : ξ' + ξ'' = η)
    {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m} (hx : x ∈ weightSpace C n ξ')
    (hy : y ∈ weightSpace C m ξ'') :
    tensorComponent C n m η (x ⊗ₜ[RatFunc ℚ] y) = x ⊗ₜ[RatFunc ℚ] y := by
  classical
  rw [tensorComponent, LinearMap.sum_apply, Finset.sum_eq_single (ξ', ξ'')]
  · rw [TensorProduct.map_tmul, weightComponent_of_mem C n hx, weightComponent_of_mem C m hy]
  · intro p _ hp
    rw [TensorProduct.map_tmul]
    by_cases h1 : ξ' = p.1
    · have h2 : ξ'' ≠ p.2 := fun h2 => hp (Prod.ext h1.symm h2.symm)
      rw [weightComponent_of_mem_of_ne C m hy h2, TensorProduct.tmul_zero]
    · rw [weightComponent_of_mem_of_ne C n hx h1, TensorProduct.zero_tmul]
  · intro hmem
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hmem

/-- On a tensor `x ⊗ y` of weight vectors of weights `λ - ξ'`, `μ - ξ''`, the projection onto the
part of weight `λ + μ - η` vanishes if `ξ' + ξ'' ≠ η`. -/
theorem tensorComponent_tmul_of_add_ne {ξ' ξ'' η : I →₀ ℕ} (h : ξ' + ξ'' ≠ η)
    {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m} (hx : x ∈ weightSpace C n ξ')
    (hy : y ∈ weightSpace C m ξ'') :
    tensorComponent C n m η (x ⊗ₜ[RatFunc ℚ] y) = 0 := by
  classical
  rw [tensorComponent, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [TensorProduct.map_tmul]
  by_cases h1 : ξ' = p.1
  · have h2 : ξ'' ≠ p.2 := by
      intro h2
      apply h
      rw [h1, h2]
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [weightComponent_of_mem_of_ne C m hy h2, TensorProduct.tmul_zero]
  · rw [weightComponent_of_mem_of_ne C n hx h1, TensorProduct.zero_tmul]

/-- The projection onto the part of weight `λ + μ - η` fixes the vectors of that weight. -/
theorem tensorComponent_of_mem {η : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m η) : tensorComponent C n m η z = z := by
  have hle : tensorTotalWeightSpace C n m η ≤
      LinearMap.eqLocus (tensorComponent C n m η) LinearMap.id :=
    tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy =>
      tensorComponent_tmul_of_add_eq C n m hξ hx hy
  exact hle hz

/-- **The graded pieces of `L(λ) ⊗ L(μ)`.**  A vector of `L(λ) ⊗ L(μ)` of weight `λ + μ - η` is
a combination over `A₀` of the tensors `m_{w₁} ⊗ m_{w₂}` of two monomials with
`|w₁| + |w₂| = η`. -/
theorem mem_span_mono_tmul_mono {η : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) (hzW : z ∈ tensorTotalWeightSpace C n m η) :
    z ∈ Submodule.span regularAtZero
      {t | ∃ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = η ∧
        t = mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂} := by
  rw [← tensorComponent_of_mem C n m hzW]
  rw [tensorLattice_eq_span_monomial] at hz
  refine Crystal.map_mem_of_mem_span _ ?_ hz
  rintro _ ⟨p, rfl⟩
  change tensorComponent C n m η (mono C n p.1 ⊗ₜ[RatFunc ℚ] mono C m p.2) ∈ _
  by_cases h : LusztigFree.weight p.1 + LusztigFree.weight p.2 = η
  · rw [tensorComponent_tmul_of_add_eq C n m h (mono_mem_weightSpace C n p.1)
      (mono_mem_weightSpace C m p.2)]
    exact Submodule.subset_span ⟨p.1, p.2, h, rfl⟩
  · rw [tensorComponent_tmul_of_add_ne C n m h (mono_mem_weightSpace C n p.1)
      (mono_mem_weightSpace C m p.2)]
    exact zero_mem _

/-! ### Stability of `L(λ) ⊗ L(μ)` in low heights -/

/-- Under the hypothesis of **TS**, `f̃_i` maps the vectors of `L(λ) ⊗ L(μ)` of weight
`λ + μ - η`, `|η| ≤ l`, into `L(λ) ⊗ L(μ)`. -/
theorem tensorKashiwaraF_mem_tensorLattice (i : I) {l : ℕ}
    (hAn : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C m, x ∈ weightSpace C m ξ →
      kashiwaraE C m i x ∈ crystalLattice C m)
    {η : I →₀ ℕ} (hη : η.degree ≤ l)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) (hzW : z ∈ tensorTotalWeightSpace C n m η) :
    tensorKashiwaraF C n m i z ∈ tensorLattice C n m := by
  refine Crystal.map_mem_of_mem_span _ ?_ (mem_span_mono_tmul_mono C n m hz hzW)
  rintro _ ⟨w₁, w₂, hww, rfl⟩
  have hlen : w₁.length + w₂.length = η.degree := by
    rw [← hww, map_add, degree_weight, degree_weight]
  exact tensorKashiwaraF_tmul_mem_of_mem_stringPart C n m i
    (mem_stringPart_crystalLattice C n i hAn (by rw [degree_weight]; omega)
      (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁))
    (mem_stringPart_crystalLattice C m i hAm (by rw [degree_weight]; omega)
      (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂))

/-- Under the hypothesis of **TS**, `f̃_i` maps the vectors of `q (L(λ) ⊗ L(μ))` of weight
`λ + μ - η`, `|η| ≤ l`, into `q (L(λ) ⊗ L(μ))`. -/
theorem tensorKashiwaraF_mem_X_smul_tensorLattice (i : I) {l : ℕ}
    (hAn : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C m, x ∈ weightSpace C m ξ →
      kashiwaraE C m i x ∈ crystalLattice C m)
    {η : I →₀ ℕ} (hη : η.degree ≤ l)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m)
    (hzW : z ∈ tensorTotalWeightSpace C n m η) :
    tensorKashiwaraF C n m i z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  rw [Crystal.mem_X_smul_iff] at hz ⊢
  rw [← map_smul]
  exact tensorKashiwaraF_mem_tensorLattice C n m i hAn hAm hη hz (Submodule.smul_mem _ _ hzW)

/-! ### The image of `L(λ + μ)` in `L(λ) ⊗ L(μ)` -/

/-- **C, on monomials.**  Assume that the operators `ẽ_i` map the vectors of height at most `l`
of `L(λ)` and of `L(μ)` into these lattices.  Then `Φ` maps the monomials `m_w` of `V(λ + μ)`
with `|w| ≤ l + 1` into `L(λ) ⊗ L(μ)`. -/
theorem tensorMap_mono_mem_tensorLattice {l : ℕ}
    (hAn : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C n,
      x ∈ weightSpace C n ξ → kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C m,
      x ∈ weightSpace C m ξ → kashiwaraE C m i x ∈ crystalLattice C m)
    (w : List I) (hw : w.length ≤ l + 1) :
    tensorMap C n m (mono C (n + m) w) ∈ tensorLattice C n m := by
  induction w with
  | nil =>
    rw [mono_nil, tensorMap_vector]
    exact tmul_mem_tensorLattice (vector_mem_crystalLattice C n) (vector_mem_crystalLattice C m)
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [mono_cons, tensorMap_kashiwaraF]
    exact tensorKashiwaraF_mem_tensorLattice C n m i (hAn i) (hAm i)
      (η := LusztigFree.weight w) (by rw [degree_weight]; omega) (ih (by omega))
      (tensorMap_mem_tensorTotalWeightSpace C n m (mono_mem_weightSpace C (n + m) w))

/-- **C.**  Assume that the operators `ẽ_i` map the vectors of height at most `l` of `L(λ)` and
of `L(μ)` into these lattices.  Then `Φ` maps the vectors of `L(λ + μ)` of weight `λ + μ - ξ`,
`|ξ| ≤ l + 1`, into `L(λ) ⊗ L(μ)`. -/
theorem tensorMap_mem_tensorLattice {l : ℕ}
    (hAn : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C n,
      x ∈ weightSpace C n ξ → kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C m,
      x ∈ weightSpace C m ξ → kashiwaraE C m i x ∈ crystalLattice C m)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1) {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ crystalLattice C (n + m)) (hxW : x ∈ weightSpace C (n + m) ξ) :
    tensorMap C n m x ∈ tensorLattice C n m := by
  rw [← weightComponent_of_mem C (n + m) hxW, ← LinearMap.comp_apply]
  refine Crystal.map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨w, rfl⟩
  change tensorMap C n m (weightComponent C (n + m) ξ (mono C (n + m) w)) ∈ _
  by_cases h : LusztigFree.weight w = ξ
  · rw [weightComponent_of_mem C (n + m) (h ▸ mono_mem_weightSpace C (n + m) w)]
    exact tensorMap_mono_mem_tensorLattice C n m hAn hAm w (by rw [← degree_weight, h]; exact hξ)
  · rw [weightComponent_of_mem_of_ne C (n + m) (mono_mem_weightSpace C (n + m) w) h, map_zero]
    exact zero_mem _

/-! ### Monomial tensors -/

/-- A monomial `m_w ∉ q L(λ)` with `|w| ≤ l` that is congruent modulo `q L(λ)` to a vector
`F_i^(a) u`, with `u ∈ L(λ)` a weight vector killed by `E_i`: the operator `K_i` acts on `u` as
`q_i ^ k` with `k ≥ a`, and the congruence holds modulo `q` times the part of `L(λ)` made of
complete `i`-strings. -/
theorem exists_opK_eq_of_mono_sub_mem (i : I) {l : ℕ}
    (hA : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    {w : List I} (hw : w.length ≤ l)
    (hw0 : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    {a : ℕ} {η : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hη : η + Finsupp.single i a = LusztigFree.weight w)
    (huW : u ∈ weightSpace C n η) (huE : opE C n i u = 0)
    (hsub : mono C n w - Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ k : ℕ, a ≤ k ∧
      opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∧
      mono C n w - Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
        (RatFunc.X : RatFunc ℚ) •
          Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  have hne : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) a • u ≠ 0 := by
    intro h0
    apply hw0
    rw [dividedPowerInt_opF_apply, h0, sub_zero] at hsub
    exact hsub
  obtain ⟨k, hak, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i huW huE hne
  rw [X_pow_mul_eq_val_zpow] at hK
  refine ⟨k, hak, hK, ?_⟩
  refine mem_X_smul_stringPart_crystalLattice C n i hA (ξ := LusztigFree.weight w)
    (by rw [degree_weight]; exact hw) hsub (sub_mem (mono_mem_weightSpace C n w) ?_)
  rw [dividedPowerInt_opF_apply, ← hη]
  exact dividedPower_theta_smul_mem_weightSpace C n i a huW

/-- **TS, the rule for monomial tensors.**  Assume **A** (`ẽ_i` preserves the lattices) and
**Pure** (a monomial not in `q L` is congruent modulo `q L` to a vector `F_i^(a) u` with `u` a
weight vector of the lattice killed by `E_i`) in height at most `l`, for `L(λ)` and `L(μ)`.
Then for two words of length at most `l`, modulo `q (L(λ) ⊗ L(μ))`, the vector
`f̃_i (m_{w₁} ⊗ m_{w₂})` is congruent to `m_{i w₁} ⊗ m_{w₂}` or to `m_{w₁} ⊗ m_{i w₂}`. -/
theorem tensorKashiwaraF_mono_tmul_mono (i : I) {l : ℕ}
    (hAn : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ →
      kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ crystalLattice C m, x ∈ weightSpace C m ξ →
      kashiwaraE C m i x ∈ crystalLattice C m)
    (hPn : ∀ w : List I, w.length ≤ l →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C n),
        η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C n ∧
        u ∈ weightSpace C n η ∧ opE C n i u = 0 ∧
        mono C n w - Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hPm : ∀ w : List I, w.length ≤ l →
      mono C m w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m →
      ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C m),
        η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C m ∧
        u ∈ weightSpace C m η ∧ opE C m i u = 0 ∧
        mono C m w - Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C m i) a u ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C m)
    {w₁ w₂ : List I} (hw₁ : w₁.length ≤ l) (hw₂ : w₂.length ≤ l) :
    tensorKashiwaraF C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) -
        mono C n (i :: w₁) ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∨
      tensorKashiwaraF C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) -
        mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m (i :: w₂) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  have hS₁ : ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n (LusztigFree.weight w₁) →
      x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := fun x hx hxW =>
    mem_stringPart_crystalLattice C n i hAn (by rw [degree_weight]; exact hw₁) hx hxW
  have hS₂ : ∀ y ∈ crystalLattice C m, y ∈ weightSpace C m (LusztigFree.weight w₂) →
      y ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m) := fun y hy hyW =>
    mem_stringPart_crystalLattice C m i hAm (by rw [degree_weight]; exact hw₂) hy hyW
  by_cases h1 : mono C n w₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · left
    have h1' := (Crystal.mem_X_smul_iff _ _).mp h1
    refine sub_mem ?_ ?_
    · rw [Crystal.mem_X_smul_iff, ← map_smul, TensorProduct.smul_tmul']
      exact tensorKashiwaraF_tmul_mem_of_mem_stringPart C n m i
        (hS₁ _ h1' (Submodule.smul_mem _ _ (mono_mem_weightSpace C n w₁)))
        (hS₂ _ (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂))
    · refine tmul_mem_smul_tensorLattice_left ?_ (mono_mem_crystalLattice C m w₂)
      rw [mono_cons, Crystal.mem_X_smul_iff, ← map_smul]
      exact kashiwaraF_mem_crystalLattice C n i h1'
  by_cases h2 : mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m
  · left
    have h2' := (Crystal.mem_X_smul_iff _ _).mp h2
    refine sub_mem ?_ ?_
    · rw [Crystal.mem_X_smul_iff, ← map_smul, ← TensorProduct.tmul_smul]
      exact tensorKashiwaraF_tmul_mem_of_mem_stringPart C n m i
        (hS₁ _ (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁))
        (hS₂ _ h2' (Submodule.smul_mem _ _ (mono_mem_weightSpace C m w₂)))
    · exact tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n (i :: w₁)) h2
  obtain ⟨a, η₁, u, hη₁, hu, huW, huE, hsub₁⟩ := hPn w₁ hw₁ h1
  obtain ⟨b, η₂, w, hη₂, hw, hwW, hwE, hsub₂⟩ := hPm w₂ hw₂ h2
  obtain ⟨k₁, ha, huK, hx⟩ := exists_opK_eq_of_mono_sub_mem C n i hAn hw₁ h1 hη₁ huW huE hsub₁
  obtain ⟨k₂, hb, hwK, hy⟩ := exists_opK_eq_of_mono_sub_mem C m i hAm hw₂ h2 hη₂ hwW hwE hsub₂
  have hrule := tensorKashiwaraF_tmul_sub_mem_of_sub_mem C n m i hu huE huK hw hwE hwK ha hb
    hx hy
  by_cases hab : a + b < k₁
  · left
    rw [if_pos hab] at hrule
    rw [mono_cons]
    exact hrule
  · right
    rw [if_neg hab] at hrule
    rw [mono_cons]
    exact hrule

/-- **C̄.**  Assume **A** and **Pure** in height at most `l` for `L(λ)` and `L(μ)`.  Then for a
word `w` with `|w| ≤ l + 1`, modulo `q (L(λ) ⊗ L(μ))`, the vector `Φ (m_w)` is congruent to zero
or to a tensor `m_{w₁} ⊗ m_{w₂}` of two monomials with `|w₁| + |w₂| = |w|`. -/
theorem tensorMap_mono_mem_or_sub_mem {l : ℕ}
    (hAn : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C n,
      x ∈ weightSpace C n ξ → kashiwaraE C n i x ∈ crystalLattice C n)
    (hAm : ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C m,
      x ∈ weightSpace C m ξ → kashiwaraE C m i x ∈ crystalLattice C m)
    (hPn : ∀ (i : I) (w : List I), w.length ≤ l →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C n),
        η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C n ∧
        u ∈ weightSpace C n η ∧ opE C n i u = 0 ∧
        mono C n w - Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hPm : ∀ (i : I) (w : List I), w.length ≤ l →
      mono C m w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m →
      ∃ (a : ℕ) (η : I →₀ ℕ) (u : IntegrableModule.RootForm C m),
        η + Finsupp.single i a = LusztigFree.weight w ∧ u ∈ crystalLattice C m ∧
        u ∈ weightSpace C m η ∧ opE C m i u = 0 ∧
        mono C m w - Crystal.dividedPowerInt
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C m i) a u ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C m)
    (w : List I) (hw : w.length ≤ l + 1) :
    tensorMap C n m (mono C (n + m) w) ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∨
      ∃ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = LusztigFree.weight w ∧
        tensorMap C n m (mono C (n + m) w) - mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
          (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  induction w with
  | nil =>
    right
    refine ⟨[], [], by rw [LusztigFree.weight_nil, add_zero], ?_⟩
    rw [mono_nil, mono_nil, mono_nil, tensorMap_vector, sub_self]
    exact zero_mem _
  | cons i w ih =>
    rw [List.length_cons] at hw
    have hwl : w.length ≤ l := by omega
    have hdeg : (LusztigFree.weight w).degree ≤ l := by rw [degree_weight]; exact hwl
    have hW := tensorMap_mem_tensorTotalWeightSpace C n m (mono_mem_weightSpace C (n + m) w)
    rw [mono_cons, tensorMap_kashiwaraF]
    rcases ih (by omega) with h0 | ⟨w₁, w₂, hww, hsub⟩
    · left
      exact tensorKashiwaraF_mem_X_smul_tensorLattice C n m i (hAn i) (hAm i) hdeg h0 hW
    · right
      have hlen : w₁.length + w₂.length = w.length := by
        have := congrArg Finsupp.degree hww
        rwa [map_add, degree_weight, degree_weight, degree_weight] at this
      have hW' : mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
          tensorTotalWeightSpace C n m (LusztigFree.weight w) :=
        tensorWeightSpace_le_tensorTotalWeightSpace hww
          (tmul_mem_tensorWeightSpace (mono_mem_weightSpace C n w₁)
            (mono_mem_weightSpace C m w₂))
      have h3 := tensorKashiwaraF_mem_X_smul_tensorLattice C n m i (hAn i) (hAm i) hdeg hsub
        (sub_mem hW hW')
      rw [map_sub] at h3
      rcases tensorKashiwaraF_mono_tmul_mono C n m i (hAn i) (hAm i) (hPn i) (hPm i)
        (w₁ := w₁) (w₂ := w₂) (by omega) (by omega) with h4 | h4
      · refine ⟨i :: w₁, w₂, ?_, ?_⟩
        · rw [LusztigFree.weight_cons, LusztigFree.weight_cons, add_assoc, hww]
        · have h5 := add_mem h3 h4
          rwa [sub_add_sub_cancel] at h5
      · refine ⟨w₁, i :: w₂, ?_, ?_⟩
        · rw [LusztigFree.weight_cons, LusztigFree.weight_cons, add_left_comm, hww]
        · have h5 := add_mem h3 h4
          rwa [sub_add_sub_cancel] at h5

variable {C n m} {l : ℕ}

/-! ### Strings of the lattice under the induction hypothesis -/

/-- If the members of the `i`-string decomposition of a vector `x`, multiplied by a scalar `a`,
lie in `L(λ)`, then `a • x` lies in the part of `L(λ)` made of complete `i`-strings. -/
theorem IsString.smul_mem_stringPart {i : I} {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {u : ℕ → IntegrableModule.RootForm C n} (hu : IsString C n i ξ x u) (a : RatFunc ℚ)
    (hL : ∀ k, a • u k ∈ crystalLattice C n) :
    a • x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  rw [hu.sum_eq, Finset.smul_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← map_smul]
  by_cases h0 : u k = 0
  · rw [h0, smul_zero, map_zero]
    exact zero_mem _
  · obtain ⟨-, r, -, hK⟩ := hu.torus k h0
    have hE : opE C n i (a • u k) = 0 := by rw [map_smul, hu.raise_eq_zero k, smul_zero]
    have hK' : opK C n i (a • u k) =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (r : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) • a • u k := by
      rw [map_smul, hK, smul_comm]
    exact Crystal.dividedPowerInt_mem_stringPart hE hK'
      (dividedPowerInt_mem_crystalLattice C n i (hL k) hE hK') k

/-- **Str, scaled.**  Under the induction hypothesis at height `l`, let `x` be a vector of weight
`λ - ξ`, `|ξ| ≤ l + 1`, and `a` a scalar with `a • x` and `a • ẽ_i x` in `L(λ)`.  Then `a • x`
lies in the part of `L(λ)` made of complete `i`-strings. -/
theorem LoopInv.smul_mem_stringPart (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (a : RatFunc ℚ) (hax : a • x ∈ crystalLattice C n)
    (hae : a • kashiwaraE C n i x ∈ crystalLattice C n) :
    a • x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  obtain ⟨u, hu⟩ := exists_isString C n i hx
  exact hu.smul_mem_stringPart a (h.smul_string_mem hξ hu a hax hae)

/-- **Str.**  Under the induction hypothesis at height `l`, the vectors of `L(λ)` of weight
`λ - ξ`, `|ξ| ≤ l`, lie in the part of `L(λ)` made of complete `i`-strings. -/
theorem LoopInv.mem_stringPart (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    x ∈ Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) :=
  mem_stringPart_crystalLattice C n i (fun ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW) hξ hx hxW

/-- Under the induction hypothesis at height `l`, the vectors of `q L(λ)` of weight `λ - ξ`,
`|ξ| ≤ l`, lie in `q` times the part of `L(λ)` made of complete `i`-strings. -/
theorem LoopInv.mem_X_smul_stringPart (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    x ∈ (RatFunc.X : RatFunc ℚ) •
      Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) :=
  mem_X_smul_stringPart_crystalLattice C n i
    (fun ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW) hξ hx hxW

/-! ### The tensor step: stability -/

/-- **TS1 (stability, scaled).**  Under the induction hypothesis at height `l`, let `x`, `y` be
weight vectors of `V(λ)`, `V(μ)` of heights at most `l + 1`, and `a`, `b` scalars with `a • x`,
`a • ẽ_i x` in `L(λ)` and `b • y`, `b • ẽ_i y` in `L(μ)`.  Then `(a b) • ẽ_i (x ⊗ y)` and
`(a b) • f̃_i (x ⊗ y)` lie in `L(λ) ⊗ L(μ)`. -/
theorem LoopInv.smul_tensorKashiwara_mem (h : LoopInv C l) (i : I) {ξ' ξ'' : I →₀ ℕ}
    (hξ' : ξ'.degree ≤ l + 1) (hξ'' : ξ''.degree ≤ l + 1)
    {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x ∈ weightSpace C n ξ') (hy : y ∈ weightSpace C m ξ'') (a b : RatFunc ℚ)
    (hax : a • x ∈ crystalLattice C n) (hae : a • kashiwaraE C n i x ∈ crystalLattice C n)
    (hby : b • y ∈ crystalLattice C m) (hbe : b • kashiwaraE C m i y ∈ crystalLattice C m) :
    (a * b) • tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈ tensorLattice C n m ∧
      (a * b) • tensorKashiwaraF C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈ tensorLattice C n m := by
  have h1 := h.smul_mem_stringPart i hξ' hx a hax hae
  have h2 := h.smul_mem_stringPart i hξ'' hy b hby hbe
  rw [← map_smul, ← map_smul, ← TensorProduct.smul_tmul_smul]
  exact ⟨tensorKashiwaraE_tmul_mem_of_mem_stringPart C n m i h1 h2,
    tensorKashiwaraF_tmul_mem_of_mem_stringPart C n m i h1 h2⟩

/-- The vectors of `V(λ) ⊗ V(μ)` of weight `λ + μ - η` are sums of vectors of weights
`(λ - ξ', μ - ξ'')` with `ξ' + ξ'' = η`. -/
theorem tensorTotalWeightSpace_le_iSup_totalWeights (η : I →₀ ℕ) :
    tensorTotalWeightSpace C n m η ≤ ⨆ p ∈ totalWeights η, tensorWeightSpace C n m p.1 p.2 :=
  iSup_le fun ξ' => iSup_le fun ξ'' => iSup_le fun hξ =>
    le_iSup₂_of_le (f := fun (p : (I →₀ ℕ) × (I →₀ ℕ)) (_ : p ∈ totalWeights η) =>
      tensorWeightSpace C n m p.1 p.2) (ξ', ξ'') hξ le_rfl

/-- **TS2 (C).**  Under the induction hypothesis at height `l`, `Φ` maps the vectors of
`L(λ + μ)` of weight `λ + μ - ξ`, `|ξ| ≤ l + 1`, into the part of `L(λ) ⊗ L(μ)` of that
weight. -/
theorem LoopInv.tensorMap_mem (h : LoopInv C l) {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l + 1)
    {x : IntegrableModule.RootForm C (n + m)} (hx : x ∈ crystalLattice C (n + m))
    (hxξ : x ∈ weightSpace C (n + m) ξ) :
    tensorMap C n m x ∈ tensorLatticeOn C n m (totalWeights ξ) :=
  mem_tensorLatticeOn_of_mem
    (tensorMap_mem_tensorLattice C n m (fun i ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW)
      (fun i ξ hξ x hx hxW => h.stable m ξ hξ i x hx hxW) hξ hx hxξ)
    (tensorTotalWeightSpace_le_iSup_totalWeights ξ
      (tensorMap_mem_tensorTotalWeightSpace C n m hxξ))

/-- **TS3 (C̄).**  Under the induction hypothesis at height `l`, for a word `w` with
`|w| ≤ l + 1`, modulo `q` times the part of `L(λ) ⊗ L(μ)` of the weight of `w`, the vector
`Φ (m_w)` is congruent to zero or to a tensor `m_{w₁} ⊗ m_{w₂}` of two monomials with
`|w₁| + |w₂| = |w|`. -/
theorem LoopInv.tensorMap_mono (h : LoopInv C l) {w : List I} (hw : w.length ≤ l + 1) :
    tensorMap C n m (mono C (n + m) w) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLatticeOn C n m (totalWeights (LusztigFree.weight w)) ∨
      ∃ w₁ w₂ : List I, LusztigFree.weight w₁ + LusztigFree.weight w₂ = LusztigFree.weight w ∧
        tensorMap C n m (mono C (n + m) w) - mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
          (RatFunc.X : RatFunc ℚ) •
            tensorLatticeOn C n m (totalWeights (LusztigFree.weight w)) := by
  have hW := tensorTotalWeightSpace_le_iSup_totalWeights (LusztigFree.weight w)
    (tensorMap_mem_tensorTotalWeightSpace C n m (mono_mem_weightSpace C (n + m) w))
  rcases tensorMap_mono_mem_or_sub_mem C n m
      (fun i ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW)
      (fun i ξ hξ x hx hxW => h.stable m ξ hξ i x hx hxW)
      (fun i _ hw hm => h.exists_mono_sub_dividedPowerInt_mem n i hw hm)
      (fun i _ hw hm => h.exists_mono_sub_dividedPowerInt_mem m i hw hm) w hw with
    h0 | ⟨w₁, w₂, hww, hsub⟩
  · exact Or.inl (mem_smul_tensorLatticeOn_of_mem h0 hW)
  · refine Or.inr ⟨w₁, w₂, hww, mem_smul_tensorLatticeOn_of_mem hsub (sub_mem hW ?_)⟩
    exact Submodule.mem_iSup_of_mem (LusztigFree.weight w₁, LusztigFree.weight w₂)
      (Submodule.mem_iSup_of_mem hww
        (tmul_mem_tensorWeightSpace (mono_mem_weightSpace C n w₁)
          (mono_mem_weightSpace C m w₂)))

/-! ### The weights of monomials congruent modulo `q` -/

/-- The projection of `V(λ)` onto its space of weight `λ - ξ` maps `L(λ)` into `L(λ)`. -/
theorem weightProjector_mem_crystalLattice (ξ : I →₀ ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ crystalLattice C n) : weightProjector C n ξ x ∈ crystalLattice C n := by
  refine Crystal.map_mem_of_mem_span _ ?_ hx
  rintro _ ⟨w, rfl⟩
  change weightProjector C n ξ (mono C n w) ∈ _
  by_cases h : LusztigFree.weight w = ξ
  · rw [weightProjector_of_mem C n (h ▸ mono_mem_weightSpace C n w)]
    exact mono_mem_crystalLattice C n w
  · rw [weightProjector_of_mem_of_ne C n h (mono_mem_weightSpace C n w)]
    exact zero_mem _

/-- Two vectors of different weights that are congruent modulo `q L(λ)` lie in `q L(λ)`: here
the second one. -/
theorem mem_X_smul_crystalLattice_of_sub_mem_of_ne {ξ η : I →₀ ℕ} (hne : ξ ≠ η)
    {x y : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ) (hy : y ∈ weightSpace C n η)
    (h : x - y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have h1 := Crystal.map_mem_X_smul (weightProjector C n η)
    (fun z hz => weightProjector_mem_crystalLattice η hz) h
  rw [map_sub, weightProjector_of_mem_of_ne C n hne hx, weightProjector_of_mem C n hy,
    zero_sub] at h1
  have h2 := neg_mem h1
  rwa [neg_neg] at h2

/-- If `ẽ_i m_w` is congruent modulo `q L(λ)` to a monomial `m_{w'}` outside `q L(λ)`, then
`|w'| + α_i = |w|`. -/
theorem weight_add_single_of_kashiwaraE_mono_sub_mem (i : I) {w w' : List I}
    (hw' : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hsub : kashiwaraE C n i (mono C n w) - mono C n w' ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    LusztigFree.weight w' + Finsupp.single i 1 = LusztigFree.weight w := by
  have hE := kashiwaraE_mem_weightSpace_sub C n i (mono_mem_weightSpace C n w)
  by_cases h1 : LusztigFree.weight w - Finsupp.single i 1 = LusztigFree.weight w'
  · rcases Nat.eq_zero_or_pos (LusztigFree.weight w i) with h0 | h0
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i (mono_mem_weightSpace C n w) h0,
        zero_sub] at hsub
      have h2 := neg_mem hsub
      rw [neg_neg] at h2
      exact absurd h2 hw'
    · rw [← h1]
      exact Finsupp.sub_add_single_one_cancel (by omega)
  · exact absurd (mem_X_smul_crystalLattice_of_sub_mem_of_ne h1 hE
      (mono_mem_weightSpace C n w') hsub) hw'

/-- **B, with weights.**  Under the induction hypothesis at height `l`, for a word `w` with
`|w| ≤ l`, the vector `ẽ_i m_w` lies in `q L(λ)` or is congruent modulo `q L(λ)` to a monomial
`m_{w'}` with `|w'| + α_i = |w|`. -/
theorem LoopInv.raise_mono_weight (h : LoopInv C l) (n : I → ℕ) {w : List I}
    (hw : w.length ≤ l) (i : I) :
    kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨
      ∃ w' : List I, LusztigFree.weight w' + Finsupp.single i 1 = LusztigFree.weight w ∧
        kashiwaraE C n i (mono C n w) - mono C n w' ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rcases h.raise_mono n w hw i with h0 | ⟨w', hw'⟩
  · exact Or.inl h0
  · by_cases h1 : mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
    · left
      have h2 := add_mem hw' h1
      rwa [sub_add_cancel] at h2
    · exact Or.inr ⟨w', weight_add_single_of_kashiwaraE_mono_sub_mem i h1 hw', hw'⟩

/-- **Pure, with strings.**  Under the induction hypothesis at height `l`, a monomial
`m_w ∉ q L(λ)` with `|w| ≤ l` is congruent, modulo `q` times the part of `L(λ)` made of complete
`i`-strings, to a vector `F_i^(a) u` with `u ∈ L(λ)` killed by `E_i`, on which `K_i` acts as
`q_i ^ k` with `k ≥ a`; moreover `α_i` occurs at least `a` times in `w`. -/
theorem LoopInv.exists_head_of_mono (h : LoopInv C l) (n : I → ℕ) (i : I) {w : List I}
    (hw : w.length ≤ l) (hm : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ (a k : ℕ) (u : IntegrableModule.RootForm C n), a ≤ k ∧ a ≤ LusztigFree.weight w i ∧
      u ∈ crystalLattice C n ∧ opE C n i u = 0 ∧
      opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∧
      mono C n w - Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u ∈
        (RatFunc.X : RatFunc ℚ) •
          Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
  obtain ⟨a, η, u, hη, hu, huW, huE, hsub⟩ := h.exists_mono_sub_dividedPowerInt_mem n i hw hm
  obtain ⟨k, hak, hK, hx⟩ := exists_opK_eq_of_mono_sub_mem C n i
    (fun ξ hξ x hx hxW => h.stable n ξ hξ i x hx hxW) hw hm hη huW huE hsub
  refine ⟨a, k, u, hak, ?_, hu, huE, hK, hx⟩
  rw [← hη, Finsupp.add_apply, Finsupp.single_eq_same]
  exact Nat.le_add_left _ _

/-! ### Tensors of vectors of strings: `ẽ_i`, `f̃_i ẽ_i` and preimages under `f̃_i` -/

/-- Let `u ∈ L(λ)`, `w ∈ L(μ)` be killed by `E_i`, with `K_i` acting as `q_i ^ k₁`, `q_i ^ k₂`,
and let `x ≡ u`, `y ≡ F_i^(b) w` modulo `q` times the parts of `L(λ)`, `L(μ)` made of complete
`i`-strings, with `b ≤ k₁` and `b ≤ k₂`.  Then `ẽ_i (x ⊗ y)` lies in `q (L(λ) ⊗ L(μ))`. -/
theorem tensorKashiwaraE_tmul_mem_X_smul_of_sub_mem (i : I) {k₁ k₂ : ℕ}
    {u : IntegrableModule.RootForm C n} {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n)
    (huE : opE C n i u = 0)
    (huK : opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hwE : opE C m i w = 0)
    (hwK : opK C m i w = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w)
    {b : ℕ} (hb₁ : b ≤ k₁) (hb : b ≤ k₂) {x : IntegrableModule.RootForm C n} {y : IntegrableModule.RootForm C m}
    (hx : x - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) ((0 : ℕ) : ℤ) u ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C m i) b w ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.raiseTilde_tmul_mem_X_smul (fun _ hp _ hr => tmul_mem_tensorLattice hp hr)
    (isHeadPair C n m i huE huK hwE hwK) (dividedPowerInt_mem_crystalLattice C n i hu huE huK)
    (dividedPowerInt_mem_crystalLattice C m i hw hwE hwK) hb₁ hb hx hy

/-- Let `u ∈ L(λ)`, `w ∈ L(μ)` be killed by `E_i`, with `K_i` acting as `q_i ^ k₁`, `q_i ^ k₂`,
and let `x ≡ F_i^(a) u`, `y ≡ F_i^(b) w` modulo `q` times the parts of `L(λ)`, `L(μ)` made of
complete `i`-strings, with `a ≤ k₁`, `b ≤ k₂`.  If `a ≥ 1` or `b > k₁`, then
`f̃_i ẽ_i (x ⊗ y) ≡ x ⊗ y` modulo `q (L(λ) ⊗ L(μ))`. -/
theorem tensorKashiwaraF_tensorKashiwaraE_tmul_sub_mem_of_sub_mem (i : I) {k₁ k₂ : ℕ}
    {u : IntegrableModule.RootForm C n} {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n)
    (huE : opE C n i u = 0)
    (huK : opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hwE : opE C m i w = 0)
    (hwK : opK C m i w = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w)
    {a b : ℕ} (ha : a ≤ k₁) (hb : b ≤ k₂) (hab : 1 ≤ a ∨ k₁ < b) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m}
    (hx : x - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) a u ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C m i) b w ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    tensorKashiwaraF C n m i (tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y)) -
      x ⊗ₜ[RatFunc ℚ] y ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.lowerTilde_raiseTilde_tmul_sub_mem (fun _ hp _ hr => tmul_mem_tensorLattice hp hr)
    (isHeadPair C n m i huE huK hwE hwK) (dividedPowerInt_mem_crystalLattice C n i hu huE huK)
    (dividedPowerInt_mem_crystalLattice C m i hw hwE hwK) ha hb hab hx hy

/-- Let `u ∈ L(λ)`, `w ∈ L(μ)` be killed by `E_i`, with `K_i` acting as `q_i ^ k₁`, `q_i ^ k₂`,
and let `x ≡ F_i^(a) u`, `y ≡ F_i^(b) w` modulo `q` times the parts of `L(λ)`, `L(μ)` made of
complete `i`-strings, with `a ≤ k₁`, `b ≤ k₂` and `a + b > k₁`.  Then
`x ⊗ y ≡ f̃_i (x ⊗ ẽ_i y)` modulo `q (L(λ) ⊗ L(μ))`. -/
theorem tmul_sub_tensorKashiwaraF_tmul_kashiwaraE_mem_of_sub_mem (i : I) {k₁ k₂ : ℕ}
    {u : IntegrableModule.RootForm C n} {w : IntegrableModule.RootForm C m} (hu : u ∈ crystalLattice C n)
    (huE : opE C n i u = 0)
    (huK : opK C n i u = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₁ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u)
    (hw : w ∈ crystalLattice C m) (hwE : opE C m i w = 0)
    (hwK : opK C m i w = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (k₂ : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w)
    {a b : ℕ} (ha : a ≤ k₁) (hb : b ≤ k₂) (hab : k₁ < a + b) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m}
    (hx : x - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) a u ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n))
    (hy : y - Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C m i) b w ∈ (RatFunc.X : RatFunc ℚ) •
        Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C m i) (opF C m i) (opK C m i) (crystalLattice C m)) :
    x ⊗ₜ[RatFunc ℚ] y - tensorKashiwaraF C n m i (x ⊗ₜ[RatFunc ℚ] kashiwaraE C m i y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  rw [← IntegrableModule.RootForm.raiseTilde_eq C m i]
  exact Crystal.tmul_sub_lowerTilde_tmul_raiseTilde_mem
    (fun _ hp _ hr => tmul_mem_tensorLattice hp hr)
    (isHeadPair C n m i huE huK hwE hwK) (dividedPowerInt_mem_crystalLattice C n i hu huE huK)
    (dividedPowerInt_mem_crystalLattice C m i hw hwE hwK) ha hb hab hx hy

/-- Under the induction hypothesis at height `l`, `ẽ_i (x ⊗ y)` lies in `q (L(λ) ⊗ L(μ))` for
weight vectors `x ∈ q L(λ)`, `y ∈ L(μ)` of heights at most `l`. -/
theorem LoopInv.tensorKashiwaraE_tmul_mem_X_smul_left (h : LoopInv C l) (i : I)
    {ξ' ξ'' : I →₀ ℕ} (hξ' : ξ'.degree ≤ l) (hξ'' : ξ''.degree ≤ l) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hxW : x ∈ weightSpace C n ξ') (hy : y ∈ crystalLattice C m)
    (hyW : y ∈ weightSpace C m ξ'') :
    tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.bilin_mem_X_smul_left
    ((TensorProduct.mk (RatFunc ℚ) _ _).compr₂ (tensorKashiwaraE C n m i))
    (fun _ hp _ hr => tensorKashiwaraE_tmul_mem_of_mem_stringPart C n m i hp hr)
    (h.mem_X_smul_stringPart i hξ' hx hxW) (h.mem_stringPart i hξ'' hy hyW)

/-- Under the induction hypothesis at height `l`, `ẽ_i (x ⊗ y)` lies in `q (L(λ) ⊗ L(μ))` for
weight vectors `x ∈ L(λ)`, `y ∈ q L(μ)` of heights at most `l`. -/
theorem LoopInv.tensorKashiwaraE_tmul_mem_X_smul_right (h : LoopInv C l) (i : I)
    {ξ' ξ'' : I →₀ ℕ} (hξ' : ξ'.degree ≤ l) (hξ'' : ξ''.degree ≤ l) {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ crystalLattice C n) (hxW : x ∈ weightSpace C n ξ')
    (hy : y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m) (hyW : y ∈ weightSpace C m ξ'') :
    tensorKashiwaraE C n m i (x ⊗ₜ[RatFunc ℚ] y) ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.bilin_mem_X_smul_right
    ((TensorProduct.mk (RatFunc ℚ) _ _).compr₂ (tensorKashiwaraE C n m i))
    (fun _ hp _ hr => tensorKashiwaraE_tmul_mem_of_mem_stringPart C n m i hp hr)
    (h.mem_stringPart i hξ' hx hxW) (h.mem_X_smul_stringPart i hξ'' hy hyW)

/-! ### The tensor step: tensors of monomials -/

/-- **TS4 (the rule for `ẽ_i` on tensors of monomials).**  Under the induction hypothesis at
height `l`, for two words of length at most `l`, the vector `ẽ_i (m_{w₁} ⊗ m_{w₂})` lies in
`q (L(λ) ⊗ L(μ))` or is congruent modulo `q (L(λ) ⊗ L(μ))` to a tensor `m_{v₁} ⊗ m_{v₂}` of two
monomials with `|v₁| + |v₂| + α_i = |w₁| + |w₂|`. -/
theorem LoopInv.tensorKashiwaraE_mono (h : LoopInv C l) (i : I) {w₁ w₂ : List I}
    (hw₁ : w₁.length ≤ l) (hw₂ : w₂.length ≤ l) :
    tensorKashiwaraE C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∨
      ∃ v₁ v₂ : List I, LusztigFree.weight v₁ + LusztigFree.weight v₂ + Finsupp.single i 1 =
          LusztigFree.weight w₁ + LusztigFree.weight w₂ ∧
        tensorKashiwaraE C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) -
          mono C n v₁ ⊗ₜ[RatFunc ℚ] mono C m v₂ ∈
            (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  have hd₁ : (LusztigFree.weight w₁).degree ≤ l := by rw [degree_weight]; exact hw₁
  have hd₂ : (LusztigFree.weight w₂).degree ≤ l := by rw [degree_weight]; exact hw₂
  by_cases h1 : mono C n w₁ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · exact Or.inl (h.tensorKashiwaraE_tmul_mem_X_smul_left i hd₁ hd₂ h1
      (mono_mem_weightSpace C n w₁) (mono_mem_crystalLattice C m w₂)
      (mono_mem_weightSpace C m w₂))
  by_cases h2 : mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m
  · exact Or.inl (h.tensorKashiwaraE_tmul_mem_X_smul_right i hd₁ hd₂
      (mono_mem_crystalLattice C n w₁) (mono_mem_weightSpace C n w₁) h2
      (mono_mem_weightSpace C m w₂))
  obtain ⟨a, k₁, u, ha, -, hu, huE, huK, hx⟩ := h.exists_head_of_mono n i hw₁ h1
  obtain ⟨b, k₂, w, hb, -, hw, hwE, hwK, hy⟩ := h.exists_head_of_mono m i hw₂ h2
  have hrule := tensorKashiwaraE_tmul_sub_mem_of_sub_mem C n m i hu huE huK hw hwE hwK ha hb
    hx hy
  by_cases hab : a + b ≤ k₁
  · rw [if_pos hab] at hrule
    rcases h.raise_mono_weight n hw₁ i with h0 | ⟨w', hww, hsub⟩
    · left
      have h3 := add_mem hrule
        (tmul_mem_smul_tensorLattice_left h0 (mono_mem_crystalLattice C m w₂))
      rwa [sub_add_cancel] at h3
    · right
      refine ⟨w', w₂, by rw [add_right_comm, hww], ?_⟩
      have h3 := tmul_mem_smul_tensorLattice_left hsub (mono_mem_crystalLattice C m w₂)
      rw [TensorProduct.sub_tmul] at h3
      have h4 := add_mem hrule h3
      rwa [sub_add_sub_cancel] at h4
  · rw [if_neg hab] at hrule
    rcases h.raise_mono_weight m hw₂ i with h0 | ⟨w', hww, hsub⟩
    · left
      have h3 := add_mem hrule
        (tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n w₁) h0)
      rwa [sub_add_cancel] at h3
    · right
      refine ⟨w₁, w', by rw [add_assoc, hww], ?_⟩
      have h3 := tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n w₁) hsub
      rw [TensorProduct.tmul_sub] at h3
      have h4 := add_mem hrule h3
      rwa [sub_add_sub_cancel] at h4

/-- **TS5 (`f̃_i ẽ_i ≡ 1` on tensors of monomials).**  Under the induction hypothesis at height
`l`, for two words of length at most `l` with `ẽ_i (m_{w₁} ⊗ m_{w₂}) ∉ q (L(λ) ⊗ L(μ))`, the
vector `f̃_i ẽ_i (m_{w₁} ⊗ m_{w₂})` is congruent to `m_{w₁} ⊗ m_{w₂}` modulo
`q (L(λ) ⊗ L(μ))`. -/
theorem LoopInv.tensorKashiwaraF_tensorKashiwaraE_mono (h : LoopInv C l) (i : I)
    {w₁ w₂ : List I} (hw₁ : w₁.length ≤ l) (hw₂ : w₂.length ≤ l)
    (he : tensorKashiwaraE C n m i (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂) ∉
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    tensorKashiwaraF C n m i (tensorKashiwaraE C n m i
        (mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂)) -
      mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  have hd₁ : (LusztigFree.weight w₁).degree ≤ l := by rw [degree_weight]; exact hw₁
  have hd₂ : (LusztigFree.weight w₂).degree ≤ l := by rw [degree_weight]; exact hw₂
  have h1 : mono C n w₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun h1 =>
    he (h.tensorKashiwaraE_tmul_mem_X_smul_left i hd₁ hd₂ h1 (mono_mem_weightSpace C n w₁)
      (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂))
  have h2 : mono C m w₂ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := fun h2 =>
    he (h.tensorKashiwaraE_tmul_mem_X_smul_right i hd₁ hd₂ (mono_mem_crystalLattice C n w₁)
      (mono_mem_weightSpace C n w₁) h2 (mono_mem_weightSpace C m w₂))
  obtain ⟨a, k₁, u, ha, -, hu, huE, huK, hx⟩ := h.exists_head_of_mono n i hw₁ h1
  obtain ⟨b, k₂, w, hb, -, hw, hwE, hwK, hy⟩ := h.exists_head_of_mono m i hw₂ h2
  by_cases hab : 1 ≤ a ∨ k₁ < b
  · exact tensorKashiwaraF_tensorKashiwaraE_tmul_sub_mem_of_sub_mem i hu huE huK hw hwE hwK
      ha hb hab hx hy
  · exfalso
    rw [not_or, not_le, not_lt] at hab
    obtain rfl : a = 0 := by omega
    exact he (tensorKashiwaraE_tmul_mem_X_smul_of_sub_mem i hu huE huK hw hwE hwK hab.2 hb
      hx hy)

/-- **TS6 (the decomposition used for the adjoint of `Φ`).**  Under the induction hypothesis at
height `l`, a tensor `m_{w₁} ⊗ m_{w₂}` of two monomials of total length `l + 1` whose first
factor is not `v_λ` is congruent modulo `q (L(λ) ⊗ L(μ))` to `f̃_i t` for some `i` and some `t`
in the part of `L(λ) ⊗ L(μ)` of weight `λ + μ - ξ`, where `ξ + α_i = |w₁| + |w₂|`. -/
theorem LoopInv.exists_tensorKashiwaraF_sub_mem (h : LoopInv C l) {w₁ w₂ : List I}
    (hw : w₁.length + w₂.length = l + 1) (hw₁ : w₁ ≠ []) :
    ∃ (i : I) (ξ : I →₀ ℕ) (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m),
      ξ + Finsupp.single i 1 = LusztigFree.weight w₁ + LusztigFree.weight w₂ ∧
      t ∈ tensorLatticeOn C n m (totalWeights ξ) ∧
      mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂ - tensorKashiwaraF C n m i t ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := by
  obtain ⟨i, w₁', rfl⟩ := List.exists_cons_of_ne_nil hw₁
  rw [List.length_cons] at hw
  have hl₁ : w₁'.length ≤ l := by omega
  have hl₂ : w₂.length ≤ l := by omega
  have hξ : LusztigFree.weight w₁' + LusztigFree.weight w₂ + Finsupp.single i 1 =
      LusztigFree.weight (i :: w₁') + LusztigFree.weight w₂ := by
    rw [LusztigFree.weight_cons]
    abel
  suffices key : ∃ t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      t ∈ tensorLatticeOn C n m (totalWeights (LusztigFree.weight w₁' + LusztigFree.weight w₂)) ∧
      mono C n (i :: w₁') ⊗ₜ[RatFunc ℚ] mono C m w₂ - tensorKashiwaraF C n m i t ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m by
    obtain ⟨t, ht, hsub⟩ := key
    exact ⟨i, _, t, hξ, ht, hsub⟩
  have hzero : mono C n (i :: w₁') ⊗ₜ[RatFunc ℚ] mono C m w₂ ∈
      (RatFunc.X : RatFunc ℚ) • tensorLattice C n m →
      ∃ t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
        t ∈ tensorLatticeOn C n m
          (totalWeights (LusztigFree.weight w₁' + LusztigFree.weight w₂)) ∧
        mono C n (i :: w₁') ⊗ₜ[RatFunc ℚ] mono C m w₂ - tensorKashiwaraF C n m i t ∈
          (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := fun hq =>
    ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact hq⟩
  by_cases h1 : mono C n w₁' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · refine hzero (tmul_mem_smul_tensorLattice_left ?_ (mono_mem_crystalLattice C m w₂))
    rw [mono_cons]
    exact Crystal.map_mem_X_smul (kashiwaraF C n i)
      (fun x hx => kashiwaraF_mem_crystalLattice C n i hx) h1
  by_cases h2 : mono C m w₂ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C m
  · exact hzero (tmul_mem_smul_tensorLattice_right (mono_mem_crystalLattice C n (i :: w₁')) h2)
  obtain ⟨a, k₁, u, ha, -, hu, huE, huK, hx⟩ := h.exists_head_of_mono n i hl₁ h1
  obtain ⟨b, k₂, w, hb, hbw, hw, hwE, hwK, hy⟩ := h.exists_head_of_mono m i hl₂ h2
  have hx' : mono C n (i :: w₁') - Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
        ((a + 1 : ℕ) : ℤ) u ∈ (RatFunc.X : RatFunc ℚ) •
      Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
    rw [mono_cons]
    have h3 := Crystal.map_mem_X_smul (kashiwaraF C n i)
      (fun p hp => by
        rw [← IntegrableModule.RootForm.lowerTilde_eq C n i]
        exact Crystal.lowerTilde_mem_stringPart (isSl2 C n i) hp) hx
    rw [map_sub] at h3
    have h4 : kashiwaraF C n i (Crystal.dividedPowerInt
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) a u) =
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((a + 1 : ℕ) : ℤ) u := by
      have h5 := Crystal.lowerTilde_dividedPower (isSl2 C n i) ha huE huK
      rw [IntegrableModule.RootForm.lowerTilde_eq] at h5
      exact_mod_cast h5
    rwa [h4] at h3
  by_cases hab : a + b < k₁
  · refine ⟨mono C n w₁' ⊗ₜ[RatFunc ℚ] mono C m w₂,
      tmul_mem_tensorLatticeOn
        (S := totalWeights (LusztigFree.weight w₁' + LusztigFree.weight w₂))
        (ξ' := LusztigFree.weight w₁') (ξ'' := LusztigFree.weight w₂) rfl
        (mono_mem_crystalLattice C n w₁') (mono_mem_weightSpace C n w₁')
        (mono_mem_crystalLattice C m w₂) (mono_mem_weightSpace C m w₂), ?_⟩
    have hrule := tensorKashiwaraF_tmul_sub_mem_of_sub_mem C n m i hu huE huK hw hwE hwK ha hb
      hx hy
    rw [if_pos hab] at hrule
    rw [mono_cons]
    have h3 := neg_mem hrule
    rwa [neg_sub] at h3
  · by_cases hak : a + 1 ≤ k₁
    · refine ⟨mono C n (i :: w₁') ⊗ₜ[RatFunc ℚ] kashiwaraE C m i (mono C m w₂), ?_, ?_⟩
      · refine tmul_mem_tensorLatticeOn (ξ' := LusztigFree.weight (i :: w₁'))
          (ξ'' := LusztigFree.weight w₂ - Finsupp.single i 1) ?_
          (mono_mem_crystalLattice C n _) (mono_mem_weightSpace C n _)
          (h.stable m _ (by rw [degree_weight]; exact hl₂) i _ (mono_mem_crystalLattice C m w₂)
            (mono_mem_weightSpace C m w₂))
          (kashiwaraE_mem_weightSpace_sub C m i (mono_mem_weightSpace C m w₂))
        change LusztigFree.weight (i :: w₁') +
          (LusztigFree.weight w₂ - Finsupp.single i 1) =
            LusztigFree.weight w₁' + LusztigFree.weight w₂
        rw [LusztigFree.weight_cons, add_comm (Finsupp.single i 1), add_assoc,
          add_comm (Finsupp.single i 1), Finsupp.sub_add_single_one_cancel (by omega)]
      · exact tmul_sub_tensorKashiwaraF_tmul_kashiwaraE_mem_of_sub_mem i hu huE huK hw hwE hwK
          hak hb (by omega) hx' hy
    · refine hzero (tmul_mem_smul_tensorLattice_left ?_ (mono_mem_crystalLattice C m w₂))
      have h5 := Crystal.X_smul_mono Crystal.stringPart_le hx'
      rwa [(isSl2 C n i).dividedPowerInt_eq_zero_of_lt huE huK (by omega), sub_zero] at h5

end IntegrableModule.RootForm

end QuantumGroup
