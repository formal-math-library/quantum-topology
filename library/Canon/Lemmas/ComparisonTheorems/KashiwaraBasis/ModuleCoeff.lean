/-
Matrix coefficients of the finite-dimensional modules of type 1 of the quantum group of `sl₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Values
import Canon.Lemmas.QuantumGroup.GenericParameter
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Matrix coefficients of finite-dimensional modules of type 1

Let `q` be a unit of a field that is not a root of unity and let `V` be a finite-dimensional module
of the quantum group `U` of `sl₂` that is spanned by weight vectors, the vectors on which `K` acts
by a power of `q`.  Every matrix coefficient `x ↦ f (x w)` of `V` is a finite combination of the
linear forms of the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n` of `O_{q⁻¹}(SL₂)`.

For two weight vectors with weights `λ` and `μ` the combination is explicit.  If `λ + μ ≥ 0`, the
coefficient `x ↦ f (x w)` is the sum of the forms of `c ^ l a ^ ((λ + μ) / 2) b ^ n` with the
coefficients `f (F ^ l E ^ n w) / ([l]! [n]!)`, because both sides take the same values on the
elements `F ^ l (K ^ s K⁻¹ ^ r) E ^ n`.  If `λ + μ ≤ 0`, the same holds with `d` in place of `a` and
the other order of `E` and `F`.

## Main results

* `coeff_eq_sum`: the coefficient at two vectors of a basis of weight vectors.
* `IsPairing.coeff_mem_range`: every coefficient comes from `O_{q⁻¹}(SL₂)`.
-/

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo

open scoped TensorProduct

variable {k : Type*} [Field k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  (σ : QuantumSlTwo q →ₐ[k] Module.End k V)

/-- In a module, `E` maps a vector of weight `m` to a vector of weight `m + 2`. -/
theorem K_apply_E_apply {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) :
    σ (K q) (σ (E q) w) = ((q ^ (m + 2) : kˣ) : k) • σ (E q) w := by
  rw [← Module.End.mul_apply, ← map_mul, K_mul_E, map_smul, map_mul, LinearMap.smul_apply,
    Module.End.mul_apply, hw, map_smul, smul_smul, zpow_add, mul_comm (q ^ m)]
  simp

/-- In a module, `F` maps a vector of weight `m` to a vector of weight `m - 2`. -/
theorem K_apply_F_apply {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) :
    σ (K q) (σ (F q) w) = ((q ^ (m - 2) : kˣ) : k) • σ (F q) w := by
  rw [← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, map_mul, LinearMap.smul_apply,
    Module.End.mul_apply, hw, map_smul, smul_smul, sub_eq_add_neg, zpow_add, mul_comm (q ^ m)]
  simp

/-- In a module, `E ^ n` maps a vector of weight `m` to a vector of weight `m + 2 n`. -/
theorem K_apply_E_pow_apply {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) (n : ℕ) :
    σ (K q) (σ (E q ^ n) w) = ((q ^ (m + 2 * 1 * n) : kˣ) : k) • σ (E q ^ n) w := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, K_apply_E_apply σ ih,
      show m + 2 * 1 * ((n + 1 : ℕ) : ℤ) = m + 2 * 1 * n + 2 by push_cast; ring]

/-- In a module, `F ^ n` maps a vector of weight `m` to a vector of weight `m - 2 n`. -/
theorem K_apply_F_pow_apply {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) (n : ℕ) :
    σ (K q) (σ (F q ^ n) w) = ((q ^ (m + 2 * -1 * n) : kˣ) : k) • σ (F q ^ n) w := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, K_apply_F_apply σ ih,
      show m + 2 * -1 * ((n + 1 : ℕ) : ℤ) = m + 2 * -1 * n - 2 by push_cast; ring]

/-- In a module, `K ^ s K⁻¹ ^ r` acts on a vector of weight `m` by `q ^ (m (s - r))`. -/
theorem torus_apply {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) (s r : ℕ) :
    σ (torus q s r) w = ((q ^ (m * ((s : ℤ) - r)) : kˣ) : k) • w := by
  have hinv : σ (Kinv q) w = ((q ^ (-m) : kˣ) : k) • w := by
    have h := congrArg (σ (Kinv q)) hw
    rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply, map_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have h1 : σ (Kinv q ^ r) w = ((q ^ (m * -(r : ℤ)) : kˣ) : k) • w := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hinv, map_smul, ih, smul_smul, ← Units.val_mul,
        ← zpow_add, show -m + m * -(r : ℤ) = m * -((r + 1 : ℕ) : ℤ) by push_cast; ring]
  have h2 : σ (K q ^ s) w = ((q ^ (m * (s : ℤ)) : kˣ) : k) • w := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hw, map_smul, ih, smul_smul, ← Units.val_mul,
        ← zpow_add, show m + m * (s : ℤ) = m * ((s + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [torus, map_mul, Module.End.mul_apply, h1, map_smul, h2, smul_smul, ← Units.val_mul,
    ← zpow_add, show m * -(r : ℤ) + m * s = m * (s - r) by ring]

section Basis

variable {ι : Type*} (e : Module.Basis ι k V) {wt : ι → ℤ} (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
  (he : ∀ i, σ (K q) (e i) = ((q ^ wt i : kˣ) : k) • e i)

include hq he in
/-- In a basis of weight vectors, a vector of weight `m` has no coordinate at a basis vector of
another weight. -/
theorem repr_eq_zero_of_weight_ne {m : ℤ} {w : V} (hw : σ (K q) w = ((q ^ m : kˣ) : k) • w) {i : ι}
    (hi : wt i ≠ m) : e.repr w i = 0 := by
  have h1 : e.repr (σ (K q) w) i = ((q ^ wt i : kˣ) : k) * e.repr w i := by
    have h : (e.coord i).comp (σ (K q)) = ((q ^ wt i : kˣ) : k) • e.coord i := by
      refine e.ext fun j => ?_
      rw [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply, e.coord_apply, e.repr_self]
      by_cases hj : j = i
      · rw [hj]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero, smul_zero]
    exact congrArg (fun f : V →ₗ[k] k => f w) h
  rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  by_contra hne
  have h2 : q ^ m = q ^ wt i := Units.ext (mul_right_cancel₀ hne h1)
  have h3 : q ^ (wt i - m) = 1 := by rw [zpow_sub, h2, mul_inv_cancel]
  exact hi (sub_eq_zero.mp (hq _ h3))

variable [Fintype ι]

include hq he in
/-- On a finite-dimensional module with a basis of weight vectors, elements `Z n` that all raise the
weights by `2 n`, or all lower them by `2 n`, act as zero for large `n`. -/
theorem exists_forall_le_apply_eq_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {Z : ℕ → QuantumSlTwo q}
    (hZ : ∀ {m : ℤ} {w : V}, σ (K q) w = ((q ^ m : kˣ) : k) • w → ∀ n : ℕ,
      σ (K q) (σ (Z n) w) = ((q ^ (m + 2 * ε * n) : kˣ) : k) • σ (Z n) w) :
    ∃ N : ℕ, ∀ n, N ≤ n → σ (Z n) = 0 := by
  have hwt (i : ι) : |wt i| ≤ ∑ j, |wt j| :=
    Finset.single_le_sum (f := fun j => |wt j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨(∑ i, |wt i|).toNat + 1, fun n hn => e.ext fun j => ?_⟩
  rw [LinearMap.zero_apply, ← e.repr.map_eq_zero_iff]
  ext i
  refine repr_eq_zero_of_weight_ne σ e hq he (hZ (he j) n) ?_
  have h1 := hwt i
  have h2 := hwt j
  rw [abs_le] at h1 h2
  rcases hε with rfl | rfl <;> omega

include hq he in
/-- The coefficient of a module at two weight vectors `e i` and `e j`, as a combination of linear
forms `A l p n` with prescribed values on products `X l (K ^ s K⁻¹ ^ r) Y n` that span the quantum
group.  With `ε = 1`, `X l = F ^ l` and `Y n = E ^ n` this applies when the sum of the two weights
is not negative; with `ε = -1`, `X l = E ^ l` and `Y n = F ^ n`, when it is not positive. -/
theorem coeff_eq_sum {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {X Y : ℕ → QuantumSlTwo q}
    (hX : ∀ {m : ℤ} {w : V}, σ (K q) w = ((q ^ m : kˣ) : k) • w → ∀ n : ℕ,
      σ (K q) (σ (X n) w) = ((q ^ (m + 2 * -ε * n) : kˣ) : k) • σ (X n) w)
    (hY : ∀ {m : ℤ} {w : V}, σ (K q) w = ((q ^ m : kˣ) : k) • w → ∀ n : ℕ,
      σ (K q) (σ (Y n) w) = ((q ^ (m + 2 * ε * n) : kˣ) : k) • σ (Y n) w)
    (hspan : ∀ {φ ψ : Module.Dual k (QuantumSlTwo q)},
      (∀ l s r n, φ (X l * torus q s r * Y n) = ψ (X l * torus q s r * Y n)) → φ = ψ)
    {A : ℕ → ℕ → ℕ → Module.Dual k (QuantumSlTwo q)}
    (hA : ∀ l m n l' s r n', A l m n (X l' * torus q s r * Y n') = if l' = l ∧ n' = n then
      ((q ^ (ε * ((l + m + n : ℕ) : ℤ) * ((s : ℤ) - r)) : kˣ) : k) else 0)
    {i j : ι} (hij : 0 ≤ ε * (wt i + wt j)) :
    ∃ N p : ℕ, e.coord i ∘ₗ σ.toLinearMap.flip (e j) = ∑ l ∈ Finset.range N,
      ∑ n ∈ Finset.range N, e.coord i (σ (X l) (σ (Y n) (e j))) • A l p n := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_le_apply_eq_zero σ e hq he (ε := -ε) (by omega) hX
  obtain ⟨N₂, hN₂⟩ := exists_forall_le_apply_eq_zero σ e hq he hε hY
  refine ⟨max N₁ N₂, (ε * (wt i + wt j) / 2).toNat, hspan fun l s r n => ?_⟩
  have hw := hY (he j) n
  have h1 : (e.coord i ∘ₗ σ.toLinearMap.flip (e j)) (X l * torus q s r * Y n) =
      ((q ^ ((wt j + 2 * ε * n) * ((s : ℤ) - r)) : kˣ) : k) *
        e.coord i (σ (X l) (σ (Y n) (e j))) := by
    change e.coord i (σ _ (e j)) = _
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, torus_apply σ hw,
      map_smul, map_smul, smul_eq_mul]
  rw [h1, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single n]
    · rw [LinearMap.smul_apply, hA, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_comm]
      by_cases h0 : e.coord i (σ (X l) (σ (Y n) (e j))) = 0
      · rw [h0, zero_mul, zero_mul]
      · have hwt : wt i = wt j + 2 * ε * n + 2 * -ε * l := by
          by_contra hne
          exact h0 (repr_eq_zero_of_weight_ne σ e hq he (hX hw l) hne)
        congr 4
        rcases hε with rfl | rfl <;> omega
    · intro n' _ hn'
      rw [LinearMap.smul_apply, hA, if_neg (fun h => hn' h.2.symm), smul_zero]
    · intro hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hN₂ n ((le_max_right _ _).trans hn)]
      simp
  · intro l' _ hl
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun n' _ => ?_
    rw [LinearMap.smul_apply, hA, if_neg (fun h => hl h.1.symm), smul_zero]
  · intro hl
    rw [Finset.mem_range, not_lt] at hl
    rw [hN₁ l ((le_max_left _ _).trans hl)]
    simp

end Basis

/-- **Matrix coefficients of a module of type 1.**  If `q` is not a root of unity, every matrix
coefficient `x ↦ f (x w)` of a finite-dimensional module that is spanned by weight vectors is the
linear form of an element of `O_{q⁻¹}(SL₂)`. -/
theorem IsPairing.coeff_mem_range {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}
    {ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k}
    {Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)} (h : IsPairing D ρ Ψ)
    (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) [Module.Finite k V]
    (hV : Submodule.span k {w : V | ∃ m : ℤ, σ (K q) w = ((q ^ m : kˣ) : k) • w} = ⊤)
    (f : Module.Dual k V) (w : V) : f ∘ₗ σ.toLinearMap.flip w ∈ LinearMap.range Ψ := by
  have hfac (l n : ℕ) : qFactorial q l * qFactorial q n ≠ 0 :=
    mul_ne_zero (qFactorial_ne_zero q hq l) (qFactorial_ne_zero q hq n)
  have hsub := Module.Basis.ofSpan_subset hV.ge
  let e := Module.Basis.ofSpan hV.ge
  have hfin := Module.Finite.finite_basis e
  have := Fintype.ofFinite ((linearIndepOn_empty k id).extend (Set.empty_subset
    {w : V | ∃ m : ℤ, σ (K q) w = ((q ^ m : kˣ) : k) • w}))
  choose wt he using fun i => hsub (Set.mem_range_self i)
  have hcoord (i j) : e.coord i ∘ₗ σ.toLinearMap.flip (e j) ∈ LinearMap.range Ψ := by
    rcases le_total 0 (wt i + wt j) with hij | hij
    · obtain ⟨N, p, h1⟩ := coeff_eq_sum σ e hq he (ε := 1) (.inl rfl) (K_apply_F_pow_apply σ)
        (K_apply_E_pow_apply σ) dual_ext_F_K_E (A := fun l m n => (qFactorial q l *
          qFactorial q n)⁻¹ • Ψ (OqSL2.c ^ l * OqSL2.a ^ m * OqSL2.b ^ n))
          (fun l m n l' s r n' => by
            rw [LinearMap.smul_apply]
            change _ • Ψ _ (wordFE q l' s r n') = _
            rw [h.monomial_a_wordFE]
            split_ifs with h2
            · rw [smul_eq_mul, inv_mul_cancel_left₀ (hfac l n), one_mul]
            · rw [smul_zero]) (i := i) (j := j) (by omega)
      rw [h1]
      exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ ⟨_, rfl⟩)
    · obtain ⟨N, p, h1⟩ := coeff_eq_sum σ e hq he (ε := -1) (.inr rfl)
        (by rw [neg_neg]; exact K_apply_E_pow_apply σ)
        (K_apply_F_pow_apply σ) dual_ext_E_K_F (A := fun l m n => (qFactorial q n *
          qFactorial q l)⁻¹ • Ψ (OqSL2.c ^ n * OqSL2.d ^ m * OqSL2.b ^ l))
          (fun l m n l' s r n' => by
            rw [LinearMap.smul_apply]
            change _ • Ψ _ (wordEF q l' s r n') = _
            rw [h.monomial_d_wordEF]
            by_cases h2 : l' = l ∧ n' = n
            · rw [if_pos h2.symm, if_pos h2, smul_eq_mul, inv_mul_cancel_left₀ (hfac n l)]
              congr 3
              push_cast
              ring
            · rw [if_neg (fun h3 => h2 h3.symm), if_neg h2, smul_zero]) (i := i) (j := j) (by omega)
      rw [h1]
      exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ ⟨_, rfl⟩)
  have h1 : f ∘ₗ σ.toLinearMap.flip w =
      ∑ i, ∑ j, (f (e i) * e.repr w j) • (e.coord i ∘ₗ σ.toLinearMap.flip (e j)) := by
    refine LinearMap.ext fun x => ?_
    change f (σ x w) = _
    conv_lhs => rw [← e.sum_repr w, map_sum, map_sum]
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    conv_lhs => rw [← e.sum_repr (σ x (e j)), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change _ = f (e i) * e.repr w j * e.repr (σ x (e j)) i
    ring
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hcoord i j)

end ComparisonTheorems.KashiwaraBasis
