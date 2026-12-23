/-
Witnesses for the tests of presentations of the clasp element by infinite families: a subalgebra
of an algebra of families of power series with a weighted topological basis, and a two-tensor.
-/
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.Completion
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.WeightedFamily
import Canon.Lemmas.Hadic.ExpSeries

/-!
# A subalgebra with a weighted topological basis

In the algebra `Option ι → k⟦X⟧` of the families of power series indexed by `Option ι`, with the
pointwise operations, and for a weight `w : ι → ℕ`:

* `Hadic.weightedSubalgebra k w`: the subalgebra of the families `f` with
  `f (some n) = f none + h^(w n) b n` for a family `b` that tends to `0`;
* `Hadic.weightedBasis k w`: the family of its elements formed by the unit and the families
  `h^(w m) δ_m`, where `δ_m` has the entry `1` at `some m` and `0` elsewhere.

The family is a topological basis of the subalgebra (`Hadic.isTopologicalBasis_weightedBasis`).
It tends to `0` in the algebra of all families when the weight tends to infinity
(`Hadic.isZeroConvergent_weightedBasis`), and does not for the weight `0`
(`Hadic.not_isZeroConvergent_weightedBasis_zero`); without the unit it is not a topological
basis (`Hadic.not_isTopologicalBasis_weightedBasis_some`).

For the index type `ℕ × Bool` and the weight `(m, b) ↦ m + 1`:

* `Hadic.pairSwap`: the involution that exchanges `(m, false)` and `(m, true)`;
* `Hadic.pairRMatrix k`: the two-tensor `R = 1 + ∑ h^(2 (m + 1)) • δ_(m, false) ⊗̂ δ_(m, true)`.

Then `R₂₁ R` is the sum of the tensors `e(i) ⊗̂ e(τ i)` over the weighted basis `e`, where `τ` is
the involution (`Hadic.hasSum_tmul_weightedBasis_pair`).
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {ι : Type*}

/-- The subalgebra of the families `f` of power series indexed by `Option ι` in which the
entries `f (some n)` differ from `f none` by `h^(w n) b n`, for a family `b` of power series
that tends to `0`. -/
def weightedSubalgebra (w : ι → ℕ) : Subalgebra k⟦X⟧ (Option ι → k⟦X⟧) where
  carrier := {f | ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧
    ∀ n, f (some n) = f none + X ^ w n * b n}
  mul_mem' := weighted_mul_mem k w
  add_mem' := weighted_add_mem k w
  algebraMap_mem' := weighted_algebraMap_mem k w

/-- The family `h^(w m) δ_m`, with the entry `h^(w m)` at `some m` and `0` elsewhere, lies in
`weightedSubalgebra k w`. -/
theorem smul_single_mem_weightedSubalgebra [DecidableEq ι] (w : ι → ℕ) (m : ι) :
    (X ^ w m : k⟦X⟧) • (Pi.single (some m) 1 : Option ι → k⟦X⟧) ∈ weightedSubalgebra k w := by
  refine ⟨Pi.single m 1, isZeroConvergent_of_eq_zero k {m} fun j hj => ?_, fun n => ?_⟩
  · rw [Pi.single_apply, if_neg (by simpa using hj)]
  · have h0 : (Pi.single (some m) 1 : Option ι → k⟦X⟧) none = 0 :=
      Pi.single_eq_of_ne (by simp) 1
    rw [Pi.smul_apply, Pi.smul_apply, h0, smul_zero, zero_add, smul_eq_mul]
    by_cases h : n = m
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by simpa using h), Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- The family `e` of elements of `weightedSubalgebra k w` with `e none = 1`, the unit, and
`e (some m) = h^(w m) δ_m`, where `δ_m` has the entry `1` at `some m` and `0` elsewhere. -/
noncomputable def weightedBasis [DecidableEq ι] (w : ι → ℕ) : Option ι → weightedSubalgebra k w
  | none => 1
  | some m => ⟨(X ^ w m : k⟦X⟧) • Pi.single (some m) 1, smul_single_mem_weightedSubalgebra k w m⟩

/-- The involution of `ℕ × Bool` that exchanges `(m, false)` and `(m, true)`. -/
def pairSwap (x : ℕ × Bool) : ℕ × Bool := (x.1, !x.2)

/-- The family of power series with the entry `h^(2 (m + 1))` at `(m, false)` and `0` at
`(m, true)`. -/
noncomputable def pairCoeff (x : ℕ × Bool) : k⟦X⟧ := if x.2 then 0 else X ^ (2 * (x.1 + 1))

/-- The two-tensor `R = 1 + ∑ h^(2 (m + 1)) • δ_(m, false) ⊗̂ δ_(m, true)` in the completed tensor
square of the algebra of the families of power series indexed by `Option (ℕ × Bool)`: the sum
is over all pairs `x = (m, b)`, with the coefficient `pairCoeff k x` on `δ_x ⊗̂ δ_(pairSwap x)`,
and converges in the `h`-adic topology. -/
noncomputable def pairRMatrix :
    completedTensor k (Option (ℕ × Bool) → k⟦X⟧) (Option (ℕ × Bool) → k⟦X⟧) :=
  1 + tsum k fun x : ℕ × Bool =>
    pairCoeff k x • tmul k (Pi.single (some x) 1) (Pi.single (some (pairSwap x)) 1)

/-- The linear map from the `0`-convergent families of power series indexed by `Option ι` to the
subalgebra `weightedSubalgebra k w`: the family `a` goes to the family with entry `a none` at
`none` and `a none + h^(w n) a (some n)` at `some n`. -/
noncomputable def weightedMap (w : ι → ℕ) :
    zeroConvergentSubmodule k (Option ι) k⟦X⟧ →ₗ[k⟦X⟧] weightedSubalgebra k w where
  toFun a := ⟨fun i => i.elim (a.1 none) fun n => a.1 none + X ^ w n * a.1 (some n),
    fun n => a.1 (some n), a.2.comp_injective k (Option.some_injective ι), fun _ => rfl⟩
  map_add' a a' := Subtype.ext (funext fun i => by
    cases i with
    | none => rfl
    | some n =>
      change (a.1 + a'.1) none + X ^ w n * (a.1 + a'.1) (some n) =
        a.1 none + X ^ w n * a.1 (some n) + (a'.1 none + X ^ w n * a'.1 (some n))
      rw [Pi.add_apply, Pi.add_apply]
      ring)
  map_smul' r a := Subtype.ext (funext fun i => by
    cases i with
    | none => rfl
    | some n =>
      change (r • a.1) none + X ^ w n * (r • a.1) (some n) =
        r * (a.1 none + X ^ w n * a.1 (some n))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring)

/-- The entry at `none` of the image of a family under `weightedMap`. -/
theorem weightedMap_apply_none (w : ι → ℕ) (a : zeroConvergentSubmodule k (Option ι) k⟦X⟧) :
    (weightedMap k w a : Option ι → k⟦X⟧) none = a.1 none :=
  rfl

/-- The entry at `some n` of the image of a family under `weightedMap`. -/
theorem weightedMap_apply_some (w : ι → ℕ) (a : zeroConvergentSubmodule k (Option ι) k⟦X⟧)
    (n : ι) :
    (weightedMap k w a : Option ι → k⟦X⟧) (some n) = a.1 none + X ^ w n * a.1 (some n) :=
  rfl

/-- The map `weightedMap` is bijective: `X ^ w n` is not a zero divisor, and the families in
the subalgebra are those of the stated form. -/
theorem weightedMap_bijective (w : ι → ℕ) : Function.Bijective (weightedMap k w) := by
  constructor
  · intro a a' h
    have h0 : a.1 none = a'.1 none := congrFun (congrArg Subtype.val h) none
    refine Subtype.ext (funext fun i => ?_)
    cases i with
    | none => exact h0
    | some n =>
      have h1 : a.1 none + X ^ w n * a.1 (some n) = a'.1 none + X ^ w n * a'.1 (some n) :=
        congrFun (congrArg Subtype.val h) (some n)
      rw [h0] at h1
      exact X_pow_mul_cancel (add_left_cancel h1)
  · rintro ⟨f, b, hb, hf⟩
    refine ⟨⟨fun i => i.elim (f none) b, isZeroConvergent_option k hb⟩,
      Subtype.ext (funext fun i => ?_)⟩
    cases i with
    | none => rfl
    | some n => exact (hf n).symm

/-- The subalgebra `weightedSubalgebra k w` is isomorphic, as a module, to the module of the
`0`-convergent families of power series indexed by `Option ι`. -/
noncomputable def weightedEquiv (w : ι → ℕ) :
    zeroConvergentSubmodule k (Option ι) k⟦X⟧ ≃ₗ[k⟦X⟧] weightedSubalgebra k w :=
  LinearEquiv.ofBijective (weightedMap k w) (weightedMap_bijective k w)

/-- The member `e none` of the family `weightedBasis k w` is the unit. -/
theorem weightedBasis_none [DecidableEq ι] (w : ι → ℕ) :
    (weightedBasis k w none : Option ι → k⟦X⟧) = 1 :=
  rfl

/-- The member `e (some m)` of the family `weightedBasis k w` is `h^(w m) δ_m`. -/
theorem weightedBasis_some [DecidableEq ι] (w : ι → ℕ) (m : ι) :
    (weightedBasis k w (some m) : Option ι → k⟦X⟧) =
      (X ^ w m : k⟦X⟧) • (Pi.single (some m) 1 : Option ι → k⟦X⟧) :=
  rfl

/-- The isomorphism `weightedEquiv k w` sends the family with the entry `1` at `i` and `0`
elsewhere to the member `e i` of the family `weightedBasis k w`. -/
theorem weightedEquiv_single [DecidableEq ι] (w : ι → ℕ) (i : Option ι)
    (h : IsZeroConvergent k (Pi.single i 1 : Option ι → k⟦X⟧)) :
    weightedEquiv k w ⟨Pi.single i 1, h⟩ = weightedBasis k w i := by
  refine Subtype.ext (funext fun j => ?_)
  cases i with
  | none =>
    rw [weightedBasis_none]
    cases j with
    | none => exact Pi.single_eq_same (M := fun _ : Option ι => k⟦X⟧) none 1
    | some n =>
      change (Pi.single none 1 : Option ι → k⟦X⟧) none +
        X ^ w n * (Pi.single none 1 : Option ι → k⟦X⟧) (some n) = 1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp), mul_zero, add_zero]
  | some m =>
    rw [weightedBasis_some]
    cases j with
    | none =>
      change (Pi.single (some m) 1 : Option ι → k⟦X⟧) none = _
      rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero]
    | some n =>
      change (Pi.single (some m) 1 : Option ι → k⟦X⟧) none +
        X ^ w n * (Pi.single (some m) 1 : Option ι → k⟦X⟧) (some n) = _
      rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp), zero_add, smul_eq_mul]
      by_cases h : n = m
      · rw [h]
      · rw [Pi.single_eq_of_ne (by simpa using h), mul_zero, mul_zero]

/-- The family `weightedBasis k w` is a topological basis of `weightedSubalgebra k w`. -/
theorem isTopologicalBasis_weightedBasis [DecidableEq ι] (w : ι → ℕ) :
    IsTopologicalBasis k (weightedBasis k w) :=
  (congrArg (IsTopologicalBasis k) (funext fun i => weightedEquiv_single k w i _)).mp
    ((isTopologicalBasis_delta k (Option ι)).map_equiv k (weightedEquiv k w))

/-- The family `weightedBasis k w`, reindexed by an involution `τ` of the index type, with
`none` fixed, is a topological basis of `weightedSubalgebra k w`. -/
theorem isTopologicalBasis_weightedBasis_comp [DecidableEq ι] (w : ι → ℕ) {τ : ι → ι}
    (hτ : Function.Involutive τ) :
    IsTopologicalBasis k fun i => weightedBasis k w (Option.map τ i) :=
  (isTopologicalBasis_weightedBasis k w).comp_equiv k (Equiv.optionCongr (hτ.toPerm τ))

/-- When the weight `w` tends to infinity, in the sense that each of its values is taken at
finitely many indices only, the family `weightedBasis k w` tends to `0` in the algebra of all
families of power series. -/
theorem isZeroConvergent_weightedBasis [DecidableEq ι] {w : ι → ℕ}
    (hw : ∀ n, {i | w i < n}.Finite) :
    IsZeroConvergent k fun i => (weightedBasis k w i : Option ι → k⟦X⟧) := by
  refine isZeroConvergent_option k ((isZeroConvergent_iff k).2 fun n => ⟨(hw n).toFinset,
    fun m hm => ⟨(X ^ (w m - n) : k⟦X⟧) • (Pi.single (some m) 1 : Option ι → k⟦X⟧), ?_⟩⟩)
  have h : n ≤ w m := not_lt.1 fun h => hm ((hw n).mem_toFinset.2 h)
  rw [weightedBasis_some, smul_smul, ← pow_add, Nat.add_sub_cancel' h]

/-- For the weight `0`, the family `weightedBasis k 0`, the unit and the `δ_m`, does not tend
to `0` in the algebra of all families of power series: no `δ_m` is a multiple of `h`. -/
theorem not_isZeroConvergent_weightedBasis_zero [DecidableEq ι] [Infinite ι] [Nontrivial k] :
    ¬ IsZeroConvergent k fun i => (weightedBasis k (0 : ι → ℕ) i : Option ι → k⟦X⟧) := by
  intro h
  refine Set.infinite_range_of_injective (Option.some_injective ι) ((h 1).subset ?_)
  rintro _ ⟨m, rfl⟩ ⟨y, hy⟩
  have h1 : (weightedBasis k (0 : ι → ℕ) (some m) : Option ι → k⟦X⟧) (some m) =
      ((X ^ 1 : k⟦X⟧) • y) (some m) := congrFun hy (some m)
  rw [weightedBasis_some, Pi.zero_apply, pow_zero, one_smul, Pi.single_eq_same, pow_one,
    Pi.smul_apply, smul_eq_mul] at h1
  have h2 := congrArg (PowerSeries.constantCoeff (R := k)) h1
  rw [map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h2
  exact one_ne_zero h2

/-- Without the unit, the family of the `h^(w m) δ_m` is not a topological basis of
`weightedSubalgebra k w`: every convergent combination of it vanishes at `none`, and the unit
does not. -/
theorem not_isTopologicalBasis_weightedBasis_some [DecidableEq ι] [Nontrivial k] (w : ι → ℕ) :
    ¬ IsTopologicalBasis k fun m : ι => weightedBasis k w (some m) := by
  intro h
  obtain ⟨a, ⟨-, ha⟩, -⟩ := h.existsUnique_coord 1
  have h1 := ha.map k ((LinearMap.proj none : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
    (weightedSubalgebra k w).val.toLinearMap)
  have h2 : (fun m => ((LinearMap.proj none : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
      (weightedSubalgebra k w).val.toLinearMap) (a m • weightedBasis k w (some m))) = 0 := by
    funext m
    change a m • (weightedBasis k w (some m) : Option ι → k⟦X⟧) none = 0
    rw [weightedBasis_some, Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero, smul_zero]
  rw [h2] at h1
  exact zero_ne_one ((hasSum_zero k).unique k h1)

section Clasp

variable [DecidableEq ι] {τ : ι → ι} {t : ι → k⟦X⟧}
  {D : completedTensor k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧)}

/-- Let `τ` be an involution of the index type that preserves the weight `w`, and `t` a family
of power series with `t (τ n) t n = 0` and `t (τ n) + t n = h^(2 w n)`.  For the two-tensor
`R = 1 + D`, where `D = ∑ t n • δ_n ⊗̂ δ_(τ n)`, the element `R₂₁ R` is the sum of the tensors
`e(i) ⊗̂ e(τ i)` over the family `e = weightedBasis k w`, where `τ none = none`: here
`R₂₁ R = 1 + D₂₁ + D`, the product `D₂₁ D` being `0`. -/
theorem hasSum_tmul_weightedBasis {w : ι → ℕ} (hτ : Function.Involutive τ)
    (hw : ∀ n, w (τ n) = w n) (h0 : ∀ n, t (τ n) * t n = 0)
    (h1 : ∀ n, t (τ n) + t n = X ^ (2 * w n))
    (hD : HasSum k (fun n => t n • unitTensor k (some n) (some (τ n))) D) :
    HasSum k (fun i => tmul k (weightedBasis k w i : Option ι → k⟦X⟧)
        (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧))
      (completionLinearMap k (TensorProduct.map LinearMap.id LinearMap.id)
        (completedTensorComm k _ _ (1 + D) * (1 + D))) := by
  have hW : completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) (1 + D) * (1 + D) =
      1 + (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D + D) := by
    have e1 : completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) (1 + D) =
        1 + completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D :=
      (map_add _ _ _).trans (congrArg (· + _) (map_one _))
    exact (congrArg (· * (1 + D)) e1).trans
      (one_add_mul_one_add (completedTensorComm_mul_self_eq_zero k h0 hD))
  have hC : HasSum k (fun n => t (τ n) • unitTensor k (some n) (some (τ n)))
      (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D) := by
    have h2 := (hasSum_comm_unitTensor k hD).comp_equiv k (hτ.toPerm τ)
    have e : (fun n => t n • unitTensor k (some (τ n)) (some n)) ∘ hτ.toPerm τ =
        fun n => t (τ n) • unitTensor k (some n) (some (τ n)) := by
      funext n
      rw [Function.comp_apply, Function.Involutive.coe_toPerm, hτ n]
    rw [e] at h2
    exact h2
  have hsum := hC.add k hD
  have e3 : ((fun n => t (τ n) • unitTensor k (some n) (some (τ n))) +
      fun n => t n • unitTensor k (some n) (some (τ n))) =
      fun n => tmul k (weightedBasis k w (some n) : Option ι → k⟦X⟧)
        (weightedBasis k w (Option.map τ (some n)) : Option ι → k⟦X⟧) := by
    funext n
    rw [Pi.add_apply, ← add_smul, h1, Option.map_some, weightedBasis_some, weightedBasis_some,
      smul_tmul, tmul_smul, smul_smul, hw, ← pow_add, two_mul, unitTensor]
  rw [e3] at hsum
  have hopt := HasSum.option k (x := fun i => tmul k (weightedBasis k w i : Option ι → k⟦X⟧)
    (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧)) hsum
  have hone : tmul k (weightedBasis k w none : Option ι → k⟦X⟧)
      (weightedBasis k w (Option.map τ none) : Option ι → k⟦X⟧) = 1 := by
    rw [Option.map_none, weightedBasis_none, tmul_one_one]
  have hid : completionLinearMap k (TensorProduct.map
      (LinearMap.id : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] (Option ι → k⟦X⟧))
      (LinearMap.id : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] (Option ι → k⟦X⟧))) = LinearMap.id := by
    rw [TensorProduct.map_id, completionLinearMap_id]
  have hfin : completionLinearMap k (TensorProduct.map
      (LinearMap.id : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] (Option ι → k⟦X⟧))
      (LinearMap.id : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] (Option ι → k⟦X⟧)))
      (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) (1 + D) * (1 + D)) =
      tmul k (weightedBasis k w none : Option ι → k⟦X⟧)
          (weightedBasis k w (Option.map τ none) : Option ι → k⟦X⟧) +
        (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D + D) :=
    (LinearMap.congr_fun hid _).trans (hW.trans (congrArg (· + _) hone.symm))
  exact (congrArg (HasSum k fun i => tmul k (weightedBasis k w i : Option ι → k⟦X⟧)
    (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧)) hfin).mpr hopt

end Clasp

section Pair

/-- The exchange of `(m, false)` and `(m, true)` is an involution. -/
theorem pairSwap_involutive : Function.Involutive pairSwap := fun x =>
  Prod.ext rfl (Bool.not_not x.2)

/-- Of the two entries of `pairCoeff` at `(m, false)` and `(m, true)`, one is `0`. -/
theorem pairCoeff_pairSwap_mul (x : ℕ × Bool) : pairCoeff k (pairSwap x) * pairCoeff k x = 0 := by
  obtain ⟨m, b⟩ := x
  cases b
  · exact zero_mul _
  · exact mul_zero _

/-- The two entries of `pairCoeff` at `(m, false)` and `(m, true)` add up to `h^(2 (m + 1))`. -/
theorem pairCoeff_pairSwap_add (x : ℕ × Bool) :
    pairCoeff k (pairSwap x) + pairCoeff k x = X ^ (2 * (x.1 + 1)) := by
  obtain ⟨m, b⟩ := x
  cases b
  · exact zero_add _
  · exact add_zero _

/-- Only finitely many pairs `(m, b)` have a weight `m + 1` below a given bound. -/
theorem finite_pair_succ_lt (n : ℕ) : {x : ℕ × Bool | x.1 + 1 < n}.Finite :=
  ((Finset.range n ×ˢ (Finset.univ : Finset Bool)).finite_toSet).subset fun _ hx =>
    Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2
      (lt_trans (Nat.lt_succ_self _) hx), Finset.mem_univ _⟩)

/-- The family `pairCoeff` tends to `0`. -/
theorem isZeroConvergent_pairCoeff : IsZeroConvergent k (pairCoeff k) := by
  refine (isZeroConvergent_iff k).2 fun n => ⟨(finite_pair_succ_lt n).toFinset, fun x hx => ?_⟩
  have h : n ≤ x.1 + 1 := not_lt.1 fun h => hx ((finite_pair_succ_lt n).mem_toFinset.2 h)
  obtain ⟨m, b⟩ := x
  cases b
  · refine ⟨X ^ (2 * (m + 1) - n), ?_⟩
    change (X : k⟦X⟧) ^ (2 * (m + 1)) = X ^ n • X ^ (2 * (m + 1) - n)
    rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (h.trans (Nat.le_mul_of_pos_left _ two_pos))]
  · exact ⟨0, (smul_zero _).symm⟩

/-- The sum in the definition of `pairRMatrix` converges. -/
theorem hasSum_pairCoeff_smul :
    HasSum k (fun x : ℕ × Bool => pairCoeff k x • unitTensor k (some x) (some (pairSwap x)))
      (tsum k fun x : ℕ × Bool =>
        pairCoeff k x • unitTensor k (some x) (some (pairSwap x))) := by
  have h := ((isZeroConvergent_pairCoeff k).smul_right k
    fun x => unitTensor k (some x) (some (pairSwap x))).exists_hasSum k
  obtain ⟨s, hs⟩ := h
  rw [tsum_eq_of_hasSum k hs]
  exact hs

/-- For the two-tensor `R = pairRMatrix k`, the element `R₂₁ R` is the sum of the tensors
`e(i) ⊗̂ e(τ i)` over the family `e` of the unit and the families `h^(m + 1) δ_(m, b)`, where
`τ` exchanges `(m, false)` and `(m, true)`. -/
theorem hasSum_tmul_weightedBasis_pair :
    HasSum k (fun i => tmul k
        (weightedBasis k (fun x : ℕ × Bool => x.1 + 1) i : Option (ℕ × Bool) → k⟦X⟧)
        (weightedBasis k (fun x : ℕ × Bool => x.1 + 1) (Option.map pairSwap i) :
          Option (ℕ × Bool) → k⟦X⟧))
      (completionLinearMap k (TensorProduct.map LinearMap.id LinearMap.id)
        (completedTensorComm k _ _ (pairRMatrix k) * pairRMatrix k)) :=
  hasSum_tmul_weightedBasis k pairSwap_involutive (fun _ => rfl) (pairCoeff_pairSwap_mul k)
    (pairCoeff_pairSwap_add k) (hasSum_pairCoeff_smul k)

end Pair

end Hadic
