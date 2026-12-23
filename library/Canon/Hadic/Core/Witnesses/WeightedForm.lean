/-
Witness for the tests of clasp forms and twist forms on a subalgebra that is not closed: the
clasp form of the subalgebra with a weighted topological basis.
-/
import Canon.Hadic.Core
import Canon.Hadic.Core.Witnesses.WeightedCore
import Canon.Lemmas.Hadic.ExpSeries

/-!
# The clasp form of a subalgebra that is not closed

Let `B = Hadic.weightedSubalgebra k w` be the subalgebra of the algebra `A` of the families of
power series indexed by `Option ι` that is spanned topologically by the unit and the families
`h^(w m) δ_m`, with its topological basis `e = Hadic.weightedBasis k w`, and let `τ` be an
involution of `ι`.

* `Hadic.seriesPairing k ι`: the pairing `(a, b) ↦ ∑ aᵢ bᵢ` of a family of power series with a
  family that tends to `0`;
* `Hadic.closureCoord k w z`: the coordinate at `h^(w z) δ_z` of an element of the closure of `B`
  in `A`, the power series `q` with `f (some z) = f none + h^(w z) q`;
* `Hadic.weightedForm k w τ`: the bilinear form on pairs `(x, y)` with `x` in the closure of `B`
  and `y` in `B` that sends `(∑ aᵢ e(τ i), ∑ bᵢ e(i))` to `∑ aᵢ bᵢ`.

When each value of the weight is taken finitely often, the form `Hadic.weightedForm k w τ` is
the clasp form of `B` for the families `e` and `e ∘ τ` (`Hadic.isClaspForm_weightedForm`).  For
the index type `ℕ × Bool`, the weight `(m, b) ↦ m + 1` and the exchange of `(m, false)` and
`(m, true)`, the family `Hadic.pairBalanced k`, which lies in the closure of `B` and not in `B`,
has the coefficients `1` at `none` and at the `(m, true)`, and `0` at the `(m, false)`
(`Hadic.hasSum_pairBalanced`).
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {ι : Type*}

section Pairing

/-- The products of a family of power series with a family that tends to `0` have their chosen
sum as a sum. -/
theorem hasSum_tsum_mul (a : ι → k⟦X⟧) {b : ι → k⟦X⟧} (hb : IsZeroConvergent k b) :
    HasSum k (fun i => a i * b i) (tsum k fun i => a i * b i) :=
  (hb.smul_left k a).hasSum_tsum k

/-- The pairing `(a, b) ↦ ∑ aᵢ bᵢ` of a family `a` of power series with a family `b` of power
series that tends to `0`; the sum converges in the `h`-adic topology. -/
noncomputable def seriesPairing (ι : Type*) :
    (ι → k⟦X⟧) →ₗ[k⟦X⟧] zeroConvergentSubmodule k ι k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧ :=
  LinearMap.mk₂ k⟦X⟧ (fun a b => tsum k fun i => a i * b.1 i)
    (fun a a' b => by
      have e : (fun i => (a + a') i * b.1 i) =
          (fun i => a i * b.1 i) + fun i => a' i * b.1 i := funext fun i => add_mul _ _ _
      rw [e]
      exact tsum_eq_of_hasSum k ((hasSum_tsum_mul k a b.2).add k (hasSum_tsum_mul k a' b.2)))
    (fun c a b => by
      have e : (fun i => (c • a) i * b.1 i) = c • fun i => a i * b.1 i :=
        funext fun i => mul_assoc _ _ _
      rw [e]
      exact tsum_eq_of_hasSum k ((hasSum_tsum_mul k a b.2).smul k c))
    (fun a b b' => by
      have e : (fun i => a i * (b + b').1 i) =
          (fun i => a i * b.1 i) + fun i => a i * b'.1 i := funext fun i => mul_add _ _ _
      rw [e]
      exact tsum_eq_of_hasSum k ((hasSum_tsum_mul k a b.2).add k (hasSum_tsum_mul k a b'.2)))
    (fun c a b => by
      have e : (fun i => a i * (c • b).1 i) = c • fun i => a i * b.1 i :=
        funext fun i => mul_left_comm _ _ _
      rw [e]
      exact tsum_eq_of_hasSum k ((hasSum_tsum_mul k a b.2).smul k c))

/-- The value of the pairing at `(a, b)` is the sum of the products `aᵢ bᵢ`. -/
theorem hasSum_seriesPairing (a : ι → k⟦X⟧) (b : zeroConvergentSubmodule k ι k⟦X⟧) :
    HasSum k (fun i => a i * b.1 i) (seriesPairing k ι a b) :=
  hasSum_tsum_mul k a b.2

end Pairing

section Closure

variable (w : ι → ℕ)

/-- In an element `f` of the closure of `weightedSubalgebra k w` in the algebra of all families,
the entry `f (some z)` differs from `f none` by a multiple of `h^(w z)`. -/
theorem exists_eq_add_of_mem_closure {f : Option ι → k⟦X⟧}
    (hf : f ∈ closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) (z : ι) :
    ∃ q : k⟦X⟧, f (some z) = f none + X ^ w z * q := by
  obtain ⟨g, ⟨b, -, hb⟩, y, hy⟩ := hf (w z)
  refine ⟨b z + (y (some z) - y none), ?_⟩
  have h1 : f (some z) - g (some z) = X ^ w z * y (some z) := congrFun hy (some z)
  have h0 : f none - g none = X ^ w z * y none := congrFun hy none
  have hg := hb z
  linear_combination h1 - h0 + hg

/-- The coordinate at `h^(w z) δ_z` of an element `f` of the closure of `weightedSubalgebra k w`:
the power series `q` with `f (some z) = f none + h^(w z) q`. -/
noncomputable def closureCoord (z : ι) :
    closure k (Subalgebra.toSubmodule (weightedSubalgebra k w)) →ₗ[k⟦X⟧] k⟦X⟧ where
  toFun f := (exists_eq_add_of_mem_closure k w f.2 z).choose
  map_add' f g := by
    have hf := (exists_eq_add_of_mem_closure k w f.2 z).choose_spec
    have hg := (exists_eq_add_of_mem_closure k w g.2 z).choose_spec
    have hfg := (exists_eq_add_of_mem_closure k w (f + g).2 z).choose_spec
    have e1 : ((f + g : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) :
        Option ι → k⟦X⟧) (some z) =
        (f : Option ι → k⟦X⟧) (some z) + (g : Option ι → k⟦X⟧) (some z) := rfl
    have e0 : ((f + g : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) :
        Option ι → k⟦X⟧) none =
        (f : Option ι → k⟦X⟧) none + (g : Option ι → k⟦X⟧) none := rfl
    refine X_pow_mul_cancel (k := w z) ?_
    linear_combination e1 - e0 + hf + hg - hfg
  map_smul' c f := by
    have hf := (exists_eq_add_of_mem_closure k w f.2 z).choose_spec
    have hcf := (exists_eq_add_of_mem_closure k w (c • f).2 z).choose_spec
    have e1 : ((c • f : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) :
        Option ι → k⟦X⟧) (some z) = c * (f : Option ι → k⟦X⟧) (some z) := rfl
    have e0 : ((c • f : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) :
        Option ι → k⟦X⟧) none = c * (f : Option ι → k⟦X⟧) none := rfl
    refine X_pow_mul_cancel (k := w z) ?_
    rw [RingHom.id_apply, smul_eq_mul]
    linear_combination e1 - e0 + c * hf - hcf

/-- The entry at `some z` of an element `f` of the closure of `weightedSubalgebra k w` is
`f none + h^(w z) q`, for the coordinate `q`. -/
theorem closure_apply_some (f : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w)))
    (z : ι) :
    (f : Option ι → k⟦X⟧) (some z) =
      (f : Option ι → k⟦X⟧) none + X ^ w z * closureCoord k w z f :=
  (exists_eq_add_of_mem_closure k w f.2 z).choose_spec

end Closure

section Basis

variable [DecidableEq ι] {w : ι → ℕ}

/-- When each value of the weight is taken finitely often, every combination `∑ aᵢ e(i)` of the
family `e = weightedBasis k w`, with arbitrary coefficients, converges in the algebra of all
families: its sum has the entry `a none` at `none` and `a none + h^(w z) a (some z)` at
`some z`. -/
theorem hasSum_smul_weightedBasis (hw : ∀ n, {i | w i < n}.Finite) (a : Option ι → k⟦X⟧) :
    HasSum k (fun i => a i • (weightedBasis k w i : Option ι → k⟦X⟧))
      (fun j => j.elim (a none) fun z => a none + X ^ w z * a (some z)) := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Option ι → k⟦X⟧) := isAdicComplete_pi X _
  obtain ⟨s, hs⟩ := ((isZeroConvergent_weightedBasis k hw).smul_left k a).exists_hasSum k
  have key : s = fun j => j.elim (a none) fun z => a none + X ^ w z * a (some z) := by
    funext j
    have hj := hs.map k (LinearMap.proj j : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
    cases j with
    | none =>
      have h2 := hasSum_of_eq_zero k
        (x := fun i => (LinearMap.proj none : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
          (a i • (weightedBasis k w i : Option ι → k⟦X⟧))) {none} fun i hi => by
          cases i with
          | none => exact absurd (Finset.mem_singleton_self _) hi
          | some m =>
            change a (some m) • (weightedBasis k w (some m) : Option ι → k⟦X⟧) none = 0
            rw [weightedBasis_some, Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero,
              smul_zero]
      have e : s none = _ := hj.unique k h2
      rw [e, Finset.sum_singleton]
      change a none • (weightedBasis k w none : Option ι → k⟦X⟧) none = a none
      rw [weightedBasis_none, Pi.one_apply, smul_eq_mul, mul_one]
    | some z =>
      have h2 := hasSum_of_eq_zero k
        (x := fun i => (LinearMap.proj (some z) : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
          (a i • (weightedBasis k w i : Option ι → k⟦X⟧))) {none, some z} fun i hi => by
          cases i with
          | none => exact absurd (Finset.mem_insert_self _ _) hi
          | some m =>
            have hm : m ≠ z := fun h => hi (by rw [h]; simp)
            change a (some m) • (weightedBasis k w (some m) : Option ι → k⟦X⟧) (some z) = 0
            rw [weightedBasis_some, Pi.smul_apply, Pi.single_eq_of_ne (by simpa using hm.symm),
              smul_zero, smul_zero]
      have e : s (some z) = _ := hj.unique k h2
      rw [e, Finset.sum_pair (by simp)]
      change a none • (weightedBasis k w none : Option ι → k⟦X⟧) (some z) +
        a (some z) • (weightedBasis k w (some z) : Option ι → k⟦X⟧) (some z) = _
      rw [weightedBasis_none, weightedBasis_some, Pi.one_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      exact congrArg _ (mul_comm _ _)
  rwa [key] at hs

/-- The same for the family `e ∘ τ`, reindexed by an involution `τ` of the index type with
`none` fixed: the combination `∑ aᵢ e(τ i)` has the entry `a none` at `none` and
`a none + h^(w z) a (some (τ z))` at `some z`. -/
theorem hasSum_smul_weightedBasis_comp {τ : ι → ι} (hτ : Function.Involutive τ)
    (hw : ∀ n, {i | w i < n}.Finite) (a : Option ι → k⟦X⟧) :
    HasSum k (fun i => a i • (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧))
      (fun j => j.elim (a none) fun z => a none + X ^ w z * a (some (τ z))) := by
  have h := (hasSum_smul_weightedBasis k hw fun j => a (Option.map τ j)).comp_equiv k
    (Equiv.optionCongr (hτ.toPerm τ))
  have e : ((fun i => a (Option.map τ i) • (weightedBasis k w i : Option ι → k⟦X⟧)) ∘
      Equiv.optionCongr (hτ.toPerm τ)) =
      fun i => a i • (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧) := by
    funext i
    cases i with
    | none => rfl
    | some z =>
      change a (some (τ (τ z))) • _ = a (some z) • _
      rw [hτ z]
      rfl
  rwa [e] at h

/-- The coefficients of a convergent combination `f = ∑ aᵢ e(τ i)` of the family `e ∘ τ` are
read off from the entries of `f`: `f none = a none` and
`f (some z) = a none + h^(w z) a (some (τ z))`. -/
theorem eq_of_hasSum_smul_weightedBasis_comp {τ : ι → ι} (hτ : Function.Involutive τ)
    (hw : ∀ n, {i | w i < n}.Finite) {a : Option ι → k⟦X⟧} {f : Option ι → k⟦X⟧}
    (h : HasSum k (fun i => a i • (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧)) f) :
    f none = a none ∧ ∀ z, f (some z) = a none + X ^ w z * a (some (τ z)) := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Option ι → k⟦X⟧) := isAdicComplete_pi X _
  rw [h.unique k (hasSum_smul_weightedBasis_comp k hτ hw a)]
  exact ⟨rfl, fun z => rfl⟩

end Basis

section Form

variable (w : ι → ℕ) (τ : ι → ι)

/-- The coefficients of an element `x` of the closure of `weightedSubalgebra k w` in the family
`e ∘ τ`, for `e = weightedBasis k w`: the entry `x none` at `none`, and at `some z` the
coordinate of `x` at `h^(w (τ z)) δ_(τ z)`. -/
noncomputable def closureCoords :
    closure k (Subalgebra.toSubmodule (weightedSubalgebra k w)) →ₗ[k⟦X⟧] (Option ι → k⟦X⟧) :=
  LinearMap.pi fun i => i.elim
    ((LinearMap.proj none : (Option ι → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) ∘ₗ
      (closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))).subtype)
    fun z => closureCoord k w (τ z)

/-- The bilinear form on pairs `(x, y)`, with `x` in the closure of `weightedSubalgebra k w` in
the algebra of all families and `y` in the subalgebra, that sends `(∑ aᵢ e(τ i), ∑ bᵢ e(i))` to
`∑ aᵢ bᵢ`, for the family `e = weightedBasis k w`: the sum of the products of the coefficients
of `x` in the family `e ∘ τ` with the coordinates of `y` in the topological basis `e`, which
tend to `0`. -/
noncomputable def weightedForm :
    closure k (Subalgebra.toSubmodule (weightedSubalgebra k w)) →ₗ[k⟦X⟧]
      weightedSubalgebra k w →ₗ[k⟦X⟧] k⟦X⟧ :=
  (seriesPairing k (Option ι)).compl₁₂ (closureCoords k w τ) (weightedEquiv k w).symm.toLinearMap

variable [DecidableEq ι] {w τ}

/-- An element `x` of the closure of `weightedSubalgebra k w` is the sum of the family `e ∘ τ`
with its coefficients `closureCoords k w τ x`, when `τ` is an involution and each value of the
weight is taken finitely often. -/
theorem hasSum_closureCoords_smul (hτ : Function.Involutive τ) (hw : ∀ n, {i | w i < n}.Finite)
    (x : closure k (Subalgebra.toSubmodule (weightedSubalgebra k w))) :
    HasSum k (fun i => closureCoords k w τ x i •
      (weightedBasis k w (Option.map τ i) : Option ι → k⟦X⟧)) (x : Option ι → k⟦X⟧) := by
  have h := hasSum_smul_weightedBasis_comp k hτ hw (closureCoords k w τ x)
  have e : (fun j : Option ι => j.elim (closureCoords k w τ x none)
      fun z => closureCoords k w τ x none + X ^ w z * closureCoords k w τ x (some (τ z))) =
      (x : Option ι → k⟦X⟧) := by
    funext j
    cases j with
    | none => rfl
    | some z =>
      change (x : Option ι → k⟦X⟧) none + X ^ w z * closureCoord k w (τ (τ z)) x = _
      rw [hτ z, ← closure_apply_some]
  rwa [e] at h

/-- When `τ` is an involution and each value of the weight is taken finitely often, the form
`weightedForm k w τ` is the clasp form of `weightedSubalgebra k w` for the families
`e = weightedBasis k w` and `e ∘ τ`. -/
theorem isClaspForm_weightedForm (hτ : Function.Involutive τ) (hw : ∀ n, {i | w i < n}.Finite) :
    IsClaspForm k (weightedSubalgebra k w) (weightedBasis k w)
      (fun i => weightedBasis k w (Option.map τ i)) (weightedForm k w τ) := by
  refine ⟨fun x a y b ha hb0 hb => ?_,
    fun x => ⟨closureCoords k w τ x, hasSum_closureCoords_smul k hτ hw x⟩⟩
  obtain ⟨hx0, hx1⟩ := eq_of_hasSum_smul_weightedBasis_comp k hτ hw ha
  have hax : a = closureCoords k w τ x := by
    funext i
    cases i with
    | none => exact hx0.symm
    | some z =>
      change a (some z) = closureCoord k w (τ z) x
      have h1 : (x : Option ι → k⟦X⟧) (some (τ z)) =
          a none + X ^ w (τ z) * a (some (τ (τ z))) := hx1 (τ z)
      rw [hτ z] at h1
      have h2 := closure_apply_some k w x (τ z)
      have h0 : (x : Option ι → k⟦X⟧) none = a none := hx0
      refine X_pow_mul_cancel (k := w (τ z)) ?_
      linear_combination h2 - h1 + h0
  have hb' : HasSum k (fun i => b i • (weightedBasis k w i : Option ι → k⟦X⟧))
      (y : Option ι → k⟦X⟧) := hb.map k (weightedSubalgebra k w).val.toLinearMap
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Option ι → k⟦X⟧) := isAdicComplete_pi X _
  have hy := hb'.unique k (hasSum_smul_weightedBasis k hw b)
  have hy0 : (y : Option ι → k⟦X⟧) none = b none := congrFun hy none
  have hy1 : ∀ z, (y : Option ι → k⟦X⟧) (some z) = b none + X ^ w z * b (some z) :=
    fun z => congrFun hy (some z)
  have hby : b = ((weightedEquiv k w).symm y).1 := by
    funext i
    cases i with
    | none =>
      have e : weightedMap k w ((weightedEquiv k w).symm y) = y :=
        (weightedEquiv k w).apply_symm_apply y
      have h0 := weightedMap_apply_none k w ((weightedEquiv k w).symm y)
      rw [e] at h0
      exact hy0.symm.trans h0
    | some z =>
      change b (some z) = weightedCoord k w z y
      have h1 := weightedSubalgebra_apply_some k w y z
      have h2 := hy1 z
      refine X_pow_mul_cancel (k := w z) ?_
      linear_combination h1 - h2 + hy0
  rw [hax, hby]
  exact hasSum_seriesPairing k _ _

end Form

section Pair

/-- The family `pairBalanced k = 1 + ∑ h^(m + 1) δ_(m, false)` in the basis reindexed by
`pairSwap`: it is the sum of the unit and of the members `h^(m + 1) δ_(m, false)`, which stand
at the indices `(m, true)` of the reindexed family, with the coefficient `1` each.  The sum
converges in the algebra of all families, and its coefficients do not tend to `0`. -/
theorem hasSum_pairBalanced :
    HasSum k (fun i : Option (ℕ × Bool) => (i.elim 1 fun x => if x.2 then 1 else 0 : k⟦X⟧) •
        (weightedBasis k (fun x : ℕ × Bool => x.1 + 1) (Option.map pairSwap i) :
          Option (ℕ × Bool) → k⟦X⟧)) (pairBalanced k) := by
  have h := hasSum_smul_weightedBasis_comp k (w := fun x : ℕ × Bool => x.1 + 1)
    pairSwap_involutive finite_pair_succ_lt
    (fun i : Option (ℕ × Bool) => (i.elim 1 fun x => if x.2 then 1 else 0 : k⟦X⟧))
  have e : (fun j : Option (ℕ × Bool) => j.elim (1 : k⟦X⟧) fun z =>
      1 + X ^ (z.1 + 1) * (if (pairSwap z).2 then 1 else 0 : k⟦X⟧)) = pairBalanced k := by
    funext j
    cases j with
    | none => rfl
    | some z =>
      obtain ⟨m, b⟩ := z
      cases b <;> simp [pairBalanced, pairSwap]
  rw [← e]
  exact h

end Pair

end Hadic
