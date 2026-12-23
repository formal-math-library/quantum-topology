/-
Witnesses for the tests of core subalgebras that are not closed: an element of the closure of
the subalgebra with a weighted topological basis that is not in it, a two-tensor in the closure
of the span of its tensors that is not in its completed tensor square, and a coproduct.
-/
import Canon.Hadic.Core.Witnesses.WeightedBasis
import Canon.Hadic.Convergent.Sanity

/-!
# A subalgebra that is not closed

Let `A` be the algebra of the families of power series indexed by `Option (ℕ × Bool)`, and `B`
its subalgebra `Hadic.weightedSubalgebra k fun x => x.1 + 1`, spanned topologically by the unit
and the families `h^(m + 1) δ_(m, b)`.  The subalgebra `B` is not closed in `A` for the `h`-adic
topology:

* `Hadic.pairBalanced k`: the family `1 + ∑ h^(m + 1) δ_(m, false)`, which lies in the closure of
  `B` (`Hadic.pairBalanced_mem_closure`) and not in `B` (`Hadic.pairBalanced_notMem`): its
  coordinates in the topological basis of `B` would all be `1`;
* `Hadic.pairRMatrix k`, the two-tensor `1 + ∑ h^(2 (m + 1)) • δ_(m, false) ⊗̂ δ_(m, true)`, lies in
  the closure of the span of the tensors of elements of `B`
  (`Hadic.pairRMatrix_mem_closure`) and not in the completed tensor square `B ⊗̂ B`, seen in
  `A ⊗̂ A` (`Hadic.pairRMatrix_notMem_range`): its coordinates at the tensors of
  `h^(m + 1) δ_(m, false)` and `h^(m + 1) δ_(m, true)` would all be `1`;
* `Hadic.pairComul k`: the algebra map `a ↦ a(none) • 1 ⊗̂ 1` from `A` to `A ⊗̂ A`.
-/

open PowerSeries

namespace Hadic

open ConvergentSanity

variable (k : Type*) [CommRing k]

/-- The algebra of the families of power series indexed by `Option (ℕ × Bool)` is separated and
complete. -/
theorem isAdicComplete_optionPair :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Option (ℕ × Bool) → k⟦X⟧) :=
  isAdicComplete_pi X _

/-- The family `1 + ∑ h^(m + 1) δ_(m, false)` of power series indexed by `Option (ℕ × Bool)`: the
entry `1 + h^(m + 1)` at `(m, false)` and `1` elsewhere. -/
noncomputable def pairBalanced : Option (ℕ × Bool) → k⟦X⟧
  | none => 1
  | some x => if x.2 then 1 else 1 + X ^ (x.1 + 1)

/-- The family `pairBalanced k` lies in the closure of the subalgebra spanned topologically by
the unit and the families `h^(m + 1) δ_(m, b)`: up to a multiple of `h^n` it is the finite sum
`1 + ∑_{m + 1 < n} h^(m + 1) δ_(m, false)`. -/
theorem pairBalanced_mem_closure :
    pairBalanced k ∈ closure k (Subalgebra.toSubmodule
      (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1)) := by
  intro n
  refine ⟨fun i => i.elim 1 fun x => if x.2 then 1 else
      if x.1 + 1 < n then 1 + X ^ (x.1 + 1) else 1, ?_,
    fun i => i.elim 0 fun x => if x.2 then 0 else
      if x.1 + 1 < n then 0 else X ^ (x.1 + 1 - n), ?_⟩
  · refine ⟨fun x => if x.2 then 0 else if x.1 + 1 < n then 1 else 0,
      isZeroConvergent_of_eq_zero k (finite_pair_succ_lt n).toFinset fun x hx => ?_, fun x => ?_⟩
    · have h : ¬ x.1 + 1 < n := fun h => hx ((finite_pair_succ_lt n).mem_toFinset.2 h)
      simp [h]
    · obtain ⟨m, b⟩ := x
      cases b
      · by_cases h : m + 1 < n <;> simp [h]
      · simp
  · funext i
    cases i with
    | none => simp [pairBalanced]
    | some x =>
      obtain ⟨m, b⟩ := x
      cases b
      · by_cases h : m + 1 < n
        · simp [pairBalanced, h]
        · simp only [pairBalanced, Pi.sub_apply, Pi.smul_apply, Option.elim_some, h,
            Bool.false_eq_true, if_false, smul_eq_mul]
          rw [add_sub_cancel_left, ← pow_add, Nat.add_sub_cancel' (not_lt.1 h)]
      · simp [pairBalanced]

/-- The family `pairBalanced k` does not lie in the subalgebra spanned topologically by the unit
and the families `h^(m + 1) δ_(m, b)`: its coordinates at the `h^(m + 1) δ_(m, false)` would all
be `1`, and do not tend to `0`. -/
theorem pairBalanced_notMem [Nontrivial k] :
    pairBalanced k ∉ weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1 := by
  rintro ⟨b, hb, hf⟩
  have hb1 : ∀ m : ℕ, b (m, false) = 1 := fun m => by
    have h : (1 : k⟦X⟧) + X ^ (m + 1) = 1 + X ^ (m + 1) * b (m, false) := hf (m, false)
    have h' : (X : k⟦X⟧) ^ (m + 1) * b (m, false) = X ^ (m + 1) * 1 := by
      rw [mul_one]
      exact (add_left_cancel h).symm
    exact X_pow_mul_cancel h'
  refine Set.infinite_range_of_injective (f := fun m : ℕ => ((m, false) : ℕ × Bool))
    (fun m m' h => congrArg Prod.fst h) ((hb 1).subset ?_)
  rintro _ ⟨m, rfl⟩ ⟨y, hy⟩
  rw [hb1, pow_one, smul_eq_mul] at hy
  have h2 := congrArg (PowerSeries.constantCoeff (R := k)) hy
  rw [map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h2
  exact one_ne_zero h2

/-- The two-tensor `pairRMatrix k` lies in the closure of the span of the tensors `x ⊗̂ y` of
elements of the subalgebra: each term `h^(2 (m + 1)) • δ_(m, false) ⊗̂ δ_(m, true)` is the tensor
of `h^(m + 1) δ_(m, false)` and `h^(m + 1) δ_(m, true)`. -/
theorem pairRMatrix_mem_closure :
    pairRMatrix k ∈ closure k (Submodule.span k⟦X⟧
      {z | ∃ x ∈ weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1,
        ∃ y ∈ weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1, tmul k x y = z}) := by
  refine Submodule.add_mem _ (le_closure k _ (Submodule.subset_span
    ⟨1, one_mem _, 1, one_mem _, tmul_one_one k⟩)) fun n => ?_
  obtain ⟨F, hF⟩ := hasSum_pairCoeff_smul k n
  refine ⟨∑ x ∈ F, pairCoeff k x • unitTensor k (some x) (some (pairSwap x)),
    Submodule.sum_mem _ fun x _ => ?_, hF F subset_rfl⟩
  obtain ⟨m, b⟩ := x
  cases b
  · refine Submodule.subset_span
      ⟨_, (weightedBasis k (fun x : ℕ × Bool => x.1 + 1) (some (m, false))).2,
        _, (weightedBasis k (fun x : ℕ × Bool => x.1 + 1) (some (m, true))).2, ?_⟩
    rw [weightedBasis_some, weightedBasis_some, smul_tmul, tmul_smul, smul_smul, ← pow_add,
      ← two_mul]
    rfl
  · change (0 : k⟦X⟧) • _ ∈ _
    rw [zero_smul]
    exact zero_mem _

/-- The algebra map `a ↦ a(none) • 1 ⊗̂ 1` from the algebra of the families of power series
indexed by `Option (ℕ × Bool)` to its completed tensor square. -/
noncomputable def pairComul :
    (Option (ℕ × Bool) → k⟦X⟧) →ₐ[k⟦X⟧]
      completedTensor k (Option (ℕ × Bool) → k⟦X⟧) (Option (ℕ × Bool) → k⟦X⟧) :=
  (Algebra.ofId k⟦X⟧ _).comp
    (Pi.evalAlgHom k⟦X⟧ (fun _ : Option (ℕ × Bool) => k⟦X⟧) none)

/-- The map `pairComul k` sends `a` to `(a(none) • 1) ⊗̂ 1`. -/
theorem pairComul_apply (a : Option (ℕ × Bool) → k⟦X⟧) :
    pairComul k a = tmul k (a none • (1 : Option (ℕ × Bool) → k⟦X⟧)) 1 := by
  change algebraMap k⟦X⟧ _ (a none) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_one_one]

section Coord

variable {ι : Type*} (w : ι → ℕ)

/-- The coordinate of an element `f` of `weightedSubalgebra k w` at `h^(w x) δ_x`: the power
series `b x` with `f (some x) = f none + h^(w x) b x`. -/
noncomputable def weightedCoord (x : ι) : weightedSubalgebra k w →ₗ[k⟦X⟧] k⟦X⟧ :=
  LinearMap.proj (some x) ∘ₗ (zeroConvergentSubmodule k (Option ι) k⟦X⟧).subtype ∘ₗ
    (weightedEquiv k w).symm.toLinearMap

/-- The entry of `f` at `some x` is `f none + h^(w x) b x`, for the coordinate `b x`. -/
theorem weightedSubalgebra_apply_some (f : weightedSubalgebra k w) (x : ι) :
    (f : Option ι → k⟦X⟧) (some x) =
      (f : Option ι → k⟦X⟧) none + X ^ w x * weightedCoord k w x f := by
  have e : weightedMap k w ((weightedEquiv k w).symm f) = f :=
    (weightedEquiv k w).apply_symm_apply f
  have h := weightedMap_apply_some k w ((weightedEquiv k w).symm f) x
  have h0 := weightedMap_apply_none k w ((weightedEquiv k w).symm f)
  rw [e] at h h0
  rw [h, h0]
  rfl

/-- The coordinates of an element of `weightedSubalgebra k w` tend to `0`. -/
theorem isZeroConvergent_weightedCoord (f : weightedSubalgebra k w) :
    IsZeroConvergent k fun x => weightedCoord k w x f :=
  ((weightedEquiv k w).symm f).2.comp_injective k (Option.some_injective ι)

end Coord

section Forms

variable {A B κ : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- For linear forms `φ` and `ψ` on an algebra `A` whose restrictions to a subalgebra `B` are
`c φ'` and `d ψ'`, the form `φ ⊗̂ ψ` on the image of `B ⊗̂ B` in `A ⊗̂ A` is `c d (φ' ⊗̂ ψ')`. -/
theorem completedTensorForm_completedTensorMap_val (B : Subalgebra k⟦X⟧ A)
    {φ ψ : A →ₗ[k⟦X⟧] k⟦X⟧} {φ' ψ' : B →ₗ[k⟦X⟧] k⟦X⟧} {c d : k⟦X⟧}
    (hφ : ∀ a : B, φ a = c * φ' a) (hψ : ∀ b : B, ψ b = d * ψ' b) (ζ : completedTensor k B B) :
    completedTensorForm k φ ψ (completedTensorMap k B.val B.val ζ) =
      c * d * completedTensorForm k φ' ψ' ζ := by
  have h : completedTensorForm k φ ψ ∘ₗ (completedTensorMap k B.val B.val).toLinearMap =
      LinearMap.mulLeft k⟦X⟧ (c * d) ∘ₗ completedTensorForm k φ' ψ' := by
    refine completedTensor_linearMap_ext k fun a b => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul,
      completedTensorForm_tmul, LinearMap.comp_apply, completedTensorForm_tmul,
      LinearMap.mulLeft_apply, Subalgebra.val_apply, Subalgebra.val_apply, hφ, hψ]
    ring
  exact LinearMap.congr_fun h ζ

/-- For families `φ` and `ψ` of linear forms on algebras `A` and `B` such that, for every `a`,
all but finitely many of the `φ m a` are multiples of `h`, all but finitely many of the
`(φ m ⊗̂ ψ m)(ζ)` are multiples of `h`, for every `ζ` in `A ⊗̂ B`. -/
theorem finite_not_dvd_completedTensorForm (φ : κ → A →ₗ[k⟦X⟧] k⟦X⟧)
    (ψ : κ → B →ₗ[k⟦X⟧] k⟦X⟧) (hφ : ∀ a : A, {m | ¬ (X : k⟦X⟧) ∣ φ m a}.Finite)
    (ζ : completedTensor k A B) :
    {m | ¬ (X : k⟦X⟧) ∣ completedTensorForm k (φ m) (ψ m) ζ}.Finite := by
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k _ ζ 1
  suffices h : {m | ¬ (X : k⟦X⟧) ∣
      completedTensorForm k (φ m) (ψ m) (toCompletion k _ s)}.Finite by
    refine h.subset fun m hm hdvd => hm ?_
    rw [map_add, map_smul, pow_one, smul_eq_mul]
    exact dvd_add hdvd (dvd_mul_right _ _)
  induction s using TensorProduct.induction_on with
  | zero =>
    refine Set.finite_empty.subset fun m hm => hm ?_
    rw [map_zero, map_zero]
    exact dvd_zero _
  | tmul a b =>
    refine (hφ a).subset fun m hm hdvd => hm ?_
    change (X : k⟦X⟧) ∣ completedTensorForm k (φ m) (ψ m) (tmul k a b)
    rw [completedTensorForm_tmul]
    exact dvd_mul_of_dvd_left hdvd _
  | add s t hs ht =>
    refine (hs.union ht).subset fun m hm => ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hm ?_
    rw [map_add, map_add]
    exact dvd_add (not_not.1 h.1) (not_not.1 h.2)

/-- A two-tensor `R` of an algebra `A` does not lie in the completed tensor square of a
subalgebra `B` when there are infinitely many pairs of linear forms `φ m`, `ψ m` on `A` with
`(φ m ⊗̂ ψ m)(R) = h^(e m) h^(e m)` whose restrictions to `B` are `h^(e m) φ' m` and
`h^(e m) ψ' m`, where for every `a` in `B` all but finitely many of the `φ' m a` are multiples
of `h`: the forms `φ' m ⊗̂ ψ' m` would all take the value `1` on a preimage of `R`. -/
theorem notMem_range_completedTensorMap_val [Nontrivial k] [Infinite κ] (B : Subalgebra k⟦X⟧ A)
    (e : κ → ℕ) {φ ψ : κ → A →ₗ[k⟦X⟧] k⟦X⟧} {φ' ψ' : κ → B →ₗ[k⟦X⟧] k⟦X⟧}
    (hφ : ∀ m (a : B), φ m a = X ^ e m * φ' m a) (hψ : ∀ m (b : B), ψ m b = X ^ e m * ψ' m b)
    (hfin : ∀ a : B, {m | ¬ (X : k⟦X⟧) ∣ φ' m a}.Finite) {R : completedTensor k A A}
    (hR : ∀ m, completedTensorForm k (φ m) (ψ m) R = X ^ e m * X ^ e m) :
    R ∉ (completedTensorMap k B.val B.val).range := by
  intro hmem
  obtain ⟨ζ, rfl⟩ := (AlgHom.mem_range _).1 hmem
  refine Set.infinite_univ (α := κ)
    ((finite_not_dvd_completedTensorForm k φ' ψ' hfin ζ).subset fun m _ hdvd => ?_)
  obtain ⟨y, hy⟩ := hdvd
  have h := (completedTensorForm_completedTensorMap_val k B (hφ m) (hψ m) ζ).symm.trans (hR m)
  rw [hy] at h
  have h1 : (1 : k⟦X⟧) = X * y := by
    refine (X_pow_mul_cancel (k := e m) (X_pow_mul_cancel (k := e m) ?_)).symm
    rw [mul_one, ← mul_assoc]
    exact h
  have h2 := congrArg (PowerSeries.constantCoeff (R := k)) h1
  rw [map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h2
  exact one_ne_zero h2

end Forms

section Pair

/-- The linear form `a ↦ a (some x) - a none` on the families of power series indexed by
`Option (ℕ × Bool)`. -/
noncomputable def pairEval (x : ℕ × Bool) : (Option (ℕ × Bool) → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (LinearMap.proj (some x) : (Option (ℕ × Bool) → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) - LinearMap.proj none

/-- The form `pairEval k x` sends `a` to `a (some x) - a none`. -/
theorem pairEval_apply (x : ℕ × Bool) (a : Option (ℕ × Bool) → k⟦X⟧) :
    pairEval k x a = a (some x) - a none :=
  rfl

/-- On the subalgebra the form `pairEval k x` is `h^(m + 1)` times the coordinate at
`x = (m, b)`. -/
theorem pairEval_coe (x : ℕ × Bool)
    (f : weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1) :
    pairEval k x (f : Option (ℕ × Bool) → k⟦X⟧) =
      X ^ (x.1 + 1) * weightedCoord k (fun x : ℕ × Bool => x.1 + 1) x f := by
  rw [pairEval_apply, weightedSubalgebra_apply_some, add_sub_cancel_left]

/-- The form `pairEval k x ⊗̂ pairEval k y` takes on the two-tensor `pairRMatrix k` the value
`pairCoeff k x`, the coefficient of `δ_x ⊗̂ δ_(pairSwap x)`, when `y = pairSwap x`, and `0`
otherwise. -/
theorem completedTensorForm_pairEval_pairRMatrix (x y : ℕ × Bool) :
    completedTensorForm k (pairEval k x) (pairEval k y) (pairRMatrix k) =
      if y = pairSwap x then pairCoeff k x else 0 := by
  have h1 : completedTensorForm k (pairEval k x) (pairEval k y)
      (1 : completedTensor k (Option (ℕ × Bool) → k⟦X⟧) (Option (ℕ × Bool) → k⟦X⟧)) = 0 := by
    rw [← tmul_one_one, completedTensorForm_tmul, pairEval_apply, Pi.one_apply, Pi.one_apply,
      sub_self, zero_mul]
  have hs := (hasSum_pairCoeff_smul k).map k (completedTensorForm k (pairEval k x) (pairEval k y))
  have h0 : ∀ z : ℕ × Bool, z ∉ ({x} : Finset (ℕ × Bool)) →
      completedTensorForm k (pairEval k x) (pairEval k y)
        (pairCoeff k z • unitTensor k (some z) (some (pairSwap z))) = 0 := by
    intro z hz
    have hne : (some x : Option (ℕ × Bool)) ≠ some z := fun h =>
      hz (Finset.mem_singleton.2 (Option.some_injective _ h).symm)
    rw [map_smul, unitTensor, completedTensorForm_tmul, pairEval_apply,
      Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (by simp), sub_zero, zero_mul, smul_zero]
  have hval := hs.unique k (hasSum_of_eq_zero k ({x} : Finset (ℕ × Bool)) h0)
  rw [pairRMatrix, map_add, h1, zero_add]
  change completedTensorForm k (pairEval k x) (pairEval k y)
    (tsum k fun z : ℕ × Bool => pairCoeff k z • unitTensor k (some z) (some (pairSwap z))) = _
  have e1 : (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧) (some x) = 1 :=
    Pi.single_eq_same _ _
  have e2 : (Pi.single (some x) 1 : Option (ℕ × Bool) → k⟦X⟧) none = 0 :=
    Pi.single_eq_of_ne (by simp) _
  have e3 : (Pi.single (some (pairSwap x)) 1 : Option (ℕ × Bool) → k⟦X⟧) none = 0 :=
    Pi.single_eq_of_ne (by simp) _
  rw [hval, Finset.sum_singleton, map_smul, unitTensor, completedTensorForm_tmul,
    pairEval_apply, pairEval_apply, e1, e2, e3, sub_zero, sub_zero, one_mul, smul_eq_mul]
  by_cases h : y = pairSwap x
  · rw [if_pos h, h, Pi.single_eq_same, mul_one]
  · rw [if_neg h, Pi.single_eq_of_ne fun h' => h (Option.some_injective _ h'), mul_zero]

/-- The two-tensor `pairRMatrix k` does not lie in the completed tensor square of the
subalgebra, seen inside that of the algebra of all families: the coordinates of a preimage at
the tensors of `h^(m + 1) δ_(m, false)` and `h^(m + 1) δ_(m, true)` would all be `1`, and they
tend to `0`. -/
theorem pairRMatrix_notMem_range [Nontrivial k] :
    pairRMatrix k ∉ (completedTensorMap k
      (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val
      (weightedSubalgebra k fun x : ℕ × Bool => x.1 + 1).val).range := by
  refine notMem_range_completedTensorMap_val k _ (fun m : ℕ => m + 1)
    (φ := fun m => pairEval k (m, false)) (ψ := fun m => pairEval k (m, true))
    (φ' := fun m => weightedCoord k (fun x : ℕ × Bool => x.1 + 1) (m, false))
    (ψ' := fun m => weightedCoord k (fun x : ℕ × Bool => x.1 + 1) (m, true))
    (fun m a => pairEval_coe k (m, false) a) (fun m b => pairEval_coe k (m, true) b)
    (fun a => ?_) fun m => ?_
  · refine ((isZeroConvergent_weightedCoord k (fun x : ℕ × Bool => x.1 + 1) a 1).preimage
      (f := fun m : ℕ => ((m, false) : ℕ × Bool))
      (Set.injOn_of_injective fun m m' h => congrArg Prod.fst h)).subset fun m hm hy => hm ?_
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, hy.trans (by rw [pow_one, smul_eq_mul])⟩
  · have h : ((m, true) : ℕ × Bool) = pairSwap (m, false) := rfl
    rw [completedTensorForm_pairEval_pairRMatrix, if_pos h, ← pow_add, ← two_mul]
    rfl

end Pair

end Hadic
