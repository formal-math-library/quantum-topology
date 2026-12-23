/-
Witnesses for the tests of the clauses of a presentation of the clasp element: topological bases
that differ by a shift, and two-tensors that pair them.
-/
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.Convergent.Sanity
import Canon.Hadic.Core.Witnesses.WeightedBasis
import Canon.Lemmas.Hadic.Linear

/-!
# Shifted topological bases

Let `B` be the subalgebra of the families of power series indexed by `Option ℕ ⊕ ℕ` that is the
image of `Hadic.weightedSubalgebra k (· + 1)` under the pullback along the retraction of
`Option ℕ ⊕ ℕ` to `Option ℕ` with the value `none` on the second summand.  It has the topological
basis `e` of the unit and the families `h^(m+1) δ_m`, which tends to `0` in the ambient algebra,
and the topological basis `g` with `g none = 1`, `g 0 = e 0` and `g m = e m + e 0` for `m > 0`,
which does not.

* `Hadic.shiftedBasis k` and `Hadic.shiftedFamily k`: the bases `e` and `g`.
* `Hadic.exists_hasSum_tmul_shiftedFamily_shiftedBasis` and
  `Hadic.exists_hasSum_tmul_shiftedBasis_shiftedFamily`: for suitable linear maps `S` and
  two-tensors `R`, the element `(S ⊗̂ id)(R₂₁ R)` is `∑ g(i) ⊗̂ e(i)`, respectively
  `∑ e(i) ⊗̂ g(i)`.
-/

open PowerSeries TensorProduct

namespace Hadic

section General

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {ι : Type*}

/-- Let `S` be linear with `S 1 = 1`, and `u`, `v` two families with `u m * v n = 0` and
`S (v m) = 0`, whose tensors `u m ⊗̂ v m` tend to `0`.  For `R = 1 + ∑ u m ⊗̂ v m` the element
`(S ⊗̂ id)(R₂₁ R)` is `1 ⊗̂ 1 + ∑ S (u m) ⊗̂ v m`: the product `D₂₁ D` of the sum `D` with its
flip is `0`, and `S ⊗̂ id` kills `D₂₁`. -/
theorem exists_hasSum_tmul_option (S : A →ₗ[k⟦X⟧] A) (u v : ι → A) (hS : S 1 = 1)
    (hSv : ∀ m, S (v m) = 0) (huv : ∀ m n, u m * v n = 0)
    (hc : IsZeroConvergent k fun m => tmul k (u m) (v m)) {a b : Option ι → A}
    (ha : a none = 1) (hb : b none = 1) (ha' : ∀ m, a (some m) = S (u m))
    (hb' : ∀ m, b (some m) = v m) :
    ∃ R : completedTensor k A A, HasSum k (fun i => tmul k (a i) (b i))
      (completionLinearMap k (TensorProduct.map S LinearMap.id)
        (completedTensorComm k A A R * R)) := by
  obtain ⟨D, hD⟩ := hc.exists_hasSum k
  refine ⟨1 + D, ?_⟩
  set F : completedTensor k A A →ₗ[k⟦X⟧] completedTensor k A A :=
    completionLinearMap k (TensorProduct.map S LinearMap.id) with hF
  have hC : HasSum k (fun m => tmul k (v m) (u m)) (completedTensorComm k A A D) :=
    hD.map k (completedTensorComm k A A).toLinearMap
  have hCD : completedTensorComm k A A D * D = 0 := by
    have hprod : ∀ n, completedTensorComm k A A D * tmul k (u n) (v n) = 0 := by
      intro n
      have h := hC.map k (LinearMap.mulRight k⟦X⟧ (tmul k (u n) (v n)))
      have e : (fun m => LinearMap.mulRight k⟦X⟧ (tmul k (u n) (v n)) (tmul k (v m) (u m))) =
          0 := funext fun m => by
        rw [LinearMap.mulRight_apply, tmul_mul_tmul, huv, tmul_zero, Pi.zero_apply]
      rw [e] at h
      exact ((hasSum_zero k).unique k h).symm
    have h := hD.map k (LinearMap.mulLeft k⟦X⟧ (completedTensorComm k A A D))
    have e : (fun n => LinearMap.mulLeft k⟦X⟧ (completedTensorComm k A A D)
        (tmul k (u n) (v n))) = 0 := funext hprod
    rw [e] at h
    exact ((hasSum_zero k).unique k h).symm
  have hFC : F (completedTensorComm k A A D) = 0 := by
    have h := hC.map k F
    have e : (fun m => F (tmul k (v m) (u m))) = 0 := funext fun m => by
      rw [hF, completionLinearMap_map_tmul, hSv, zero_tmul, Pi.zero_apply]
    rw [e] at h
    exact ((hasSum_zero k).unique k h).symm
  have hF1 : F 1 = tmul k (a none) (b none) := by
    rw [hF, ← tmul_one_one k, completionLinearMap_map_tmul, hS, LinearMap.id_apply, ha, hb]
  have hFD : HasSum k (fun m => tmul k (a (some m)) (b (some m))) (F D) := by
    have h := hD.map k F
    have e : (fun m => F (tmul k (u m) (v m))) = fun m => tmul k (a (some m)) (b (some m)) :=
      funext fun m => by rw [hF, completionLinearMap_map_tmul, LinearMap.id_apply, ha', hb']
    rwa [e] at h
  have hW : completedTensorComm k A A (1 + D) * (1 + D) =
      1 + (completedTensorComm k A A D + D) := by
    rw [map_add, map_one]
    exact one_add_mul_one_add hCD
  rw [hW, map_add, map_add, hFC, zero_add, hF1]
  exact HasSum.option k hFD

end General

section Shifted

variable (k : Type*) [CommRing k]

/-- The algebra map that extends a family indexed by `Option ℕ` by its entry at `none` on the
second summand of `Option ℕ ⊕ ℕ`. -/
noncomputable def shiftedEmbedding :
    (Option ℕ → k⟦X⟧) →ₐ[k⟦X⟧] (Option ℕ ⊕ ℕ → k⟦X⟧) :=
  AlgHom.pi fun i : Option ℕ ⊕ ℕ =>
    Pi.evalAlgHom k⟦X⟧ (fun _ : Option ℕ => k⟦X⟧) (Sum.elim id (fun _ => none) i)

/-- The map `shiftedEmbedding` is injective. -/
theorem shiftedEmbedding_injective : Function.Injective (shiftedEmbedding k) :=
  fun _ _ h => funext fun i => congrFun h (Sum.inl i)

/-- The image of the subalgebra `weightedSubalgebra k (· + 1)`. -/
noncomputable def shiftedSubalgebra : Subalgebra k⟦X⟧ (Option ℕ ⊕ ℕ → k⟦X⟧) :=
  (weightedSubalgebra k fun m : ℕ => m + 1).map (shiftedEmbedding k)

/-- The isomorphism of `weightedSubalgebra k (· + 1)` with its image. -/
noncomputable def shiftedEquiv :
    (weightedSubalgebra k fun m : ℕ => m + 1) ≃ₗ[k⟦X⟧] shiftedSubalgebra k :=
  (Subalgebra.equivMapOfInjective _ (shiftedEmbedding k)
    (shiftedEmbedding_injective k)).toLinearEquiv

/-- The basis `e`: the unit and the families `h^(m+1) δ_m`. -/
noncomputable def shiftedBasis (i : Option ℕ) : shiftedSubalgebra k :=
  shiftedEquiv k (weightedBasis k (fun m : ℕ => m + 1) i)

/-- The coefficient of `e 0` in the member `g i - e i`: it is `1` at the positive integers and
`0` elsewhere. -/
noncomputable def shiftCoeff : Option ℕ → k⟦X⟧
  | some (_ + 1) => 1
  | _ => 0

/-- The basis `g`: the family `g i = e i + c i • e 0`, with `c = shiftCoeff k`. -/
noncomputable def shiftedFamily (i : Option ℕ) : shiftedSubalgebra k :=
  shiftedBasis k i + shiftCoeff k i • shiftedBasis k (some 0)

/-- The family `e` is a topological basis of its subalgebra. -/
theorem isTopologicalBasis_shiftedBasis : IsTopologicalBasis k (shiftedBasis k) :=
  (isTopologicalBasis_weightedBasis k _).map_equiv k (shiftedEquiv k)

/-- The sum of the products of a `0`-convergent family with `shiftCoeff k`, as a linear map. -/
noncomputable def shiftSum :
    zeroConvergentSubmodule k (Option ℕ) k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧ where
  toFun a := tsum k fun i => shiftCoeff k i * a.1 i
  map_add' a a' := by
    have e : (fun i => shiftCoeff k i * (a + a').1 i) =
        (fun i => shiftCoeff k i * a.1 i) + fun i => shiftCoeff k i * a'.1 i :=
      funext fun i => mul_add _ _ _
    rw [e]
    exact tsum_eq_of_hasSum k (((a.2.smul_left k (shiftCoeff k)).hasSum_tsum k).add k
      ((a'.2.smul_left k (shiftCoeff k)).hasSum_tsum k))
  map_smul' c a := by
    have e : (fun i => shiftCoeff k i * (c • a).1 i) = c • fun i => shiftCoeff k i * a.1 i :=
      funext fun i => mul_left_comm _ _ _
    rw [e]
    exact tsum_eq_of_hasSum k (((a.2.smul_left k (shiftCoeff k)).hasSum_tsum k).smul k c)

/-- The value of `shiftSum` at the family with the single entry `1` at `i`. -/
theorem shiftSum_delta (i : Option ℕ) : shiftSum k (delta k (Option ℕ) i) = shiftCoeff k i := by
  refine tsum_eq_of_hasSum k ?_
  have h1 := hasSum_of_eq_zero k (x := fun j => shiftCoeff k j *
    (Pi.single i 1 : Option ℕ → k⟦X⟧) j) {i} fun j hj => by
      rw [Pi.single_eq_of_ne (by simpa using hj), mul_zero]
  rwa [Finset.sum_singleton, Pi.single_eq_same, mul_one] at h1

/-- The shift `a ↦ a + (∑ c i a i) δ_0` of the `0`-convergent families, an automorphism. -/
noncomputable def shiftAut :
    zeroConvergentSubmodule k (Option ℕ) k⟦X⟧ ≃ₗ[k⟦X⟧]
      zeroConvergentSubmodule k (Option ℕ) k⟦X⟧ :=
  have h0 : shiftSum k (delta k (Option ℕ) (some 0)) = 0 := shiftSum_delta k (some 0)
  LinearEquiv.ofLinearMap (LinearMap.id + (shiftSum k).smulRight (delta k (Option ℕ) (some 0)))
    (LinearMap.id - (shiftSum k).smulRight (delta k (Option ℕ) (some 0)))
    (LinearMap.ext fun a => by simp [h0, sub_eq_add_neg])
    (LinearMap.ext fun a => by simp [h0, sub_eq_add_neg])

/-- The family `g` is a topological basis of the same subalgebra. -/
theorem isTopologicalBasis_shiftedFamily : IsTopologicalBasis k (shiftedFamily k) := by
  classical
  refine (congrArg (IsTopologicalBasis k) (funext fun i => ?_)).mp
    ((isTopologicalBasis_delta k (Option ℕ)).map_equiv k
      ((shiftAut k).trans ((weightedEquiv k fun m : ℕ => m + 1).trans (shiftedEquiv k))))
  have e : ∀ j, weightedEquiv k (fun m : ℕ => m + 1) (delta k (Option ℕ) j) =
      weightedBasis k (fun m : ℕ => m + 1) j := fun j => weightedEquiv_single k _ j _
  simp [shiftAut, shiftSum_delta, shiftedFamily, shiftedBasis, e]

/-- The entry of `e i` at a point of the first summand. -/
theorem shiftedBasis_apply (i : Option ℕ) (x : Option ℕ ⊕ ℕ) :
    (shiftedBasis k i : Option ℕ ⊕ ℕ → k⟦X⟧) x =
      (weightedBasis k (fun m : ℕ => m + 1) i : Option ℕ → k⟦X⟧)
        (Sum.elim id (fun _ => none) x) :=
  rfl

/-- The unit is the member `none` of both bases. -/
theorem shifted_none :
    (shiftedBasis k none : Option ℕ ⊕ ℕ → k⟦X⟧) = 1 ∧
      (shiftedFamily k none : Option ℕ ⊕ ℕ → k⟦X⟧) = 1 := by
  have h : (shiftedBasis k none : Option ℕ ⊕ ℕ → k⟦X⟧) = 1 := rfl
  refine ⟨h, ?_⟩
  simp [shiftedFamily, shiftCoeff, h]

/-- The member `e (some m)` is `h^(m+1) δ_m`. -/
theorem shiftedBasis_some (m : ℕ) :
    (shiftedBasis k (some m) : Option ℕ ⊕ ℕ → k⟦X⟧) =
      (X ^ (m + 1) : k⟦X⟧) • Pi.single (Sum.inl (some m)) 1 := by
  refine funext fun x => ?_
  rw [shiftedBasis_apply, weightedBasis_some]
  rcases x with (_ | j) | j <;> simp [Pi.single_apply]

/-- The member `g (some m)` is `e (some m) + c m • e (some 0)`. -/
theorem shiftedFamily_some (m : ℕ) :
    (shiftedFamily k (some m) : Option ℕ ⊕ ℕ → k⟦X⟧) =
      (X ^ (m + 1) : k⟦X⟧) • Pi.single (Sum.inl (some m)) 1 +
        shiftCoeff k (some m) • ((X : k⟦X⟧) • Pi.single (Sum.inl (some 0)) 1) := by
  simp [shiftedFamily, shiftedBasis_some]

/-- The family `e` tends to `0` in the algebra of all families. -/
theorem isZeroConvergent_shiftedBasis :
    IsZeroConvergent k fun i => (shiftedBasis k i : Option ℕ ⊕ ℕ → k⟦X⟧) :=
  (isZeroConvergent_weightedBasis k (w := fun m : ℕ => m + 1) fun n =>
    (Finset.range n).finite_toSet.subset fun _ hm =>
      Finset.mem_coe.2 (Finset.mem_range.2 (lt_trans (Nat.lt_succ_self _) hm))).map k
    (shiftedEmbedding k).toLinearMap

/-- The family `g` does not tend to `0` in the algebra of all families: the entries of its
members at `inl (some 0)` are `h` from the member `some 0` on. -/
theorem not_isZeroConvergent_shiftedFamily [Nontrivial k] :
    ¬ IsZeroConvergent k fun i => (shiftedFamily k i : Option ℕ ⊕ ℕ → k⟦X⟧) := by
  intro h
  refine Set.infinite_range_of_injective (f := fun m : ℕ => some (m + 1))
    (fun a b hab => by simpa using hab) ((h 2).subset ?_)
  rintro _ ⟨m, rfl⟩ ⟨y, hy⟩
  have h1 := congrFun hy (Sum.inl (some 0))
  simp [shiftedFamily_some, shiftCoeff] at h1
  have h2 := congrArg (PowerSeries.coeff (R := k) 1) h1
  simp [sq, mul_assoc, PowerSeries.coeff_X] at h2

/-- The linear map that sends `f` to the family with the entry `f none + h^(m+1) (f m' - f none)`
at `m`, where `m'` is the copy of `m` in the second summand, and `f none` elsewhere. -/
noncomputable def shiftedDiagonal :
    (Option ℕ ⊕ ℕ → k⟦X⟧) →ₗ[k⟦X⟧] (Option ℕ ⊕ ℕ → k⟦X⟧) where
  toFun f
    | Sum.inl (some m) =>
      f (Sum.inl none) + X ^ (m + 1) * (f (Sum.inr m) - f (Sum.inl none))
    | Sum.inl none => f (Sum.inl none)
    | Sum.inr _ => f (Sum.inl none)
  map_add' f f' := funext fun x => by rcases x with (_ | m) | m <;> simp; ring
  map_smul' c f := funext fun x => by rcases x with (_ | m) | m <;> simp; ring

/-- The pullback along the map that sends `m` to its copy in the second summand and every other
point to `none`. -/
noncomputable def shiftedPullback :
    (Option ℕ ⊕ ℕ → k⟦X⟧) →ₗ[k⟦X⟧] (Option ℕ ⊕ ℕ → k⟦X⟧) :=
  LinearMap.funLeft k⟦X⟧ k⟦X⟧
    (Sum.elim (fun o : Option ℕ => o.elim (Sum.inl none) Sum.inr) fun _ => Sum.inl none)

/-- For `S = shiftedDiagonal k` there is a two-tensor `R` with `(S ⊗̂ id)(R₂₁ R) = ∑ g i ⊗̂ e i`. -/
theorem exists_hasSum_tmul_shiftedFamily_shiftedBasis :
    ∃ R, HasSum k (fun i => tmul k (shiftedFamily k i : Option ℕ ⊕ ℕ → k⟦X⟧)
        (shiftedBasis k i : Option ℕ ⊕ ℕ → k⟦X⟧))
      (completionLinearMap k (TensorProduct.map (shiftedDiagonal k) LinearMap.id)
        (completedTensorComm k _ _ R * R)) := by
  refine exists_hasSum_tmul_option k (shiftedDiagonal k)
    (fun m => Pi.single (Sum.inr m) 1 + shiftCoeff k (some m) • Pi.single (Sum.inr 0) 1)
    (fun m => (shiftedBasis k (some m) : Option ℕ ⊕ ℕ → k⟦X⟧)) ?_ ?_ ?_ ?_
    (shifted_none k).2 (shifted_none k).1 ?_ fun _ => rfl
  · refine funext fun x => ?_
    rcases x with (_ | m) | m <;> simp [shiftedDiagonal]
  · intro m
    rw [shiftedBasis_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j <;> simp [shiftedDiagonal]
  · intro m n
    rw [shiftedBasis_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j <;> simp [Pi.single_apply]
  · refine (isZeroConvergent_iff k).2 fun n => ⟨Finset.range n, fun m hm => ?_⟩
    have h : n ≤ m + 1 := le_trans (not_lt.1 fun h => hm (Finset.mem_range.2 h)) (Nat.le_succ m)
    refine ⟨(X ^ (m + 1 - n) : k⟦X⟧) • tmul k
      (Pi.single (Sum.inr m) 1 + shiftCoeff k (some m) • Pi.single (Sum.inr 0) 1)
      (Pi.single (Sum.inl (some m)) 1), ?_⟩
    rw [shiftedBasis_some, tmul_smul, smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  · intro m
    rw [shiftedFamily_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j
    · simp [shiftedDiagonal]
    · by_cases h0 : j = 0 <;> by_cases h1 : j = m <;> simp_all [shiftedDiagonal, mul_comm]
      ring
    · simp [shiftedDiagonal]

/-- For `S = shiftedPullback k` there is a two-tensor `R` with `(S ⊗̂ id)(R₂₁ R) = ∑ e i ⊗̂ g i`. -/
theorem exists_hasSum_tmul_shiftedBasis_shiftedFamily :
    ∃ R, HasSum k (fun i => tmul k (shiftedBasis k i : Option ℕ ⊕ ℕ → k⟦X⟧)
        (shiftedFamily k i : Option ℕ ⊕ ℕ → k⟦X⟧))
      (completionLinearMap k (TensorProduct.map (shiftedPullback k) LinearMap.id)
        (completedTensorComm k _ _ R * R)) := by
  refine exists_hasSum_tmul_option k (shiftedPullback k)
    (fun m => (X ^ (m + 1) : k⟦X⟧) • Pi.single (Sum.inr m) 1)
    (fun m => (shiftedFamily k (some m) : Option ℕ ⊕ ℕ → k⟦X⟧)) ?_ ?_ ?_ ?_
    (shifted_none k).1 (shifted_none k).2 ?_ fun _ => rfl
  · rfl
  · intro m
    rw [shiftedFamily_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j <;> simp [shiftedPullback]
  · intro m n
    rw [shiftedFamily_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j <;> simp [Pi.single_apply]
  · refine (isZeroConvergent_iff k).2 fun n => ⟨Finset.range n, fun m hm => ?_⟩
    have h : n ≤ m + 1 := le_trans (not_lt.1 fun h => hm (Finset.mem_range.2 h)) (Nat.le_succ m)
    refine ⟨(X ^ (m + 1 - n) : k⟦X⟧) • tmul k (Pi.single (Sum.inr m) 1)
      (shiftedFamily k (some m) : Option ℕ ⊕ ℕ → k⟦X⟧), ?_⟩
    rw [smul_tmul, smul_smul, ← pow_add, Nat.add_sub_cancel' h]
  · intro m
    rw [shiftedBasis_some]
    refine funext fun x => ?_
    rcases x with (_ | j) | j <;> simp [shiftedPullback, Pi.single_apply]

end Shifted

end Hadic
