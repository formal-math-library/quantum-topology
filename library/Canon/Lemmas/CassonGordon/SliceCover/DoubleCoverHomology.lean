/-
Homology of a double covering over a base without two-torsion.
-/
import Canon.Lemmas.SingularHomology.FreeCyclicCovering
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# The homology of a double covering

Let `π : E → B` be a double covering with involution `T`.  A class of `H_{n+1}(E; ℤ)` with image
zero in `B` is of the form `T y - y` when `H_n(B; ℤ)` has no element of order two.  If `T - 1` is
onto then, as `(T - 1) ^ 2 = 2 (1 - T)`, all elements are divisible by two, and a finitely
generated group of this kind is killed by an odd number.

## Main results

* `CassonGordon.exists_homologyMap_sub_eq`: the classes with image zero.
* `CassonGordon.exists_two_nsmul_eq`, `CassonGordon.exists_odd_zsmul_eq_zero`: the algebra.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Twice a chain is zero only if the chain is zero. -/
theorem eq_zero_of_chain_add_self_eq_zero (X : Type) [TopologicalSpace X] (n : ℕ)
    {c : (singularChainComplexB ℤ X).X n} (h : c + c = 0) : c = 0 := by
  refine (chainEquiv X n).injective ((Finsupp.ext fun s => ?_).trans (map_zero _).symm)
  have h' := congrArg (fun u => chainEquiv X n u s) h
  simp only [map_add, map_zero, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h'
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

variable {π : C(E, B)} (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (T : E ≃ₜ E)
  (hπT : ∀ x, π (T x) = π x) (hT : ∀ x, T (T x) = x) (hfree : ∀ x, T x ≠ x)
  (hfib : ∀ x y, π x = π y → y = x ∨ y = T x)

include hfib in
/-- Points of a fibre differ by powers of the involution. -/
theorem exists_pow_apply_eq (x y : E) (h : π x = π y) : ∃ i : ℕ, y = (T ^ i) x := by
  rcases hfib x y h with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, by rw [pow_one]⟩]

include hπ hsurj hπT hT hfree hfib in
/-- **Classes with image zero in the base of a double covering** come from `T - 1`, if the
homology of the base has no element of order two one degree below. -/
theorem exists_homologyMap_sub_eq (n : ℕ)
    (htors : ∀ c : (singularChainComplexB ℤ B).homology n, c + c = 0 → c = 0)
    (x : (singularChainComplexB ℤ E).homology (n + 1))
    (hx : (HomologicalComplex.homologyMap (singularChainMap ℤ π) (n + 1)).hom x = 0) :
    ∃ y, (HomologicalComplex.homologyMap (singularChainMap ℤ (T : C(E, E))) (n + 1)).hom y - y
      = x := by
  have hfib' := exists_pow_apply_eq T hfib
  have hT2 : T ^ 2 = 1 := by
    ext e
    rw [pow_two]
    exact hT e
  have hfree' : ∀ e i, 0 < i → i < 2 → (T ^ i) e ≠ e := fun e i h₀ h₁ => by
    obtain rfl : i = 1 := by omega
    rw [pow_one]
    exact hfree e
  have hTT : ∀ k (c : (singularChainComplexB ℤ E).X k),
      chainAct E k T (chainAct E k T c) = c := fun k c => by
    have h := congrArg (fun f : AddMonoid.End _ => f c) (chainAct_pow_eq_one hT2 k)
    rw [pow_two] at h
    exact h
  have hπT' : ∀ k (c : (singularChainComplexB ℤ E).X k),
      chainPush π k (chainAct E k T c) = chainPush π k c := fun k c => by
    have hc : π.comp (T : C(E, E)) = π := ContinuousMap.ext hπT
    exact (chainPush_comp (T : C(E, E)) π k c).symm.trans (by rw [hc])
  have hnorm : ∀ k (c : (singularChainComplexB ℤ E).X k),
      CyclicTower.norm (fun k => chainAct E k T) 2 k c = c + chainAct E k T c := fun k c => by
    rw [CyclicTower.norm, CyclicTower.sum_apply, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]
    rfl
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ (n + 1) x
  have hdc : chainD E n c = 0 := (isCycle_succ_iff ℤ n c).1 hc
  rw [homologyMap_cycleClass ℤ _ _ c hc] at hx
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ (n + 1) _ (isCycle_map ℤ _ _ c hc)).1 hx
  obtain ⟨w, rfl⟩ := chainPush_surjective_of_isCoveringMap hπ hsurj (n + 2) w
  have h0 : chainPush π (n + 1) (c - chainD E (n + 1) w) = 0 := by
    rw [map_sub, chainPush_chainD]
    exact sub_eq_zero.2 hw.symm
  obtain ⟨y, hy⟩ := exists_eq_chainAct_sub_of_chainPush_eq_zero T hπ hsurj hπT hfib' _ _ h0
  have hdy : chainAct E n T (chainD E n y) = chainD E n y := by
    have h := congrArg (chainD E n) hy
    rw [map_sub, map_sub, hdc, chainD_chainD, chainD_chainAct, sub_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨z, hz⟩ := exists_eq_norm_of_chainAct_eq T two_ne_zero hT2 hfree' n _ hdy
  rw [hnorm] at hz
  have hdπy : chainPush π n z + chainPush π n z = chainD B n (chainPush π (n + 1) y) := by
    rw [← chainPush_chainD, hz, map_add, hπT']
  have hzc : IsCycle ℤ (singularChainComplexB ℤ B) n (chainPush π n z) := by
    refine eq_zero_of_chain_add_self_eq_zero B _ ?_
    exact (map_add ((singularChainComplexB ℤ B).sc n).g.hom _ _).symm.trans
      ((congrArg _ hdπy).trans (isCycle_d ℤ n (chainPush π (n + 1) y)))
  have hzero : cycleClass ℤ (singularChainComplexB ℤ B) n (chainPush π n z) = 0 := by
    refine htors _ ?_
    rw [← cycleClass_add ℤ n _ _ hzc hzc, hdπy]
    exact cycleClass_d ℤ n _
  obtain ⟨v, hv⟩ := (cycleClass_eq_zero_iff ℤ n _ hzc).1 hzero
  obtain ⟨v, rfl⟩ := chainPush_surjective_of_isCoveringMap hπ hsurj (n + 1) v
  have h1 : chainPush π n (z - chainD E n v) = 0 := by
    rw [map_sub, chainPush_chainD]
    exact sub_eq_zero.2 hv.symm
  obtain ⟨u, hu⟩ := exists_eq_chainAct_sub_of_chainPush_eq_zero T hπ hsurj hπT hfib' _ _ h1
  set y' := y - (v + chainAct E (n + 1) T v) with hy'
  have hy'c : IsCycle ℤ (singularChainComplexB ℤ E) (n + 1) y' := by
    refine (isCycle_succ_iff ℤ n y').2 (?_ : chainD E n y' = 0)
    rw [hy', map_sub, map_add, hz, chainD_chainAct]
    have hN : z + chainAct E n T z =
        chainD E n v + chainAct E n T (chainD E n v) := by
      have hu' := congrArg (chainAct E n T) hu
      rw [map_sub, map_sub, hTT] at hu'
      have h2 : (z - chainD E n v) + (chainAct E n T z - chainAct E n T (chainD E n v)) = 0 := by
        rw [hu, hu']
        abel
      rw [← sub_eq_zero, ← h2]
      abel
    rw [hN, sub_self]
  refine ⟨cycleClass ℤ _ (n + 1) y', ?_⟩
  rw [homologyMap_cycleClass ℤ _ _ y' hy'c, ← cycleClass_sub ℤ _ _ _ (isCycle_map ℤ _ _ y' hy'c)
    hy'c]
  have hdiff : chainAct E (n + 1) T y' - y' = c - chainD E (n + 1) w := by
    rw [hy', map_sub, map_add, hTT, hy]
    abel
  refine (congrArg (cycleClass ℤ _ (n + 1)) hdiff).trans ?_
  exact (cycleClass_sub ℤ _ _ _ hc (isCycle_d ℤ (n + 1) w)).trans
    ((congrArg _ (cycleClass_d ℤ (n + 1) w)).trans (sub_zero _))

variable {A : Type*} [AddCommGroup A]

/-- If `t - 1` is onto for an involution `t` then every element is divisible by two. -/
theorem exists_two_nsmul_eq (t : A →+ A) (ht : ∀ a, t (t a) = a)
    (h : ∀ a, ∃ b, t b - b = a) (a : A) : ∃ b, (2 : ℕ) • b = a := by
  obtain ⟨b, rfl⟩ := h a
  obtain ⟨c, rfl⟩ := h b
  exact ⟨c - t c, by rw [map_sub, ht, two_nsmul]; abel⟩

/-- A finitely generated group divisible by two is killed by an odd number. -/
theorem exists_odd_zsmul_eq_zero [Module.Finite ℤ A] (h : ∀ a : A, ∃ b, (2 : ℕ) • b = a) :
    ∃ m : ℤ, Odd m ∧ ∀ a : A, m • a = 0 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ A) Module.Finite.fg_top fun a _ => by
      obtain ⟨b, rfl⟩ := h a
      rw [← natCast_zsmul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 hr
  exact ⟨r, ⟨k, by omega⟩, fun a => hr0 a trivial⟩

end CassonGordon
