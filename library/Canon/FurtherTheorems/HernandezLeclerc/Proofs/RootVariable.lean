/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.HernandezLeclerc.AlmostPositive
import Canon.Lemmas.FurtherTheorems.HernandezLeclerc.OppositeSeed
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing
import Canon.FurtherTheorems.HernandezLeclerc
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.Denominator

/-!
# The cluster variables of almost positive roots

For every almost positive root `β` there is exactly one cluster variable with denominator vector
`β`, and there are no other cluster variables than these and the frozen ones.

## Main statements

* `FurtherTheorems.HernandezLeclerc.isRootVariable_iff`.
* `FurtherTheorems.HernandezLeclerc.isRootVariable_indeterminates`,
  `FurtherTheorems.HernandezLeclerc.isRootVariable_neighbourVariable`.
* `FurtherTheorems.HernandezLeclerc.exists_isRootVariable_of_mem_clusterVariables`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed Finset MvPolynomial QuantumGroup QuantumGroup.QuantumAffine

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {I₀ : Finset (Fin n)} {β : Fin n → ℤ}
  {z : DoubledField n}

/-- The denominator vector of an element at the initial cluster. -/
theorem hasDenominatorVector_iff :
    HasDenominatorVector (initialSeed A I₀).1 (fun k => β (mutableVertex k)) z ↔
      ∃ N : MvPolynomial (Fin (n + n)) ℤ, (∀ i, ¬ X (Fin.castAdd n i) ∣ N) ∧
        z * ∏ i, indeterminates (Fin.castAdd n i) ^ β i =
          eval₂ (Int.castRingHom (DoubledField n)) indeterminates N := by
  have hprod : ∏ k : mutableLabels n, (initialSeed A I₀).1 k ^ β (mutableVertex k) =
      ∏ i, indeterminates (Fin.castAdd n i) ^ β i := by
    rw [← (mutableEquiv n).prod_comp]
    exact prod_congr rfl fun i _ => by
      rw [mutableVertex_mutableEquiv, coe_mutableEquiv]
      rfl
  have h0 : ∏ i, indeterminates (Fin.castAdd n i) ^ β i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (indeterminates_ne_zero _)
  refine exists_congr fun N => and_congr ⟨fun h i => ?_, fun h k => ?_⟩ ?_
  · simpa using h (mutableEquiv n i)
  · obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective k
    simpa using h i
  · rw [hprod, eq_div_iff h0]
    rfl

/-- The cluster variables at the initial seed. -/
theorem clusterVariables_initialSeed : clusterVariables (initialSeed A I₀) =
    clusterVariables ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) :=
  (clusterVariables_neg _ _).symm

/-- Mutations keep the frozen variables. -/
theorem fst_natAdd_of_labelledReachable {S T : (Fin (n + n) → DoubledField n) ×
    Matrix (Fin (n + n)) (mutableLabels n) ℤ} (hT : LabelledReachable S T) (s : Fin n) :
    T.1 (Fin.natAdd n s) = S.1 (Fin.natAdd n s) := by
  induction hT with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := h
    obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
    exact (Function.update_of_ne (by
      rw [coe_mutableEquiv]
      exact natAdd_ne_castAdd s k) _ _).trans ih

variable {C : CartanDatum (Fin n)}

/-- An almost positive root is not zero. -/
theorem ne_zero_of_mem_almostPositiveRoots (hβ : β ∈ almostPositiveRoots C) : β ≠ 0 := by
  rintro rfl
  rcases hβ with h | ⟨i, hi⟩
  · obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots h.1
    have := C.d_pos j
    have h0 : C.rootNorm 0 = 0 := by simp [CartanDatum.rootNorm, CartanDatum.form]
    omega
  · simpa using congrFun hi i

/-- **The cluster variable of an almost positive root** is the expansion of this root. -/
theorem isRootVariable_iff (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hβ : β ∈ almostPositiveRoots C) :
    IsRootVariable C.cartan I₀ β z ↔ z = rootElement (bipartiteRank C I₀) C.cartan I₀ β := by
  have hg := isExpansionRule_bipartiteRank hd hI₀
  have hsym := cartan_comm_of_isSymmetric hd
  have hdef := isDefiniteBlock_bipartiteAdjacency hfin hd
  have hβ' : IsAlmostPositive (bipartiteAdjacency C.cartan) univ (β ∘ mutableVertex) :=
    (isAlmostPositive_iff hfin hd β).2 (hβ.imp_right fun ⟨i, hi⟩ => ⟨i, hi.symm⟩)
  rw [IsRootVariable, clusterVariables_initialSeed, hasDenominatorVector_iff]
  constructor
  · rintro ⟨⟨T, hT, u, rfl⟩, N, hN, h⟩
    induction u using Fin.addCases with
    | left i =>
      obtain ⟨γ, -, hγ⟩ := exists_rootElement_eq hg hsym hI₀ hdef hT i
      rw [hγ] at h ⊢
      rw [denominator_unique hN (not_X_dvd_rootNumerator hg) h (rootElement_mul_prod hI₀)]
    | right s =>
      rw [fst_natAdd_of_labelledReachable hT] at h
      refine absurd (denominator_unique (d' := 0) (P' := X (Fin.natAdd n s)) hN (fun i hi => ?_) h
        (by simp)) (ne_zero_of_mem_almostPositiveRoots hβ)
      rw [X_dvd_X] at hi
      exact natAdd_ne_castAdd s i hi.symm
  · rintro rfl
    obtain ⟨T, hT, i, hi⟩ := exists_eq_rootElement hg hsym hI₀ hdef hβ'
    exact ⟨⟨T, hT, _, hi⟩, _, not_X_dvd_rootNumerator hg, rootElement_mul_prod hI₀⟩

/-- Every cluster variable is that of an almost positive root or a frozen one. -/
theorem exists_isRootVariable_of_mem_clusterVariables (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hz : z ∈ clusterVariables (initialSeed C.cartan I₀)) :
    (∃ β ∈ almostPositiveRoots C, IsRootVariable C.cartan I₀ β z) ∨
      ∃ i, z = (initialSeed C.cartan I₀).1 (Fin.natAdd n i) := by
  rw [clusterVariables_initialSeed] at hz
  obtain ⟨T, hT, u, rfl⟩ := hz
  induction u using Fin.addCases with
  | left i =>
    obtain ⟨β, hβ, h⟩ := exists_rootElement_eq (isExpansionRule_bipartiteRank hd hI₀)
      (cartan_comm_of_isSymmetric hd) hI₀ (isDefiniteBlock_bipartiteAdjacency hfin hd) hT i
    have hβ' : β ∈ almostPositiveRoots C :=
      ((isAlmostPositive_iff hfin hd β).1 hβ).imp_right fun ⟨i, hi⟩ => ⟨i, hi.symm⟩
    exact .inl ⟨β, hβ', (isRootVariable_iff hfin hd hI₀ hβ').2 h⟩
  | right s => exact .inr ⟨s, fst_natAdd_of_labelledReachable hT s⟩

/-- The initial variables are the cluster variables of the negatives of the simple roots. -/
theorem isRootVariable_indeterminates (i : Fin n) :
    IsRootVariable A I₀ (Pi.single i (-1)) (indeterminates (Fin.castAdd n i)) := by
  refine ⟨⟨_, Relation.ReflTransGen.refl, _, rfl⟩,
    hasDenominatorVector_iff.2 ⟨1, fun j hj => ?_, ?_⟩⟩
  · exact (X_prime (R := ℤ) (i := Fin.castAdd n j)).not_dvd_one hj
  · rw [prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_neg_one, mul_inv_cancel₀ (indeterminates_ne_zero _), eval₂_one]

/-- The variables exchanged for the initial ones are the cluster variables of the simple roots. -/
theorem isRootVariable_neighbourVariable (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i : Fin n) :
    IsRootVariable A I₀ (Pi.single i 1) (neighbourVariable A i) := by
  refine ⟨?_, hasDenominatorVector_iff.2 ⟨X (Fin.natAdd n i) +
    ∏ j ∈ neighbourVertices A i, X (Fin.castAdd n j), fun j hj => ?_, ?_⟩⟩
  · rw [clusterVariables_initialSeed]
    refine ⟨_, Relation.ReflTransGen.single ⟨mutableEquiv n i, rfl⟩, Fin.castAdd n i, ?_⟩
    rw [mutationAt_hernandezLeclercMatrix hA i, Function.update_self]
  · let φ : MvPolynomial (Fin (n + n)) ℤ →+* ℤ := eval₂Hom (RingHom.id ℤ) (Fin.addCases 0 1)
    have hl : ∀ i, φ (X (Fin.castAdd n i)) = 0 := fun i => by simp [φ]
    have hr : φ (X (Fin.natAdd n i)) = 1 := by
      simp only [φ, coe_eval₂Hom, eval₂_X, Fin.addCases_right, Pi.one_apply]
    obtain ⟨r, hr'⟩ := hj
    have h := congrArg φ hr'
    rw [map_mul, hl, zero_mul, map_add, hr, map_prod, prod_congr rfl fun j _ => hl j,
      prod_const] at h
    have : (0 : ℤ) ≤ 0 ^ (neighbourVertices A i).card := by positivity
    omega
  · rw [prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_one, neighbourVariable, div_mul_cancel₀ _ (indeterminates_ne_zero _)]
    simp only [eval₂_add, eval₂_X, eval₂_prod]

end FurtherTheorems.HernandezLeclerc
