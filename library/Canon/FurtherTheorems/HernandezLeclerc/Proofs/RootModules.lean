/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.Denominator
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleTruncation

/-!
# The simple modules of `C_1` attached to almost positive roots

An isomorphism of the cluster algebra of the seed of Hernandez and Leclerc onto the Grothendieck
ring of `C_1` takes the element with denominator vector `γ` to the class of the simple module whose
highest monomial has `Y_{i,q^(3 ξ_i)}` with exponent `γ i` for positive `γ i` and
`Y_{i,q^(2 - ξ_i)}` with exponent `-γ i` for negative `γ i`.

## Main definitions

* `FurtherTheorems.HernandezLeclerc.rootPoints`.

## Main statements

* `FurtherTheorems.HernandezLeclerc.exists_eq_rootElement_of_simple`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine Cluster SkewSymmetrizableSeed
  Finset

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- The spectral parameters at the vertex `i` of the highest monomial attached to `γ`. -/
def rootPoints (q : ℂˣ) (I₀ : Finset (Fin n)) (γ : Fin n → ℤ) (i : Fin n) : Multiset ℂˣ :=
  Multiset.replicate (γ i).toNat (q ^ (3 * bipartiteHeight I₀ i)) +
    Multiset.replicate (-γ i).toNat (q ^ (2 - bipartiteHeight I₀ i))

/-- The monomial of given polynomials of a highest vector of a simple module is on top of its
q-character. -/
theorem hasTopMonomial_of_isHighestLWeightVector (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (S : TypeOneModule C q) [IsSimpleModule (QuantumGroup.QuantumAffine C q) S]
    {π : Fin n → Polynomial ℂ} {v : S} (hv : IsHighestLWeightVector C q S π v)
    {μ : Fin n → Multiset ℂˣ}
    (hμ : ∀ i, π i = ((μ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod) :
    HasTopMonomial C q (qCharacter C q S) (∑ i, variablesAt i (μ i)) := by
  have hcart := cartan_eq_of_isHighestLWeightVector S.typeOne.1 (qPow_sub_inv_ne_zero hq) hμ hv
  obtain ⟨h1, h2⟩ := LoopAction.lSpace_highest
    (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)) C.cartan_diag C.cartan_nonpos C.d_pos
    hq hC.shortStrings hcart (LoopAction.iSup_layer_eq_top _
      (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hcart hv.2.2.1 hv.1
      (isSimple_loopAction S.typeOne.1 (qPow_sub_inv_ne_zero hq)))
  refine ⟨(coeff_qCharacter_highest hC hq S hv.1 hcart hv.2.2.1).1, fun r hr => ?_⟩
  obtain ⟨k, s, hs, he⟩ := h2 _ ((coeff_qCharacter_ne_zero_iff S.typeOne hq r).mp hr)
  exact ⟨s, rootSums_subset_lowerCone C q k s hs, monomialEigen_injective C.d_pos hq he⟩

/-- **The class of the simple module attached to `γ`** is the image of the element with denominator
vector `γ`. -/
theorem exists_eq_rootElement_of_simple (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q)
    {Φ : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)) →+
      RepGroup C q}
    (hΦ : IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ)
    (hval : ∀ i, (∃ V : TypeOneModule C q,
        IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
        ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
          (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
      ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
        ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
          (a : DoubledField n) = indeterminates (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V)
    (γ : Fin n → ℤ) (V : TypeOneModule C q)
    [IsSimpleModule (QuantumGroup.QuantumAffine C q) V]
    {π : Fin n → Polynomial ℂ} {v : V} (hv : IsHighestLWeightVector C q V π v)
    (hπ : ∀ i, π i =
      ((rootPoints q I₀ γ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod) :
    IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧
    ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
      (a : DoubledField n) = rootElement (bipartiteRank C I₀) C.cartan I₀ γ ∧
        Φ a = RepGroup.of C q V := by
  classical
  have htop := hasTopMonomial_of_isHighestLWeightVector hfin hq V hv hπ
  set m := ∑ i, variablesAt i (rootPoints q I₀ γ i) with hm
  have hinjz : Function.Injective fun e : ℤ => q ^ e :=
    injective_zpow_iff_not_isOfFinOrder.mpr hq
  have hne : ∀ e e' : ℤ, q ^ e = q ^ e' ↔ e = e' := fun e e' => hinjz.eq_iff
  have hcount : ∀ (i : Fin n) (e : ℤ), m (i, q ^ e) =
      (if 3 * bipartiteHeight I₀ i = e then ((γ i).toNat : ℤ) else 0) +
        if 2 - bipartiteHeight I₀ i = e then ((-γ i).toNat : ℤ) else 0 := by
    intro i e
    rw [hm, sum_variablesAt_apply, rootPoints, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate]
    simp only [hne]
    push_cast
    rfl
  have hdom : IsDominant m := fun x =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => variablesAt_nonneg j (rootPoints q I₀ γ j)) x
  have hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 := by
    rintro ⟨i, b⟩ hx
    rw [hm, sum_variablesAt_apply] at hx
    have hb : b ∈ rootPoints q I₀ γ i := Multiset.count_ne_zero.1 (by exact_mod_cast hx)
    rcases bipartiteHeight_eq_zero_or_one (I₀ := I₀) i with h | h <;>
      rcases Multiset.mem_add.1 hb with hb | hb <;> rw [Multiset.eq_of_mem_replicate hb, h]
    · exact ⟨0, Nat.zero_le 1, by simp [h]⟩
    · exact ⟨1, le_rfl, by simp [h]⟩
    · exact ⟨1, le_rfl, by simp [h]⟩
    · exact ⟨0, Nat.zero_le 1, by simp [h]⟩
  have hmem := (isInCategoryC_iff_of_hasTopMonomial hfin hd hI₀ hq hdom htop).2 hsupp
  refine ⟨hmem, ?_⟩
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  obtain ⟨a, ha⟩ : RepGroup.of C q V ∈ Φ.range :=
    hΦ.2.1.ge (AddSubgroup.subset_closure ⟨V, hmem, rfl⟩)
  refine ⟨a, ?_, ha⟩
  rw [← truncation_comp_eq_coe hfin hsimple hd hI₀ hq hΦ hval hφ, ha, hφ,
    truncation_qCharacter_simple hfin hd hI₀ hq V htop hsupp
      (fun k => if k ∈ I₀ then (γ k).toNat else (-γ k).toNat)
      (fun k => if k ∈ I₀ then (-γ k).toNat else (γ k).toNat), rootElement]
  · refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => ?_)
      (congrArg (fun γ => blockExpansion (bipartiteRank C I₀) univ γ (bipartiteSign I₀) _) ?_)
    · by_cases hk : k ∈ I₀ <;> simp [hk]
    · funext k
      by_cases hk : mutableVertex k ∈ I₀ <;>
        simp only [hk, if_true, if_false, Function.comp_apply] <;> omega
  · intro k
    rw [hcount]
    by_cases hk : k ∈ I₀ <;> simp [hk, bipartiteHeight]
  · intro k
    rw [hcount]
    by_cases hk : k ∈ I₀ <;> simp [hk, bipartiteHeight]

end FurtherTheorems.HernandezLeclerc
