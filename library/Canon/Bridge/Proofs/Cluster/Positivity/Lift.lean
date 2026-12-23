import Canon.Bridge.Proofs.Cluster.Positivity.QuantumExpansion
import Canon.Bridge.Proofs.Cluster.Positivity.Specialization
import Canon.Bridge.Proofs.Cluster.Positivity.ClassicalSeeds
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Construction

/-!
# Quantum lifts of chains of seeds

A pair of a family and an exchange matrix with skew-symmetric principal part has, with principal
coefficients added, a quantum seed whose compatibility is the identity. The specialisation that
sends `v` to `1`, the added variables to `1` and the others to the family carries the mutations of
this seed to those of the pair.

## Main statements

* `Cluster.SkewSymmetrizableSeed.exists_quantumLift`.
-/

noncomputable section

open scoped LaurentPolynomial
open Matrix Finset Canon

namespace Cluster.SkewSymmetrizableSeed

variable {m : ℕ} {ex : Finset (Fin m)}

/-- The exchangeable labels among the labels with principal coefficients added. -/
abbrev doubledLabels (ex : Finset (Fin m)) : Finset (Fin m ⊕ ex) :=
  ex.map Function.Embedding.inl

/-- The label of an exchangeable label among the labels with principal coefficients added. -/
abbrev labelOf (j : doubledLabels ex) : ex :=
  ⟨Sum.elim id (fun u : ex => (u : Fin m)) j.1, by
    obtain ⟨i, hi, e⟩ := Finset.mem_map.1 j.2
    rw [← e]
    exact hi⟩

private theorem inl_labelOf (j : doubledLabels ex) : Sum.inl (labelOf j : Fin m) = j.1 := by
  obtain ⟨i, hi, e⟩ := Finset.mem_map.1 j.2
  simp only [← e]
  rfl

private theorem inl_mem_doubledLabels (k : ex) : Sum.inl (k : Fin m) ∈ doubledLabels ex :=
  Finset.mem_map.2 ⟨k, k.2, rfl⟩

/-- A matrix with skew-symmetric principal part has a quantum seed with principal coefficients
added and compatibility the identity. -/
theorem exists_quantumSeed_principal {v : ℤ[T;T⁻¹]ˣ} {B : Matrix (Fin m) ex ℤ}
    (hB : ∀ i j : ex, B i j = -B j i) :
    ∃ (F : Type) (_ : DivisionRing F) (_ : Algebra ℤ[T;T⁻¹] F)
      (S : QuantumSeed v F (doubledLabels ex)), IsScalarCompatible S.B S.Λ 1 ∧
        ∀ i j, S.B (Sum.inl i) j = B i (labelOf j) := by
  classical
  let B' : Matrix (Fin m ⊕ ex) (doubledLabels ex) ℤ := fun i j =>
    Sum.elim (fun i => B i (labelOf j)) (fun u => if u = labelOf j then 1 else 0) i
  let Λ : Matrix (Fin m ⊕ ex) (Fin m ⊕ ex) ℤ := fun i j =>
    Sum.elim (fun i => Sum.elim (fun _ => 0) (fun u : ex => if i = (u : Fin m) then 1 else 0) j)
      (fun u : ex => Sum.elim (fun i => if i = (u : Fin m) then -1 else 0) (fun w : ex => B u w) j) i
  have hΛ : ∀ i j, Λ i j = -Λ j i := by
    rintro (i | u) (j | w) <;> simp only [Λ, Sum.elim_inl, Sum.elim_inr, neg_zero]
    · split_ifs <;> simp
    · split_ifs <;> simp
    · exact hB u w
  have hskew : ∀ i j : doubledLabels ex, B' i j = -B' j i := fun i j => by
    rw [← inl_labelOf i, ← inl_labelOf j]
    exact hB _ _
  have hcomp : ∀ (i : Fin m ⊕ ex) (j : doubledLabels ex),
      (Λ * B') i j = if i = j.1 then 1 else 0 := by
    intro i j
    rw [mul_apply, Fintype.sum_sum_type, ← inl_labelOf j]
    rcases i with i | u
    · simp only [Λ, B', Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Sum.inl.injEq]
    · simp only [Λ, B', Sum.elim_inl, Sum.elim_inr,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, neg_one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, reduceCtorEq, if_false]
      ring
  exact ⟨_, inferInstance, inferInstance,
    QuantumSeed.ofCompatible v B' Λ hskew hΛ ⟨fun _ => 1, fun _ => one_pos, hcomp⟩,
    ⟨one_pos, hΛ, hcomp⟩, fun _ _ => rfl⟩

variable {K : Type*} [Field K] {F : Type*} [DivisionRing F] [Algebra ℤ[T;T⁻¹] F]
  {v : ℤ[T;T⁻¹]ˣ} {S₀ : QuantumSeed v F (doubledLabels ex)}

/-- The product of powers of a family with the exponents of the original labels. -/
abbrev familyMonomial (x : Fin m → K) (a : Fin m ⊕ ex → ℤ) : K :=
  ∏ i, x i ^ a (Sum.inl i)

/-- Products of powers of non-zero elements multiply by adding exponents. -/
theorem familyMonomial_add {x : Fin m → K} (hx : ∀ i, x i ≠ 0) (a b : Fin m ⊕ ex → ℤ) :
    familyMonomial x (a + b) = familyMonomial x a * familyMonomial x b := by
  rw [familyMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hx i)]

private theorem M_mem {U : QuantumSeed v F (doubledLabels ex)}
    (h : QuantumSeed.MutationEquivalent S₀ U) {a : Fin m ⊕ ex → ℤ} (ha : 0 ≤ a) :
    U.M a ∈ S₀.laurentTorus := by
  refine S₀.quantumUpperClusterAlgebra_le_laurentTorus
    (S₀.quantumClusterAlgebra_le_upper ?_)
  rw [QuantumSeed.quantumClusterAlgebra_eq_of_equivalent h]
  exact U.M_mem_quantumClusterAlgebra a fun i _ => ha i

/-- The value of a product of monomials of a seed reached by mutations, `v` specialised to `1`. -/
theorem map_M_mul_M (ρ : S₀.laurentTorus →+* K)
    (hρ : ∀ e : ℤ, ρ (algebraMap _ _ ((v ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 1)
    {U : QuantumSeed v F (doubledLabels ex)} {a b c : S₀.laurentTorus}
    {α β : Fin m ⊕ ex → ℤ} (ha : (a : F) = U.M α) (hb : (b : F) = U.M β)
    (hc : (c : F) = U.M (α + β)) : ρ a * ρ b = ρ c := by
  rw [← map_mul, show a * b = algebraMap _ _
      ((v ^ (α ⬝ᵥ (U.Λ *ᵥ β)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * c from
    Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ha, hb, hc, U.M_mul, Algebra.smul_def]
      rfl), map_mul, hρ, one_mul]

/-- One mutation of the quantum seed is carried to the mutation of the pair. -/
private theorem step_lift (ρ : S₀.laurentTorus →+* K)
    (hρ : ∀ e : ℤ, ρ (algebraMap _ _ ((v ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 1)
    {U : QuantumSeed v F (doubledLabels ex)} (hU : QuantumSeed.MutationEquivalent S₀ U)
    {x : Fin m → K} {B : Matrix (Fin m) ex ℤ} (k : ex) (hx : ∀ i, x i ≠ 0)
    (hB : ∀ i j, U.B (Sum.inl i) j = B i (labelOf j))
    (hval : ∀ a, 0 ≤ a → ∀ h : U.M a ∈ S₀.laurentTorus, ρ ⟨U.M a, h⟩ = familyMonomial x a) :
    (∀ i j, (U.mutate ⟨Sum.inl k, inl_mem_doubledLabels k⟩).B (Sum.inl i) j =
        (mutationAt k x B).2 i (labelOf j)) ∧
      ∀ a, 0 ≤ a → ∀ h : (U.mutate ⟨Sum.inl k, inl_mem_doubledLabels k⟩).M a ∈ S₀.laurentTorus,
        ρ ⟨(U.mutate ⟨Sum.inl k, inl_mem_doubledLabels k⟩).M a, h⟩ =
          familyMonomial (mutationAt k x B).1 a := by
  classical
  set k' : doubledLabels ex := ⟨Sum.inl k, inl_mem_doubledLabels k⟩
  have hk' : labelOf k' = k := rfl
  have hm := U.isMutationAt_mutate k'
  set U' := U.mutate k'
  have hU' : QuantumSeed.MutationEquivalent S₀ U' := hU.trans _ _ _ (.rel _ _ (.inl ⟨k', hm⟩))
  refine ⟨fun i j => ?_, ?_⟩
  · have hkj : U.B (Sum.inl (k : Fin m)) j = B k (labelOf j) := hB _ _
    have hiff : (Sum.inl i = (k' : Fin m ⊕ ex) ∨ j = k') ↔
        (i = (k : Fin m) ∨ labelOf j = k) := by
      refine or_congr (Iff.of_eq (Sum.inl.injEq _ _)) ⟨fun e => by rw [e]; exact hk', fun e => ?_⟩
      exact Subtype.ext (by rw [← inl_labelOf j, e])
    change mutateExchangeMatrix U.B k' (Sum.inl i) j = matrixMutation _ B k i (labelOf j)
    simp only [mutateExchangeMatrix, matrixMutation, Matrix.of_apply, hiff, hB]
    split_ifs
    · rfl
    · rw [show U.B (k' : Fin m ⊕ ex) j = B k (labelOf j) from hkj, hk']
  · have hval0 : ∀ a, 0 ≤ a → a k'.1 = 0 → ∀ h : U'.M a ∈ S₀.laurentTorus,
        ρ ⟨U'.M a, h⟩ = familyMonomial x a := fun a ha h0 h => by
      simp only [hm.eq_of_apply_eq_zero a h0]
      exact hval a ha _
    have he : (0 : Fin m ⊕ ex → ℤ) ≤ Pi.single k'.1 1 := fun i => by
      rcases eq_or_ne i k'.1 with rfl | h <;> simp [*]
    -- the exchange relation
    set r := ρ ⟨U'.M (Pi.single k'.1 1), M_mem hU' he⟩
    have hp : ∀ f : Fin m ⊕ ex → ℤ, familyMonomial x (fun i => max (f i) 0) =
        ∏ i, x i ^ (f (Sum.inl i)).toNat := fun f =>
      Finset.prod_congr rfl fun i _ => by
        dsimp only
        rw [← Int.toNat_eq_max, zpow_natCast]
    have hrel : x k * r =
        ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat := by
      set P : Fin m ⊕ ex → ℤ := fun i => max (U.B i k') 0
      set N : Fin m ⊕ ex → ℤ := fun i => max (-U.B i k') 0
      have hP : 0 ≤ P := fun i => le_max_right _ _
      have hN : 0 ≤ N := fun i => le_max_right _ _
      have hPe : Pi.single k'.1 1 + U.exchangePos k' = P := by
        rw [QuantumSeed.exchangePos, ← add_assoc, add_neg_cancel, zero_add]
      have hNe : Pi.single k'.1 1 + U.exchangeNeg k' = N := by
        rw [QuantumSeed.exchangeNeg, ← add_assoc, add_neg_cancel, zero_add]
      have hxk : ρ ⟨U.M (Pi.single k'.1 1), M_mem hU he⟩ = x k := by
        rw [hval _ he, familyMonomial, Finset.prod_eq_single (k : Fin m)
          (fun i _ hi => by simp [k', hi]) (by simp)]
        simp [k']
      have e : (⟨U.M (Pi.single k'.1 1), M_mem hU he⟩ : S₀.laurentTorus) *
          ⟨U'.M (Pi.single k'.1 1), M_mem hU' he⟩ =
          algebraMap _ _ ((v ^ (Pi.single k'.1 1 ⬝ᵥ (U.Λ *ᵥ U.exchangePos k')) : ℤ[T;T⁻¹]ˣ) :
              ℤ[T;T⁻¹]) * ⟨U.M P, M_mem hU hP⟩ +
            algebraMap _ _ ((v ^ (Pi.single k'.1 1 ⬝ᵥ (U.Λ *ᵥ U.exchangeNeg k')) : ℤ[T;T⁻¹]ˣ) :
              ℤ[T;T⁻¹]) * ⟨U.M N, M_mem hU hN⟩ := by
        refine Subtype.ext ?_
        change U.M (Pi.single k'.1 1) * U'.M (Pi.single k'.1 1) = _
        rw [hm.clusterRelation, mul_add, U.M_mul, U.M_mul, hPe, hNe,
          Algebra.smul_def, Algebra.smul_def]
        rfl
      have e' := congrArg ρ e
      rw [map_mul, map_add, map_mul, map_mul, hρ, hρ, one_mul, one_mul, hxk, hval P hP,
        hval N hN] at e'
      rw [e', hp, hp]
      simp only [hB, hk']
    have hr : r = (mutationAt k x B).1 k := by
      simp only [mutationAt, Function.update_self]
      rw [eq_div_iff (hx k), mul_comm, hrel]
    -- powers of the new monomial
    intro a
    generalize hn : (a k'.1).toNat = n
    induction n generalizing a with
    | zero =>
      intro ha h
      have h0 : a k'.1 = 0 := le_antisymm (Int.toNat_eq_zero.1 hn) (ha _)
      rw [hval0 a ha h0]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases eq_or_ne i (k : Fin m) with rfl | hi
      · rw [h0, zpow_zero, zpow_zero]
      · simp only [mutationAt, Function.update_of_ne hi]
    | succ n ih =>
      intro ha h
      have hb : 0 ≤ a - Pi.single k'.1 1 := fun i => by
        rcases eq_or_ne i k'.1 with rfl | hi
        · simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simpa [hi] using ha i
      have e := map_M_mul_M ρ hρ (a := ⟨_, M_mem hU' hb⟩) (b := ⟨_, M_mem hU' he⟩)
        (c := ⟨U'.M a, h⟩) (U := U') rfl rfl (by rw [sub_add_cancel])
      rw [← e, ih _ (by simp; omega) hb, show ρ ⟨U'.M (Pi.single k'.1 1), M_mem hU' he⟩ = r from rfl,
        hr]
      simp only [familyMonomial]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (k : Fin m)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (k : Fin m)), mul_right_comm]
      congr 1
      · rcases eq_or_ne ((mutationAt k x B).1 k) 0 with h0 | h0
        · have h1 : (0 : ℤ) < a (Sum.inl (k : Fin m)) := by
            change 0 < a k'.1
            omega
          simp [h0, zero_zpow _ h1.ne']
        · rw [← zpow_add_one₀ h0]
          simp [k']
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [k', (Finset.mem_erase.1 hi).1]

/-- A chain of mutations of pairs with non-zero members is the image of a chain of mutations of
quantum seeds. -/
theorem exists_quantumLift (ρ : S₀.laurentTorus →+* K)
    (hρ : ∀ e : ℤ, ρ (algebraMap _ _ ((v ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 1)
    {T S : (Fin m → K) × Matrix (Fin m) ex ℤ}
    (hB : ∀ i j, S₀.B (Sum.inl i) j = T.2 i (labelOf j))
    (hval : ∀ a, 0 ≤ a → ∀ h : S₀.M a ∈ S₀.laurentTorus, ρ ⟨S₀.M a, h⟩ = familyMonomial T.1 a)
    (hTS : Relation.ReflTransGen
      (fun U V => IsRegularPair U ∧ ∃ k, V = mutationAt k U.1 U.2) T S) :
    ∃ U : QuantumSeed v F (doubledLabels ex),
      Relation.ReflTransGen (fun a b => ∃ i, QuantumSeed.IsMutationAt i a b) S₀ U ∧
      ∀ a, 0 ≤ a → ∀ h : U.M a ∈ S₀.laurentTorus, ρ ⟨U.M a, h⟩ = familyMonomial S.1 a := by
  suffices ∃ U : QuantumSeed v F (doubledLabels ex),
      Relation.ReflTransGen (fun a b => ∃ i, QuantumSeed.IsMutationAt i a b) S₀ U ∧
      (∀ i j, U.B (Sum.inl i) j = S.2 i (labelOf j)) ∧
      ∀ a, 0 ≤ a → ∀ h : U.M a ∈ S₀.laurentTorus, ρ ⟨U.M a, h⟩ = familyMonomial S.1 a from
    this.imp fun U h => ⟨h.1, h.2.2⟩
  induction hTS with
  | refl => exact ⟨S₀, .refl, hB, hval⟩
  | tail _ hs ih =>
    obtain ⟨hreg, k, rfl⟩ := hs
    obtain ⟨U, hchain, hUB, hUval⟩ := ih
    exact ⟨_, hchain.tail ⟨_, U.isMutationAt_mutate _⟩,
      step_lift ρ hρ (QuantumSeed.mutationEquivalent_of_reflTransGen hchain) k hreg.1 hUB hUval⟩

end Cluster.SkewSymmetrizableSeed
