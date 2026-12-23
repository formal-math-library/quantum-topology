/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.BipartiteMatrix
import Canon.Cluster.ReachableClusters
import Canon.Lemmas.Cluster.CoefficientTransfer.BoundarySeed
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Seeds with a frozen copy of the labels and seeds with tropical coefficients

A seed on the labels `Fin (n + n)`, the last `n` frozen, whose members are the indeterminates, is
the image of a seed with coefficients in the tropical semifield of `n` generators, and so are all
seeds reached from it, each step matching a mutation.

## Main definitions

* `Cluster.mutableEquiv`: the exchangeable labels are the vertices.
* `Cluster.IsCoefficientImage`: a pair is the image of a seed with tropical coefficients.

## Main statements

* `Cluster.exists_isCoefficientImage`, `Cluster.IsCoefficientImage.exists_of_reachable`.
-/

noncomputable section

namespace Cluster

open ClusterAlgebra MvPolynomial SkewSymmetrizableSeed

variable {n : ℕ}

/-- The exchangeable labels are the vertices. -/
def mutableEquiv (n : ℕ) : Fin n ≃ mutableLabels n where
  toFun i := ⟨Fin.castAdd n i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩⟩
  invFun := mutableVertex
  left_inv _ := rfl
  right_inv _ := rfl

/-- The label of a vertex. -/
@[simp]
theorem coe_mutableEquiv (i : Fin n) : (mutableEquiv n i : Fin (n + n)) = Fin.castAdd n i :=
  rfl

/-- The vertex of the label of a vertex. -/
@[simp]
theorem mutableVertex_mutableEquiv (i : Fin n) : mutableVertex (mutableEquiv n i) = i :=
  rfl

/-- A frozen label is not the label of a vertex. -/
theorem natAdd_ne_castAdd (s i : Fin n) : Fin.natAdd n s ≠ Fin.castAdd n i := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

variable {K : Type*} [Field K]

/-- The pair `T` is the image under `f` of the seed `S` with coefficients in the tropical
semifield on the frozen labels, these going to the members `b`. -/
structure IsCoefficientImage
    (S : SemifieldSeed (FreeTropicalSemifield (Fin n))
      (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n))
    (f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+* K) (b : Fin n → K)
    (T : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ) : Prop where
  /-- The exchangeable members. -/
  cluster : ∀ i, T.1 (Fin.castAdd n i) = f (S.x i)
  /-- The frozen members. -/
  frozen : ∀ s, T.1 (Fin.natAdd n s) = b s
  /-- The principal part. -/
  principal : ∀ i j, T.2 (Fin.castAdd n i) (mutableEquiv n j) = S.B i j
  /-- The exponents of the coefficients. -/
  exponent : ∀ s j, (Multiplicative.toAdd (S.y j)) s = T.2 (Fin.natAdd n s) (mutableEquiv n j)

/-- Mutation keeps being a coefficient image. -/
theorem IsCoefficientImage.mutationAt
    {S : SemifieldSeed (FreeTropicalSemifield (Fin n))
      (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n)}
    {f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+* K} {b : Fin n → K}
    (hf : ∀ p : FreeTropicalSemifield (Fin n),
      f (SemifieldSeed.coeff p) = ∏ s, b s ^ (Multiplicative.toAdd p) s)
    (hb : ∀ s, b s ≠ 0) {T : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (h : IsCoefficientImage S f b T) (k : Fin n) :
    IsCoefficientImage (S.mutate k) f b
      (SkewSymmetrizableSeed.mutationAt (mutableEquiv n k) T.1 T.2) := by
  classical
  set c : Fin n → Fin n → ℤ := fun s j => T.2 (Fin.natAdd n s) (mutableEquiv n j) with hc
  set y1 : FreeTropicalSemifield (Fin n) := S.y k + 1 with hy1
  have hone : ∀ s, (Multiplicative.toAdd y1) s = min (c s k) 0 := fun s => by
    rw [show Multiplicative.toAdd y1 = Multiplicative.toAdd (S.y k) ⊓ 0 from rfl,
      Finsupp.inf_apply, h.exponent s k]
    rfl
  have hm1 : f (SemifieldSeed.coeff y1) = ∏ s, b s ^ min (c s k) 0 := by
    rw [hf]
    exact Finset.prod_congr rfl fun s _ => by rw [hone s]
  have hy : f (SemifieldSeed.coeff (S.y k)) =
      (∏ s, b s ^ (c s k).toNat) * ∏ s, b s ^ min (c s k) 0 := by
    rw [hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← zpow_natCast, ← zpow_add₀ (hb s), h.exponent s k]
    congr 1
    show c s k = _
    omega
  have hneg : ∀ s, b s ^ (-c s k).toNat * b s ^ min (c s k) 0 = 1 := fun s => by
    rw [← zpow_natCast, ← zpow_add₀ (hb s)]
    convert zpow_zero (b s) using 2
    omega
  refine ⟨fun i => ?_, fun s => ?_, fun i j => ?_, fun s j => ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · simp only [SkewSymmetrizableSeed.mutationAt, coe_mutableEquiv, Function.update_self,
        SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, map_div₀, map_mul, map_add,
        map_prod, map_pow, Fin.prod_univ_add, h.cluster, h.frozen, h.principal, hy, ← hy1, hm1]
      have hm : ∏ s, b s ^ min (c s i) 0 ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun s _ => zpow_ne_zero _ (hb s)
      have hn : (∏ s, b s ^ (-c s i).toNat) * ∏ s, b s ^ min (c s i) 0 = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun s _ => hneg s
      rw [← div_div]
      congr 1
      rw [eq_div_iff hm]
      linear_combination (∏ l, f (S.x l) ^ (-S.B l i).toNat) * hn
    · simp only [SkewSymmetrizableSeed.mutationAt, coe_mutableEquiv, SemifieldSeed.mutate]
      rw [Function.update_of_ne (fun he => hi (Fin.castAdd_injective n n he)),
        Function.update_of_ne hi, h.cluster]
  · simp only [SkewSymmetrizableSeed.mutationAt, coe_mutableEquiv]
    rw [Function.update_of_ne (natAdd_ne_castAdd s k), h.frozen]
  · simp only [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate]
    by_cases hij : i = k ∨ j = k
    · rw [matrixMutation_of_eq _ _ _ _ _ (hij.imp (fun e => by rw [e, coe_mutableEquiv])
        (congrArg _)), matrixMutation_of_eq id _ _ _ _ hij, h.principal]
    · rw [not_or] at hij
      rw [matrixMutation_of_ne (fun l : mutableLabels n => (l : Fin (n + n))) T.2
          (mutableEquiv n k) (Fin.castAdd n i) (mutableEquiv n j) (fun e => hij.1 (Fin.castAdd_injective n n e))
        (fun e => hij.2 ((mutableEquiv n).injective e)),
        matrixMutation_of_ne id _ _ _ _ hij.1 hij.2, coe_mutableEquiv, h.principal, h.principal,
        h.principal]
      rfl
  · simp only [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate]
    rcases eq_or_ne j k with rfl | hj
    · rw [if_pos rfl, matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl), toAdd_inv, Finsupp.neg_apply,
        h.exponent]
    · rw [if_neg hj, matrixMutation_of_ne (fun l : mutableLabels n => (l : Fin (n + n))) T.2
          (mutableEquiv n k) (Fin.natAdd n s) (mutableEquiv n j) (fun e => natAdd_ne_castAdd s k e)
        (fun e => hj ((mutableEquiv n).injective e)), coe_mutableEquiv, h.principal, toAdd_mul,
        toAdd_mul, toAdd_zpow, toAdd_zpow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hone, h.exponent, h.exponent]
      show c s j + max (S.B k j) 0 * c s k + -S.B k j * min (c s k) 0 =
        c s j + max (c s k) 0 * S.B k j + c s k * max (-S.B k j) 0
      rcases le_total 0 (c s k) with h1 | h1 <;> rcases le_total 0 (S.B k j) with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, neg_nonneg.2, neg_nonpos.2,
          h1, h2] <;> ring

/-- The images of the indeterminates under an injective map from rational polynomials are
algebraically independent over the integers. -/
theorem algebraicIndependent_int_of_injective {σ τ : Type*} {g : MvPolynomial σ ℚ →+* K}
    (hg : Function.Injective g) {e : τ → σ} (he : Function.Injective e) :
    AlgebraicIndependent ℤ fun u => g (X (e u)) := by
  suffices h : AlgebraicIndependent ℤ fun u => g (X u) from h.comp e he
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hev : ∀ r : MvPolynomial σ ℤ,
      aeval (fun u => g (X u)) r = g (MvPolynomial.map (Int.castRingHom ℚ) r) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => rw [aeval_C, MvPolynomial.map_C, eq_intCast, eq_intCast, map_intCast, map_intCast]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, MvPolynomial.map_X]
  exact MvPolynomial.map_injective _ Int.cast_injective
    ((hg ((hev p).symm.trans (hp.trans (map_zero _).symm))).trans (map_zero _).symm)

/-- The indeterminates with any matrix of skew-symmetrizable principal part are a coefficient
image. -/
theorem exists_isCoefficientImage (B : Matrix (Fin (n + n)) (mutableLabels n) ℤ)
    (hB : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).IsSkewSymmetrizable) :
    ∃ (S : SemifieldSeed (FreeTropicalSemifield (Fin n))
        (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n))
      (f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+*
        FractionRing (MvPolynomial (Fin (n + n)) ℚ)),
      IsCoefficientImage S f
          (fun s => algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X (Fin.natAdd n s)))
          (fun u => algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u), B) ∧
        ∀ p : FreeTropicalSemifield (Fin n), f (SemifieldSeed.coeff p) =
          ∏ s, algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X (Fin.natAdd n s)) ^
            (Multiplicative.toAdd p) s := by
  classical
  set x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
    algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u) with hx
  have hw := (algebraicIndependent_int_of_injective
      (IsFractionRing.injective (MvPolynomial (Fin (n + n)) ℚ)
        (FractionRing (MvPolynomial (Fin (n + n)) ℚ))))
    (finSumFinEquiv (m := n) (n := n)).injective
  obtain ⟨S, f, hSB, hy, hfx, hfc, -⟩ := exists_seed_of_algebraicIndependent hw hB
    (Matrix.of fun s j => B (Fin.natAdd n s) (mutableEquiv n j))
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hfx hfc
  refine ⟨S, f, ⟨fun i => (hfx i).symm, fun s => rfl, fun i j => by rw [hSB]; rfl, fun s j => ?_⟩,
    hfc⟩
  rw [hy j, toAdd_prod, Finsupp.finsetSum_apply, Finset.sum_eq_single s]
  · simp [FreeTropicalSemifield.generator]
  · intro t _ ht
    simp [FreeTropicalSemifield.generator, Finsupp.single_eq_of_ne (Ne.symm ht)]
  · exact fun h => absurd (Finset.mem_univ s) h

/-- The pairs reached from a coefficient image are the images of reachable seeds. -/
theorem IsCoefficientImage.exists_of_reachable
    {S : SemifieldSeed (FreeTropicalSemifield (Fin n))
      (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n)}
    {f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+* K} {b : Fin n → K}
    (hf : ∀ p : FreeTropicalSemifield (Fin n),
      f (SemifieldSeed.coeff p) = ∏ s, b s ^ (Multiplicative.toAdd p) s)
    (hb : ∀ s, b s ≠ 0) {T T' : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (h : IsCoefficientImage S f b T) (hr : LabelledReachable T T') :
    ∃ S', S.Reachable S' ∧ IsCoefficientImage S' f b T' := by
  induction hr with
  | refl => exact ⟨S, Relation.ReflTransGen.refl, h⟩
  | @tail U V _ hs ih =>
    obtain ⟨S', hS', hU⟩ := ih
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
    exact ⟨S'.mutate k, Relation.ReflTransGen.tail hS' ⟨k, rfl⟩, hU.mutationAt hf hb k⟩

end Cluster
