/-
Log-canonical brackets along sequences of mutations of seeds.
-/
import Canon.Cluster.LogCanonical
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.PoissonMutation

/-!
# Compatible Poisson brackets of a cluster algebra of geometric type

The condition `Bᵀ Ω = [D 0]` at the initial seed is carried along every sequence of mutations, so
the bracket is log-canonical in every extended cluster; conversely, log-canonicity after one
mutation in each direction gives the condition at the initial seed.
-/

noncomputable section

namespace Cluster.SkewSymmetrizableSeed

open PoissonAlgebra

variable {m : ℕ} {ex : Finset (Fin m)}

/-- The principal part of a mutated exchange matrix is the mutated principal part. -/
theorem principalPart_mutationAt (B : Matrix (Fin m) ex ℤ) (k : ex) :
    principalPart (matrixMutation (fun j : ex => (j : Fin m)) B k) =
      matrixMutation id (principalPart B) k := by
  ext j l
  simp [principalPart, matrixMutation]

/-- A skew-symmetrizable principal part is sign-skew-symmetric. -/
theorem pos_iff_neg_of_isSkewSymmetrizable {B : Matrix (Fin m) ex ℤ}
    (h : (principalPart B).IsSkewSymmetrizable) (a b : ex) : 0 < B a b ↔ B b a < 0 := by
  obtain ⟨d, hd, h⟩ := h
  have e : d a * B a b = -(d b * B b a) := h a b
  have ha := hd a
  have hb := hd b
  constructor <;> intro hs
  · by_contra! hc
    nlinarith
  · by_contra! hc
    nlinarith

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {P : PoissonAlgebra K F}

/-- One mutation of an extended cluster on which a bracket is log-canonical with a pair gives
another one, with the same diagonal matrix. -/
theorem exists_pair_mutationAt [CharZero K] {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    {Ω : Matrix (Fin m) (Fin m) K} {D : ex → K} (hP : P.IsLogCanonicalWith x Ω)
    (hD : IsPoissonPair (fun j : ex => (j : Fin m)) B (fun i j => Ω i j) D)
    (hB : (principalPart B).IsSkewSymmetrizable) (k : ex) :
    ∃ Ω' : Matrix (Fin m) (Fin m) K, P.IsLogCanonicalWith (mutationAt k x B).1 Ω' ∧
      IsPoissonPair (fun j : ex => (j : Fin m)) (mutationAt k x B).2 (fun i j => Ω' i j) D := by
  let f : ex → Fin m := fun j => (j : Fin m)
  have hskew : ∀ i j, Ω i j = -Ω j i := fun i j => by
    simpa using congrFun (congrFun hP.1 j) i
  have hdiag : ∀ i, Ω i i = 0 := fun i => by
    have h2 : (2 : K) * Ω i i = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.2 (hskew i i)
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  let Ω' : Matrix (Fin m) (Fin m) K := Matrix.of (exchangeForm f B k fun i j => Ω i j)
  have hskew' : ∀ i j, Ω' i j = -Ω' j i := fun i j => exchangeForm_skew hskew i j
  refine ⟨Ω', ⟨?_, fun i j => ?_⟩,
    hD.mutate Subtype.val_injective hskew hdiag (pos_iff_neg_of_isSkewSymmetrizable hB)⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact hskew' j i
  have hy' : ∀ i, i ≠ f k → (mutationAt k x B).1 i = x i := fun i hi =>
    Function.update_of_ne hi _ _
  by_cases hk : x (f k) = 0
  · have h0 : (mutationAt k x B).1 (f k) = 0 := by
      simp [mutationAt, f, show x k = 0 from hk]
    rcases eq_or_ne i (f k) with rfl | hi
    · simp [h0]
    rcases eq_or_ne j (f k) with rfl | hj
    · simp [h0]
    rw [hy' i hi, hy' j hj, hP.2]
    simp [Ω', exchangeForm, hi, hj]
  · refine bracket_exchange (f := f) (B := B) (k := k) (Ω := fun i j => Ω i j) P hP.2 hy' hk ?_
      (fun j hj => ?_) i j
    · have hk' : x k ≠ 0 := hk
      simp only [mutationAt, f, Function.update_self]
      rw [mul_div_cancel₀ _ hk']
    · rw [hD k j, if_neg hj.symm]

/-- **A pair at the initial seed makes the bracket compatible.** -/
theorem isClusterCompatible_of_pair [CharZero K] {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    {Ω : Matrix (Fin m) (Fin m) K} {D : ex → K} (hP : P.IsLogCanonicalWith x Ω)
    (hD : IsPoissonPair (fun j : ex => (j : Fin m)) B (fun i j => Ω i j) D)
    (hB : (principalPart B).IsSkewSymmetrizable) : P.IsClusterCompatible x B := by
  intro T hT
  suffices h : (∃ Ω' : Matrix (Fin m) (Fin m) K, P.IsLogCanonicalWith T.1 Ω' ∧
      IsPoissonPair (fun j : ex => (j : Fin m)) T.2 (fun i j => Ω' i j) D) ∧
      (principalPart T.2).IsSkewSymmetrizable from ⟨_, h.1.choose_spec.1⟩
  induction hT with
  | refl => exact ⟨⟨Ω, hP, hD⟩, hB⟩
  | @tail U V _ hUV ih =>
    obtain ⟨k, rfl⟩ := hUV
    obtain ⟨⟨Ω', hP', hD'⟩, hB'⟩ := ih
    refine ⟨exists_pair_mutationAt hP' hD' hB' k, ?_⟩
    change (principalPart (matrixMutation (fun j : ex => (j : Fin m)) U.2 k)).IsSkewSymmetrizable
    rw [principalPart_mutationAt]
    exact isSkewSymmetrizable_matrixMutation hB' k

/-- **A compatible bracket has a pair at the initial seed**, when no column of the exchange
matrix is zero. -/
theorem sum_mul_eq_zero_of_isClusterCompatible {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    {Ω : Matrix (Fin m) (Fin m) K} (hx : AlgebraicIndependent K x)
    (hP : P.IsLogCanonicalWith x Ω) (hc : P.IsClusterCompatible x B)
    (hB : ∀ k, ∃ i, B i k ≠ 0) (k : ex) {j : Fin m} (hj : j ≠ k) :
    ∑ i, (B i k : K) * Ω i j = 0 := by
  obtain ⟨Ω', hΩ'⟩ := hc (mutationAt k x B) (Relation.ReflTransGen.single ⟨k, rfl⟩)
  have h := hΩ'.2 k j
  simp only [mutationAt, Function.update_self, Function.update_of_ne hj] at h
  refine sum_mul_eq_zero_of_bracket_exchange (f := fun j : ex => (j : Fin m))
    (Ω := fun i j => Ω i j) P hx hP.2 (hB k) ?_ h
  rw [mul_div_cancel₀ _ (hx.ne_zero k)]

end Cluster.SkewSymmetrizableSeed
