import Canon.Lemmas.Graph.SmallNorm.Rigid
import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.Subfactor.LabelGraph.Multiplicity
import Canon.Lemmas.Subfactor.PrincipalGraphConnected
import Canon.Subfactor.Amenable.Sanity
import Canon.Subfactor.CentralVectors.Sanity
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.Witnesses.GapGrowth
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The growth of the relative commutants and the norm of the principal graph

In a Jones tower `T` of an inclusion of factors of type II₁ of finite index the dimension of
`(T 0)' ∩ T k` is the number of closed walks of length `2 k` at the base of the principal graph `Γ`,
so it is at most `‖Γ‖ ^ (2 k)`. Hence the inclusion is amenable when these dimensions grow as fast
as the powers of the index.

## Main results

* `ComparisonTheorems.StronglyAmenable.finrank_relativeCommutant_eq`: the dimensions count closed walks.
* `ComparisonTheorems.StronglyAmenable.finrank_relativeCommutant_le`: the dimensions and the norm.
* `ComparisonTheorems.StronglyAmenable.isAmenable_of_lt_finrank`: growth and amenability.
-/

open scoped ENNReal

namespace ComparisonTheorems.StronglyAmenable

variable {V : Type*}

open SmallNormGraph

/-- In a locally finite graph only finitely many vertices are reached by walks of a given length
from the base. -/
theorem finite_support_walkCount (Γ : PointedGraph V) (hfin : ∀ x, {y | Γ.adj x y ≠ 0}.Finite)
    (k : ℕ) : (Function.support (Γ.walkCount k)).Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton Γ.base).subset fun v hv => ?_
    by_contra h
    classical
    exact hv ((Γ.walkCount_zero v).trans (if_neg h))
  | succ k ih =>
    refine (ih.biUnion fun x _ => hfin x).subset fun v hv => ?_
    obtain ⟨w, hw⟩ : ∃ w, Γ.walkCount k w * Γ.adj v w ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (finsum_eq_zero_of_forall_eq_zero h)
    exact Set.mem_biUnion (left_ne_zero_of_mul hw) fun h => right_ne_zero_of_mul hw
      ((Γ.adj_comm _ _).trans h)

/-- The walks of length `k` from the base have square sum at most `c ^ (2 * k)` in a graph of norm
at most `c`. -/
theorem sum_walkCount_sq_le (Γ : PointedGraph V) (hfin : ∀ x, {y | Γ.adj x y ≠ 0}.Finite) {c : ℝ}
    (hc : NormLE Γ.adj c) (k : ℕ) (t : Finset V) :
    ∑ v ∈ t, (Γ.walkCount k v : ℝ) ^ 2 ≤ (c ^ 2) ^ k := by
  classical
  induction k generalizing t with
  | zero =>
    simp only [Γ.walkCount_zero, pow_zero]
    calc ∑ v ∈ t, (((if v = Γ.base then 1 else 0 : ℕ) : ℝ)) ^ 2
        = ∑ v ∈ t, if v = Γ.base then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> norm_num
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    let s := (finite_support_walkCount Γ hfin k).toFinset
    have h : ∀ v, (Γ.walkCount (k + 1) v : ℝ) =
        ∑ w ∈ s, (Γ.adj v w : ℝ) * (Γ.walkCount k w : ℝ) := fun v => by
      rw [Γ.walkCount_succ, finsum_eq_sum_of_support_subset (s := s) _ fun w hw => by
        rw [Set.Finite.coe_toFinset]
        exact left_ne_zero_of_mul hw]
      push_cast
      exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    simp only [h]
    calc ∑ v ∈ t, (∑ w ∈ s, (Γ.adj v w : ℝ) * (Γ.walkCount k w : ℝ)) ^ 2
        ≤ c ^ 2 * ∑ w ∈ s, (Γ.walkCount k w : ℝ) ^ 2 := hc s t _
      _ ≤ c ^ 2 * (c ^ 2) ^ k := mul_le_mul_of_nonneg_left (ih s) (sq_nonneg c)
      _ = (c ^ 2) ^ (k + 1) := (pow_succ' _ _).symm

/-- **Closed walks and the norm.** In a locally finite graph the number of closed walks of length
`2 k` at the base is at most the `2 k`-th power of the norm. -/
theorem walkCount_base_le (Γ : PointedGraph V) (hfin : ∀ x, {y | Γ.adj x y ≠ 0}.Finite) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : Γ.graphNorm ≤ ENNReal.ofReal c) (k : ℕ) :
    (Γ.walkCount (2 * k) Γ.base : ℝ) ≤ (c ^ 2) ^ k := by
  have h := sum_walkCount_sq_le Γ hfin ((graphNorm_le_iff Γ hc0).1 hc) (2 * k) {Γ.base}
  rw [Finset.sum_singleton, show (c ^ 2) ^ (2 * k) = ((c ^ 2) ^ k) ^ 2 by
    rw [mul_comm, pow_mul]] at h
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).1 h

open Subfactor Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Γ : PointedGraph V}

/-- A principal graph `Γ` of an inclusion with a Jones tower `T` is locally finite and connected,
and the dimension of the relative commutant `(T 0)' ∩ T (k + 1)` is the number of closed walks of
length `2 * (k + 1)` at its base. -/
theorem finrank_relativeCommutant_eq (hJ : IsJonesTower N M T e tr) (hΓ : N.IsPrincipalGraph M Γ) :
    (∀ x, {y | Γ.adj x y ≠ 0}.Finite) ∧
      (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Connected ∧ ∀ k,
        finrank ℂ (relativeCommutant (T 0) (T (k + 1))) = Γ.walkCount (2 * (k + 1)) Γ.base := by
  obtain ⟨hN, hM, hNM, hidx, hΓ⟩ := hΓ
  obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, -, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  have hconn := Subfactor.IsPrincipalGraph.connected hEN hEl hEr b bs hb hbs hPN hPM hΓ
  obtain ⟨-, X, hL, hbase⟩ := hΓ
  refine ⟨TensorPowerSucc.finite_neighbours hEl hEr hEN b bs hb hbs hPN hPM hL, hconn,
    fun k => ?_⟩
  have h2 := (TowerCentralVectorsSanity.finite_towerCentralVectors hJ k.succPNat).2.1
  have h3 := TowerCentralVectorsSanity.finrank_towerCentralVectors_eq hJ k.succPNat
  have h4 := TensorPowerSucc.finrank_central_eq_walkCount hEl hEr hEN b bs hb hbs hPN hPM hL hbase k
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← h4]
  exact (h3.symm.trans h2).symm

/-- The relative commutant `(T 0)' ∩ T (k + 1)` of a Jones tower has dimension at most
`c ^ (2 * (k + 1))` when some principal graph of the inclusion has norm at most `c`. -/
theorem finrank_relativeCommutant_le (hJ : IsJonesTower N M T e tr) (hΓ : N.IsPrincipalGraph M Γ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : Γ.graphNorm ≤ ENNReal.ofReal c) (k : ℕ) :
    (finrank ℂ (relativeCommutant (T 0) (T (k + 1))) : ℝ) ≤ (c ^ 2) ^ (k + 1) := by
  obtain ⟨hfin, -, h⟩ := finrank_relativeCommutant_eq hJ hΓ
  rw [h]
  exact walkCount_base_le Γ hfin hc0 hc (k + 1)

/-- **Growth and amenability.** If for every real `r` below the index some `(T 0)' ∩ T k` with
`k ≥ 1` has dimension above `r ^ k`, then the inclusion is amenable. -/
theorem isAmenable_of_lt_finrank {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hJ : IsJonesTower N M T e tr)
    (h : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < VonNeumannAlgebra.jonesIndex N M →
      ∃ k, r ^ (k + 1) < finrank ℂ (relativeCommutant (T 0) (T (k + 1)))) : IsAmenable N M := by
  have hN := hJ.isIIOneFactor_fst
  have hM := hJ.isIIOneFactor_snd
  have hNM := hJ.le
  have hidx := hJ.index_ne_top
  obtain ⟨V, Γ, hΓ⟩ := (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM hidx).1
  refine (AmenableSanity.isAmenable_iff_jonesIndex_le hN hM hNM hidx hΓ).2
    (le_of_not_gt fun hlt => ?_)
  have htop : Γ.graphNorm ≠ ⊤ := fun h0 => by
    rw [h0] at hlt
    exact absurd hlt (by simp)
  have hc : ENNReal.ofReal Γ.graphNorm.toReal = Γ.graphNorm := ENNReal.ofReal_toReal htop
  obtain ⟨k, hk⟩ := h (Γ.graphNorm.toReal ^ 2) (sq_nonneg _) (by
    rwa [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hc])
  exact hk.not_ge (finrank_relativeCommutant_le hJ ⟨hN, hM, hNM, hidx, hΓ⟩ ENNReal.toReal_nonneg
    hc.ge k)

end ComparisonTheorems.StronglyAmenable
