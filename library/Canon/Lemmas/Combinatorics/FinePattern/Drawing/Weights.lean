/-
Weights on a complex and on its fine subdivision.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Weights of the fine subdivision

A point of a complex is a weight on its vertices: nonnegative, of sum one, supported on a simplex.
A vertex of the fine subdivision is such a point: an old vertex, the middle of an edge, or the point
with weight one half at one corner of a triangle and one quarter at the other two.  Linearly
extended this maps the weights on the subdivision one to one onto those of the complex.

## Main definitions and results

* `FinePattern.weights`, `FinePattern.body`: the weights on a simplex and on a complex.
* `FinePattern.openWeights`: the weights without zero on a simplex.
* `FinePattern.fineWeights`: the linear extension.
-/

universe u

noncomputable section

open Set

namespace FinePattern

variable {V : Type u}

/-- The weights on a finite set of vertices. -/
def weights (t : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ t, x v = 0) ∧ ∑ v ∈ t, x v = 1}

/-- The weights that vanish nowhere on their set of vertices. -/
def openWeights (t : Finset V) : Set (V → ℝ) := {x ∈ weights t | ∀ v ∈ t, 0 < x v}

/-- The simplices of a complex, vertices included. -/
def simplices (K : Set (Finset V)) : Set (Finset V) := {t | t ∈ K ∨ t.card = 1}

/-- The weights on the simplices of a complex. -/
def body (K : Set (Finset V)) : Set (V → ℝ) := ⋃ t ∈ simplices K, weights t

theorem weights_mono {s t : Finset V} (h : s ⊆ t) : weights s ⊆ weights t :=
  fun _ ⟨h0, hs, h1⟩ => ⟨h0, fun v hv => hs v fun hv' => hv (h hv'),
    (Finset.sum_subset h fun v _ hv => hs v hv).symm.trans h1⟩

theorem weights_subset_body {K : Set (Finset V)} {t : Finset V} (h : t ∈ simplices K) :
    weights t ⊆ body K :=
  fun _ hx => mem_biUnion h hx

/-- A weight on two sets of vertices is one on their common part. -/
theorem weights_inter [DecidableEq V] {s t : Finset V} {x : V → ℝ} (hs : x ∈ weights s)
    (ht : x ∈ weights t) : x ∈ weights (s ∩ t) := by
  refine ⟨hs.1, fun v hv => ?_, (Finset.sum_subset Finset.inter_subset_left fun v hv hn => ?_).trans
    hs.2.2⟩
  · by_cases hv' : v ∈ s
    · exact ht.2.1 v fun h => hv (Finset.mem_inter.2 ⟨hv', h⟩)
    · exact hs.2.1 v hv'
  · exact ht.2.1 v fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩)

/-- A weight is in the open weights of a subset, its support. -/
theorem exists_openWeights {t : Finset V} {x : V → ℝ} (hx : x ∈ weights t) :
    ∃ s ⊆ t, x ∈ openWeights s := by
  classical
  refine ⟨t.filter (x · ≠ 0), Finset.filter_subset _ _, ⟨hx.1, fun v hv => ?_, ?_⟩,
    fun v hv => (hx.1 v).lt_of_ne' (Finset.mem_filter.1 hv).2⟩
  · by_contra h
    exact hv (Finset.mem_filter.2 ⟨by_contra fun h' => h (hx.2.1 v h'), h⟩)
  · rw [Finset.sum_filter_ne_zero]
    exact hx.2.2

theorem convex_weights (t : Finset V) : Convex ℝ (weights t) := by
  rintro x ⟨hx0, hxs, hx1⟩ y ⟨hy0, hys, hy1⟩ a b ha hb hab
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hx0 v)) (mul_nonneg hb (hy0 v))
  · simp [hxs v hv, hys v hv]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, hy1, hab]

theorem convex_openWeights (t : Finset V) : Convex ℝ (openWeights t) := by
  rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ a b ha hb hab
  refine ⟨convex_weights t hx hy ha hb hab, fun v hv => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    simpa [hab] using hy0 v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx0 v hv)) (mul_nonneg hb (hy.1 v))

theorem isClosed_weights (t : Finset V) : IsClosed (weights t) := by
  simp only [weights, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    ((isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const))

theorem isCompact_weights (t : Finset V) : IsCompact (weights t) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_weights t)
    (fun x hx v _ => ⟨hx.1 v, ?_⟩)
  by_cases hv : v ∈ t
  · exact hx.2.2 ▸ Finset.single_le_sum (fun w _ => hx.1 w) hv
  · exact (hx.2.1 v hv).le.trans zero_le_one

/-- The open weights are dense in the weights. -/
theorem weights_subset_closure_openWeights (t : Finset V) :
    weights t ⊆ closure (openWeights t) := by
  classical
  intro x hx
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [weights] at hx
  let c : V → ℝ := fun v => if v ∈ t then (t.card : ℝ)⁻¹ else 0
  have hpos : (0 : ℝ) < (t.card : ℝ)⁻¹ := by
    have : 0 < t.card := ht.card_pos
    positivity
  have hc : c ∈ openWeights t := by
    refine ⟨⟨fun v => ?_, fun v hv => if_neg hv, ?_⟩, fun v hv => by simp [c, hv, hpos]⟩
    · simp only [c]; split <;> positivity
    · rw [Finset.sum_congr rfl fun v hv => if_pos hv, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast ht.card_pos.ne')
  have hsub : (fun r : ℝ => (1 - r) • x + r • c) '' Ioo 0 1 ⊆ openWeights t := by
    rintro _ ⟨r, ⟨h0, h1⟩, rfl⟩
    refine ⟨convex_weights t hx hc.1 (by linarith) h0.le (by ring), fun v hv => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx.1 v)) (mul_pos h0 (hc.2 v hv))
  refine closure_mono hsub ?_
  have h := mem_closure_image (f := fun r : ℝ => (1 - r) • x + r • c)
    (s := Ioo (0 : ℝ) 1) (x := 0)
    (Continuous.continuousAt (by fun_prop)) (by rw [closure_Ioo zero_ne_one]; simp)
  simpa using h

/-- A node of the subdivision as a weight. -/
def nodeWeight [DecidableEq V] : Node V → V → ℝ
  | .old a, v => if v = a then 1 else 0
  | .mid e, v => if v ∈ e then 1 / 2 else 0
  | .inner t a, v => if v = a then 1 / 2 else if v ∈ t then 1 / 4 else 0

variable [DecidableEq V] {K : Set (Finset V)}

/-- **Linear extension**: a weight on the subdivision as a weight on the complex. -/
def fineWeights (x : FineVertex K → ℝ) (v : V) : ℝ := ∑ᶠ n, x n * nodeWeight n.1 v

/-- On a simplex it is a finite sum. -/
theorem fineWeights_eq_sum {τ : Finset (FineVertex K)} {x : FineVertex K → ℝ}
    (hx : x ∈ weights τ) : fineWeights x = fun v => ∑ n ∈ τ, x n * nodeWeight n.1 v :=
  funext fun v => finsum_eq_sum_of_support_subset _ fun n hn => by
    by_contra h
    exact hn (by simp [hx.2.1 n (by simpa using h)])

/-- It is continuous on each simplex. -/
theorem continuousOn_fineWeights (τ : Finset (FineVertex K)) :
    ContinuousOn (fineWeights (K := K)) (weights τ) :=
  (Continuous.continuousOn (f := fun x v => ∑ n ∈ τ, x n * nodeWeight n.1 v) (by fun_prop)).congr
    fun _ hx => fineWeights_eq_sum hx

/-- A node lies in each simplex that holds its vertices. -/
theorem nodeWeight_mem {n : Node V} (hn : n.IsValid K) {t : Finset V}
    (h : ∀ v, nodeWeight n v ≠ 0 → v ∈ t) : nodeWeight n ∈ weights t := by
  refine ⟨fun v => ?_, fun v hv => by_contra fun h' => hv (h v h'), ?_⟩
  · cases n <;> simp only [nodeWeight] <;> split_ifs <;> norm_num
  cases n with
  | old a =>
    simp only [nodeWeight, Finset.sum_ite_eq']
    exact if_pos (h a (by simp [nodeWeight]))
  | mid e =>
    obtain ⟨-, he⟩ := hn
    simp only [nodeWeight]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 fun v hv => h v (by simp [nodeWeight, hv]),
      Finset.sum_const, he]
    norm_num
  | inner s a =>
    obtain ⟨-, hs, ha⟩ := hn
    have hst : s ⊆ t := fun v hv => h v (by simp only [nodeWeight]; split_ifs <;> norm_num)
    rw [← Finset.sum_subset hst fun v _ hv => by
      have : v ≠ a := fun e => hv (e ▸ ha)
      simp [nodeWeight, hv, this], ← Finset.add_sum_erase s _ ha,
      Finset.sum_congr rfl fun v hv => show nodeWeight (.inner s a) v = (1 / 4 : ℝ) by
        simp [nodeWeight, Finset.ne_of_mem_erase hv, Finset.mem_of_mem_erase hv],
      Finset.sum_const, Finset.card_erase_of_mem ha, hs]
    simp [nodeWeight]
    norm_num

/-- A simplex goes into each simplex that holds its nodes. -/
theorem fineWeights_mem {τ : Finset (FineVertex K)} {x : FineVertex K → ℝ} (hx : x ∈ weights τ)
    {t : Finset V} (h : ∀ n ∈ τ, ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ t) :
    fineWeights x ∈ weights t := by
  rw [fineWeights_eq_sum hx]
  have hn := fun n (hn : n ∈ τ) => nodeWeight_mem (K := K) n.2 (h n hn)
  refine ⟨fun v => Finset.sum_nonneg fun n h' => mul_nonneg (hx.1 n) ((hn n h').1 v),
    fun v hv => Finset.sum_eq_zero fun n h' => by rw [(hn n h').2.1 v hv, mul_zero], ?_⟩
  rw [Finset.sum_comm, ← hx.2.2]
  exact Finset.sum_congr rfl fun n h' => by rw [← Finset.mul_sum, (hn n h').2.2, mul_one]

end FinePattern

end
