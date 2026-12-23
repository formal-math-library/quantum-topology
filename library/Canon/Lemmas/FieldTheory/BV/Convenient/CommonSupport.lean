/-
Bounded sets of observables have common supports.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Supports of bounded sets of observables

A set of observables on an open `U` which is bounded on every section over a power of `U` is
bounded on every smooth array, and in each polynomial degree the supports lie in the power of one
compact subset of `U`: otherwise a locally finite sum of test arrays would be a section with
unbounded values.

## Main results

* `BVTheory.exists_bound_of_isScalarlyBounded`: bounds on smooth arrays.
* `BVTheory.exists_common_support`: the common compact set.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {U : Set M} {d : ℤ}
  {B : Set (Jet E)}

/-- A bounded set of observables is bounded on each smooth array. -/
theorem exists_bound_of_isScalarlyBounded (hU : IsOpen U)
    (hB : ∀ O ∈ B, IsClassicalObservable U d O) (hbd : IsScalarlyBounded (observableValue U) B)
    {k : ℕ} {s : Kernel E k} (hs : IsSmoothKernel s) : ∃ c, ∀ O ∈ B, |O k s| ≤ c := by
  obtain ⟨c, hc⟩ := hbd ⟨k, s, hs.contMDiffOn⟩
  exact ⟨c, fun O hO => observableValue_smooth hU (hB O hO) hs ▸ hc O hO⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
variable (n) in
include n in
/-- An open subset of a second countable manifold is a union of compact sets, each in the interior
of the next. -/
theorem exists_exhaustion [SecondCountableTopology M] (hU : IsOpen U) :
    ∃ C : ℕ → Set M, (∀ j, IsCompact (C j) ∧ C j ⊆ U ∧ C j ⊆ interior (C (j + 1))) ∧
      ∀ K ⊆ U, IsCompact K → ∃ j, K ⊆ C j := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let X := CompactExhaustion.choice U
  refine ⟨fun j => Subtype.val '' X j, fun j => ⟨(X.isCompact j).image continuous_subtype_val,
    Subtype.coe_image_subset _ _, ?_⟩, fun K hKU hK => ?_⟩
  · exact (image_mono (X.subset_interior_succ j)).trans (interior_maximal
      (image_mono interior_subset) (hU.isOpenMap_subtype_val _ isOpen_interior))
  · have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) := Subtype.isCompact_iff.2 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKU])
    obtain ⟨j, hj⟩ := X.exists_superset_of_isCompact hK'
    exact ⟨j, fun x hx => ⟨⟨x, hKU hx⟩, hj hx, rfl⟩⟩

/-- **Common support**: in each polynomial degree the observables of a bounded set have their
supports in the power of one compact subset of `U`. -/
theorem exists_common_support [SecondCountableTopology M] (hU : IsOpen U)
    (hB : ∀ O ∈ B, IsClassicalObservable U d O) (hbd : IsScalarlyBounded (observableValue U) B)
    (k : ℕ) : ∃ C ⊆ U, IsCompact C ∧ ∀ O ∈ B, distSupport (O k) ⊆ univ.pi fun _ => C := by
  obtain ⟨C, hC, hCK⟩ := exists_exhaustion n hU
  let P : ℕ → Set (Fin k → M) := fun j => univ.pi fun _ => C j
  have hPc : ∀ j, IsCompact (P j) := fun j => isCompact_univ_pi fun _ => (hC j).1
  have hCmono : Monotone C :=
    monotone_nat_of_le_succ fun j => (hC j).2.2.trans interior_subset
  have hPint : ∀ j, P j ⊆ interior (P (j + 1)) := fun j =>
    (pi_mono fun _ _ => (hC j).2.2).trans
      (interior_pi_set (s := fun _ : Fin k => C (j + 1)) finite_univ).ge
  by_contra hn
  push Not at hn
  have hm : ∀ m, ∃ O ∈ B, ∃ (s : Kernel E k) (m' : ℕ), IsTestKernel s ∧
      tsupport s ⊆ (P m)ᶜ ∧ O k s ≠ 0 ∧ m < m' ∧ distSupport (O k) ⊆ P m' := fun m => by
    obtain ⟨O, hO, hsub⟩ := hn (C m) (hC m).2.1 (hC m).1
    obtain ⟨x, hx, hxP⟩ := not_subset.1 hsub
    obtain ⟨s, hs, hsW, hne⟩ := hx _ (hPc m).isClosed.isOpen_compl hxP
    obtain ⟨D, hDU, hD, hsupp⟩ := (hB O hO).hasCompactSupportIn k
    obtain ⟨l, hl⟩ := hCK D hDU hD
    exact ⟨O, hO, s, max l (m + 1), hs, hsW, hne, le_max_right l (m + 1),
      hsupp.trans (pi_mono fun _ _ => hl.trans (hCmono (le_max_left _ _)))⟩
  choose O hOB s next hs hsW hne hlt hsupp using hm
  -- the indices, the partial sums with prescribed values, and their locally finite limit
  let m : ℕ → ℕ := fun j => next^[j] 0
  have hms : ∀ j, m (j + 1) = next (m j) := fun j => Function.iterate_succ_apply' next j 0
  have hmstrict : StrictMono m := strictMono_nat_of_lt_succ fun j => hms j ▸ hlt (m j)
  let S : ℕ → Kernel E k := fun j => Nat.rec (0 : Kernel E k)
    (fun j S => S + ((j + 1 - O (m j) k S) / O (m j) k (s (m j))) • s (m j)) j
  have hSs : ∀ j, S (j + 1) =
      S j + ((j + 1 - O (m j) k (S j)) / O (m j) k (s (m j))) • s (m j) := fun _ => rfl
  have hSsm : ∀ j, IsSmoothKernel (S j) := fun j => by
    induction j with
    | zero => exact isSmoothKernel_zero
    | succ j ih => rw [hSs]; exact ih.add ((hs _).1.const_smul _)
  have hPmono : ∀ {i j}, i ≤ j → P (m i) ⊆ P (m j) := fun h =>
    pi_mono fun _ _ => hCmono (hmstrict.monotone h)
  have hstab : ∀ i l, i ≤ l → EqOn (S l) (S i) (P (m i)) := fun i l hil => by
    induction l, hil using Nat.le_induction with
    | base => exact fun x _ => rfl
    | succ l hil ih =>
      intro x hx
      have h0 : s (m l) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hsW _ h (hPmono hil hx)
      rw [hSs, Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero, ih hx]
  let a : Kernel E k := fun x => S (Classical.epsilon fun j => x ∈ P (m j)) x
  have haS : ∀ i, EqOn a (S i) (P (m i)) := fun i x hx => by
    have h : x ∈ P (m (Classical.epsilon fun j => x ∈ P (m j))) :=
      Classical.epsilon_spec (p := fun j => x ∈ P (m j)) ⟨i, hx⟩
    show S _ x = S i x
    rcases le_total i (Classical.epsilon fun j => x ∈ P (m j)) with hle | hle
    · exact hstab _ _ hle hx
    · exact (hstab _ _ hle h).symm
  have hnhds : ∀ x ∈ univ.pi (fun _ : Fin k => U), ∃ i, P (m i) ∈ 𝓝 x := fun x hx => by
    obtain ⟨j, hj⟩ := hCK (range x) (range_subset_iff.2 fun i => hx i trivial)
      (finite_range x).isCompact
    refine ⟨j + 1, Filter.mem_of_superset (mem_interior_iff_mem_nhds.1
      (hPint j (fun i _ => hj (mem_range_self i)))) ?_⟩
    exact pi_mono fun _ _ => hCmono hmstrict.le_apply
  have ha : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ a
      (univ.pi fun _ => U) := fun x hx => by
    obtain ⟨i, hi⟩ := hnhds x hx
    exact ((hSsm i x).congr_of_eventuallyEq
      (Filter.eventually_of_mem hi (haS i))).contMDiffWithinAt
  obtain ⟨c, hc⟩ := hbd ⟨k, a, ha⟩
  obtain ⟨j, hj⟩ := exists_nat_gt c
  have hD : ∀ i, IsDistribution (O (m i) k) := fun i => (hB _ (hOB _)).isDistribution k
  have hcpt : ∀ i, IsCompact (distSupport (O (m i) k)) :=
    fun i => ((hB _ (hOB _)).hasCompactSupportIn k).isCompact_distSupport
  have hsm : ∀ i, distSupport (O (m i) k) ⊆ P (m (i + 1)) := fun i => hms i ▸ hsupp (m i)
  have hval : observableValue U ⟨k, a, ha⟩ (O (m j)) = O (m j) k (S (j + 2)) := by
    refine observableValue_eq hU _ (hD j) (hcpt j)
      ((hB _ (hOB _)).hasCompactSupportIn k).distSupport_subset (hSsm (j + 2)) fun x hx => ?_
    refine Filter.eventually_of_mem (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1
      (hPint _ (hsm j hx))) ?_) fun y hy => (haS (j + 2) hy).symm
    exact pi_mono fun _ _ => hCmono (hmstrict (Nat.lt_succ_self (j + 1)))
  have hO : O (m j) k (S (j + 2)) = j + 1 := by
    have hadm : ∀ {t : Kernel E k}, IsSmoothKernel t → IsAdmissible (O (m j) k) t :=
      fun ht => (isAdmissible_iff (hcpt j)).2 ht
    have h1 : O (m j) k (s (m (j + 1))) = 0 := (hD j).apply_of_disjoint _ (hadm (hs _).1)
      (disjoint_left.2 fun x hx hxO => hsW _ hx (hsm j hxO))
    have hstep : ∀ i, O (m j) k (S (i + 1)) = O (m j) k (S i) +
        (i + 1 - O (m i) k (S i)) / O (m i) k (s (m i)) * O (m j) k (s (m i)) := fun i => by
      rw [hSs]
      exact ((hD j).map_add _ _ (hadm (hSsm i)) (hadm ((hs _).1.const_smul _))).trans
        (congrArg (_ + ·) ((hD j).map_smul _ _ (hadm (hs _).1)))
    rw [hstep (j + 1), h1, mul_zero, add_zero, hstep j, div_mul_cancel₀ _ (hne _)]
    ring
  have hle := hc _ (hOB (m j))
  rw [hval, hO, abs_of_nonneg (by positivity)] at hle
  linarith

end BVTheory
