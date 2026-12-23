import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.PartitionOfUnity

/-!
# Selections over small clusters

Let a compact set of pairs of a point and a parameter have, over each parameter, its points in
finitely many disjoint open sets, the clusters, and for each cluster a value admissible at the
points near those of the set in it.  When the admissible values are convex, near the set there is a
continuous admissible choice which near each point depends on the parameter alone: the clusters
of finitely many parameters give locally constant choices, and a partition of unity in the
parameter combines them.

With linear maps as values this gives coordinates near the critical points which are affine near
each of them.

## Main results

* `CobordismGeneral.FramedFunctions.exists_clusterSelection`: the selection.
-/

open Set Filter
open scoped Topology

namespace CobordismGeneral.FramedFunctions

variable {E P G : Type*} [TopologicalSpace E] [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [CompactSpace P] in
/-- The parameters over which the fibre of a compact set lies in an open set of pairs form an open
set. -/
theorem isOpen_setOf_fibre_subset {K : Set (E × P)} (hK : IsCompact K) {W : Set (E × P)}
    (hW : IsOpen W) : IsOpen {p | ∀ e, (e, p) ∈ K → (e, p) ∈ W} := by
  have he : {p | ∀ e, (e, p) ∈ K → (e, p) ∈ W} = (Prod.snd '' (K \ W))ᶜ := by
    ext p
    simp
  rw [he]
  exact ((hK.diff hW).image continuous_snd).isClosed.isOpen_compl

/-- **Selection over small clusters.** If over each parameter a compact set lies in finitely many
disjoint open sets, each with a value in the convex sets `t` near the points of the set in it,
then on a neighbourhood of the set there is a continuous choice in `t` which near each point
depends on the parameter alone. -/
theorem exists_clusterSelection {K : Set (E × P)} (hK : IsCompact K) {t : E × P → Set G}
    (ht : ∀ q, Convex ℝ (t q))
    (hclusters : ∀ p, ∃ (n : ℕ) (V : Fin n → Set E) (g : Fin n → G), (∀ i, IsOpen (V i)) ∧
      Pairwise (Function.onFun Disjoint V) ∧ (∀ e, (e, p) ∈ K → e ∈ ⋃ i, V i) ∧
      ∀ i, ∀ e ∈ V i, (e, p) ∈ K → ∀ᶠ y in 𝓝 (e, p), g i ∈ t y) :
    ∃ (U : Set (E × P)) (a : E × P → G), IsOpen U ∧ K ⊆ U ∧ ContinuousOn a U ∧
      (∀ q ∈ U, a q ∈ t q) ∧ ∀ q ∈ U, ∀ᶠ y in 𝓝 q, a y = a (q.1, y.2) := by
  classical
  choose n V g hV hdisj hcov hgood using hclusters
  let W : P → Set (E × P) := fun p₀ =>
    ⋃ i, Prod.fst ⁻¹' V p₀ i ∩ interior {y | g p₀ i ∈ t y}
  have hW : ∀ p₀, IsOpen (W p₀) := fun p₀ =>
    isOpen_iUnion fun i => ((hV p₀ i).preimage continuous_fst).inter isOpen_interior
  have hself : ∀ p, ∀ e, (e, p) ∈ K → (e, p) ∈ W p := fun p e he => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov p e he)
    exact mem_iUnion.2 ⟨i, hi, mem_interior_iff_mem_nhds.2 (hgood p i e hi he)⟩
  -- finitely many parameters serve all
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p₀ => {p | ∀ e, (e, p) ∈ K → (e, p) ∈ W p₀})
    (fun p₀ => isOpen_setOf_fibre_subset hK (hW p₀))
    fun p _ => mem_iUnion.2 ⟨p, hself p⟩
  obtain ⟨lam, hlam⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun j : s => {p | ∀ e, (e, p) ∈ K → (e, p) ∈ W j.1})
    (fun j => isOpen_setOf_fibre_subset hK (hW j.1)) (locallyFinite_of_finite _)
    fun p _ => by
      obtain ⟨j, hj, hp⟩ := mem_iUnion₂.1 (hs (mem_univ p))
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hp⟩
  -- the choice of each of them, off its clusters zero
  let c : s → E → G := fun j e => if h : ∃ i, e ∈ V j.1 i then g j.1 h.choose else 0
  have hc : ∀ (j : s) (y : E × P), y ∈ W j.1 → c j y.1 ∈ t y ∧
      ∀ᶠ e in 𝓝 y.1, c j e = c j y.1 := by
    intro j y hy
    obtain ⟨i, hi, hit⟩ := mem_iUnion.1 hy
    have hci : ∀ e ∈ V j.1 i, c j e = g j.1 i := fun e he => by
      have h : ∃ i, e ∈ V j.1 i := ⟨i, he⟩
      have hh : h.choose = i := by
        by_contra hne
        exact (hdisj j.1 hne).le_bot ⟨h.choose_spec, he⟩
      simp only [c, dif_pos h, hh]
    rw [hci y.1 hi]
    exact ⟨interior_subset (s := {y | g j.1 i ∈ t y}) hit,
      ((hV j.1 i).eventually_mem hi).mono hci⟩
  let U : Set (E × P) := ⋂ j : s, {q | q.2 ∈ tsupport (lam j) → q ∈ W j.1}
  let a : E × P → G := fun q => ∑ j, lam j q.2 • c j q.1
  have hU : ∀ q ∈ U, ∀ j : s, lam j q.2 ≠ 0 → q ∈ W j.1 := fun q hq j hj =>
    mem_iInter.1 hq j (subset_tsupport _ hj)
  refine ⟨U, a, ?_, fun q hq => mem_iInter.2 fun j hj => hlam j hj q.1 hq, ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · refine isOpen_iInter_of_finite fun j => ?_
    simp only [imp_iff_not_or, ofPred_or]
    exact ((isClosed_tsupport _).preimage continuous_snd).isOpen_compl.union (hW j.1)
  · intro q hq
    refine (tendsto_finsetSum _ fun j _ => ?_).mono_left nhdsWithin_le_nhds
    change ContinuousAt (fun y : E × P => lam j y.2 • c j y.1) q
    by_cases hj : q.2 ∈ tsupport (lam j)
    · have hcq : ContinuousAt (c j) q.1 :=
        (continuousAt_const (y := c j q.1)).congr
          ((hc j q (mem_iInter.1 hq j hj)).2.mono fun y hy => hy.symm)
      exact (((lam j).continuous.comp continuous_snd).continuousAt).smul
        (hcq.comp continuousAt_fst)
    · refine (continuousAt_const (y := (0 : G))).congr ?_
      filter_upwards [((isClosed_tsupport _).preimage continuous_snd).isOpen_compl.mem_nhds hj]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport (f := lam j) hy, zero_smul]
  · -- a combination of admissible values is admissible
    have hsum : ∑ j, lam j q.2 = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact lam.sum_eq_one (mem_univ _)
    change ∑ j, lam j q.2 • c j q.1 ∈ t q
    rw [← Finset.sum_filter_of_ne (p := fun j => lam j q.2 ≠ 0) fun j _ h hj =>
      h (by rw [hj, zero_smul])]
    refine (ht q).sum_mem (fun j _ => lam.nonneg j q.2) ?_ fun j hj =>
      (hc j q (hU q hq j (Finset.mem_filter.1 hj).2)).1
    rw [Finset.sum_filter_ne_zero, hsum]
  · have h : ∀ᶠ y in 𝓝 q, ∀ j, lam j y.2 ≠ 0 → c j y.1 = c j q.1 :=
      eventually_all.2 fun j => by
        by_cases hj : q.2 ∈ tsupport (lam j)
        · exact ((continuous_fst.tendsto q).eventually
            (hc j q (mem_iInter.1 hq j hj)).2).mono fun _ hy _ => hy
        · filter_upwards [((isClosed_tsupport _).preimage continuous_snd).isOpen_compl.mem_nhds hj]
            with y hy h
          exact absurd (image_eq_zero_of_notMem_tsupport (f := lam j) hy) h
    filter_upwards [h] with y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : lam j y.2 = 0
    · simp [hj]
    · exact congrArg _ (hy j hj)

end CobordismGeneral.FramedFunctions
