import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Exact.Basic
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Completions of exact sequences

Let `K → G → H` be an exact sequence of commutative topological groups. Suppose that `K` carries the
topology induced from `G`, that the neighbourhoods of zero in `G` have a countable basis of
subgroups `V n`, and that the images of the `V n` are a basis of the neighbourhoods of zero in `H`.
Then the sequence of the completions is exact. If `G → H` is surjective, so is the map of the
completions.

* `ComplementaryLemmas.completion_injective`: the completion of `K` embeds into that of `G`.
* `ComplementaryLemmas.completion_surjective`: the completion of `G` maps onto that of `H`.
* `ComplementaryLemmas.completion_exact`: the sequence of the completions is exact.
-/

open Filter Topology UniformSpace

namespace ComplementaryLemmas

variable {K G H : Type*} [AddCommGroup K] [UniformSpace K] [IsUniformAddGroup K] [AddCommGroup G]
  [UniformSpace G] [IsUniformAddGroup G] [AddCommGroup H] [UniformSpace H] [IsUniformAddGroup H]

section Injective

variable {i : K →+ G} (hi : IsInducing i)
include hi

/-- The map of the completions is inducing if the map of the groups is. -/
theorem isUniformInducing_completion : IsUniformInducing (i.completion hi.continuous) :=
  Completion.isUniformInducing_extension
    ((Completion.isUniformInducing_coe G).comp (AddMonoidHom.isUniformInducing_of_isInducing hi))

/-- The map of the completions is injective if the topology of the first group is induced. -/
theorem completion_injective : Function.Injective (i.completion hi.continuous) :=
  (isUniformInducing_completion hi).injective

end Injective

/-- The elements of the group in the closure of an open subgroup in the completion. -/
theorem coe_mem_closure_image {W : AddSubgroup H} (hW : (W : Set H) ∈ 𝓝 0) {h : H} :
    (h : Completion H) ∈ closure ((↑) '' (W : Set H)) ↔ h ∈ W := by
  have h1 := Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image (W : Set H)
  rw [(W.isClosed_of_isOpen (W.isOpen_of_mem_nhds hW)).closure_eq] at h1
  exact (Set.ext_iff.mp h1 h).symm

/-- Every element of the completion is approximated by elements of the group. -/
theorem exists_sub_coe_mem_closure_image {W : Set H} (hW : W ∈ 𝓝 0) (y : Completion H) :
    ∃ h : H, y - h ∈ closure ((↑) '' W : Set (Completion H)) := by
  have h1 : closure ((↑) '' W : Set (Completion H)) ∈ 𝓝 (y - y) := by
    rw [sub_self]
    exact Completion.isDenseInducing_coe.closure_image_mem_nhds hW
  obtain ⟨_, h2, h, rfl⟩ := mem_closure_iff_nhds.mp (Completion.denseRange_coe y) _
    ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds h1)
  exact ⟨h, h2⟩

variable {V : ℕ → AddSubgroup G} (hVa : Antitone V)
  (hV : (𝓝 (0 : G)).HasBasis (fun _ => True) fun n => (V n : Set G)) {p : G →+ H}
  (hp : Continuous p) (hps : Function.Surjective p)
  (hW : (𝓝 (0 : H)).HasBasis (fun _ => True) fun n => ((V n).map p : Set H))
include hVa hV hps hW

/-- The map of the completions is surjective if the map of the groups is surjective and open and the
neighbourhoods of zero have a countable basis of subgroups. -/
theorem completion_surjective : Function.Surjective (p.completion hp) := by
  intro y
  choose h hh using fun n => exists_sub_coe_mem_closure_image (hW.mem_of_mem (i := n) trivial) y
  have hWa : Antitone fun n => (V n).map p := fun m n hmn => AddSubgroup.map_mono (hVa hmn)
  let C (n : ℕ) : AddSubgroup (Completion H) :=
    (((V n).map p).map Completion.toCompl).topologicalClosure
  have hd (n : ℕ) : h (n + 1) - h n ∈ (V n).map p := by
    rw [← coe_mem_closure_image (hW.mem_of_mem trivial)]
    have h1 : (C n : Set (Completion H)) = closure ((↑) '' ((V n).map p : Set H)) := rfl
    have h2 : y - h (n + 1) ∈ C n :=
      closure_mono (Set.image_mono (hWa n.le_succ)) (hh (n + 1))
    rw [← h1, Completion.coe_sub, SetLike.mem_coe]
    convert sub_mem (show y - h n ∈ C n from hh n) h2 using 1
    abel
  choose v hv hv' using hd
  obtain ⟨g₀, hg₀⟩ := hps (h 0)
  let g (n : ℕ) : G := g₀ + ∑ i ∈ Finset.range n, v i
  have hg (n : ℕ) : p (g n) = h n := by
    induction n with
    | zero => simpa [g] using hg₀
    | succ n hn =>
      have h1 : g (n + 1) = g n + v n := by
        simp only [g, Finset.sum_range_succ, add_assoc]
      rw [h1, map_add, hn, hv', add_sub_cancel]
  have hgV {m n : ℕ} (hmn : m ≤ n) : g n - g m ∈ V m := by
    have h1 : g n - g m = ∑ i ∈ Finset.Ico m n, v i := by
      rw [Finset.sum_Ico_eq_sub _ hmn]
      exact add_sub_add_left_eq_sub _ _ _
    rw [h1]
    exact sum_mem fun i hi => hVa (Finset.mem_Ico.mp hi).1 (hv i)
  have hc : CauchySeq g := hV.uniformity_of_nhds_zero.cauchySeq_iff'.mpr fun m _ =>
    ⟨m, fun n hn => sub_mem_comm_iff.mp (hgV hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    ((Completion.uniformContinuous_coe G).comp_cauchySeq hc)
  have h1 : Tendsto (fun n => y - (h n : Completion H)) atTop (𝓝 0) :=
    (hW.hasBasis_of_isDenseInducing Completion.isDenseInducing_coe).tendsto_right_iff.mpr
      fun m _ => eventually_atTop.mpr
        ⟨m, fun n hn => closure_mono (Set.image_mono (hWa hn)) (hh n)⟩
  have h2 : Tendsto (fun n => (h n : Completion H)) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub h1
  refine ⟨x, tendsto_nhds_unique ?_ h2⟩
  have h3 := ((p.continuous_completion hp).tendsto x).comp hx
  refine h3.congr fun n => ?_
  exact (p.completion_coe hp (g n)).trans (congrArg _ (hg n))

omit hps in
/-- The sequence of the completions is exact at the middle term. -/
theorem completion_exact {i : K →+ G} (hi : IsInducing i) (hip : Function.Exact i p) :
    Function.Exact (i.completion hi.continuous) (p.completion hp) := by
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · have h1 (n : ℕ) : ∃ u : K, x - i u ∈ closure ((↑) '' (V n : Set G)) := by
      obtain ⟨g, hg⟩ := exists_sub_coe_mem_closure_image (hV.mem_of_mem (i := n) trivial) x
      have h2 : p.completion hp (x - g) ∈ closure ((↑) '' ((V n).map p : Set H)) := by
        refine closure_mono ?_ (image_closure_subset_closure_image (p.continuous_completion hp)
          ⟨_, hg, rfl⟩)
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨p v, ⟨v, hv, rfl⟩, (p.completion_coe hp v).symm⟩
      rw [map_sub, hx, p.completion_coe hp, zero_sub, ← Completion.coe_neg,
        coe_mem_closure_image (hW.mem_of_mem trivial), neg_mem_iff] at h2
      obtain ⟨v, hv, hv'⟩ := h2
      obtain ⟨u, hu⟩ := (hip (g - v)).mp (by rw [map_sub, hv', sub_self])
      refine ⟨u, ?_⟩
      have h3 : x - i u = x - g + v := by
        rw [hu, Completion.coe_sub]
        abel
      rw [h3]
      exact add_mem (S := AddSubgroup (Completion G))
        (s := ((V n).map Completion.toCompl).topologicalClosure) hg
        (subset_closure ⟨v, hv, rfl⟩)
    choose u hu using h1
    have h2 : Tendsto (fun n => x - (i (u n) : Completion G)) atTop (𝓝 0) :=
      (hV.hasBasis_of_isDenseInducing Completion.isDenseInducing_coe).tendsto_right_iff.mpr
        fun m _ => eventually_atTop.mpr
          ⟨m, fun n hn => closure_mono (Set.image_mono (hVa hn)) (hu n)⟩
    have h3 : Tendsto (fun n => (i (u n) : Completion G)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub h2
    exact (isUniformInducing_completion hi).isComplete_range.isClosed.mem_of_tendsto h3
      (.of_forall fun n => ⟨u n, i.completion_coe hi.continuous (u n)⟩)
  · rintro ⟨z, rfl⟩
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq ((p.continuous_completion hp).comp (i.continuous_completion hi.continuous))
        continuous_const
    | ih u =>
      rw [i.completion_coe hi.continuous, p.completion_coe hp, hip.apply_apply_eq_zero,
        Completion.coe_zero]

end ComplementaryLemmas
