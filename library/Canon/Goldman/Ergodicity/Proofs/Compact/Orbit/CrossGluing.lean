/-
A set that is locally null or conull is null or conull when fibres and values are connected.
-/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Clopen

/-!
# Gluing over connected values

Let `m` be open on an open set `W`, with preconnected fibres there, and let a set be null or
conull near every point of `W`.  Then the values are of two disjoint open kinds, and the set is
almost everywhere the preimage of one of them, with no measure on the values.  When the values
are dense in a preconnected set near each of whose points one kind is absent, only one kind
occurs.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_isOpen_ae_mem_iff_of_crosses`: the open kinds.
* `Goldman.CompactErgodicity.Orbit.subset_or_subset_of_locally_one_kind`: one kind only.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {X L : Type*} [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace L]
  {F : Type*} [FunLike F (Set X) ℝ≥0∞] [OuterMeasureClass F X] {ν : F} {m : X → L}
  {W A : Set X} {V : Set L}

/-- **Two kinds of values.**  If `m` is open on the open set `W`, with preconnected fibres there,
and `A` is null or conull near every point of `W`, then the values of `W` split into two disjoint
open sets, and on `W` the set is almost everywhere the preimage of the first and its complement
that of the second. -/
theorem exists_isOpen_ae_mem_iff_of_crosses (hW : IsOpen W)
    (hopen : ∀ N, IsOpen N → N ⊆ W → IsOpen (m '' N))
    (hpos : ∀ N, IsOpen N → N ⊆ W → N.Nonempty → ν N ≠ 0)
    (hfib : ∀ M ∈ m '' W, IsPreconnected (W ∩ m ⁻¹' {M}))
    (hloc : ∀ x ∈ W, ∃ N ∈ 𝓝 x, ν (N ∩ A) = 0 ∨ ν (N \ A) = 0) :
    ∃ P Q : Set L, IsOpen P ∧ IsOpen Q ∧ Disjoint P Q ∧ P ∪ Q = m '' W ∧
      ν ((W ∩ m ⁻¹' P) \ A) = 0 ∧ ν (W ∩ m ⁻¹' Q ∩ A) = 0 := by
  -- the open parts of `W` on which the set is null, or conull
  let O : Bool → Set X := fun c =>
    ⋃₀ {N | IsOpen N ∧ N ⊆ W ∧ ν (if c then N \ A else N ∩ A) = 0}
  have hOo : ∀ c : Bool, IsOpen (O c) := fun c => isOpen_sUnion fun N hN => hN.1
  have hOW : ∀ c : Bool, O c ⊆ W := fun c => sUnion_subset fun N hN => hN.2.1
  have hOnull : ∀ c : Bool, ν (if c then O c \ A else O c ∩ A) = 0 := by
    intro c
    obtain ⟨T, hTc, hTs, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable
      {N | IsOpen N ∧ N ⊆ W ∧ ν (if c then N \ A else N ∩ A) = 0} fun N hN => hN.1
    cases c <;>
    · refine measure_mono_null (fun x hx => ?_)
        ((measure_biUnion_null_iff hTc).2 fun N hN => (hTs hN).2.2)
      obtain ⟨N, hN, hxN⟩ := mem_sUnion.1 (hTeq.symm.subset hx.1)
      exact mem_biUnion hN ⟨hxN, hx.2⟩
  have hOdisj : Disjoint (O true) (O false) := by
    refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne => ?_)
    refine hpos _ ((hOo true).inter (hOo false)) (inter_subset_left.trans (hOW true)) hne
      (measure_mono_null ?_ (measure_union_null (hOnull true) (hOnull false)))
    intro x hx
    by_cases hxA : x ∈ A
    · exact .inr ⟨hx.2, hxA⟩
    · exact .inl ⟨hx.1, hxA⟩
  have hcover : W ⊆ O true ∪ O false := fun x hx => by
    obtain ⟨N, hN, hnull⟩ := hloc x hx
    have hxN : x ∈ interior N ∩ W := ⟨mem_interior_iff_mem_nhds.2 hN, hx⟩
    rcases hnull with h | h
    · exact .inr ⟨_, ⟨isOpen_interior.inter hW, inter_subset_right, measure_mono_null
        (inter_subset_inter_left _ (inter_subset_left.trans interior_subset)) h⟩, hxN⟩
    · exact .inl ⟨_, ⟨isOpen_interior.inter hW, inter_subset_right, measure_mono_null
        (sdiff_subset_sdiff_left (inter_subset_left.trans interior_subset)) h⟩, hxN⟩
  -- each value is of one kind
  have hVdisj : Disjoint (m '' O true) (m '' O false) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain ⟨z, hz, hzt, hzf⟩ := hfib (m x) (mem_image_of_mem m (hOW true hx)) _ _
      (hOo true) (hOo false) (inter_subset_left.trans hcover) ⟨x, ⟨hOW true hx, rfl⟩, hx⟩
      ⟨y, ⟨hOW false hy, hyx⟩, hy⟩
    exact Set.disjoint_left.1 hOdisj hzt hzf
  refine ⟨m '' O true, m '' O false, hopen _ (hOo _) (hOW _), hopen _ (hOo _) (hOW _), hVdisj,
    ?_, measure_mono_null ?_ (hOnull true), measure_mono_null ?_ (hOnull false)⟩
  · rw [← image_union]
    exact congrArg (m '' ·) (Subset.antisymm (union_subset (hOW _) (hOW _)) hcover)
  · rintro x ⟨⟨hxW, hxP⟩, hxA⟩
    refine ⟨(hcover hxW).resolve_right fun h => ?_, hxA⟩
    exact Set.disjoint_left.1 hVdisj hxP (mem_image_of_mem m h)
  · rintro x ⟨⟨hxW, hxQ⟩, hxA⟩
    refine ⟨(hcover hxW).resolve_left fun h => ?_, hxA⟩
    exact Set.disjoint_left.1 hVdisj (mem_image_of_mem m h) hxQ

omit [SecondCountableTopology X] in
/-- **One kind.**  Two open sets whose union is dense in a preconnected set, one of which is
absent near each of its points, do not both occur there. -/
theorem subset_or_subset_of_locally_one_kind {P Q : Set L}
    (hV : IsPreconnected V) (hdense : V ⊆ closure (P ∪ Q))
    (hone : ∀ M ∈ V, ∃ U ∈ 𝓝 M, U ∩ P = ∅ ∨ U ∩ Q = ∅) :
    (∀ M ∈ V, M ∉ P) ∨ ∀ M ∈ V, M ∉ Q := by
  let G : Set L → Set L := fun S => {M | ∃ U ∈ 𝓝 M, U ∩ S = ∅}
  have hGo : ∀ S, IsOpen (G S) := fun S => isOpen_iff_mem_nhds.2 fun M ⟨U, hU, hUS⟩ => by
    obtain ⟨U', hU', hU'o, hMU'⟩ := mem_nhds_iff.1 hU
    exact mem_of_superset (hU'o.mem_nhds hMU') fun M' hM' =>
      ⟨U, mem_of_superset (hU'o.mem_nhds hM') hU', hUS⟩
  have hcov : V ⊆ G P ∪ G Q := fun M hM => by
    obtain ⟨U, hU, h | h⟩ := hone M hM
    exacts [.inl ⟨U, hU, h⟩, .inr ⟨U, hU, h⟩]
  have hdisj : V ∩ (G P ∩ G Q) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro M ⟨hM, ⟨U, hU, hUP⟩, U', hU', hUQ⟩
    obtain ⟨z, ⟨hz, hz'⟩, hzP | hzQ⟩ := mem_closure_iff_nhds.1 (hdense hM) _ (inter_mem hU hU')
    · exact (eq_empty_iff_forall_notMem.1 hUP z) ⟨hz, hzP⟩
    · exact (eq_empty_iff_forall_notMem.1 hUQ z) ⟨hz', hzQ⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hV _ _ (hGo P) (hGo Q) hcov hdisj with h | h
  · refine .inl fun M hM hMP => ?_
    obtain ⟨U, hU, hUP⟩ := h hM
    exact (eq_empty_iff_forall_notMem.1 hUP M) ⟨mem_of_mem_nhds hU, hMP⟩
  · refine .inr fun M hM hMQ => ?_
    obtain ⟨U, hU, hUQ⟩ := h hM
    exact (eq_empty_iff_forall_notMem.1 hUQ M) ⟨mem_of_mem_nhds hU, hMQ⟩

end Goldman.CompactErgodicity.Orbit
