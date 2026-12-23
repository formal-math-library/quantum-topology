/-
Compact sets disjoint from their translates in a covering have sectioned neighbourhoods.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Separation.Hausdorff

/-!
# Sectioned neighbourhoods of sets disjoint from their translates

Let `p : E → N` be a quotient covering map by a group `G` and let a compact set `K` of `E` be
disjoint from all its translates by elements other than `1`.  Then `p` maps a neighbourhood of `K`
homeomorphically onto an open set, so `p '' K` has an open neighbourhood, as small as wished,
with a continuous section sending `p '' K` back to `K`.

In the cyclic case of the disc embedding theorem `K` is a lifted union of thickened sheets in
which a root curve is null-homotopic: whatever is built inside such a neighbourhood of `p '' K`
meets itself only on the sheet `1`.

## Main results

* `DiscEmbedding.injOn_of_disjoint_translates`: the covering is injective on such a set.
* `DiscEmbedding.exists_section_of_disjoint_translates`: the sectioned neighbourhood.
-/

open scoped Pointwise Topology
open Set Function

namespace DiscEmbedding

variable {E N G : Type*} [TopologicalSpace E] [TopologicalSpace N] [Group G] [MulAction G E]
  {p : E → N} {K : Set E}

/-- A quotient covering is injective on a set disjoint from its translates. -/
theorem injOn_of_disjoint_translates (hp : IsQuotientCoveringMap p G)
    (hK : ∀ x : G, x ≠ 1 → Disjoint K (x • K)) : InjOn p K := by
  intro a ha b hb hab
  obtain ⟨x, hx⟩ := hp.apply_eq_iff_mem_orbit.1 hab
  by_cases h : x = 1
  · simpa [h] using hx.symm
  · exact absurd ⟨b, hb, hx⟩ (disjoint_left.1 (hK x h) ha)

/-- **Sectioned neighbourhood**: the image of a compact set disjoint from its translates has,
inside any open set containing it, an open neighbourhood with a continuous section which inverts
the covering on the set. -/
theorem exists_section_of_disjoint_translates [Nonempty E] [T2Space N]
    (hp : IsQuotientCoveringMap p G) (hc : IsCompact K)
    (hK : ∀ x : G, x ≠ 1 → Disjoint K (x • K)) {W : Set N} (hW : IsOpen W) (hKW : p '' K ⊆ W) :
    ∃ (U : Set N) (s : N → E), IsOpen U ∧ p '' K ⊆ U ∧ U ⊆ W ∧ ContinuousOn s U ∧
      (∀ a ∈ U, p (s a) = a) ∧ ∀ e ∈ K, s (p e) = e := by
  obtain ⟨V₀, hV₀, hKV₀, hinj⟩ := (injOn_of_disjoint_translates hp hK).exists_isOpen_superset hc
    (fun e _ => hp.isCoveringMap.continuous.continuousAt)
    fun e _ => (hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective e).imp
      fun u hu => ⟨hu.1.mem_nhds hu.2.1, hu.2.2⟩
  set V := V₀ ∩ p ⁻¹' W with hVdef
  have hV : IsOpen V := hV₀.inter (hW.preimage hp.isCoveringMap.continuous)
  have hKV : K ⊆ V := fun e he => ⟨hKV₀ he, hKW (mem_image_of_mem p he)⟩
  have hVinj : InjOn p V := hinj.mono inter_subset_left
  have hop : IsOpenMap p := hp.isOpenQuotientMap.isOpenMap
  refine ⟨p '' V, invFunOn p V, hop V hV, image_mono hKV, ?_, ?_, fun a ha => invFunOn_eq ha,
    fun e he => hVinj.leftInvOn_invFunOn (hKV he)⟩
  · rintro _ ⟨e, he, rfl⟩
    exact he.2
  · rintro _ ⟨e, he, rfl⟩
    intro O hO
    rw [hVinj.leftInvOn_invFunOn he] at hO
    have : p '' (O ∩ V) ∈ 𝓝 (p e) :=
      hop.image_mem_nhds (Filter.inter_mem hO (hV.mem_nhds he))
    refine Filter.mem_map.2 (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds this) ?_)
    rintro _ ⟨e', ⟨he'O, he'V⟩, rfl⟩
    simpa only [mem_preimage, hVinj.leftInvOn_invFunOn he'V] using he'O

end DiscEmbedding
