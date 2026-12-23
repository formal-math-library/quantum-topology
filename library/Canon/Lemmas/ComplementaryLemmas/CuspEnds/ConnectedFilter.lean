/-
Maps that leave the compact sets of a punctured space run into a puncture.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Maps that run into a puncture

A map into a compact space without finitely many points that leaves all compact sets converges to
one of these points, if the filter has a basis of connected sets.

## Main result

* `ComplementaryLemmas.CuspEnds.exists_tendsto_nhds`
-/

open Set Topology Filter

namespace ComplementaryLemmas.CuspEnds

/-- The half lines towards the positive end of the real line are connected. -/
theorem exists_isPreconnected_of_mem_atTop {s : Set ℝ} (hs : s ∈ atTop) :
    ∃ t ∈ atTop, t ⊆ s ∧ IsPreconnected t :=
  let ⟨a, ha⟩ := mem_atTop_sets.1 hs
  ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩

/-- The half lines towards the negative end of the real line are connected. -/
theorem exists_isPreconnected_of_mem_atBot {s : Set ℝ} (hs : s ∈ atBot) :
    ∃ t ∈ atBot, t ⊆ s ∧ IsPreconnected t :=
  let ⟨a, ha⟩ := mem_atBot_sets.1 hs
  ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩

/-- A map that converges to a puncture leaves the compact sets. -/
theorem tendsto_cocompact {F T : Type*} [TopologicalSpace F] [T2Space F] {P : Set F} {l : Filter T}
    {c : T → ↥Pᶜ} {p : F} (hp : p ∈ P) (h : Tendsto (fun t => (c t : F)) l (𝓝 p)) :
    Tendsto c l (cocompact _) :=
  hasBasis_cocompact.tendsto_right_iff.2 fun C hC => by
    filter_upwards [h ((hC.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
      fun ⟨z, _, hz⟩ => z.2 (hz ▸ hp))] with t ht h1 using ht ⟨_, h1, rfl⟩

/-- **A map that leaves the compact sets converges to a puncture**, if the filter has a basis of
connected sets. -/
theorem exists_tendsto_nhds {F T : Type*} [TopologicalSpace F] [CompactSpace F] [T2Space F]
    [TopologicalSpace T] {P : Set F} (hP : P.Finite) {l : Filter T} [l.NeBot]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {c : T → ↥Pᶜ} (hc : Continuous c)
    (h : Tendsto c l (cocompact _)) : ∃ p ∈ P, Tendsto (fun t => (c t : F)) l (𝓝 p) := by
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  have hev : ∀ V : Set F, IsOpen V → P ⊆ V → ∀ᶠ t in l, (c t : F) ∈ V := fun V hV hPV => by
    have hK : IsCompact (Subtype.val ⁻¹' Vᶜ : Set ↥Pᶜ) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff fun z hz => by
        rw [Subtype.range_coe]
        exact fun hzP => hz (hPV hzP)).2 hV.isClosed_compl.isCompact
    filter_upwards [h hK.compl_mem_cocompact] with t ht using not_not.1 ht
  have hV : ∀ Q : Set F, IsOpen (⋃ q ∈ Q, U q) := fun Q => isOpen_biUnion fun q _ => (hU q).2
  have hdisj : ∀ p ∈ P, ∀ z ∈ U p, z ∉ ⋃ q ∈ P \ {p}, U q := fun p hp z hz hz' => by
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz'
    exact (hUd hp hq.1 (Ne.symm hq.2)).notMem_of_mem_left hz hzq
  obtain ⟨s, hs, hsU, hsc⟩ := hl _ (hev _ (hV P) fun p hp => mem_biUnion hp (hU p).1)
  obtain ⟨t₀, ht₀⟩ := Filter.nonempty_of_mem hs
  obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hsU ht₀)
  have hc' : Continuous fun t => (c t : F) := continuous_subtype_val.comp hc
  have hsub : s ⊆ {t | (c t : F) ∈ U p} := by
    refine hsc.subset_left_of_subset_union ((hU p).2.preimage hc') ((hV (P \ {p})).preimage hc')
      (disjoint_left.2 fun t h1 h2 => hdisj p hp _ h1 h2) (fun t ht => ?_) ⟨t₀, ht₀, htp⟩
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.1 (hsU ht)
    by_cases hqp : q = p
    · exact .inl (hqp ▸ h1)
    · exact .inr (mem_biUnion (show q ∈ P \ {p} from ⟨hq, hqp⟩) h1)
  refine ⟨p, hp, tendsto_def.2 fun V hpV => ?_⟩
  obtain ⟨W, hWV, hW, hpW⟩ := mem_nhds_iff.1 hpV
  filter_upwards [hs, hev (W ∪ ⋃ q ∈ P \ {p}, U q) (hW.union (hV _)) fun q hq => by
    by_cases hqp : q = p
    · exact .inl (hqp ▸ hpW)
    · exact .inr (mem_biUnion (show q ∈ P \ {p} from ⟨hq, hqp⟩) (hU q).1)] with t h1 h2
  exact hWV (h2.resolve_right (hdisj p hp _ (hsub h1)))

end ComplementaryLemmas.CuspEnds
