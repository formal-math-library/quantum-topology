/-
Refinements of covers of paracompact spaces on whose overlaps local statements hold.
-/
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.ShrinkingLemma

/-!
# Local statements on the overlaps of a refinement

On a paracompact Hausdorff space a statement on the overlaps of the members of a cover that holds
near each of their points holds on whole members of a refinement.

## Main results

* `CechCohomology.exists_refinement`.
-/

open Set Filter TopologicalSpace Topology

namespace CechCohomology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {k : ℕ}

/-- Let `Q s N` be statements on a tuple `s` of members of a cover and a set `N` that pass to
smaller sets and hold near each point of the overlap of `s`.  Then the cover has a refinement such
that `Q` holds for every tuple of members that meet, on each of these members. -/
theorem exists_refinement (U : (x : X) → OpenNhdsOf x) (Q : (Fin k → X) → Set X → Prop)
    (hQ : ∀ s N N', N' ⊆ N → Q s N → Q s N')
    (hloc : ∀ s x, (∀ i, x ∈ U (s i)) → ∃ N ∈ 𝓝 x, Q s N) :
    ∃ (t : X → X) (V : (x : X) → OpenNhdsOf x), (∀ x, (V x : Set X) ⊆ U (t x)) ∧
      ∀ s x, (∀ i, x ∈ V (s i)) → ∀ i, Q (t ∘ s) (V (s i)) := by
  obtain ⟨v, hvo, hvc, hvf, hvU⟩ := precise_refinement (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, (U x).mem⟩)
  obtain ⟨w, hwc, hwo, hwv⟩ := exists_iUnion_eq_closure_subset hvo (fun x => hvf.point_finite x) hvc
  choose t ht using fun x => mem_iUnion.1 (hwc.ge (mem_univ x))
  choose O hO hOf using hvf
  choose N hN hQN using hloc
  classical
  let K (x : X) : Set X := O x ∩ w (t x) ∩
    (⋂ i ∈ {i | (v i ∩ O x).Nonempty}, if x ∈ v i then univ else (closure (w i))ᶜ) ∩
    ⋂ s ∈ {s : Fin k → X | ∀ j, s j ∈ {i | (v i ∩ O x).Nonempty}},
      if h : ∀ j, x ∈ U (s j) then N s x h else univ
  have hK (x : X) : K x ∈ 𝓝 x := by
    refine inter_mem (inter_mem (inter_mem (hO x) ((hwo _).mem_nhds (ht x))) ?_) ?_
    · refine (biInter_mem (hOf x)).2 fun i _ => ?_
      split_ifs with h
      · exact univ_mem
      · exact isClosed_closure.isOpen_compl.mem_nhds fun h' => h (hwv i h')
    · refine (biInter_mem (Finite.pi' fun _ => hOf x)).2 fun s _ => ?_
      split_ifs with h
      · exact hN s x h
      · exact univ_mem
  refine ⟨t, fun x => ⟨⟨interior (K x), isOpen_interior⟩, mem_interior_iff_mem_nhds.2 (hK x)⟩,
    fun x y hy => hvU _ (hwv _ (subset_closure (interior_subset hy).1.1.2)), fun s y hy i => ?_⟩
  have hy' (j : Fin k) : y ∈ K (s j) := interior_subset (hy j)
  have hF (j : Fin k) : (v (t (s j)) ∩ O (s i)).Nonempty :=
    ⟨y, hwv _ (subset_closure (hy' j).1.1.2), (hy' i).1.1.1⟩
  have hs (j : Fin k) : s i ∈ U (t (s j)) := by
    refine hvU _ (by_contra fun h => ?_)
    have := mem_iInter₂.1 (hy' i).1.2 (t (s j)) (hF j)
    rw [if_neg h] at this
    exact this (subset_closure (hy' j).1.1.2)
  refine hQ _ _ _ (fun z hz => ?_) (hQN (t ∘ s) (s i) hs)
  have := mem_iInter₂.1 (interior_subset hz).2 (t ∘ s) hF
  rwa [dif_pos (c := ∀ j, s i ∈ U ((t ∘ s) j)) hs] at this

end CechCohomology
