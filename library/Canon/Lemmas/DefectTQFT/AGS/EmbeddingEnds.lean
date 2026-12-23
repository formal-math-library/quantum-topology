import Canon.Lemmas.Links3.Topology.NestedContinua
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# What an open embedding leaves out

Let a space with finitely many ends be embedded as an open set with compact closure in a connected
space.  The points that an end comes close to lie in one component of the complement, and every
component is met by some end, so the complement has finitely many components.

## Main results

* `DefectTQFT.AGS.endLimit`: the points that an end comes close to.
* `DefectTQFT.AGS.exists_endLimit_subset`: every component of the complement belongs to an end.
* `DefectTQFT.AGS.finite_components_compl`: the complement has finitely many components.
-/

open Set Topology

namespace DefectTQFT.AGS

variable {C S : Type*} [TopologicalSpace C] [TopologicalSpace S]

/-- The points that the image of the end `B` comes close to. -/
def endLimit (e : C → S) (B : ℕ → Set C) : Set S := ⋂ k, closure (e '' B k)

variable {e : C → S} {B : ℕ → Set C}

omit [TopologicalSpace C] in
theorem endLimit_subset_closure : endLimit e B ⊆ closure (range e) :=
  (iInter_subset _ 0).trans (closure_mono (image_subset_range _ _))

/-- An end that leaves every compact set comes close only to points of the complement. -/
theorem disjoint_endLimit [T2Space S] [WeaklyLocallyCompactSpace C] (he : IsOpenEmbedding e)
    (hB : ∀ Q, IsCompact Q → ∃ k, Disjoint (B k) Q) : endLimit e B ⊆ (range e)ᶜ := by
  rintro _ hy ⟨c, rfl⟩
  obtain ⟨Q, hQ, hcQ⟩ := exists_compact_mem_nhds c
  obtain ⟨k, hk⟩ := hB Q hQ
  have h1 := mem_closure_iff_nhds.1 (mem_iInter.1 hy k) _ (he.isOpenMap.image_mem_nhds hcQ)
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := h1
  rw [he.injective hab] at hb
  exact disjoint_left.1 hk hb ha

theorem isPreconnected_endLimit [T2Space S] (he : Continuous e) (hc : IsCompact (closure (range e)))
    (hB : Antitone B) (hB' : ∀ k, IsPreconnected (B k)) : IsPreconnected (endLimit e B) :=
  Published3.isPreconnected_iInter_of_antitone
    (fun _ _ h => closure_mono (image_mono (hB h)))
    (fun _ => hc.of_isClosed_subset isClosed_closure (closure_mono (image_subset_range _ _)))
    fun k => ((hB' k).image e he.continuousOn).closure

omit [TopologicalSpace C] in
theorem endLimit_nonempty [T2Space S] (hc : IsCompact (closure (range e)))
    (hB : Antitone B) (hB' : ∀ k, (B k).Nonempty) : (endLimit e B).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun k => closure_mono (image_mono (hB k.le_succ))) (fun k => ((hB' k).image e).closure)
    (hc.of_isClosed_subset isClosed_closure (closure_mono (image_subset_range _ _)))
    fun _ => isClosed_closure

/-- A point of the complement in the closure is one that some end comes close to. -/
theorem mem_endLimit [T2Space S] (he : Continuous e) {N : ℕ} {B : Fin N → ℕ → Set C}
    (hB : ∀ p, Antitone (B p)) (hcov : ∀ k, ∃ Q, IsCompact Q ∧ (⋃ p, B p k) ∪ Q = univ) {y : S}
    (hy : y ∈ closure (range e)) (hye : y ∉ range e) : ∃ p, y ∈ endLimit e (B p) := by
  have h1 : ∀ k, ∃ p, y ∈ closure (e '' B p k) := fun k => by
    obtain ⟨Q, hQ, hu⟩ := hcov k
    rw [← image_univ, ← hu, image_union, image_iUnion, closure_union,
      (hQ.image he).isClosed.closure_eq, closure_iUnion_of_finite] at hy
    exact mem_iUnion.1 (hy.resolve_right fun h => hye (image_subset_range _ _ h))
  choose p hp using h1
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber p
  refine ⟨q, mem_iInter.2 fun k => ?_⟩
  obtain ⟨l, hl, hkl⟩ := (infinite_coe_iff.1 hq).exists_gt k
  exact closure_mono (image_mono (hB q hkl.le)) ((show p l = q from hl) ▸ hp l)

/-- **Every component of the complement belongs to an end.** -/
theorem exists_endLimit_subset [T2Space S] [ConnectedSpace S] [LocallyConnectedSpace S]
    [Nonempty C] [WeaklyLocallyCompactSpace C] (he : IsOpenEmbedding e)
    (hc : IsCompact (closure (range e))) {N : ℕ} {B : Fin N → ℕ → Set C}
    (hB : ∀ p, Antitone (B p)) (hB' : ∀ p k, IsPreconnected (B p k))
    (hQ : ∀ Q, IsCompact Q → ∃ k, ∀ p, Disjoint (B p k) Q)
    (hcov : ∀ k, ∃ Q, IsCompact Q ∧ (⋃ p, B p k) ∪ Q = univ) {x : S} (hx : x ∉ range e) :
    ∃ p, (endLimit e (B p)).Nonempty ∧
      endLimit e (B p) ⊆ connectedComponentIn (range e)ᶜ x := by
  set K := connectedComponentIn (range e)ᶜ x
  obtain ⟨y, hyK, hy⟩ : (K ∩ closure (range e)).Nonempty := by
    by_contra hn
    have hKo : IsOpen K := isOpen_iff_mem_nhds.2 fun y hy => by
      have hy' : y ∈ (closure (range e))ᶜ := fun h => hn ⟨y, hy, h⟩
      have h2 := (isClosed_closure.isOpen_compl (X := S)).connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hy')
      refine Filter.mem_of_superset h2 ?_
      rw [show K = connectedComponentIn (range e)ᶜ y from connectedComponentIn_eq hy]
      exact connectedComponentIn_mono y (compl_subset_compl.2 subset_closure)
    have hK1 : K = univ := IsClopen.eq_univ
      ⟨Published3.isClosed_connectedComponentIn he.isOpen_range.isClosed_compl x, hKo⟩
      ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨c⟩ := ‹Nonempty C›
    exact connectedComponentIn_subset _ _ (hK1 ▸ mem_univ (e c) : e c ∈ K) ⟨c, rfl⟩
  obtain ⟨p, hp⟩ := mem_endLimit he.continuous hB hcov hy (connectedComponentIn_subset _ _ hyK)
  refine ⟨p, ⟨y, hp⟩, ?_⟩
  rw [show K = connectedComponentIn (range e)ᶜ y from connectedComponentIn_eq hyK]
  exact (isPreconnected_endLimit he.continuous hc (hB p) (hB' p)).subset_connectedComponentIn hp
    (disjoint_endLimit he fun Q h => (hQ Q h).imp fun _ h => h p)

/-- **The complement has finitely many components.** -/
theorem finite_components_compl [T2Space S] [ConnectedSpace S] [LocallyConnectedSpace S]
    [Nonempty C] [WeaklyLocallyCompactSpace C] (he : IsOpenEmbedding e)
    (hc : IsCompact (closure (range e))) {N : ℕ} {B : Fin N → ℕ → Set C}
    (hB : ∀ p, Antitone (B p)) (hB' : ∀ p k, IsPreconnected (B p k))
    (hQ : ∀ Q, IsCompact Q → ∃ k, ∀ p, Disjoint (B p k) Q)
    (hcov : ∀ k, ∃ Q, IsCompact Q ∧ (⋃ p, B p k) ∪ Q = univ) :
    (connectedComponentIn (range e)ᶜ '' (range e)ᶜ).Finite := by
  classical
  refine (finite_range fun p => if h : (endLimit e (B p)).Nonempty then
    connectedComponentIn (range e)ᶜ h.some else ∅).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hpx⟩ := exists_endLimit_subset he hc hB hB' hQ hcov hx
  exact ⟨p, (dif_pos hp).trans (connectedComponentIn_eq (hpx hp.some_mem)).symm⟩

end DefectTQFT.AGS
