/-
Graph claspers whose edges are ranked from a root outwards: their nodes and edges form a simply
connected set.
-/
import Canon.Lemmas.Clasper.DiskLeafRetract

/-!
# Ranked graph claspers are trees

Call the constituent at the end `false` of an edge its home and the constituent at its end `true`
its partner.  Suppose that the edges of a surface with an atlas of star charts have an injective
rank such that every edge has larger rank than the other edges with an end at its partner, that
the home of one edge, the root edge, is a leaf or a disk-leaf, and that the home of every other
edge is the partner of some edge.  Then the edges, taken in the order of decreasing rank, each
followed by its partner if that is a node, build up the union of the nodes and the edges piece by
piece: each new band meets what is there along one of its short sides, and each new node along
one of its chords.  A convex piece attached along such a part can be pushed onto it, so the union
of the nodes and the edges is simply connected.

## Main definitions and results

* `Clasper.slotChordProj`: the projection of the standard disc onto its chord at a slot.
* `Clasper.partnerNode`: the node at the end `true` of an edge.
* `Clasper.IsAtlas.simplyConnectedSpace_of_rank`: the nodes and the edges of a ranked surface
  form a simply connected set.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Standard pieces and their chords -/

/-- The projection of the standard disc onto its chord at the slot `k`: the projection onto the
chord at slot `0`, turned to the slot `k`. -/
def slotChordProj (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := slotRot k (chordProj (slotRotInv k p))

/-- The projection onto the chord at a slot is continuous. -/
theorem continuous_slotChordProj (k : Fin 3) : Continuous (slotChordProj k) := by
  have h : Continuous (slotRotInv k) := by
    show Continuous fun p : ℝ × ℂ => (p.1, (starRingEnd ℂ) (slotDir k) * p.2)
    exact continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact (contDiff_slotRot k).continuous.comp (continuous_chordProj.comp h)

/-- The projection onto the chord at a slot takes its values in that chord. -/
theorem slotChordProj_mem (k : Fin 3) (p : ℝ × ℂ) : slotChordProj k p ∈ slotRot k '' stdChord :=
  mem_image_of_mem _ (chordProj_mem_stdChord _)

/-- The projection onto the chord at a slot fixes the points of that chord. -/
theorem slotChordProj_of_mem {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ slotRot k '' stdChord) :
    slotChordProj k p = p := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [slotChordProj, slotRotInv_slotRot, chordProj_of_mem_stdChord hq]

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-! ### Ranked surfaces -/

/-- The node at the end `true` of the edge `e`, its partner; the empty set if this end lies at a
leaf or at a disk-leaf. -/
def partnerNode (node : Fin nn → Set M)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (e : Fin ne) : Set M :=
  Sum.elim (fun _ => ∅) (Sum.elim (fun _ => ∅) fun vs : Fin nn × Fin 3 => node vs.1)
    (ends.symm (e, true))

/-- **Ranked surfaces are trees.**  Call the constituent at the end `false` of an edge its home
and the constituent at its end `true` its partner.  Suppose that the edges of a surface with an
atlas of star charts have an injective rank `r` such that every edge has larger rank than the
other edges with an end at its partner, that the home of the edge `e₀` is a leaf or a disk-leaf,
and that the home of every other edge is the partner of another edge.  Then the union of the
nodes and the edges is simply connected.

The edges are taken in the order of decreasing rank, beginning with `e₀`, each followed by its
partner if that is a node.  The band of an edge meets the pieces before it along its short side
in its home, and its partner meets them along the chord at which the band is attached; so each
piece can be pushed onto a part that lies in the pieces before it. -/
theorem IsAtlas.simplyConnectedSpace_of_rank [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (r : Fin ne → ℕ)
    (hr : Function.Injective r)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → r (ends x).1 < r (ends y).1)
    (e₀ : Fin ne) (hroot : ∀ v s, ends (Sum.inr (Sum.inr (v, s))) ≠ (e₀, false))
    (hhome : ∀ e, e ≠ e₀ → ∃ y, (ends y).2 = true ∧ (ends y).1 ≠ e ∧
      endConstituent y = endConstituent (ends.symm (e, false))) :
    SimplyConnectedSpace ↥((⋃ v, node v) ∪ ⋃ e, edge e) := by
  classical
  -- the pieces are closed
  have hnodeEq : ∀ v, node v = χ (Sum.inr (Sum.inr v)) '' stdDisc := h.2.2.2.2.1
  have hnodeCont : ∀ v : Fin nn, ContinuousOn (χ (Sum.inr (Sum.inr v))) stdDisc := fun v =>
    (h.1 _).continuousOn.mono (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)))
  have hnodeCl : ∀ v, IsClosed (node v) := fun v => by
    rw [hnodeEq v]
    exact (isCompact_stdDisc.image_of_continuousOn (hnodeCont v)).isClosed
  have hedgeEq : ∀ e, edge e = (fun q => χ (endConstituent (ends.symm (e, false)))
      (slotRot (endSlot (ends.symm (e, false))) q)) '' stdBand := fun e => by
    have h1 := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, image_image]
  have hbandCont : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      ContinuousOn (fun q => χ (endConstituent x) (slotRot (endSlot x) q)) stdBand := fun x =>
    (h.1 _).continuousOn.comp (contDiff_slotRot _).continuous.continuousOn fun q hq =>
      slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq)
  have hedgeCl : ∀ e, IsClosed (edge e) := fun e => by
    rw [hedgeEq e]
    exact (isCompact_stdBand.image_of_continuousOn (hbandCont _)).isClosed
  -- the partner of an edge, if it is a node
  have hpnode : ∀ e z, z ∈ partnerNode node ends e →
      ∃ w s, ends (Sum.inr (Sum.inr (w, s))) = (e, true) ∧ z ∈ node w := by
    intro e z hz
    unfold partnerNode at hz
    have hx : ends (ends.symm (e, true)) = (e, true) := Equiv.apply_symm_apply _ _
    generalize ends.symm (e, true) = x at hz hx
    rcases x with l | d | ⟨w, s⟩
    · exact absurd hz (notMem_empty z)
    · exact absurd hz (notMem_empty z)
    · exact ⟨w, s, hx, hz⟩
  have hpnode' : ∀ e w s, ends (Sum.inr (Sum.inr (w, s))) = (e, true) →
      partnerNode node ends e = node w := by
    intro e w s hws
    unfold partnerNode
    rw [← hws, Equiv.symm_apply_apply]
    rfl
  have hpnodeCl : ∀ e, IsClosed (partnerNode node ends e) := fun e => by
    unfold partnerNode
    rcases ends.symm (e, true) with l | d | ⟨w, s⟩
    · exact isClosed_empty
    · exact isClosed_empty
    · exact hnodeCl w
  -- a constituent is the partner of at most one edge
  have hpart : ∀ x y, (ends x).2 = true → (ends y).2 = true →
      endConstituent x = endConstituent y → (ends x).1 = (ends y).1 := by
    intro x y hx hy hc
    by_contra hne
    have h1 := hrank x y hy hne hc
    have h2 := hrank y x hx (Ne.symm hne) hc.symm
    omega
  -- the root edge has the largest rank
  have hmax : ∀ e, r e ≤ r e₀ := by
    obtain ⟨em, -, hem⟩ := Finset.exists_max_image Finset.univ r ⟨e₀, Finset.mem_univ _⟩
    have hm : em = e₀ := by
      by_contra hne
      obtain ⟨y, hy, hye, hc⟩ := hhome em hne
      have h1 := hrank (ends.symm (em, false)) y hy
        (by rw [Equiv.apply_symm_apply]; exact fun e => hye e.symm) hc.symm
      rw [Equiv.apply_symm_apply] at h1
      have h1' : r em < r (ends y).1 := h1
      have h2 := hem (ends y).1 (Finset.mem_univ _)
      omega
    intro e
    rw [← hm]
    exact hem e (Finset.mem_univ _)
  -- the home of an edge other than the root edge is a node, the partner of an edge of larger rank
  have hhome' : ∀ e, e ≠ e₀ → ∃ w k s a, ends (Sum.inr (Sum.inr (w, k))) = (e, false) ∧
      ends (Sum.inr (Sum.inr (w, s))) = (a, true) ∧ r e < r a := by
    intro e he
    obtain ⟨y, hy, hye, hc⟩ := hhome e he
    have hxe : ends (ends.symm (e, false)) = (e, false) := Equiv.apply_symm_apply _ _
    have hlt := hrank (ends.symm (e, false)) y hy
      (by rw [hxe]; exact fun e' => hye e'.symm) hc.symm
    rw [hxe] at hlt
    have hye' : ends y = ((ends y).1, true) := Prod.ext rfl hy
    generalize ends.symm (e, false) = x at hc hxe
    rcases y with l | d | ⟨w, s⟩ <;> rcases x with l' | d' | ⟨w', k⟩ <;>
      simp only [endConstituent, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hc
    · subst hc
      rw [hxe] at hy
      exact absurd hy (by simp)
    · subst hc
      rw [hxe] at hy
      exact absurd hy (by simp)
    · subst hc
      exact ⟨w, k, s, _, hxe, hye', hlt⟩
  -- no edge has its two ends at one node
  have hself : ∀ e w k s, ends (Sum.inr (Sum.inr (w, k))) = (e, false) →
      ends (Sum.inr (Sum.inr (w, s))) ≠ (e, true) := by
    intro e w k s hk hs
    by_cases he : e = e₀
    · exact hroot w k (he ▸ hk)
    · obtain ⟨w', k', s', a, hk', hs', hra⟩ := hhome' e he
      obtain rfl : w' = w := by
        have := ends.injective (hk'.trans hk.symm)
        exact (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj this))).1
      have h1 := hpart (Sum.inr (Sum.inr (w', s'))) (Sum.inr (Sum.inr (w', s))) (by rw [hs'])
        (by rw [hs]) rfl
      rw [hs', hs] at h1
      have h1' : a = e := h1
      rw [h1'] at hra
      exact lt_irrefl _ hra
  -- every node is the partner of an edge
  have hnodePartner : ∀ v, ∃ s, (ends (Sum.inr (Sum.inr (v, s)))).2 = true := by
    intro v
    by_cases h0 : (ends (Sum.inr (Sum.inr (v, 0)))).2 = true
    · exact ⟨0, h0⟩
    · have h0' : ends (Sum.inr (Sum.inr (v, 0))) = ((ends (Sum.inr (Sum.inr (v, 0)))).1, false) :=
        Prod.ext rfl (by simpa using h0)
      have he : (ends (Sum.inr (Sum.inr (v, 0)))).1 ≠ e₀ := fun e => hroot v 0 (e ▸ h0')
      obtain ⟨w, k, s, a, hk, hs, -⟩ := hhome' _ he
      obtain rfl : w = v := by
        have := ends.injective (hk.trans h0'.symm)
        exact (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj this))).1
      exact ⟨s, by rw [hs]⟩
  -- the pieces of the edges of rank at least `t`
  let X : ℕ → Set M := fun t => ⋃ e ∈ {e | t ≤ r e}, (edge e ∪ partnerNode node ends e)
  have hXcl : ∀ t, IsClosed (X t) := fun t =>
    (Set.toFinite _).isClosed_biUnion fun e _ => (hedgeCl e).union (hpnodeCl e)
  -- attaching the partner of an edge
  have pushNode : ∀ (A : Set M) (e : Fin ne), IsClosed A → SimplyConnectedSpace A → edge e ⊆ A →
      (∀ w s, ends (Sum.inr (Sum.inr (w, s))) = (e, true) →
        A ∩ node w ⊆ χ (Sum.inr (Sum.inr w)) '' (slotRot s '' stdChord)) →
      SimplyConnectedSpace ↥(A ∪ partnerNode node ends e) := by
    intro A e hA hsc hedge hnode
    have hcases : ∀ x, ends.symm (e, true) = x → SimplyConnectedSpace ↥(A ∪
        Sum.elim (fun _ => ∅) (Sum.elim (fun _ => ∅) fun vs : Fin nn × Fin 3 => node vs.1) x) := by
      rintro (l | d | ⟨w, s⟩) hx
      · show SimplyConnectedSpace ↥(A ∪ ∅)
        rw [union_empty]
        exact hsc
      · show SimplyConnectedSpace ↥(A ∪ ∅)
        rw [union_empty]
        exact hsc
      · show SimplyConnectedSpace ↥(A ∪ node w)
        have hws : ends (Sum.inr (Sum.inr (w, s))) = (e, true) := by
          rw [← hx, Equiv.apply_symm_apply]
        have hAK : A ∩ χ (Sum.inr (Sum.inr w)) '' stdDisc ⊆
            χ (Sum.inr (Sum.inr w)) '' (slotRot s '' stdChord) := by
          rw [← hnodeEq w]
          exact hnode w s hws
        rw [hnodeEq w]
        refine simplyConnectedSpace_union_image_of_convex hA hsc isCompact_stdDisc convex_stdDisc
          (hnodeCont w) (h.injOn_stdPiece (Sum.inr (Sum.inr w)))
          (continuous_slotChordProj s).continuousOn (fun p _ => slotChordProj_mem s p) ?_
          (fun p hp => slotChordProj_of_mem hp) hAK ?_
        · rintro _ ⟨q, hq, rfl⟩
          exact slotRot_mem_stdDisc_of_mem_stdChord s hq
        · have h1 := h.image_stdChord_subset w s
          rw [hws] at h1
          exact fun z hz => hedge (h1 hz).1
    exact hcases _ rfl
  -- the induction on the rank, downwards from the rank of the root edge
  have key : ∀ d, d ≤ r e₀ → SimplyConnectedSpace ↥(X (r e₀ - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hU : {e | r e₀ - 0 ≤ r e} = {e₀} := by
        ext e
        simp only [Nat.sub_zero, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun he => hr (le_antisymm (hmax e) he), fun he => he ▸ le_rfl⟩
      have hX : X (r e₀ - 0) = edge e₀ ∪ partnerNode node ends e₀ := by
        show (⋃ e ∈ {e | r e₀ - 0 ≤ r e}, (edge e ∪ partnerNode node ends e)) = _
        rw [hU, biUnion_singleton]
      rw [hX]
      have hbase : SimplyConnectedSpace ↥(edge e₀) := by
        rw [hedgeEq e₀]
        exact simplyConnectedSpace_image_of_convex isCompact_stdBand convex_stdBand
          ⟨_, two_mem_stdBand⟩ (hbandCont _) (h.band_injOn _)
      refine pushNode _ e₀ (hedgeCl e₀) hbase Subset.rfl ?_
      intro w s hws z hz
      obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 ((h.edge_inter_node_eq e₀ w).subset hz)
      have hkt : ends (Sum.inr (Sum.inr (w, k))) = (e₀, true) := by
        refine Prod.ext hk ?_
        by_contra hf
        exact hroot w k (Prod.ext hk (by simpa using hf))
      have hks : k = s := by
        have := ends.injective (hkt.trans hws.symm)
        exact (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj this))).2
      rw [← hks]
      exact hzk
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, r e₀ - (d + 1) = t := ⟨_, rfl⟩
      have ht' : r e₀ - d = t + 1 := by omega
      rw [ht]
      rw [ht'] at ih'
      by_cases hex : ∃ e, r e = t
      · obtain ⟨e, he⟩ := hex
        have hU : {e' | t ≤ r e'} = insert e {e' | t + 1 ≤ r e'} := by
          ext e'
          simp only [mem_ofPred_eq, mem_insert_iff]
          constructor
          · intro h1
            rcases Nat.lt_or_ge t (r e') with h2 | h2
            · exact Or.inr h2
            · exact Or.inl (hr (by omega))
          · rintro (rfl | h1) <;> omega
        have hX : X t = (X (t + 1) ∪ edge e) ∪ partnerNode node ends e := by
          show (⋃ e' ∈ {e' | t ≤ r e'}, (edge e' ∪ partnerNode node ends e')) =
            ((⋃ e' ∈ {e' | t + 1 ≤ r e'}, (edge e' ∪ partnerNode node ends e')) ∪ edge e) ∪
              partnerNode node ends e
          rw [hU, biUnion_insert, union_comm, union_assoc]
        rw [hX]
        have he0 : e ≠ e₀ := by
          rintro rfl
          omega
        have hmemX : ∀ z ∈ X (t + 1), ∃ e', r e < r e' ∧
            (z ∈ edge e' ∨ z ∈ partnerNode node ends e') := by
          intro z hz
          obtain ⟨e', he', hz'⟩ := mem_iUnion₂.1 hz
          have he'' : t + 1 ≤ r e' := he'
          exact ⟨e', by omega, hz'⟩
        obtain ⟨w, k, s0, a, hk, hs0, hra⟩ := hhome' e he0
        -- the band of `e` is attached along its short side in its home
        have hA1 : SimplyConnectedSpace ↥(X (t + 1) ∪ edge e) := by
          have hx : ends.symm (e, false) = Sum.inr (Sum.inr (w, k)) := by
            rw [← hk, Equiv.symm_apply_apply]
          have hedge : edge e = (fun q => χ (Sum.inr (Sum.inr w)) (slotRot k q)) '' stdBand := by
            rw [hedgeEq e, hx]
            rfl
          have hchord : (fun q => χ (Sum.inr (Sum.inr w)) (slotRot k q)) '' stdChord =
              χ (Sum.inr (Sum.inr w)) '' (slotRot k '' stdChord) := by
            rw [image_image]
          rw [hedge]
          refine simplyConnectedSpace_union_image_of_convex (hXcl (t + 1)) ih' isCompact_stdBand
            convex_stdBand (hbandCont (Sum.inr (Sum.inr (w, k))))
            (h.band_injOn (Sum.inr (Sum.inr (w, k)))) continuous_chordProj.continuousOn
            (fun p _ => chordProj_mem_stdChord p) stdChord_subset_stdBand
            (fun p hp => chordProj_of_mem_stdChord hp) ?_ ?_
          · rintro z ⟨hzX, hzE⟩
            obtain ⟨e', he', hz'⟩ := hmemX z hzX
            rcases hz' with hz' | hz'
            · exfalso
              obtain ⟨q, hq, rfl⟩ := hzE
              refine h.band_notMem_edge (Sum.inr (Sum.inr (w, k))) hq ?_ hz'
              rw [hk]
              intro h2
              have h2' : e' = e := h2
              rw [h2'] at he'
              exact lt_irrefl _ he'
            · obtain ⟨w', s', hws', hzw'⟩ := hpnode e' z hz'
              rw [← hedge] at hzE
              obtain ⟨⟨k', hk'⟩, hzk'⟩ :=
                mem_iUnion.1 ((h.edge_inter_node_eq e w').subset ⟨hzE, hzw'⟩)
              have hkf : ends (Sum.inr (Sum.inr (w', k'))) = (e, false) := by
                refine Prod.ext hk' ?_
                by_contra hf
                have h1 := hpart (Sum.inr (Sum.inr (w', k'))) (Sum.inr (Sum.inr (w', s')))
                  (by simpa using hf) (by rw [hws']) rfl
                rw [hk', hws'] at h1
                have h1' : e = e' := h1
                rw [← h1'] at he'
                exact lt_irrefl _ he'
              have hwk : (w', k') = (w, k) :=
                Sum.inr.inj (Sum.inr.inj (ends.injective (hkf.trans hk.symm)))
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwk
              rw [hchord]
              exact hzk'
          · rw [hchord]
            intro z hz
            have hzw : z ∈ node w := (h.image_stdChord_subset w k hz).2
            refine mem_iUnion₂.2 ⟨a, (by omega : t + 1 ≤ r a), Or.inr ?_⟩
            rw [hpnode' a w s0 hs0]
            exact hzw
        -- the partner of `e` is attached along the chord at which the band of `e` ends
        refine pushNode _ e ((hXcl (t + 1)).union (hedgeCl e)) hA1 subset_union_right ?_
        rintro w' s' hws z ⟨hzX | hzE, hzw⟩
        · exfalso
          obtain ⟨e', he', hz'⟩ := hmemX z hzX
          rcases hz' with hz' | hz'
          · obtain ⟨⟨k', hk'⟩, -⟩ :=
              mem_iUnion.1 ((h.edge_inter_node_eq e' w').subset ⟨hz', hzw⟩)
            have h1 := hrank (Sum.inr (Sum.inr (w', k'))) (Sum.inr (Sum.inr (w', s')))
              (by rw [hws]) (by rw [hk', hws]; rintro rfl; omega) rfl
            rw [hk', hws] at h1
            have h1' : r e' < r e := h1
            omega
          · obtain ⟨w'', s'', hws'', hzw''⟩ := hpnode e' z hz'
            by_cases hww : w'' = w'
            · subst hww
              have h1 := hpart (Sum.inr (Sum.inr (w'', s''))) (Sum.inr (Sum.inr (w'', s')))
                (by rw [hws'']) (by rw [hws]) rfl
              rw [hws'', hws] at h1
              have h1' : e' = e := h1
              rw [h1'] at he'
              exact lt_irrefl _ he'
            · have hc : (Sum.inr (Sum.inr w'') : Fin nl ⊕ Fin nd ⊕ Fin nn) ≠ Sum.inr (Sum.inr w') :=
                fun e => hww (Sum.inr.inj (Sum.inr.inj e))
              rw [hnodeEq w''] at hzw''
              rw [hnodeEq w'] at hzw
              exact Set.disjoint_left.1 (h.disjoint_constituent hc) hzw'' hzw
        · obtain ⟨⟨k', hk'⟩, hzk'⟩ :=
            mem_iUnion.1 ((h.edge_inter_node_eq e w').subset ⟨hzE, hzw⟩)
          have hkt : ends (Sum.inr (Sum.inr (w', k'))) = (e, true) := by
            refine Prod.ext hk' ?_
            by_contra hf
            exact hself e w' k' s' (Prod.ext hk' (by simpa using hf)) hws
          have hks : k' = s' := by
            have := ends.injective (hkt.trans hws.symm)
            exact (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj this))).2
          rw [← hks]
          exact hzk'
      · have hU : {e' | t ≤ r e'} = {e' | t + 1 ≤ r e'} := by
          ext e'
          simp only [mem_ofPred_eq]
          have : r e' ≠ t := fun h2 => hex ⟨e', h2⟩
          omega
        have hX : X t = X (t + 1) := by
          show (⋃ e' ∈ {e' | t ≤ r e'}, (edge e' ∪ partnerNode node ends e')) = _
          rw [hU]
        rw [hX]
        exact ih'
  -- all edges have rank at least `0`
  have hfinal : X 0 = (⋃ v, node v) ∪ ⋃ e, edge e := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨e, -, hz'⟩ := mem_iUnion₂.1 hz
      rcases hz' with hz' | hz'
      · exact Or.inr (mem_iUnion.2 ⟨e, hz'⟩)
      · obtain ⟨w, s, -, hzw⟩ := hpnode e z hz'
        exact Or.inl (mem_iUnion.2 ⟨w, hzw⟩)
    · rintro z (hz | hz)
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hz
        obtain ⟨s, hs⟩ := hnodePartner v
        refine mem_iUnion₂.2 ⟨(ends (Sum.inr (Sum.inr (v, s)))).1, Nat.zero_le _, Or.inr ?_⟩
        rw [hpnode' _ v s (Prod.ext rfl hs)]
        exact hv
      · obtain ⟨e, he⟩ := mem_iUnion.1 hz
        exact mem_iUnion₂.2 ⟨e, Nat.zero_le _, Or.inl he⟩
  have hall := key (r e₀) le_rfl
  rw [Nat.sub_self, hfinal] at hall
  exact hall

end Atlas

end Clasper
