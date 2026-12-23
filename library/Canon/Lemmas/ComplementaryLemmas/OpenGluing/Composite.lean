/-
Two surfaces with matching open boundaries have a composite.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.FreeLabels
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Remaining

/-!
# Existence of composites

When two surfaces are glued by nodes and unstable discs are contracted one after another, this comes
to an end, and the last stage is a stable surface.

## Main results

* `exists_free_hole`: every component has a hole that is not closed.
* `exists_presents`: a last stage presents a surface.
* `exists_isStableGluing`: two surfaces have a composite.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {G : GluingStage S T}

/-- The boundary circle of a hole lies in the component of its centre. -/
theorem boundaryParam_mem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
    (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ connectedComponent (c.point i) := by
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have := symm_mem_connectedComponent (c.closedBall_subset i) (z := (ζ : ℂ)⁻¹)
    (by rw [mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]) h0
  rwa [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)] at this

/-- **Every component has a hole that is not closed.** -/
theorem exists_free_hole {α β : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (x : S.carrier) : ∃ i ∉ range S.closedOut, S.coords.point i ∈ connectedComponent x := by
  obtain ⟨i, ζ, hi, -, h⟩ := S.free_boundary x
  have hcirc : ∀ i ζ, i ∉ range S.closedOut → ∃ j ∉ range S.closedOut,
      S.coords.point j ∈ connectedComponent (S.coords.boundaryParam i ζ) := fun i ζ hi =>
    ⟨i, hi, connectedComponent_eq (boundaryParam_mem S.coords i ζ) ▸ mem_connectedComponent⟩
  have key : ∀ a b, Relation.EqvGen (fun a b => b ∈ connectedComponent a ∨ ∃ k,
      a = S.coords.boundaryParam (S.node k).1.1 (S.node k).1.2 ∧
        b = S.coords.boundaryParam (S.node k).2.1 (S.node k).2.2) a b →
      ((∃ j ∉ range S.closedOut, S.coords.point j ∈ connectedComponent a) ↔
        ∃ j ∉ range S.closedOut, S.coords.point j ∈ connectedComponent b) := fun a b h => by
    induction h with
    | rel a b h =>
      rcases h with h | ⟨k, rfl, rfl⟩
      · rw [connectedComponent_eq h]
      · exact iff_of_true (hcirc _ _ (S.special_not_closed (.inr (.inr (k, false)))))
          (hcirc _ _ (S.special_not_closed (.inr (.inr (k, true)))))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ h).2 (hcirc i ζ hi)

/-- Every component of the disjoint union has a hole that is not closed. -/
theorem exists_free_centre (x : S.carrier ⊕ T.carrier) : ∃ i : Fin S.holes ⊕ Fin T.holes,
    (∀ c, i ≠ .inr (T.closedOut c)) ∧ centre S T i ∈ connectedComponent x := by
  rcases x with x | x
  · obtain ⟨i, -, h⟩ := exists_free_hole S x
    exact ⟨.inl i, fun c => Sum.inl_ne_inr,
      (apply_mem_connectedComponent .inl isClosed_range_inl _ _).2 h⟩
  · obtain ⟨i, hi, h⟩ := exists_free_hole T x
    exact ⟨.inr i, fun c hc => hi ⟨c, (Sum.inr_injective hc).symm⟩,
      (apply_mem_connectedComponent .inr isClosed_range_inr _ _).2 h⟩

/-- Only discs without closed boundary are contracted, and not all of them. -/
theorem contracted_aux (h : Relation.ReflTransGen Contracts (nodal S T) G) :
    (∀ i ∈ G.contracted, ∀ c, i ≠ .inr (T.closedOut c)) ∧
      ∀ _ : Fin S.holes ⊕ Fin T.holes, ∃ i, i ∉ G.contracted := by
  induction h with
  | refl => exact ⟨fun i hi => hi.elim, fun i => ⟨i, fun hi => hi⟩⟩
  | tail h h' ih =>
    obtain ⟨q, r, hqr, hne, -, -, hc, -⟩ := h'
    obtain ⟨L⟩ := nonempty_listing h
    obtain ⟨-, u, rfl⟩ := (L.mem_special_iff q.1 q).1
      ⟨rfl, .inr (.inr ⟨_, hqr, Sym2.mem_mk_left q r⟩)⟩
    obtain ⟨-, v, rfl⟩ := (L.mem_special_iff r.1 r).1
      ⟨rfl, .inr (.inr ⟨_, hqr, Sym2.mem_mk_right _ r⟩)⟩
    rw [hc]
    refine ⟨?_, fun _ => ⟨(L.point v).1, not_or.2 ⟨hne, L.notMem_contracted v⟩⟩⟩
    rintro i (rfl | hi)
    exacts [L.ne_closedOut u, ih.1 i hi]

/-- A disc of a stage that has just the two branches of one node. -/
theorem Listing.exists_loop (L : Listing G) {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∈ G.loops) :
    ∃ n : L.Node, ∀ u, (L.point u).1 = i ↔ ∃ b, u = .inr (n, b) := by
  obtain ⟨-, q, r, hqr, hs⟩ := hi
  rw [L.node_eq] at hqr
  obtain ⟨n, hn⟩ := hqr
  have hs' : G.special i = {L.point (.inr (n, false)), L.point (.inr (n, true))} := by
    rw [hs]
    rcases Sym2.eq_iff.1 hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, pair_comm _ _]
  refine ⟨n, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · have : L.point u ∈ G.special i := (L.mem_special_iff i _).2 ⟨hu, u, rfl⟩
    rw [hs'] at this
    rcases this with h | h
    exacts [⟨false, L.injective h⟩, ⟨true, L.injective h⟩]
  · have h1 : L.point (.inr (n, false)) ∈ G.special i := hs' ▸ mem_insert _ _
    have h2 : L.point (.inr (n, true)) ∈ G.special i := hs' ▸ mem_insert_of_mem _ rfl
    rintro ⟨b, rfl⟩
    cases b
    exacts [h1.1, h2.1]

/-- The special points of a surface as a part of those of a stage. -/
def insertNodes {a c k : ℕ} {N : Type*} (ν : Fin k → N) :
    Fin a ⊕ Fin c ⊕ Fin k × Bool → (Fin a ⊕ Fin c) ⊕ N × Bool
  | .inl u => .inl (.inl u)
  | .inr (.inl u) => .inl (.inr u)
  | .inr (.inr (j, b)) => .inr (ν j, b)

theorem injective_insertNodes {a c k : ℕ} {N : Type*} {ν : Fin k → N} (hν : Injective ν) :
    Injective (insertNodes (a := a) (c := c) ν) := by
  rintro (u | u | ⟨j, b⟩) (v | v | ⟨l, d⟩) h
  · exact congrArg _ (Sum.inl_injective (Sum.inl_injective h))
  · exact absurd (Sum.inl_injective h) Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  · exact absurd (Sum.inl_injective h) Sum.inr_ne_inl
  · exact congrArg _ (congrArg _ (Sum.inr_injective (Sum.inl_injective h)))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inr_ne_inl
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
    exact congrArg _ (congrArg _ (Prod.ext (hν h1) h2))

/-- **A last stage presents a surface.** -/
theorem exists_presents (hG : Relation.ReflTransGen Contracts (nodal S T) G)
    (hlast : ∀ H, ¬ G.Contracts H) : ∃ U : BorderedNodalSurface α γ, G.Presents U := by
  classical
  obtain ⟨L⟩ := nonempty_listing hG
  obtain ⟨hcl, hne⟩ := contracted_aux hG
  choose k hk using fun i : {i // i ∈ G.loops} => L.exists_loop i.2
  have hloop : ∀ i ∈ G.loops, i ∉ G.contracted := fun i hi => by
    have := L.notMem_contracted (.inr (k ⟨i, hi⟩, false))
    rwa [(hk ⟨i, hi⟩ _).2 ⟨false, rfl⟩] at this
  obtain ⟨m, ε, c, hc, hc'⟩ := exists_boundaryCoordinates L.isDisc hloop
  have hcomp : CompactSpace (remaining G) := by
    have := S.compactSpace
    have := T.compactSpace
    refine isCompact_iff_compactSpace.1 ?_
    have := (isClosed_range_remaining (G := G)).isCompact
    rwa [Subtype.range_coe] at this
  -- the circles
  let σ : Fin S.holes ⊕ Fin T.holes → Fin m := fun i =>
    if h : i ∉ G.contracted then ε (.inl ⟨i, h⟩) else ε (.inl ⟨_, (hne i).choose_spec⟩)
  have hσ : ∀ i (h : i ∉ G.contracted), σ i = ε (.inl ⟨i, h⟩) := fun i h => dif_pos h
  have hσi : ∀ i j, i ∉ G.contracted → j ∉ G.contracted → σ i = σ j → i = j :=
    fun i j hi hj h => by
      rw [hσ i hi, hσ j hj] at h
      exact congrArg Subtype.val (Sum.inl_injective (ε.injective h))
  clear_value σ
  let f : (Fin S.holes ⊕ Fin T.holes) × Circle → Fin m × Circle := fun p => (σ p.1, p.2)
  have hf : Injective (f ∘ L.point) := fun u v h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact L.injective (Prod.ext (hσi _ _ (L.notMem_contracted u) (L.notMem_contracted v) h1) h2)
  have hclosed : ∀ c, .inr (T.closedOut c) ∉ G.contracted := fun c h => hcl _ h c rfl
  let closedOut : Fin γ.numClosed ↪ Fin m := ⟨fun c => σ (.inr (T.closedOut c)), fun c c' h =>
    T.closedOut.injective (Sum.inr_injective (hσi _ _ (hclosed c) (hclosed c') h))⟩
  -- the nodes
  obtain ⟨N, ν, hν, hνr⟩ : ∃ (N : ℕ) (ν : Fin N → L.Node), Injective ν ∧
      ∀ n, n ∈ range ν ↔ ∀ b, (L.point (.inr (n, b))).1 ∉ G.loops := by
    let e := Finite.equivFin {n : L.Node // ∀ b, (L.point (.inr (n, b))).1 ∉ G.loops}
    refine ⟨_, fun j => e.symm j, Subtype.val_injective.comp e.symm.injective, fun n => ⟨?_, ?_⟩⟩
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
    · exact fun h => ⟨e ⟨n, h⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  let node : Fin N → (Fin m × Circle) × (Fin m × Circle) := fun j =>
    (f (L.point (.inr (ν j, false))), f (L.point (.inr (ν j, true))))
  have hsp : ∀ s, specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node s =
      f (L.point (insertNodes ν s)) := by
    rintro (a | a | ⟨j, b⟩)
    · exact congrArg f (congrFun L.openIn_eq a)
    · exact congrArg f (congrFun L.openOut_eq a)
    · cases b <;> rfl
  have hs : ∀ s, (L.point (insertNodes ν s)).1 ∉ G.loops := by
    rintro (a | a | ⟨j, b⟩) h
    · obtain ⟨b, hb⟩ := (hk ⟨_, h⟩ _).1 rfl
      exact Sum.inl_ne_inr hb
    · obtain ⟨b, hb⟩ := (hk ⟨_, h⟩ _).1 rfl
      exact Sum.inl_ne_inr hb
    · exact (hνr _).1 (mem_range_self j) b h
  have hs' : ∀ u, (L.point u).1 ∉ G.loops → u ∈ range (insertNodes ν) := by
    rintro ((a | a) | ⟨n, b⟩) h
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (.inl a), rfl⟩
    · obtain ⟨j, rfl⟩ := (hνr n).2 fun b' h' => by
        obtain ⟨b'', h''⟩ := (hk ⟨_, h'⟩ _).1 rfl
        refine h ((hk ⟨_, h'⟩ (.inr (n, b))).2 ⟨b, ?_⟩ ▸ h')
        exact congrArg (fun n => Sum.inr (n, b)) (congrArg Prod.fst (Sum.inr_injective h''))
      exact ⟨.inr (.inr (j, b)), rfl⟩
  -- the labels
  obtain ⟨label, hlab, hlab1, hlab2⟩ : ∃ label : Fin m × Circle → Λ,
      (∀ i ∉ G.contracted, i ∉ G.loops → ∀ ζ, label (σ i, ζ) = stageLabel S T i ζ) ∧
      (∀ i ζ, label (σ i.1, ζ) = L.after (.inr (k i, false))) ∧
      ∀ i ζ, label (ε (.inr i), ζ) = L.before (.inr (k i, false)) := by
    refine ⟨fun p => Sum.elim (fun i : {i // i ∉ G.contracted} =>
        if h : i.1 ∈ G.loops then L.after (.inr (k ⟨i.1, h⟩, false)) else stageLabel S T i p.2)
      (fun i => L.before (.inr (k i, false))) (ε.symm p.1),
      fun i hi hi' ζ => ?_, fun i ζ => ?_, fun i ζ => ?_⟩
    · simp only [hσ i hi, ε.symm_apply_apply, Sum.elim_inl, dif_neg hi']
    · simp only [hσ i (hloop i i.2), ε.symm_apply_apply, Sum.elim_inl, dif_pos i.2]
    · simp only [ε.symm_apply_apply, Sum.elim_inr]
  have hfree : ∀ i, i ∉ G.contracted → σ i ∉ range closedOut → ∀ c, i ≠ .inr (T.closedOut c) := by
    rintro _ hi h c rfl
    exact h ⟨c, rfl⟩
  have hfree' : ∀ u, σ (L.point u).1 ∉ range closedOut := fun u ⟨c, h⟩ =>
    L.ne_closedOut u c (hσi _ _ (L.notMem_contracted u) (hclosed c) h.symm)
  have hmem : ∀ i ζ, i ∉ G.contracted → i ∉ G.loops → (σ i, ζ) ∉ range
      (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node) → (i, ζ) ∉ range L.point := by
    rintro i ζ hi hi' h ⟨u, hu⟩
    obtain ⟨s, rfl⟩ := hs' u (hu ▸ hi')
    exact h ⟨s, (hsp s).trans (hu ▸ rfl)⟩
  have hlc : ∀ i ζ, i ∉ range closedOut → (i, ζ) ∉ range
      (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node) →
        ∀ᶠ η in 𝓝 ζ, label (i, η) = label (i, ζ) := fun i ζ hi hζ => by
    obtain ⟨⟨i, hi'⟩ | i, rfl⟩ := ε.surjective i
    · rw [← hσ i hi'] at hi hζ ⊢
      by_cases hl : i ∈ G.loops
      · exact Eventually.of_forall fun η => (hlab1 ⟨i, hl⟩ η).trans (hlab1 ⟨i, hl⟩ ζ).symm
      · obtain ⟨l, hb, ha⟩ := L.other (i, ζ) hi' (hfree i hi' hi) (hmem i ζ hi' hl hζ)
        simpa only [hlab i hi' hl] using eventually_stageLabel (hfree i hi' hi) hb ha
    · exact Eventually.of_forall fun η => (hlab2 i η).trans (hlab2 i ζ).symm
  have hside : ∀ s, Before (fun η => label (σ (L.point (insertNodes ν s)).1, η))
      (L.point (insertNodes ν s)).2 (L.before (insertNodes ν s)) ∧
      After (fun η => label (σ (L.point (insertNodes ν s)).1, η))
      (L.point (insertNodes ν s)).2 (L.after (insertNodes ν s)) := fun s => by
    simp only [hlab _ (L.notMem_contracted (insertNodes ν s)) (hs s)]
    exact ⟨before_stageLabel (L.ne_closedOut _) (L.before_point _),
      after_stageLabel (L.ne_closedOut _) (L.after_point _)⟩
  -- the components
  have hval : IsOpenEmbedding (Subtype.val : remaining G → S.carrier ⊕ T.carrier) :=
    (remaining G).2.isOpenEmbedding_subtypeVal
  have hcc : ∀ x y : remaining G, (y : S.carrier ⊕ T.carrier) ∈
      connectedComponent (x : S.carrier ⊕ T.carrier) ↔ y ∈ connectedComponent x :=
    apply_mem_connectedComponent hval isClosed_range_remaining
  have hσc : ∀ i ∉ G.contracted, (c.point (σ i) : S.carrier ⊕ T.carrier) = centre S T i :=
    fun i hi => hσ i hi ▸ (hc ⟨i, hi⟩).1
  have hrem : ∀ x : remaining G, ∀ i,
      centre S T i ∈ connectedComponent (x : S.carrier ⊕ T.carrier) → i ∉ G.contracted :=
    fun x i hi h => mem_remaining_of_mem x.2 hi i h mem_connectedComponent
  have hfb : ∀ x : remaining G, ∃ i ζ, i ∉ range closedOut ∧ (i, ζ) ∉ range
      (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node) ∧
      Relation.EqvGen (fun a b => b ∈ connectedComponent a ∨ ∃ k,
        a = c.boundaryParam (node k).1.1 (node k).1.2 ∧
          b = c.boundaryParam (node k).2.1 (node k).2.2) x (c.boundaryParam i ζ) := fun x => by
    obtain ⟨i, hi, hix⟩ := exists_free_centre (x : S.carrier ⊕ T.carrier)
    have hi' := hrem x i hix
    have hfin : {ζ | (σ i, ζ) ∈ range (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node)}.Finite :=
      (finite_range _).preimage (Prod.mk_right_injective (σ i)).injOn
    obtain ⟨t, ht⟩ := ((tendsto_mul_exp 1).eventually
      (hfin.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 1))).exists
    refine ⟨σ i, _, ?_, ht, .rel _ _ (.inl ?_)⟩
    · rintro ⟨c, h⟩
      exact hi c (hσi _ _ (hclosed c) hi' h).symm
    · rw [← hσc i hi', hcc] at hix
      exact connectedComponent_eq hix ▸ boundaryParam_mem c (σ i) _
  -- the discs
  have hcard : ∀ i ∉ G.contracted, i ∉ G.loops → Nat.card {s // (specialPoints (f ∘ G.openIn)
      (f ∘ G.openOut) node s).1 = σ i} = (G.special i).ncard := fun i hi hi' => by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨L.point (insertNodes ν s.1),
      (L.mem_special_iff i _).2 ⟨hσi _ _ (L.notMem_contracted _) hi ?_, _, rfl⟩⟩) ⟨?_, ?_⟩)
    · exact (congrArg Prod.fst (hsp s.1)).symm.trans s.2
    · exact fun s t h =>
        Subtype.ext (injective_insertNodes hν (L.injective (congrArg Subtype.val h)))
    · rintro ⟨p, hp⟩
      obtain ⟨rfl, u, rfl⟩ := (L.mem_special_iff i p).1 hp
      obtain ⟨s, rfl⟩ := hs' u hi'
      exact ⟨⟨s, by rw [hsp]⟩, rfl⟩
  have hdisc : ∀ i ∉ G.contracted, Surface.HasGenus (connectedComponent (c.point (σ i))) 0 →
      (∀ j, c.point j ∈ connectedComponent (c.point (σ i)) → j = σ i) → IsDisc S T i :=
    fun i hi h h' => by
      rw [← hasGenus_image hval isClosed_range_remaining, hσc i hi] at h
      refine ⟨h, fun j hj => ?_⟩
      change centre S T j ∈ connectedComponent (centre S T i) at hj
      rw [← hσc i hi] at hj
      have hj' := hrem _ j hj
      rw [← hσc j hj', hcc] at hj
      exact hσi _ _ hj' hi (h' _ hj)
  have hst : ∀ i, Surface.HasGenus (connectedComponent (c.point i)) 0 →
      (∀ j, c.point j ∈ connectedComponent (c.point i) → j = i) →
      (∃ s, s ∈ range (Sum.inr ∘ Sum.inr) ∧
        (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node s).1 = i) →
      3 ≤ Nat.card {s // (specialPoints (f ∘ G.openIn) (f ∘ G.openOut) node s).1 = i} := by
    rintro _ h0 h1 ⟨_, ⟨⟨j, b⟩, rfl⟩, rfl⟩
    rw [hsp] at h0 h1 ⊢
    set u : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ L.Node × Bool := .inr (ν j, b)
    have hu := L.notMem_contracted u
    have hu' : (L.point u).1 ∉ G.loops := (hνr _).1 (mem_range_self j) b
    have hd := hdisc _ hu h0 h1
    refine le_of_le_of_eq ?_ (hcard _ hu hu').symm
    have hfin : (G.special (L.point u).1).Finite :=
      (finite_range L.point).subset fun p hp => ((L.mem_special_iff _ p).1 hp).2
    by_contra h3
    have h2 : (G.special (L.point u).1).encard ≤ 2 := by
      rw [← hfin.cast_ncard_eq]
      exact_mod_cast (show _ ≤ 2 by omega)
    set v : (Fin α.numOpen ⊕ Fin γ.numOpen) ⊕ L.Node × Bool := .inr (ν j, !b)
    have huv : s(L.point u, L.point v) ∈ G.node := by
      rw [L.node_eq]
      refine ⟨ν j, ?_⟩
      cases b
      exacts [rfl, Sym2.eq_swap]
    by_cases hv : (L.point v).1 = (L.point u).1
    · refine hu' ⟨hd, L.point u, L.point v, huv, ?_⟩
      have hne : L.point u ≠ L.point v := L.injective.ne fun h => by
        have := congrArg Prod.snd (Sum.inr_injective h)
        cases b <;> cases this
      refine ((toFinite _).eq_of_subset_of_encard_le ?_ (h2.trans_eq (encard_pair hne).symm)).symm
      rintro _ (rfl | rfl)
      exacts [(L.mem_special_iff _ _).2 ⟨rfl, u, rfl⟩, (L.mem_special_iff _ _).2 ⟨hv, v, rfl⟩]
    · exact hlast ⟨_, _, _, _⟩ ⟨_, _, huv, hv, hd, h2, rfl, rfl, rfl, rfl⟩
  let U : BorderedNodalSurface α γ := {
    numClosed_in_eq_zero := S.numClosed_in_eq_zero
    carrier := remaining G
    compactSpace := hcomp
    holes := m
    coords := c
    nodes := N
    node := node
    closedOut := closedOut
    closedMark := T.closedMark
    openIn := f ∘ G.openIn
    openOut := f ∘ G.openOut
    label := label
    injective_special := fun s t h =>
      injective_insertNodes hν (hf ((hsp s).symm.trans (h.trans (hsp t))))
    special_not_closed := fun s => hsp s ▸ hfree' _
    label_locallyConstant := hlc
    label_openIn := fun o => by
      change ∀ᶠ t in 𝓝[>] (0 : ℝ),
        label (σ (G.openIn o).1, (G.openIn o).2 * Circle.exp (-t)) = _ ∧
          label (σ (G.openIn o).1, (G.openIn o).2 * Circle.exp t) = _
      rw [show G.openIn o = L.point (.inl (.inl o)) from congrFun L.openIn_eq o,
        ← (L.openIn_label o).1, ← (L.openIn_label o).2]
      exact (hside (.inl o)).1.and (hside (.inl o)).2
    label_openOut := fun o => by
      change ∀ᶠ t in 𝓝[>] (0 : ℝ),
        label (σ (G.openOut o).1, (G.openOut o).2 * Circle.exp (-t)) = _ ∧
          label (σ (G.openOut o).1, (G.openOut o).2 * Circle.exp t) = _
      rw [show G.openOut o = L.point (.inl (.inr o)) from congrFun L.openOut_eq o,
        ← (L.openOut_label o).1, ← (L.openOut_label o).2]
      exact (hside (.inr (.inl o))).1.and (hside (.inr (.inl o))).2
    label_node := fun j => by
      filter_upwards [(hside (.inr (.inr (j, false)))).1, (hside (.inr (.inr (j, false)))).2,
        (hside (.inr (.inr (j, true)))).1, (hside (.inr (.inr (j, true)))).2] with t h1 h2 h3 h4
      exact ⟨h1.trans ((L.node_label (ν j) false).trans h4.symm),
        h3.trans ((L.node_label (ν j) true).trans h2.symm)⟩
    free_boundary := hfb
    stable := hst }
  refine ⟨U, Subtype.val, σ, ?_⟩
  intro f' point lab
  refine ⟨contMDiff_subtype_val.mdifferentiable one_ne_zero, hval, Subtype.range_coe,
    fun i hi => ?_, fun j hj => ?_, ?_, rfl, rfl, fun c => ⟨rfl, rfl⟩, fun p h1 h2 h3 => ?_,
    fun i hi => ?_⟩
  · exact hσ i hi ▸ hc ⟨i, hi⟩
  · obtain ⟨⟨i, hi⟩ | i, rfl⟩ := ε.surjective j
    exacts [absurd ⟨i, hi, hσ i hi⟩ hj, ⟨i, i.2, hc' i⟩]
  · ext z
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨_, ⟨L.node_eq ▸ mem_range_self (ν j), fun p hp => ?_⟩, rfl⟩
      rcases Sym2.mem_iff.1 hp with rfl | rfl
      exacts [(hνr _).1 (mem_range_self j) _, (hνr _).1 (mem_range_self j) _]
    · rintro ⟨_, ⟨hz, hz'⟩, rfl⟩
      rw [L.node_eq] at hz
      obtain ⟨n, rfl⟩ := hz
      obtain ⟨j, rfl⟩ := (hνr n).2 fun b => by
        cases b
        exacts [hz' _ (Sym2.mem_mk_left _ _), hz' _ (Sym2.mem_mk_right _ _)]
      exact ⟨j, rfl⟩
  · exact (hlab p.1 h1 h2 p.2).trans (stageLabel_of_notMem h3)
  · have hi' := hloop i hi
    have hne : ε (.inr ⟨i, hi⟩) ≠ σ i := fun h => by
      rw [hσ i hi'] at h
      exact Sum.inr_ne_inl (ε.injective h)
    have hj : ∀ j, c.point j ∈ connectedComponent (c.point (σ i)) ↔
        j = σ i ∨ j = ε (.inr ⟨i, hi⟩) := fun j => by
      rw [← hcc, hσc i hi']
      constructor
      · intro h
        obtain ⟨⟨j, hj'⟩ | j, rfl⟩ := ε.surjective j
        · rw [(hc ⟨j, hj'⟩).1] at h
          exact .inl ((hσ j hj').symm.trans (congrArg σ (hi.1.2 j h)))
        · have := hi.1.2 j.1 ((connectedComponent_eq h).trans
            (connectedComponent_eq (hc' j)).symm ▸ mem_connectedComponent)
          exact .inr (congrArg (fun j => ε (.inr j)) (Subtype.ext this))
      · rintro (rfl | rfl)
        exacts [hσc i hi' ▸ mem_connectedComponent, hc' ⟨i, hi⟩]
    have hk0 : (L.point (.inr (k ⟨i, hi⟩, false))).1 = i := (hk ⟨i, hi⟩ _).2 ⟨false, rfl⟩
    refine ⟨⟨?_, ?_, fun j hj' => ?_⟩, L.point (.inr (k ⟨i, hi⟩, false)),
      L.point (.inr (k ⟨i, hi⟩, true)), ε (.inr ⟨i, hi⟩), L.node_eq ▸ mem_range_self _, hk0, hne,
      (hj _).2 (.inr rfl), ?_⟩
    · refine (hasGenus_image hval isClosed_range_remaining (c.point (σ i)) 0).1 ?_
      rw [hσc i hi']
      exact hi.1.1
    · have : {j | c.point j ∈ connectedComponent (c.point (σ i))} = {σ i, ε (.inr ⟨i, hi⟩)} :=
        ext hj
      exact (congrArg ncard this).trans (ncard_pair hne.symm)
    · have key : j ∉ σ '' {i | i ∉ G.contracted ∧ i ∉ G.loops} := by
        rintro ⟨i', ⟨h1, h2⟩, rfl⟩
        rcases (hj _).1 hj' with h | h
        · exact h2 (hσi _ _ h1 hi' h ▸ hi)
        · rw [hσ i' h1] at h
          exact Sum.inl_ne_inr (ε.injective h)
      refine ⟨fun ⟨c, h⟩ => key ⟨_, ⟨hclosed c, fun h' => ?_⟩, h⟩,
        fun s h => key ⟨_, ⟨L.notMem_contracted _, hs s⟩, (congrArg Prod.fst (hsp s)).symm.trans h⟩⟩
      exact L.ne_closedOut _ c ((hk ⟨_, h'⟩ _).2 ⟨false, rfl⟩)
    · have h1 := L.after_point (.inr (k ⟨i, hi⟩, false))
      have h2 := L.before_point (.inr (k ⟨i, hi⟩, false))
      rw [hk0] at h1 h2
      filter_upwards [h1, h2] with t h1 h2 ζ
      exact ⟨(hlab1 ⟨i, hi⟩ ζ).trans h1.symm, (hlab2 ⟨i, hi⟩ ζ).trans h2.symm⟩

variable (S T) in
/-- **Two surfaces have a composite.** -/
theorem exists_isStableGluing : ∃ U : BorderedNodalSurface α γ, IsStableGluing S T U := by
  obtain ⟨G, hG, hlast⟩ := exists_last_stage S T
  obtain ⟨U, hU⟩ := exists_presents hG hlast
  exact ⟨U, G, hG, hU⟩

end ComplementaryLemmas.GluingStage
