/-
The order in which unstable discs are contracted.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Stages

/-!
# The order of contractions

Two unstable discs of a stage can be contracted in either order, with the same result, unless they
are joined by a node and each is contracted to the other.

## Main definitions

* `contract`: the stage after a disc has been contracted along one of its nodes.

## Main results

* `contract_eq_contract`: if a disc has two nodes, it does not matter which of them is used.
* `exists_common_contraction`: two discs can be contracted one after the other.
-/

open Filter Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {G H : GluingStage S T}
  {q r q' r' : (Fin S.holes ⊕ Fin T.holes) × Circle}

theorem ext_stage (h1 : G.contracted = H.contracted) (h2 : G.node = H.node)
    (h3 : G.openIn = H.openIn) (h4 : G.openOut = H.openOut) : G = H := by
  cases G
  cases H
  simp_all

/-- The points on the circle of `q` move to `r`. -/
def move (q r p : (Fin S.holes ⊕ Fin T.holes) × Circle) : (Fin S.holes ⊕ Fin T.holes) × Circle :=
  if p.1 = q.1 then r else p

theorem move_of_eq {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (h : p.1 = q.1) : move q r p = r :=
  if_pos h

theorem move_of_ne {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (h : p.1 ≠ q.1) : move q r p = p :=
  if_neg h

/-- The disc of `q` can be contracted along the node with the branches `q` and `r`. -/
structure CanContract (G : GluingStage S T) (q r : (Fin S.holes ⊕ Fin T.holes) × Circle) :
    Prop where
  mem : s(q, r) ∈ G.node
  ne : r.1 ≠ q.1
  isDisc : IsDisc S T q.1
  le_two : (G.special q.1).encard ≤ 2

/-- The stage after the disc of `q` has been contracted to `r`. -/
def contract (G : GluingStage S T) (q r : (Fin S.holes ⊕ Fin T.holes) × Circle) :
    GluingStage S T where
  contracted := insert q.1 G.contracted
  node := Sym2.map (move q r) '' (G.node \ {s(q, r)})
  openIn := move q r ∘ G.openIn
  openOut := move q r ∘ G.openOut

theorem contracts_iff : G.Contracts H ↔ ∃ q r, G.CanContract q r ∧ H = G.contract q r := by
  constructor
  · rintro ⟨q, r, h1, h2, h3, h4, h⟩
    obtain ⟨_, _, _, _⟩ := H
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨q, r, ⟨h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨q, r, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨q, r, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩

theorem CanContract.contracts (h : G.CanContract q r) : G.Contracts (G.contract q r) :=
  contracts_iff.2 ⟨q, r, h, rfl⟩

/-- The branches of a node are special points. -/
theorem mem_special_of_mem_node {z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)} (hz : z ∈ G.node)
    {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (hp : p ∈ z) : p ∈ G.special p.1 :=
  ⟨rfl, .inr (.inr ⟨z, hz, hp⟩)⟩

/-- A contraction adds no special points. -/
theorem special_contract_subset (h : s(q, r) ∈ G.node) (i : Fin S.holes ⊕ Fin T.holes) :
    (G.contract q r).special i ⊆ G.special i := by
  have key : ∀ p, p ∈ G.special p.1 → (move q r p).1 = i → move q r p ∈ G.special i := by
    intro p hp hi'
    by_cases hpq : p.1 = q.1
    · rw [move_of_eq hpq] at hi' ⊢
      exact hi' ▸ mem_special_of_mem_node h (Sym2.mem_mk_right q r)
    · rw [move_of_ne hpq] at hi' ⊢
      exact hi' ▸ hp
  rintro _ ⟨hi', ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨_, ⟨z, ⟨hz, -⟩, rfl⟩, hp⟩⟩
  · exact key _ ⟨rfl, .inl ⟨o, rfl⟩⟩ hi'
  · exact key _ ⟨rfl, .inr (.inl ⟨o, rfl⟩)⟩ hi'
  · obtain ⟨p, hpz, rfl⟩ := Sym2.mem_map.1 hp
    exact key p (mem_special_of_mem_node hz hpz) hi'

namespace Listing

variable (L : Listing G)

include L

theorem notMem_contracted_of_mem_node {z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)}
    (hz : z ∈ G.node) {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (hp : p ∈ z) :
    p.1 ∉ G.contracted := by
  obtain ⟨-, u, rfl⟩ := (L.mem_special_iff _ _).1 (mem_special_of_mem_node hz hp)
  exact L.notMem_contracted u

/-- A special point is a branch of at most one node. -/
theorem node_eq_of_mem {z z' : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)} (hz : z ∈ G.node)
    (hz' : z' ∈ G.node) {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (hp : p ∈ z) (hp' : p ∈ z') :
    z = z' := by
  rw [L.node_eq] at hz hz'
  obtain ⟨n, rfl⟩ := hz
  obtain ⟨n', rfl⟩ := hz'
  obtain ⟨b, hb⟩ : ∃ b, p = L.point (.inr (n, b)) := (Sym2.mem_iff.1 hp).elim
    (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨b', hb'⟩ : ∃ b, p = L.point (.inr (n', b)) := (Sym2.mem_iff.1 hp').elim
    (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain rfl : n = n' := congrArg Prod.fst (Sum.inr_injective (L.injective (hb.symm.trans hb')))
  rfl

/-- A marked point is no branch of a node. -/
theorem notMem_node_of_openIn {z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)} (hz : z ∈ G.node)
    (a) : G.openIn a ∉ z := by
  rw [L.node_eq] at hz
  obtain ⟨n, rfl⟩ := hz
  rw [L.openIn_eq]
  intro h
  rcases Sym2.mem_iff.1 h with h | h <;> exact Sum.inl_ne_inr (L.injective h)

theorem notMem_node_of_openOut {z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)} (hz : z ∈ G.node)
    (c) : G.openOut c ∉ z := by
  rw [L.node_eq] at hz
  obtain ⟨n, rfl⟩ := hz
  rw [L.openOut_eq]
  intro h
  rcases Sym2.mem_iff.1 h with h | h <;> exact Sum.inl_ne_inr (L.injective h)

end Listing

/-- A disc with at most two special points, two of them `q` and `q'`, has no other. -/
theorem CanContract.eq_or_eq (h : G.CanContract q r) (hq' : q' ∈ G.special q.1) (hne : q ≠ q')
    {p : (Fin S.holes ⊕ Fin T.holes) × Circle} (hp : p ∈ G.special q.1) : p = q ∨ p = q' := by
  by_contra! hpq
  have h3 : ({q, q', p} : Set _).encard = 3 :=
    encard_eq_three.2 ⟨_, _, _, hne, hpq.1.symm, hpq.2.symm, rfl⟩
  have h4 : ({q, q', p} : Set _).encard ≤ 2 := (encard_le_encard ?_).trans h.le_two
  · rw [h3] at h4
    exact absurd h4 (by decide)
  · rintro _ (rfl | rfl | rfl)
    exacts [mem_special_of_mem_node h.mem (Sym2.mem_mk_left _ _), hq', hp]

theorem mem_node_contract_of_ne (L : Listing G) (h : G.CanContract q r) (h' : G.CanContract q' r')
    (hqq : q.1 = q'.1) (hne : q ≠ q') {z} (hz : z ∈ (G.contract q r).node) :
    z ∈ (G.contract q' r').node := by
  have hq' : q' ∈ G.special q.1 :=
    hqq ▸ mem_special_of_mem_node h'.mem (Sym2.mem_mk_left _ _)
  have hnn : s(q, r) ≠ s(q', r') := fun h1 => by
    rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
    exacts [hne h2, h.ne (h2 ▸ hqq.symm)]
  obtain ⟨z, ⟨hz, hzn⟩, rfl⟩ := hz
  by_cases hzn' : z = s(q', r')
  · subst hzn'
    refine ⟨s(q, r), ⟨h.mem, hnn⟩, ?_⟩
    rw [Sym2.map_mk, Sym2.map_mk, move_of_eq hqq, move_of_ne (hqq ▸ h.ne), move_of_eq hqq.symm,
      move_of_ne (hqq ▸ h'.ne), Sym2.eq_swap]
  · have hz' : ∀ p ∈ z, p.1 ≠ q.1 := fun p hp hpq => by
      rcases h.eq_or_eq hq' hne (hpq ▸ mem_special_of_mem_node hz hp) with rfl | rfl
      exacts [hzn (L.node_eq_of_mem hz h.mem hp (Sym2.mem_mk_left _ _)),
        hzn' (L.node_eq_of_mem hz h'.mem hp (Sym2.mem_mk_left _ _))]
    refine ⟨z, ⟨hz, hzn'⟩, Sym2.map_congr fun p hp => ?_⟩
    rw [move_of_ne (hz' p hp), move_of_ne (hqq ▸ hz' p hp)]

/-- **If a disc has two nodes, it does not matter which of them is used** to contract it. -/
theorem contract_eq_contract (L : Listing G) (h : G.CanContract q r) (h' : G.CanContract q' r')
    (hqq : q.1 = q'.1) (hne : q ≠ q') : G.contract q r = G.contract q' r' := by
  have hq' : q' ∈ G.special q.1 :=
    hqq ▸ mem_special_of_mem_node h'.mem (Sym2.mem_mk_left _ _)
  have hnode : (G.contract q r).node = (G.contract q' r').node := Subset.antisymm
    (fun z => mem_node_contract_of_ne L h h' hqq hne)
    fun z => mem_node_contract_of_ne L h' h hqq.symm hne.symm
  have key : ∀ p, p ∈ G.special p.1 → (∀ z ∈ G.node, p ∉ z) → move q r p = move q' r' p := by
    intro p hp hpz
    have : p.1 ≠ q.1 := fun hpq => by
      rcases h.eq_or_eq hq' hne (hpq ▸ hp) with rfl | rfl
      exacts [hpz _ h.mem (Sym2.mem_mk_left _ _), hpz _ h'.mem (Sym2.mem_mk_left _ _)]
    rw [move_of_ne this, move_of_ne (hqq ▸ this)]
  have hin : (G.contract q r).openIn = (G.contract q' r').openIn := funext fun a =>
    key _ ⟨rfl, .inl ⟨a, rfl⟩⟩ fun z hz => L.notMem_node_of_openIn hz a
  have hout : (G.contract q r).openOut = (G.contract q' r').openOut := funext fun c =>
    key _ ⟨rfl, .inr (.inl ⟨c, rfl⟩)⟩ fun z hz => L.notMem_node_of_openOut hz c
  have hcon : (G.contract q r).contracted = (G.contract q' r').contracted :=
    congrArg (insert · G.contracted) hqq
  exact ext_stage hcon hnode hin hout

/-- A disc that can be contracted remains so when another disc is contracted, if its node does not
lead to the other disc. -/
theorem CanContract.after (h : G.CanContract q r) (h' : G.CanContract q' r') (hq : q.1 ≠ q'.1)
    (hr : r'.1 ≠ q.1) : (G.contract q r).CanContract q' r' := by
  refine ⟨⟨s(q', r'), ⟨h'.mem, fun h1 => ?_⟩, ?_⟩, h'.ne, h'.isDisc,
    (encard_le_encard (special_contract_subset h.mem _)).trans h'.le_two⟩
  · rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
    exacts [hq (congrArg Prod.fst h2.symm), hr (congrArg Prod.fst h2)]
  · rw [Sym2.map_mk, move_of_ne hq.symm, move_of_ne hr]

/-- **Two discs can be contracted one after the other**, if one of them is not contracted to the
other. -/
theorem exists_common_contraction (L : Listing G) (h : G.CanContract q r)
    (h' : G.CanContract q' r') (hq : q.1 ≠ q'.1) (hr : r'.1 ≠ q.1) :
    ∃ K, (G.contract q r).Contracts K ∧ (G.contract q' r').Contracts K := by
  have hn : s(q, r) ≠ s(q', r') := fun h1 => by
    rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, -⟩
    exacts [hq (congrArg Prod.fst h2), hr (congrArg Prod.fst h2.symm)]
  have hmove : ∀ p, move q' r' (move q r p) = move q (move q' r' r) (move q' r' p) := by
    intro p
    by_cases hp : p.1 = q.1
    · have hp' : move q' r' p = p := move_of_ne (by rwa [hp])
      rw [hp', move_of_eq (r := r) hp, move_of_eq hp]
    · by_cases hp' : p.1 = q'.1
      · rw [move_of_ne hp, move_of_eq hp', move_of_ne hr]
      · rw [move_of_ne hp, move_of_ne hp', move_of_ne hp]
  refine ⟨_, (h.after h' hq hr).contracts, contracts_iff.2 ⟨q, move q' r' r, ⟨?_, ?_, h.isDisc,
    (encard_le_encard (special_contract_subset h'.mem _)).trans h.le_two⟩, ?_⟩⟩
  · refine ⟨s(q, r), ⟨h.mem, hn⟩, ?_⟩
    rw [Sym2.map_mk, move_of_ne hq]
  · by_cases hr' : r.1 = q'.1
    · rwa [move_of_eq hr']
    · rw [move_of_ne hr']
      exact h.ne
  · refine ext_stage (insert_comm _ _ _) ?_ (funext fun a => hmove _) (funext fun c => hmove _)
    have hmap : ∀ z, Sym2.map (move q' r') (Sym2.map (move q r) z) =
        Sym2.map (move q (move q' r' r)) (Sym2.map (move q' r') z) := fun z => by
      rw [Sym2.map_map, Sym2.map_map]
      exact Sym2.map_congr fun p _ => hmove p
    ext z
    constructor
    · rintro ⟨_, ⟨⟨z, ⟨hz, hzn⟩, rfl⟩, hzn'⟩, rfl⟩
      refine ⟨_, ⟨⟨z, ⟨hz, ?_⟩, rfl⟩, fun h1 => ?_⟩, (hmap z).symm⟩
      · rintro rfl
        exact hzn' (by rw [Sym2.map_mk, move_of_ne hq.symm, move_of_ne hr]; rfl)
      · obtain ⟨a, ha, ha'⟩ := Sym2.mem_map.1 (h1 ▸ Sym2.mem_mk_left q (move q' r' r))
        by_cases haq : a.1 = q'.1
        · exact hr (congrArg Prod.fst ((move_of_eq haq).symm.trans ha'))
        · obtain rfl := (move_of_ne haq).symm.trans ha'
          exact hzn (L.node_eq_of_mem hz h.mem ha (Sym2.mem_mk_left _ _))
    · rintro ⟨_, ⟨⟨z, ⟨hz, hzn⟩, rfl⟩, hzn'⟩, rfl⟩
      refine ⟨_, ⟨⟨z, ⟨hz, ?_⟩, rfl⟩, fun h1 => ?_⟩, hmap z⟩
      · rintro rfl
        exact hzn' (by rw [Sym2.map_mk, move_of_ne hq]; rfl)
      · obtain ⟨a, ha, ha'⟩ := Sym2.mem_map.1 (h1 ▸ Sym2.mem_mk_left q' r')
        by_cases haq : a.1 = q.1
        · obtain rfl := (move_of_eq haq).symm.trans ha'
          exact hn (L.node_eq_of_mem h.mem h'.mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _))
        · obtain rfl := (move_of_ne haq).symm.trans ha'
          exact hzn (L.node_eq_of_mem hz h'.mem ha (Sym2.mem_mk_left _ _))

end ComplementaryLemmas.GluingStage
