/-
Isomorphic stages in the gluing of two nodal surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Contraction
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.PieceMap

/-!
# Matching stages

Two stages in the gluing of surfaces match if the components that have not been contracted are
isomorphic and the marked points, the nodes and the labels correspond.  If one of two matching
stages has a disc that can be contracted, so has the other, and the results match.

## Main definitions

* `Matching`: an isomorphism of stages, given on each boundary circle.
* `Agree`: the stages present isomorphic surfaces.

## Main results

* `Matching.exists_canContract`, `Matching.contract`: contraction of matching stages.
-/

open Filter Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S S' S'' : BorderedNodalSurface α β}
  {T T' T'' : BorderedNodalSurface β γ}

variable (S T) in
/-- The boundary circle `i` of the disjoint union of `S` and `T`. -/
def rim (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) : S.carrier ⊕ T.carrier :=
  Sum.map (S.coords.boundaryParam · ζ) (T.coords.boundaryParam · ζ) i

variable (S T) in
/-- The component of the boundary circle `i`, without the holes. -/
def part (i : Fin S.holes ⊕ Fin T.holes) : Set (S.carrier ⊕ T.carrier) :=
  connectedComponent (centre S T i) ∩ (.inl '' S.coords.surface ∪ .inr '' T.coords.surface)

variable (S T) in
/-- The boundary circle `i` belongs to an exceptional annulus of `S` or of `T`. -/
def IsAnnular (i : Fin S.holes ⊕ Fin T.holes) : Prop :=
  Sum.elim (fun i => S.IsExceptionalAnnulus i) (fun i => T.IsExceptionalAnnulus i) i

/-- An isomorphism of two stages: a bijection `σ` of the boundary circles that are left, with
homeomorphisms `ψ i` of these circles that extend to their components. -/
structure Matching (G : GluingStage S T) (G' : GluingStage S' T') where
  /-- The bijection of the boundary circles. -/
  σ : Fin S.holes ⊕ Fin T.holes → Fin S'.holes ⊕ Fin T'.holes
  /-- The homeomorphisms of the boundary circles. -/
  ψ : Fin S.holes ⊕ Fin T.holes → Circle ≃ₜ Circle
  bijOn : BijOn σ G.contractedᶜ G'.contractedᶜ
  isDisc_iff : ∀ i ∉ G.contracted, IsDisc S' T' (σ i) ↔ IsDisc S T i
  exists_map : ∀ i ∉ G.contracted, ∃ (Φ : S.carrier ⊕ T.carrier → S'.carrier ⊕ T'.carrier)
    (Ψ : S'.carrier ⊕ T'.carrier → S.carrier ⊕ T.carrier),
      PieceMap (¬ IsAnnular S T i) (part S T i) (part S' T' (σ i)) Φ Ψ ∧
      ∀ j, centre S T j ∈ connectedComponent (centre S T i) →
        centre S' T' (σ j) ∈ connectedComponent (centre S' T' (σ i)) ∧
          ∀ ζ, Φ (rim S T j ζ) = rim S' T' (σ j) (ψ j ζ)
  openIn : ∀ o, G'.openIn o = (σ (G.openIn o).1, ψ (G.openIn o).1 (G.openIn o).2)
  openOut : ∀ o, G'.openOut o = (σ (G.openOut o).1, ψ (G.openOut o).1 (G.openOut o).2)
  node : G'.node = Sym2.map (fun p => (σ p.1, ψ p.1 p.2)) '' G.node
  closed : ∀ c, σ (.inr (T.closedOut c)) = .inr (T'.closedOut c) ∧
    T'.closedMark c = ψ (.inr (T.closedOut c)) (T.closedMark c)
  label : ∀ i ∉ G.contracted, (∀ c, i ≠ .inr (T.closedOut c)) →
    {ζ | circleLabel S' T' (σ i) (ψ i ζ) ≠ circleLabel S T i ζ}.Finite

namespace Matching

/-- Every stage matches itself. -/
def refl (G : GluingStage S T) : Matching G G where
  σ := id
  ψ _ := Homeomorph.refl _
  bijOn := bijOn_id _
  isDisc_iff _ _ := Iff.rfl
  exists_map i _ := ⟨id, id, .refl _ _, fun _ hj => ⟨hj, fun _ => rfl⟩⟩
  openIn _ := rfl
  openOut _ := rfl
  node := by
    rw [show (fun p : (Fin S.holes ⊕ Fin T.holes) × Circle => (id p.1, Homeomorph.refl _ p.2)) = id
      from rfl, Sym2.map_id, image_id]
  closed _ := ⟨rfl, rfl⟩
  label i _ _ := by
    refine finite_empty.subset fun ζ hζ => hζ ?_
    rfl

variable {G : GluingStage S T} {G' : GluingStage S' T'} (M : Matching G G')

/-- The map of the points of the boundary circles. -/
def toFun (p : (Fin S.holes ⊕ Fin T.holes) × Circle) : (Fin S'.holes ⊕ Fin T'.holes) × Circle :=
  (M.σ p.1, M.ψ p.1 p.2)

theorem injOn_toFun : InjOn M.toFun {p | p.1 ∉ G.contracted} := by
  rintro ⟨i, ζ⟩ hi ⟨j, η⟩ hj h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl := M.bijOn.injOn hi hj h1
  exact Prod.ext rfl ((M.ψ i).injective h2)

/-- Special points correspond. -/
theorem special_eq (L : Listing G) {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ G.contracted) :
    G'.special (M.σ i) = M.toFun '' G.special i := by
  have key : ∀ p, p ∈ G.special p.1 → M.σ p.1 = M.σ i → M.toFun p ∈ M.toFun '' G.special i := by
    intro p hp hpi
    obtain ⟨-, u, rfl⟩ := (L.mem_special_iff _ _).1 hp
    exact ⟨_, M.bijOn.injOn (L.notMem_contracted u) hi hpi ▸ hp, rfl⟩
  ext p
  constructor
  · rintro ⟨hpi, ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨z, hz, hp⟩⟩
    · rw [M.openIn] at hpi ⊢
      exact key _ ⟨rfl, .inl ⟨o, rfl⟩⟩ hpi
    · rw [M.openOut] at hpi ⊢
      exact key _ ⟨rfl, .inr (.inl ⟨o, rfl⟩)⟩ hpi
    · rw [M.node] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨p, hpz, rfl⟩ := Sym2.mem_map.1 hp
      exact key p (mem_special_of_mem_node hz hpz) hpi
  · rintro ⟨p, ⟨rfl, ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨z, hz, hp⟩⟩, rfl⟩
    · exact ⟨rfl, .inl ⟨o, M.openIn o⟩⟩
    · exact ⟨rfl, .inr (.inl ⟨o, M.openOut o⟩)⟩
    · exact ⟨rfl, .inr (.inr ⟨_, M.node ▸ ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨p, hp, rfl⟩⟩)⟩

/-- Pairs of points that correspond to the same pair are equal. -/
theorem eq_of_map_eq {z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle)}
    (hz : ∀ p ∈ z, p.1 ∉ G.contracted) {q r : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (hq : q.1 ∉ G.contracted) (hr : r.1 ∉ G.contracted)
    (h : Sym2.map M.toFun z = s(M.toFun q, M.toFun r)) : z = s(q, r) := by
  induction z with
  | _ a b =>
    have ha := hz a (Sym2.mem_mk_left a b)
    have hb := hz b (Sym2.mem_mk_right a b)
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [M.injOn_toFun ha hq h1, M.injOn_toFun hb hr h2]
    · rw [M.injOn_toFun ha hr h1, M.injOn_toFun hb hq h2, Sym2.eq_swap]

/-- Matching stages have the same discs that can be contracted. -/
theorem canContract_iff (L : Listing G) {q r : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (hq : q.1 ∉ G.contracted) (hr : r.1 ∉ G.contracted) :
    G'.CanContract (M.toFun q) (M.toFun r) ↔ G.CanContract q r := by
  have hcard : (G'.special (M.toFun q).1).encard = (G.special q.1).encard := by
    rw [show (M.toFun q).1 = M.σ q.1 from rfl, M.special_eq L hq]
    exact (M.injOn_toFun.mono fun p hp => show p.1 ∉ _ from hp.1.symm ▸ hq).encard_image
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, fun h => h2 (congrArg M.σ h), (M.isDisc_iff _ hq).1 h3, hcard ▸ h4⟩
    rw [M.node] at h1
    obtain ⟨z, hz, h⟩ := h1
    exact M.eq_of_map_eq (fun p hp => L.notMem_contracted_of_mem_node hz hp) hq hr h ▸ hz
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨M.node ▸ ⟨_, h1, rfl⟩, fun h => h2 (M.bijOn.injOn hr hq h), (M.isDisc_iff _ hq).2 h3,
      hcard ▸ h4⟩

/-- **Contractions of matching stages match.** -/
def contract (L : Listing G) {q r : (Fin S.holes ⊕ Fin T.holes) × Circle} (h : G.CanContract q r) :
    Matching (G.contract q r) (G'.contract (M.toFun q) (M.toFun r)) := by
  have hq := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_left q r)
  have hr := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_right q r)
  have hmove : ∀ p, p.1 ∉ G.contracted →
      move (M.toFun q) (M.toFun r) (M.toFun p) = M.toFun (move q r p) := by
    intro p hp
    by_cases hpq : p.1 = q.1
    · rw [move_of_eq hpq, move_of_eq (congrArg M.σ hpq)]
    · rw [move_of_ne hpq, move_of_ne fun h1 => hpq (M.bijOn.injOn hp hq h1)]
  have hsub : ∀ {i}, i ∉ insert q.1 G.contracted → i ∉ G.contracted := fun hi h1 => hi (.inr h1)
  exact
  { σ := M.σ
    ψ := M.ψ
    bijOn := by
      have h1 : ∀ {J : Type _} (a : J) (C : Set J), (insert a C)ᶜ = Cᶜ \ {a} := fun a C => by
        ext; simp [and_comm]
      change BijOn M.σ (insert q.1 G.contracted)ᶜ (insert (M.σ q.1) G'.contracted)ᶜ
      rw [h1, h1]
      exact M.bijOn.sdiff_singleton hq
    isDisc_iff := fun i hi => M.isDisc_iff i (hsub hi)
    exists_map := fun i hi => M.exists_map i (hsub hi)
    openIn := fun o => by
      have h1 : (G.openIn o).1 ∉ G.contracted := L.openIn_eq ▸ L.notMem_contracted _
      exact (congrArg (move _ _) (M.openIn o)).trans (hmove _ h1)
    openOut := fun o => by
      have h1 : (G.openOut o).1 ∉ G.contracted := L.openOut_eq ▸ L.notMem_contracted _
      exact (congrArg (move _ _) (M.openOut o)).trans (hmove _ h1)
    node := by
      have hmap : ∀ z ∈ G.node, Sym2.map (move (M.toFun q) (M.toFun r)) (Sym2.map M.toFun z) =
          Sym2.map M.toFun (Sym2.map (move q r) z) := fun z hz => by
        rw [Sym2.map_map, Sym2.map_map]
        exact Sym2.map_congr fun p hp => hmove p (L.notMem_contracted_of_mem_node hz hp)
      ext z
      constructor
      · rintro ⟨_, ⟨h1, h2⟩, rfl⟩
        rw [M.node] at h1
        obtain ⟨z, hz, rfl⟩ := h1
        refine ⟨_, ⟨z, ⟨hz, ?_⟩, rfl⟩, (hmap z hz).symm⟩
        rintro rfl
        exact h2 rfl
      · rintro ⟨_, ⟨z, ⟨hz, h2⟩, rfl⟩, rfl⟩
        refine ⟨_, ⟨M.node ▸ ⟨z, hz, rfl⟩, fun h3 => h2 ?_⟩, hmap z hz⟩
        exact M.eq_of_map_eq (fun p hp => L.notMem_contracted_of_mem_node hz hp) hq hr h3
    closed := M.closed
    label := fun i hi => M.label i (hsub hi) }

/-- Every contraction of the second of two matching stages comes from one of the first. -/
theorem exists_canContract (L : Listing G) {H' : GluingStage S' T'} (h : G'.Contracts H') :
    ∃ q r, G.CanContract q r ∧ H' = G'.contract (M.toFun q) (M.toFun r) := by
  obtain ⟨q', r', h', rfl⟩ := contracts_iff.1 h
  have hmem := h'.mem
  rw [M.node] at hmem
  obtain ⟨z, hz, hz'⟩ := hmem
  induction z with
  | _ a b =>
    have ha := L.notMem_contracted_of_mem_node hz (Sym2.mem_mk_left a b)
    have hb := L.notMem_contracted_of_mem_node hz (Sym2.mem_mk_right a b)
    rcases Sym2.eq_iff.1 hz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨a, b, (M.canContract_iff L ha hb).1 h', rfl⟩,
      ⟨b, a, (M.canContract_iff L hb ha).1 h', rfl⟩]

end Matching

open BorderedNodalSurface (Moduli)

/-- All surfaces that two stages present are the same point of `N(α, γ)`. -/
def Agree (A : GluingStage S T) (B : GluingStage S' T') : Prop :=
  ∀ U V, A.Presents U → B.Presents V → Moduli.mk U = Moduli.mk V

theorem Agree.trans {A : GluingStage S T} {B : GluingStage S' T'} {C : GluingStage S'' T''}
    (h : Agree A B) (h' : Agree B C) (hB : ∃ W, B.Presents W) : Agree A C := fun U V hU hV =>
  let ⟨W, hW⟩ := hB
  (h U W hU hW).trans (h' W V hW hV)

end ComplementaryLemmas.GluingStage
