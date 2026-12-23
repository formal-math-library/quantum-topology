import Canon.Lemmas.Jacobi.Forest.Reading
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.VogelLadder

/-!
# The path between two legs of a tree

In a uni-trivalent graph without cycles a walk from one leg to another runs through different
trivalent vertices. An edge that leads from this path to a vertex off the path can be used for the
IHX relation; in both graphs that arise the path runs through one more vertex.

## Main definitions

* `Checks.TreeBasis.Runs`: a walk runs through the vertices of a list.

## Main results

* `Checks.TreeBasis.exists_runs`: the path between two legs exists.
* `Checks.TreeBasis.Runs.ihx`: the exchanges of the IHX relation make the path longer.
* `Checks.TreeBasis.mem_of_closed`: a path that no edge leaves runs through all vertices.
-/

open Jacobi Jacobi.Diagram Function

namespace Checks.TreeBasis

/-! ### Permuting the slots of the vertices -/

section Slots

variable {V L : Type*} (D : Diagram V L) (σ : V → Equiv.Perm (Fin 3))

/-- Permuting the slots keeps every half-edge at its vertex. -/
theorem vertexOf_slotsPerm (x : HalfEdge V L) : vertexOf (slotsPerm L σ x) = vertexOf x := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- Permuting the slots creates no cycle. -/
theorem hasCycle_of_slotsPerm (h : (D.conj (slotsPerm L σ)).HasCycle) : D.HasCycle := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(slotsPerm L σ).symm x, Relation.TransGen.lift _ (fun a b hab => ?_) _ _ hx⟩
  obtain ⟨a, rfl⟩ := (slotsPerm L σ).surjective a
  obtain ⟨b, rfl⟩ := (slotsPerm L σ).surjective b
  obtain ⟨h1, h2⟩ := hab
  rw [map_pair_apply] at h1 h2
  rw [vertexOf_slotsPerm, vertexOf_slotsPerm] at h1
  change D.Step _ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨h1, fun e => h2 (congrArg _ e)⟩

/-- Permuting the slots keeps a graph connected. -/
theorem connected_slotsPerm (h : D.Connected) : (D.conj (slotsPerm L σ)).Connected := by
  refine ⟨h.1, fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← vertexOf_slotsPerm σ x, ← vertexOf_slotsPerm σ y]
  exact Linked.map (slotsPerm L σ) (fun z => map_pair_apply _ _ _)
    (fun z z' hz => Linked.of_eq (by rw [vertexOf_slotsPerm, vertexOf_slotsPerm, hz]))
    (h.2 (vertexOf x) (vertexOf y)) x y rfl rfl

end Slots

/-! ### The path between two legs -/

section Path

variable {V L : Type*}

/-- A walk arrives at the half-edge `y` and runs through the vertices of a list, entering `v`
through its slot `a v` and leaving it through its slot `b v`, until it arrives at `t`. -/
def Runs (D : Diagram V L) (a b : V → Fin 3) (t : HalfEdge V L) : HalfEdge V L → List V → Prop
  | y, [] => y = t
  | y, v :: q => y = Sum.inl (v, a v) ∧ Runs D a b t (D.pair (Sum.inl (v, b v))) q

variable {D E : Diagram V L} {a b a' b' : V → Fin 3} {t y : HalfEdge V L} {q : List V}

/-- The walk arrives at its end or at a vertex of the list. -/
theorem Runs.head (h : Runs D a b t y q) : y = t ∨ ∃ u ∈ q, y = Sum.inl (u, a u) := by
  cases q with
  | nil => exact Or.inl h
  | cons v q => exact Or.inr ⟨v, List.mem_cons_self, h.1⟩

/-- From a vertex of the list the walk arrives at its end or at a vertex of the list. -/
theorem Runs.next (h : Runs D a b t y q) {u : V} (hu : u ∈ q) :
    D.pair (Sum.inl (u, b u)) = t ∨ ∃ w ∈ q, D.pair (Sum.inl (u, b u)) = Sum.inl (w, a w) := by
  induction q generalizing y with
  | nil => exact absurd hu List.not_mem_nil
  | cons v q ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.2.head.imp_right fun ⟨w, hw, e⟩ => ⟨w, List.mem_cons_of_mem _ hw, e⟩
    · exact (ih h.2 hu).imp_right fun ⟨w, hw, e⟩ => ⟨w, List.mem_cons_of_mem _ hw, e⟩

/-- At a vertex of the list the walk arrives from its start or from a vertex of the list. -/
theorem Runs.prev (h : Runs D a b t y q) {u : V} (hu : u ∈ q) :
    Sum.inl (u, a u) = y ∨ ∃ w ∈ q, Sum.inl (u, a u) = D.pair (Sum.inl (w, b w)) := by
  induction q generalizing y with
  | nil => exact absurd hu List.not_mem_nil
  | cons v q ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact Or.inl h.1.symm
    · rcases ih h.2 hu with e | ⟨w, hw, e⟩
      · exact Or.inr ⟨v, List.mem_cons_self, e⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, e⟩

/-- The walk depends only on the half-edges that it meets. -/
theorem Runs.congr (h : Runs D a b t y q) (ha : ∀ u ∈ q, a' u = a u)
    (hb : ∀ u ∈ q, E.pair (Sum.inl (u, b' u)) = D.pair (Sum.inl (u, b u))) :
    Runs E a' b' t y q := by
  induction q generalizing y with
  | nil => exact h
  | cons v q ih =>
    refine ⟨by rw [ha v List.mem_cons_self]; exact h.1, ?_⟩
    rw [hb v List.mem_cons_self]
    exact ih h.2 (fun u hu => ha u (List.mem_cons_of_mem _ hu))
      fun u hu => hb u (List.mem_cons_of_mem _ hu)

/-- A further vertex `w` put behind the vertex `v` of the path. -/
theorem Runs.insert (h : Runs D a b t y q) (hq : q.Nodup) {v w : V} (hv : v ∈ q)
    (ha : ∀ u ∈ q, a' u = a u)
    (hb : ∀ u ∈ q, u ≠ v → E.pair (Sum.inl (u, b' u)) = D.pair (Sum.inl (u, b u)))
    (hvw : E.pair (Sum.inl (v, b' v)) = Sum.inl (w, a' w))
    (hw : E.pair (Sum.inl (w, b' w)) = D.pair (Sum.inl (v, b v))) :
    ∃ q', Runs E a' b' t y q' ∧ q'.Perm (w :: q) := by
  induction q generalizing y with
  | nil => exact absurd hv List.not_mem_nil
  | cons u q ih =>
    have hu := List.nodup_cons.1 hq
    have ha' := fun x hx => ha x (List.mem_cons_of_mem u hx)
    have h1 : y = Sum.inl (u, a' u) := by rw [ha u List.mem_cons_self]; exact h.1
    by_cases huv : u = v
    · subst huv
      refine ⟨u :: w :: q, ⟨h1, hvw, ?_⟩, List.Perm.swap ..⟩
      rw [hw]
      exact h.2.congr ha' fun x hx =>
        hb x (List.mem_cons_of_mem _ hx) fun e => hu.1 (e ▸ hx)
    · have hv' : v ∈ q := (List.mem_cons.1 hv).resolve_left (Ne.symm huv)
      obtain ⟨q', h2, h3⟩ := ih h.2 hu.2 hv' ha' fun x hx => hb x (List.mem_cons_of_mem _ hx)
      refine ⟨u :: q', ⟨h1, ?_⟩, (h3.cons u).trans (List.Perm.swap ..)⟩
      rwa [hb u List.mem_cons_self huv]

/-- Permuting the slots carries the walk along. -/
theorem Runs.slotsPerm (h : Runs D a b t y q) (σ : V → Equiv.Perm (Fin 3)) :
    Runs (D.conj (slotsPerm L σ)) (fun v => σ v (a v)) (fun v => σ v (b v)) (slotsPerm L σ t)
      (slotsPerm L σ y) q := by
  induction q generalizing y with
  | nil => exact congrArg _ h
  | cons v q ih =>
    refine ⟨congrArg _ h.1, ?_⟩
    have := ih h.2
    rwa [← map_pair_apply] at this

open scoped Classical in
/-- In a graph without cycles a walk that does not turn back runs through different vertices. -/
theorem exists_runs (hD : ¬ D.HasCycle) {x z : HalfEdge V L}
    (h : Relation.ReflTransGen D.Step x z) {l : L} (hz : D.pair z = Sum.inr l) :
    ∃ (a b : V → Fin 3) (q : List V), (∀ v, a v ≠ b v) ∧ q.Nodup ∧
      Runs D a b (Sum.inr l) (D.pair x) q ∧
      ∀ u ∈ q, ∃ z', Relation.TransGen D.Step x z' ∧ vertexOf z' = Sum.inl u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨fun _ => 0, fun _ => 1, [], fun _ => zero_ne_one, List.nodup_nil, hz,
      fun u hu => absurd hu List.not_mem_nil⟩
  | @head x x' hx h ih =>
    obtain ⟨a, b, q, hab, hq, hr, hm⟩ := ih
    rcases hp : D.pair x with ⟨v, i⟩ | l'
    · obtain ⟨j, hij, rfl⟩ : ∃ j, i ≠ j ∧ x' = Sum.inl (v, j) := by
        rcases hx.eq_or_eq hp with rfl | rfl
        · exact ⟨i + 1, (slot_add_one_ne i).symm, rfl⟩
        · exact ⟨i + 2, (slot_add_two_ne i).symm, rfl⟩
      have hv : v ∉ q := fun hv => by
        obtain ⟨z', h1, h2⟩ := hm v hv
        exact vertexOf_ne_of_transGen_step hD h1 h2
      refine ⟨update a v i, update b v j, v :: q, fun u => ?_, List.nodup_cons.2 ⟨hv, hq⟩,
        ⟨by rw [update_self], ?_⟩, fun u hu => ?_⟩
      · by_cases hu : u = v
        · subst hu
          rwa [update_self, update_self]
        · rw [update_of_ne hu, update_of_ne hu]
          exact hab u
      · rw [update_self]
        have hne : ∀ u ∈ q, u ≠ v := fun u hu e => hv (e ▸ hu)
        refine hr.congr (fun u hu => update_of_ne (hne u hu) ..) fun u hu => ?_
        rw [update_of_ne (hne u hu)]
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨_, Relation.TransGen.single hx, rfl⟩
        · obtain ⟨z', h1, h2⟩ := hm u hu
          exact ⟨z', Relation.TransGen.head hx h1, h2⟩
    · exact absurd hx (not_step_of_pair_eq_inr hp)

/-- The IHX exchanges at an edge that leads off the path make the path longer. -/
theorem Runs.ihx [DecidableEq V] [DecidableEq L] {s l : L}
    (h : Runs D a b (Sum.inr l) (D.pair (Sum.inr s)) q) (hab : ∀ u, a u ≠ b u) (hq : q.Nodup)
    {v w : V} (hv : v ∈ q) (hw : w ∉ q) (hvw : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hav : a v = 1) (hbv : b v = 2) {j : Fin 3} (hj : j ≠ 0) :
    ∃ (a' b' : V → Fin 3) (q' : List V), (∀ u, a' u ≠ b' u) ∧ q'.Perm (w :: q) ∧
      Runs (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) a' b' (Sum.inr l)
        ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inr s)) q' := by
  have hwq : ∀ u ∈ q, u ≠ w := fun u hu e => hw (e ▸ hu)
  set g : Equiv.Perm (HalfEdge V L) := Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) with hg
  have hgx : ∀ x : HalfEdge V L, x ≠ Sum.inl (v, 2) → x ≠ Sum.inl (w, j) → g x = x :=
    fun x => Equiv.swap_apply_of_ne_of_ne
  have hga : ∀ u ∈ q, g (Sum.inl (u, a u)) = Sum.inl (u, a u) := fun u hu => by
    refine hgx _ (fun e => ?_) fun e => hwq u hu (congrArg Prod.fst (Sum.inl_injective e))
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl_injective e)
    rw [h1, hav] at h2
    exact absurd h2 (by decide)
  have hgb : ∀ u ∈ q, u ≠ v → g (Sum.inl (u, b u)) = Sum.inl (u, b u) := fun u hu huv =>
    hgx _ (fun e => huv (congrArg Prod.fst (Sum.inl_injective e))) fun e =>
      hwq u hu (congrArg Prod.fst (Sum.inl_injective e))
  have hgr : ∀ l : L, g (Sum.inr l) = Sum.inr l := fun l => hgx _ Sum.inr_ne_inl Sum.inr_ne_inl
  have hgn : ∀ u ∈ q, g (D.pair (Sum.inl (u, b u))) = D.pair (Sum.inl (u, b u)) := fun u hu => by
    rcases h.next hu with e | ⟨u', hu', e⟩
    · rw [e, hgr]
    · rw [e, hga u' hu']
  have hp : ∀ x, (D.conj g).pair x = g (D.pair (g x)) := fun x => conj_swap_pair_apply D _ _ x
  have hs : (D.conj g).pair (Sum.inr s) = D.pair (Sum.inr s) := by
    rw [hp, hgr]
    rcases h.head with e | ⟨u, hu, e⟩
    · rw [e, hgr]
    · rw [e, hga u hu]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hvj : (Sum.inl (v, 0) : HalfEdge V L) ≠ Sum.inl (v, 2) := fun e =>
    h02 (congrArg Prod.snd (Sum.inl_injective e))
  have hwj : (Sum.inl (w, 0) : HalfEdge V L) ≠ Sum.inl (w, j) := fun e =>
    hj (congrArg Prod.snd (Sum.inl_injective e)).symm
  obtain ⟨q', h1, h2⟩ := h.insert (E := D.conj g) (a' := update a w 0)
    (b' := update (update b v 0) w j) (w := w) hq hv (fun u hu => update_of_ne (hwq u hu) ..)
    (fun u hu huv => by
      rw [update_of_ne (hwq u hu), update_of_ne huv, hp, hgb u hu huv, hgn u hu])
    (by
      rw [update_of_ne (hwq v hv), update_self, update_self, hp,
        hgx _ hvj fun e => hwq v hv (congrArg Prod.fst (Sum.inl_injective e)), hvw,
        hgx _ (fun e => hwq v hv (congrArg Prod.fst (Sum.inl_injective e)).symm) hwj])
    (by
      rw [update_self, hp, hg, Equiv.swap_apply_right, ← hg, ← hbv, hgn v hv])
  refine ⟨_, _, q', fun u => ?_, h2, hs ▸ h1⟩
  by_cases huw : u = w
  · subst huw
    rw [update_self, update_self]
    exact hj.symm
  · rw [update_of_ne huw, update_of_ne huw]
    by_cases huv : u = v
    · subst huv
      rw [update_self, hav]
      decide
    · rw [update_of_ne huv]
      exact hab u

/-- The half-edges at which the walk arrives are those at which it enters a vertex, and its end. -/
theorem Runs.cons_eq_append (h : Runs D a b t y q) :
    y :: q.map (fun v => D.pair (Sum.inl (v, b v))) = q.map (fun v => Sum.inl (v, a v)) ++ [t] := by
  induction q generalizing y with
  | nil => exact congrArg (fun x => [x]) h
  | cons v q ih => exact congrArg₂ List.cons h.1 (ih h.2)

/-- If no edge leads off the path from the first to the last leg, every trivalent vertex lies on
it. -/
theorem mem_of_closed (hc : D.Connected) {s l : L}
    (hr : Runs D a b (Sum.inr l) (D.pair (Sum.inr s)) q)
    (hcl : ∀ u ∈ q, ∀ i w m, D.pair (Sum.inl (u, i)) = Sum.inl (w, m) → w ∈ q) (v : V) : v ∈ q := by
  have key : ∀ c, D.Linked (Sum.inr s) c →
      Sum.elim (· ∈ q) (fun l => ∀ u m, D.pair (Sum.inr l) = Sum.inl (u, m) → u ∈ q) c := by
    intro c hc
    induction hc with
    | refl =>
      intro u m hu
      rcases hr.head with e | ⟨w, hw, e⟩
      · exact absurd (hu.symm.trans e) Sum.inl_ne_inr
      · have h1 : u = w := congrArg Prod.fst (Sum.inl_injective (hu.symm.trans e))
        exact h1 ▸ hw
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rcases x with ⟨u, i⟩ | l' <;> rcases hx : D.pair _ with ⟨w, m⟩ | l''
      · exact hcl u ih i w m hx
      · intro u' m' hu'
        rw [← hx, D.pair_pair] at hu'
        have h1 : u = u' := congrArg Prod.fst (Sum.inl_injective hu')
        exact h1 ▸ ih
      · exact ih w m hx
      · intro u' m' hu'
        rw [← hx, D.pair_pair] at hu'
        exact absurd hu' Sum.inr_ne_inl
  exact key (Sum.inl v) (hc.2 _ _)

end Path

end Checks.TreeBasis
