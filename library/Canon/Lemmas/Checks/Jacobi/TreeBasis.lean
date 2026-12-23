import Canon.Lemmas.Checks.Jacobi.TreePath
import Canon.Lemmas.Jacobi.TreeCount
import Canon.Lemmas.Jacobi.TreeIHX
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The trees with `m` labelled legs

The space of uni-trivalent graphs with `m` labelled legs, modulo AS and IHX, contains the span of
the trees. For a permutation `τ` of `m - 2` letters let `T_τ` be the tree in which the path from the
first to the last leg runs through all trivalent vertices and meets the other legs in the order `τ`.
These trees are a basis, so that the space of trees has dimension `(m - 2)!`. They span, since an
edge that leads off the path makes the path longer in both terms of the IHX relation. They are
linearly independent, since the Lie word that a tree gives when it is read from its last leg tells
them apart.

## Main definitions

* `Checks.TreeBasis.comb`: the tree `T_τ`.
* `Checks.TreeBasis.rootWord`: the Lie word of a tree, read from one of its legs.
* `Checks.TreeBasis.treePart`: the span of the trees.

## Main results

* `Checks.TreeBasis.exists_basis_treePart`: the trees `T_τ` are a basis of the space of trees.
* `Checks.TreeBasis.finrank_treePart`: this space has dimension `(m - 2)!`.
-/

noncomputable section

open Jacobi Jacobi.Diagram Function

namespace Checks.TreeBasis

/-! ### The trees `T_τ` -/

section Comb

variable {k : ℕ}

/-- The half-edge through which the path from the first to the last leg leaves its `j`-th vertex. -/
def leave (j : Fin (k + 1)) : HalfEdge (Fin k) (Fin (k + 2)) :=
  Fin.cases (Sum.inr 0) (fun v => Sum.inl (v, 2)) j

/-- The half-edge at which the path from the first to the last leg arrives next. -/
def arrive (j : Fin (k + 1)) : HalfEdge (Fin k) (Fin (k + 2)) :=
  Fin.lastCases (Sum.inr (Fin.last _)) (fun v => Sum.inl (v, 0)) j

/-- The path starts at the first leg. -/
@[simp]
theorem leave_zero : leave (0 : Fin (k + 1)) = Sum.inr 0 := rfl

/-- The path leaves a trivalent vertex through slot `2`. -/
@[simp]
theorem leave_succ (v : Fin k) : leave v.succ = Sum.inl (v, 2) := rfl

/-- The path ends at the last leg. -/
@[simp]
theorem arrive_last : arrive (Fin.last k) = Sum.inr (Fin.last _) := Fin.lastCases_last ..

/-- The path enters a trivalent vertex through slot `0`. -/
@[simp]
theorem arrive_castSucc (v : Fin k) : arrive v.castSucc = Sum.inl (v, 0) :=
  Fin.lastCases_castSucc ..

/-- The first leg is the only one that the path leaves. -/
theorem eq_zero_of_leave {j : Fin (k + 1)} {l : Fin (k + 2)} (h : leave j = Sum.inr l) : l = 0 := by
  induction j using Fin.cases with
  | zero => exact (Sum.inr_injective h).symm
  | succ v => exact absurd h Sum.inl_ne_inr

/-- The last leg is the only one at which the path arrives. -/
theorem eq_last_of_arrive {j : Fin (k + 1)} {l : Fin (k + 2)} (h : arrive j = Sum.inr l) :
    l = Fin.last _ := by
  induction j using Fin.lastCases with
  | last => exact (Sum.inr_injective (arrive_last.symm.trans h)).symm
  | cast v => exact absurd ((arrive_castSucc v).symm.trans h) Sum.inl_ne_inr

variable (τ : Equiv.Perm (Fin k))

/-- The half-edges of the tree `T_τ`, two for each edge: the edges on the path from the first to the
last leg, and the edges that join a leg to this path. -/
def combEnd : (Fin (k + 1) ⊕ Fin k) × Bool → HalfEdge (Fin k) (Fin (k + 2))
  | (Sum.inl j, false) => leave j
  | (Sum.inl j, true) => arrive j
  | (Sum.inr i, false) => Sum.inl (i, 1)
  | (Sum.inr i, true) => Sum.inr (τ i).succ.castSucc

/-- Every half-edge belongs to an edge of `T_τ`. -/
theorem combEnd_surjective : Surjective (combEnd τ) := by
  rintro (⟨v, i⟩ | l)
  · fin_cases i
    · exact ⟨(Sum.inl v.castSucc, true), arrive_castSucc v⟩
    · exact ⟨(Sum.inr v, false), rfl⟩
    · exact ⟨(Sum.inl v.succ, false), rfl⟩
  · induction l using Fin.lastCases with
    | last => exact ⟨(Sum.inl (Fin.last _), true), arrive_last⟩
    | cast l =>
      induction l using Fin.cases with
      | zero => exact ⟨(Sum.inl 0, false), rfl⟩
      | succ l => exact ⟨(Sum.inr (τ.symm l), true), by
          rw [combEnd, Equiv.apply_symm_apply]⟩

/-- Every half-edge belongs to one edge of `T_τ`, as one of its two halves. -/
theorem combEnd_bijective : Bijective (combEnd τ) :=
  (Fintype.bijective_iff_surjective_and_card _).2 ⟨combEnd_surjective τ, by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega⟩

/-- The tree `T_τ`: a path from the first to the last leg, to whose trivalent vertices the other
legs are joined in the order `τ`. -/
def comb : Diagram (Fin k) (Fin (k + 2)) :=
  ofPerm (Equiv.ofBijective _ (combEnd_bijective τ))
    (Involutive.toPerm (fun x => (x.1, !x.2)) fun x => Prod.ext rfl (Bool.not_not x.2))
    (fun a => Prod.ext rfl (Bool.not_not a.2))
    (fun a h => Bool.not_ne_self a.2 (congrArg Prod.snd h))

/-- The two halves of an edge of `T_τ`. -/
theorem comb_pair (x : Fin (k + 1) ⊕ Fin k) (b : Bool) :
    (comb τ).pair (combEnd τ (x, b)) = combEnd τ (x, !b) := by
  have h := (Equiv.ofBijective _ (combEnd_bijective τ)).symm_apply_apply (x, b)
  exact congrArg (fun y => combEnd τ (y.1, !y.2)) h

variable {D : Diagram (Fin k) (Fin (k + 2))}

/-- A connected graph whose trivalent vertices all lie, in their order, on the path from the first
to the last leg is one of the trees `T_τ`. -/
theorem exists_eq_comb (hc : D.Connected) (h : ∀ j, D.pair (leave j) = arrive j) :
    ∃ τ, D = comb τ := by
  have h' : ∀ j, D.pair (arrive j) = leave j := fun j => by rw [← h, D.pair_pair]
  have key : ∀ l : Fin k, ∃ v : Fin k, D.pair (Sum.inr l.succ.castSucc) = Sum.inl (v, 1) := by
    intro l
    rcases hl : D.pair (Sum.inr l.succ.castSucc) with ⟨v, i⟩ | l'
    · rw [D.pair_eq_iff] at hl
      have h0 : l.succ.castSucc ≠ 0 := fun e => Fin.succ_ne_zero l (Fin.castSucc_injective _ e)
      have h1 : l.succ.castSucc ≠ Fin.last _ := (Fin.castSucc_lt_last _).ne
      fin_cases i
      · exact absurd (eq_zero_of_leave ((h' v.castSucc).symm.trans
          ((congrArg D.pair (arrive_castSucc v)).trans hl.symm))) h0
      · exact ⟨v, rfl⟩
      · exact absurd (eq_last_of_arrive ((h v.succ).symm.trans hl.symm)) h1
    · exfalso
      have hP : ∀ c, D.Linked (Sum.inr l.succ.castSucc) c →
          c = Sum.inr l.succ.castSucc ∨ c = Sum.inr l' := by
        intro c hc
        induction hc with
        | refl => exact Or.inl rfl
        | tail _ hbc ih =>
          obtain ⟨x, hx, rfl⟩ := hbc
          rcases ih with rfl | rfl
          · rw [eq_inr_of_vertexOf_eq hx, hl]
            exact Or.inr rfl
          · rw [eq_inr_of_vertexOf_eq hx, ← hl, D.pair_pair]
            exact Or.inl rfl
      have h0 := (hP (Sum.inr 0) (hc.2 _ _)).resolve_left fun e =>
        Fin.succ_ne_zero l (Fin.castSucc_injective _ (Sum.inr_injective e).symm)
      have h1 := (hP (Sum.inr (Fin.last _)) (hc.2 _ _)).resolve_left fun e =>
        (Fin.castSucc_lt_last _).ne (Sum.inr_injective e).symm
      exact Fin.last_pos.ne (Sum.inr_injective (h0.trans h1.symm))
  choose f hf using key
  have hfi : Injective f := fun i j hij => by
    have := D.pair_injective ((hf i).trans (hij ▸ (hf j).symm))
    exact Fin.succ_injective _ (Fin.castSucc_injective _ (Sum.inr_injective this))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have he : ∀ i, D.pair (Sum.inl (i, 1)) = Sum.inr (e.symm i).succ.castSucc := fun i => by
    rw [D.pair_eq_iff, hf]
    exact congrArg (fun x => Sum.inl (x, 1)) (e.apply_symm_apply i).symm
  refine ⟨e.symm, Diagram.ext fun x => ?_⟩
  obtain ⟨⟨x, b⟩, rfl⟩ := combEnd_surjective e.symm x
  rw [comb_pair]
  rcases x with j | i <;> cases b
  · exact h j
  · exact h' j
  · exact he i
  · exact (D.pair_eq_iff.1 (he i)).symm

/-- The path of `T_τ` is connected. -/
theorem linked_leave (j : Fin (k + 1)) :
    (comb τ).Linked (Sum.inr 0) (vertexOf (leave j)) := by
  induction j using Fin.induction with
  | zero => exact Linked.refl _ _
  | succ v ih =>
    have h := (comb τ).linked_pair (combEnd τ (Sum.inl v.castSucc, false))
    rw [comb_pair] at h
    have e : vertexOf (arrive v.castSucc) = vertexOf (leave v.succ) := by
      rw [arrive_castSucc]
      rfl
    exact ih.trans (e ▸ h)

/-- The graph `T_τ` is connected. -/
theorem connected_comb : (comb τ).Connected := by
  have key : ∀ c, (comb τ).Linked (Sum.inr 0) c := by
    intro c
    obtain ⟨x, rfl⟩ := exists_vertexOf_eq c
    obtain ⟨⟨x, b⟩, rfl⟩ := combEnd_surjective τ x
    have h : (comb τ).Linked (Sum.inr 0) (vertexOf (combEnd τ (x, false))) := by
      rcases x with j | i
      · exact linked_leave τ j
      · exact linked_leave τ i.succ
    cases b
    · exact h
    · have h' := (comb τ).linked_pair (combEnd τ (x, false))
      rw [comb_pair] at h'
      exact h.trans h'
  exact ⟨⟨Sum.inr 0⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The number of steps that a walk can still take. -/
def rank : HalfEdge (Fin k) (Fin (k + 2)) → ℕ
  | Sum.inl (v, i) => if i = 0 then v else if i = 1 then 0 else k - v
  | Sum.inr _ => k + 1

/-- Along the path the rank goes down by one at each step. -/
theorem rank_leave (j : Fin (k + 1)) : rank (leave j) = k + 1 - j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ v =>
    rw [leave_succ, Fin.val_succ, Nat.add_sub_add_right]
    rfl

/-- Against the path the rank is at least the number of vertices ahead. -/
theorem le_rank_arrive (j : Fin (k + 1)) : (j : ℕ) ≤ rank (arrive j) := by
  induction j using Fin.lastCases with
  | last => exact (arrive_last (k := k)).symm ▸ Nat.le_succ k
  | cast v => exact (arrive_castSucc v).symm ▸ le_refl _

/-- The graph `T_τ` has no cycle. -/
theorem not_hasCycle_comb : ¬ (comb τ).HasCycle := by
  refine not_hasCycle_of_rank rank fun x y h => ?_
  obtain ⟨⟨x, b⟩, rfl⟩ := combEnd_surjective τ x
  have hp := comb_pair τ x b
  rcases x with j | i <;> cases b
  · induction j using Fin.lastCases with
    | last => exact absurd h (not_step_of_pair_eq_inr (hp.trans arrive_last))
    | cast v =>
      have hv : k - v < rank (leave v.castSucc) := by
        rw [rank_leave, Fin.val_castSucc]
        omega
      rcases h.eq_or_eq (hp.trans (arrive_castSucc v)) with rfl | rfl
      · exact (Nat.zero_le _).trans_lt hv
      · exact hv
  · induction j using Fin.cases with
    | zero => exact absurd h (not_step_of_pair_eq_inr hp)
    | succ v =>
      have hv : (v : ℕ) < rank (arrive v.succ) := by
        have := le_rank_arrive v.succ
        rwa [Fin.val_succ] at this
      rcases h.eq_or_eq hp with rfl | rfl
      · exact lt_of_le_of_lt (le_refl _) hv
      · exact lt_of_le_of_lt (Nat.zero_le _) hv
  · exact absurd h (not_step_of_pair_eq_inr hp)
  · rcases h.eq_or_eq hp with rfl | rfl
    · exact (Nat.sub_le ..).trans_lt (Nat.lt_succ_self k)
    · exact i.2.trans (Nat.lt_succ_self k)

end Comb

/-! ### The trees `T_τ` span -/

section Span

variable {V : Type*} {k : ℕ} {D : Diagram V (Fin (k + 2))} {a b : V → Fin 3} {q : List V}

/-- Three different slots can be moved to `0`, `1`, `2`. -/
theorem exists_slots : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    ∃ σ : Equiv.Perm (Fin 3), σ i = 0 ∧ σ j = 1 ∧ σ l = 2 := by
  decide

/-- A list that contains every vertex once numbers the vertices. -/
theorem exists_ofFn_eq [Fintype V] (hq : q.Nodup) (h : ∀ v, v ∈ q) (hk : Fintype.card V = k) :
    ∃ e : Fin k ≃ V, List.ofFn e = q := by
  classical
  have : q.length = k := by
    rw [← hk, ← List.toFinset_card_of_nodup hq, Finset.card_eq_iff_eq_univ]
    exact Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (h v)
  subst this
  exact ⟨hq.getEquivOfForallMemList q h, List.ofFn_get q⟩

variable [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- A tree all of whose trivalent vertices lie on the path from the first to the last leg is one of
the trees `T_τ`, up to the sign. -/
theorem exists_cls_eq_comb (hc : D.Connected) (hab : ∀ v, a v ≠ b v) (hq : q.Nodup)
    (hv : ∀ v, v ∈ q) (hk : Fintype.card V = k)
    (hr : Runs D a b (Sum.inr (Fin.last _)) (D.pair (Sum.inr 0)) q) :
    ∃ (τ : Equiv.Perm (Fin k)) (ε : ℤˣ), (comb τ).cls R = (ε : ℤ) • D.cls R := by
  obtain ⟨e, rfl⟩ := exists_ofFn_eq hq hv hk
  have key : ∀ v, ∃ σ : Equiv.Perm (Fin 3), σ (a v) = 0 ∧ σ (b v) = 2 := fun v => by
    obtain ⟨c, h1, h2⟩ : ∃ c : Fin 3, a v ≠ c ∧ c ≠ b v := by
      generalize a v = i
      generalize b v = j
      revert i j
      decide
    obtain ⟨σ, h3, -, h4⟩ := exists_slots (a v) c (b v) h1 (hab v) h2
    exact ⟨σ, h3, h4⟩
  choose σ h0 h2 using key
  have hc' := (connected_slotsPerm D σ hc).relabel e.symm
  set E := D.conj (slotsPerm _ σ) with hE
  have hFG : (fun j : Fin (k + 1) => Fin.cases (E.pair (Sum.inr 0))
        (fun i => E.pair (Sum.inl (e i, 2))) j : Fin (k + 1) → HalfEdge V (Fin (k + 2))) =
      fun j => Fin.lastCases (Sum.inr (Fin.last _)) (fun i => Sum.inl (e i, 0)) j := by
    apply List.ofFn_injective
    have h := (hr.slotsPerm σ).cons_eq_append
    rw [← map_pair_apply, List.map_ofFn, List.map_ofFn] at h
    rw [List.ofFn_succ, List.ofFn_succ_last]
    simpa [comp_def, h0, h2, -map_pair] using h
  obtain ⟨τ, hτ⟩ := exists_eq_comb hc' fun j => by
    have h : (E.relabel e.symm).pair (leave j) = vertexEquiv _ e.symm
        (Fin.cases (E.pair (Sum.inr 0)) (fun i => E.pair (Sum.inl (e i, 2))) j) := by
      induction j using Fin.cases with
      | zero => exact relabel_pair_inr ..
      | succ v =>
        have := E.relabel_pair_inl e.symm (e v) 2
        rwa [e.symm_apply_apply] at this
    rw [h, congrFun hFG j]
    induction j using Fin.lastCases with
    | last => simp
    | cast v => simp
  refine ⟨τ, ∏ v, Equiv.Perm.sign (σ v), ?_⟩
  rw [← hτ, cls_relabel, cls_conj_slotsPerm]

/-- Every tree is a combination of the trees `T_τ`: an edge that leads off the path from the first
to the last leg makes the path longer in both terms of the IHX relation. -/
theorem cls_mem_of_runs {N : Submodule R (Space R (Fin (k + 2)))}
    (hN : ∀ τ : Equiv.Perm (Fin k), (comb τ).cls R ∈ N) (n : ℕ) (hc : D.Connected)
    (hD : ¬ D.HasCycle) (hab : ∀ v, a v ≠ b v) (hq : q.Nodup)
    (hr : Runs D a b (Sum.inr (Fin.last _)) (D.pair (Sum.inr 0)) q)
    (hn : Fintype.card V ≤ q.length + n) : D.cls R ∈ N := by
  have unit : ∀ {x y : Space R (Fin (k + 2))} (ε : ℤˣ), x = (ε : ℤ) • y → x ∈ N → y ∈ N := by
    intro x y ε hxy hx
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [hxy, Units.val_one, one_smul] at hx
    · rw [hxy, Units.val_neg, Units.val_one, neg_smul, one_smul] at hx
      exact neg_mem_iff.1 hx
  induction n generalizing D a b q with
  | zero =>
    have hv : ∀ v, v ∈ q := fun v => by
      by_contra hv
      have := (List.nodup_cons.2 ⟨hv, hq⟩).length_le_card
      rw [List.length_cons] at this
      omega
    have hk := card_add_two_eq_card hc hD
    rw [Fintype.card_fin] at hk
    obtain ⟨τ, ε, h⟩ := exists_cls_eq_comb (R := R) hc hab hq hv (by omega) hr
    exact unit ε h (hN τ)
  | succ n ih =>
    by_cases hcl : ∀ u ∈ q, ∀ i w m, D.pair (Sum.inl (u, i)) = Sum.inl (w, m) → w ∈ q
    · have hv := mem_of_closed hc hr hcl
      refine ih hc hD hab hq hr ?_
      have : Fintype.card V ≤ q.length := by
        classical
        rw [← List.toFinset_card_of_nodup hq]
        exact Finset.card_le_card fun v _ => List.mem_toFinset.2 (hv v)
      omega
    push Not at hcl
    obtain ⟨v, hv, i, w, m, hvw, hw⟩ := hcl
    have hne : v ≠ w := fun e => hw (e ▸ hv)
    have hia : i ≠ a v := fun e => by
      rw [e] at hvw
      rcases hr.prev hv with h | ⟨u, hu, h⟩
      · rw [h, D.pair_pair] at hvw
        exact Sum.inr_ne_inl hvw
      · rw [h, D.pair_pair] at hvw
        have h1 : u = w := congrArg Prod.fst (Sum.inl_injective hvw)
        exact hw (h1 ▸ hu)
    have hib : i ≠ b v := fun e => by
      rw [e] at hvw
      rcases hr.next hv with h | ⟨u, hu, h⟩
      · exact Sum.inr_ne_inl (h.symm.trans hvw)
      · have h1 : u = w := congrArg Prod.fst (Sum.inl_injective (h.symm.trans hvw))
        exact hw (h1 ▸ hu)
    obtain ⟨σ, h0, h1, h2⟩ := exists_slots i (a v) (b v) hia hib (hab v)
    let ρ : V → Equiv.Perm (Fin 3) := update (fun _ => Equiv.swap m 0) v σ
    have hρv : ρ v = σ := update_self ..
    have hρw : ρ w = Equiv.swap m 0 := update_of_ne hne.symm ..
    have hp : (D.conj (slotsPerm _ ρ)).pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
      have := map_pair_apply (slotsPerm _ ρ) D (Sum.inl (v, i))
      rwa [hvw, slotsPerm_inl, slotsPerm_inl, hρv, hρw, h0, Equiv.swap_apply_left] at this
    have hr' := hr.slotsPerm ρ
    rw [← map_pair_apply, slotsPerm_inr, slotsPerm_inr] at hr'
    have hcE := connected_slotsPerm D ρ hc
    have hDE := fun h => hD (hasCycle_of_slotsPerm D ρ h)
    have hcl := cls_conj_slotsPerm (R := R) ρ D
    set E := D.conj (slotsPerm _ ρ)
    have key : ∀ j : Fin 3, j ≠ 0 →
        (E.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).cls R ∈ N := fun j hj => by
      obtain ⟨a', b', q', hab', hq', hr''⟩ := hr'.ihx (fun u e => hab u ((ρ u).injective e)) hq
        hv hw hp (by rw [hρv, h1]) (by rw [hρv, h2]) hj
      refine ih ((connected_conj_swap_ihx_iff hp (by decide) hj).2 hcE)
        (fun h => hDE (HasCycle.of_conj_swap_ihx E hne hp hj h)) hab'
        (hq'.nodup_iff.2 (List.nodup_cons.2 ⟨hw, hq⟩)) hr'' ?_
      rw [hq'.length_eq, List.length_cons]
      omega
    refine unit _ hcl ?_
    rw [cls_ihx E hne hp]
    exact N.add_mem (key 1 (by decide)) (key 2 (by decide))

end Span

/-! ### The Lie word read from a leg -/

section Word

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] [DecidableEq L] (t : L)

/-- A tree as a diagram whose legs are coloured by themselves. -/
def ofTree {n : ℕ} (D : Diagram (Fin n) L) (hc : D.Connected) : TangleDiagram L where
  V := Fin n
  L := L
  graph := D
  legs s := [s]
  legs_nodup s := List.nodup_singleton s
  legs_disjoint _ _ h := List.disjoint_singleton.2 fun e => h (List.mem_singleton.1 e).symm
  legs_cover l := ⟨l, List.mem_singleton_self l⟩
  linked_leg _ := ⟨t, hc.2 _ _⟩

/-- The coefficient of the leg `t` in the tensor of a tree is the Lie word read from `t`. -/
theorem legCoeff_treeTensor {n : ℕ} (D : Diagram (Fin n) L) (hc : D.Connected) :
    legCoeff R t ((ofTree t D hc).treeTensor R) = D.word R id (Sum.inr t) := by
  have h : (ofTree t D hc).site = id := funext fun l =>
    (ofTree t D hc).site_eq_of_mem (List.mem_singleton_self l)
  unfold TangleDiagram.treeTensor
  rw [map_sum, h]
  refine (Finset.sum_eq_single t (fun l _ hl => ?_)
    fun ht => absurd (Finset.mem_univ t) ht).trans ?_
  · exact (legCoeff_single_tmul t l _).trans (if_neg hl)
  · exact (legCoeff_single_tmul t t _).trans (if_pos rfl)

open Classical in
/-- The linear map that sends a tree to the Lie word read from its leg `t`, in the other legs, and
every other graph to zero. -/
def rootWord : Space R L →ₗ[R] FreeLieAlgebra R L :=
  Space.lift (fun _ D => if D.Connected ∧ ¬ D.HasCycle then D.word R id (Sum.inr t) else 0)
    (fun n D e => by
      have he : D.relabel e = D.map (isoEquiv e (Equiv.refl L)) :=
        congrArg (fun e => D.map e) (by ext (⟨v, i⟩ | l) <;> rfl)
      have h : (D.relabel e).Connected ∧ ¬ (D.relabel e).HasCycle ↔ D.Connected ∧ ¬ D.HasCycle := by
        rw [he]
        exact and_congr (connected_map_isoEquiv_iff ..) (hasCycle_map_isoEquiv_iff ..).not
      refine ite_congr (propext h) (fun _ => ?_) fun _ => rfl
      rw [he]
      exact lieWord_map_isoEquiv R D e (Equiv.refl L) id id (fun _ => rfl) _ (Sum.inr t))
    (fun n D v i j hij => by
      have h : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Connected ∧
          ¬ (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).HasCycle ↔
          D.Connected ∧ ¬ D.HasCycle :=
        and_congr (connected_conj_swap_slots_iff v i j) (hasCycle_conj_swap_slots_iff D v i j).not
      by_cases hD : D.Connected ∧ ¬ D.HasCycle
      · rw [if_pos hD, if_pos (h.2 hD), ← legCoeff_treeTensor t D hD.1,
          ← legCoeff_treeTensor t _ (h.2 hD).1, ← map_neg]
        exact congrArg _ (TangleDiagram.treeTensor_swapSlots R (D := ofTree t D hD.1) hD v hij)
      · rw [if_neg hD, if_neg (mt h.1 hD)]
        exact (neg_zero (G := FreeLieAlgebra R L)).symm)
    (fun n D v w hvw hp => by
      have h : ∀ j : Fin 3, j ≠ 0 →
          ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Connected ∧
            ¬ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle ↔
          D.Connected ∧ ¬ D.HasCycle) := fun j hj =>
        and_congr (connected_conj_swap_ihx_iff hp (by decide) hj) (not_congr
          ⟨HasCycle.of_conj_swap_ihx D hvw hp hj, fun h => HasCycle.of_conj_swap_ihx _ hvw
            (conj_swap_pair_zero hp (by decide) hj) hj (by rwa [conj_swap_conj_swap])⟩)
      by_cases hD : D.Connected ∧ ¬ D.HasCycle
      · have h1 := (h 1 (by decide)).2 hD
        have h2 := (h 2 (by decide)).2 hD
        rw [if_pos hD, if_pos h1, if_pos h2, ← legCoeff_treeTensor t D hD.1,
          ← legCoeff_treeTensor t _ h1.1, ← legCoeff_treeTensor t _ h2.1, ← map_add]
        exact congrArg _ (TangleDiagram.treeTensor_ihx R (D := ofTree t D hD.1) hD hp hvw)
      · rw [if_neg hD, if_neg (mt (h 1 (by decide)).1 hD), if_neg (mt (h 2 (by decide)).1 hD)]
        exact (add_zero (0 : FreeLieAlgebra R L)).symm)

/-- The value of `rootWord` on a tree. -/
theorem rootWord_of {n : ℕ} {D : Diagram (Fin n) L} (hc : D.Connected) (hD : ¬ D.HasCycle) :
    rootWord t (Space.of R n D) = D.word R id (Sum.inr t) :=
  (Space.lift_of _ _ _ _ _ _).trans (if_pos ⟨hc, hD⟩)

end Word

/-! ### The trees `T_τ` are linearly independent -/

section Independent

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The operator that puts the letter `i` before every word. -/
def putFirst (i : Fin k) : Module.End R (Option (List (Fin k)) →₀ R) :=
  Finsupp.linearCombination R fun o => o.elim 0 fun l => Finsupp.single (some (i :: l)) 1

/-- The operator that sends the further basis vector to a word, and every word to zero. -/
def start (l : List (Fin k)) : Module.End R (Option (List (Fin k)) →₀ R) :=
  Finsupp.linearCombination R fun o => o.elim (Finsupp.single (some l) 1) fun _ => 0

/-- The bracket of the two kinds of operators puts a letter before the word. -/
theorem lie_putFirst_start (i : Fin k) (l : List (Fin k)) :
    ⁅putFirst R i, start R l⁆ = start R (i :: l) := by
  refine Finsupp.lhom_ext' fun o => LinearMap.ext_ring ?_
  rcases o with _ | l' <;> simp [putFirst, start]

/-- The words as operators: the first leg starts with the empty word, and the legs `1, …, k` put
their letter before it. -/
def operators : FreeLieAlgebra R (Fin (k + 2)) →ₗ⁅R⁆ Module.End R (Option (List (Fin k)) →₀ R) :=
  FreeLieAlgebra.lift R fun l : Fin (k + 2) =>
    Fin.cases (start R []) (fun l => Fin.lastCases 0 (putFirst R) l) l

/-- The Lie word that `T_τ` gives, read up to the `j`-th vertex of its path, is the operator of the
word of the legs met so far. -/
theorem operators_word_comb (τ : Equiv.Perm (Fin k)) (j : Fin (k + 1)) :
    operators R ((comb τ).word R id (arrive j)) = start R (((List.ofFn τ).take j).reverse) := by
  induction j using Fin.induction with
  | zero =>
    have h : (comb τ).pair (arrive 0) = Sum.inr 0 := comb_pair τ (Sum.inl 0) true
    rw [word_of_pair_eq_inr _ _ h]
    exact FreeLieAlgebra.lift_of_apply ..
  | succ v ih =>
    have h : (comb τ).pair (arrive v.succ) = Sum.inl (v, 2) := comb_pair τ (Sum.inl v.succ) true
    have h1 : (comb τ).pair (Sum.inl (v, 1)) = Sum.inr (τ v).succ.castSucc :=
      comb_pair τ (Sum.inr v) false
    have e1 : operators R ((comb τ).word R id (Sum.inl (v, 1))) = putFirst R (τ v) := by
      rw [word_of_pair_eq_inr _ _ h1]
      refine (FreeLieAlgebra.lift_of_apply ..).trans ?_
      rw [id_eq, ← Fin.succ_castSucc, Fin.cases_succ]
      exact Fin.lastCases_castSucc ..
    have e2 : ((List.ofFn τ).take v.succ).reverse =
        τ v :: ((List.ofFn τ).take v.castSucc).reverse := by
      have hv : (v : ℕ) < (List.ofFn τ).length := by rw [List.length_ofFn]; exact v.2
      rw [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem hv, List.reverse_append,
        List.getElem_ofFn]
      rfl
    rw [word_of_pair_eq_inl (not_hasCycle_comb τ) _ h, LieHom.map_lie, e2, ← lie_putFirst_start,
      ← ih, ← e1, arrive_castSucc]
    rfl

/-- The classes of the trees `T_τ` are linearly independent. -/
theorem linearIndependent_comb :
    LinearIndependent R fun τ : Equiv.Perm (Fin k) => (comb τ).cls R := by
  let f : Space R (Fin (k + 2)) →ₗ[R] (Option (List (Fin k)) →₀ R) :=
    LinearMap.applyₗ (Finsupp.single none (1 : R)) ∘ₗ
      (operators R).toLinearMap ∘ₗ rootWord (Fin.last _)
  refine LinearIndependent.of_comp f ?_
  have hf : f ∘ (fun τ : Equiv.Perm (Fin k) => (comb τ).cls R) =
      fun τ : Equiv.Perm (Fin k) => Finsupp.single (some (List.ofFn τ).reverse) (1 : R) :=
        funext fun τ => by
    have h := operators_word_comb R τ (Fin.last k)
    rw [arrive_last, Fin.val_last, List.take_of_length_le (List.length_ofFn ..).le] at h
    change operators R (rootWord (Fin.last _) ((comb τ).cls R)) (Finsupp.single none 1) = _
    rw [cls_fin, rootWord_of _ (connected_comb τ) (not_hasCycle_comb τ), h]
    simp [start]
  rw [hf]
  exact (Finsupp.linearIndependent_single_one R _).comp _ fun τ τ' h => DFunLike.coe_injective
    (List.ofFn_injective (List.reverse_injective (Option.some_injective _ h)))

end Independent

/-! ### The space of trees -/

section TreePart

variable (R : Type*) [CommRing R]

/-- The span of the trees with `m` labelled legs. -/
def treePart (m : ℕ) : Submodule R (Space R (Fin m)) :=
  Submodule.span R {x | ∃ (n : ℕ) (D : Diagram (Fin n) (Fin m)),
    D.Connected ∧ ¬ D.HasCycle ∧ x = Space.of R n D}

/-- The trees `T_τ` span the space of trees. -/
theorem span_comb (k : ℕ) :
    Submodule.span R (Set.range fun τ : Equiv.Perm (Fin k) => (comb τ).cls R) =
      treePart R (k + 2) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨τ, rfl⟩
    exact ⟨k, comb τ, connected_comb τ, not_hasCycle_comb τ, cls_fin ..⟩
  · rintro _ ⟨n, D, hc, hD, rfl⟩
    have hne : (Sum.inr (Fin.last _) : Fin n ⊕ Fin (k + 2)) ≠ Sum.inr 0 := fun e =>
      Fin.last_pos.ne' (Sum.inr_injective e)
    obtain ⟨y, hy, hy'⟩ := (exists_walk_of_linked_leg
      (hc.2 (Sum.inr 0) (Sum.inr (Fin.last _)))).resolve_left hne
    obtain ⟨a, b, q, hab, hq, hr, -⟩ := exists_runs hD hy (eq_inr_of_vertexOf_eq hy')
    rw [SetLike.mem_coe, ← cls_fin]
    exact cls_mem_of_runs (fun τ => Submodule.subset_span ⟨τ, rfl⟩) n hc hD hab hq hr
      (by rw [Fintype.card_fin]; omega)

/-- **The trees `T_τ` are a basis of the space of trees with `m` labelled legs**, `m = k + 2`. -/
theorem exists_basis_treePart (k : ℕ) :
    ∃ B : Module.Basis (Equiv.Perm (Fin k)) R (treePart R (k + 2)),
      ∀ τ, (B τ : Space R (Fin (k + 2))) = (comb τ).cls R := by
  refine ⟨(Module.Basis.span (linearIndependent_comb R)).map (LinearEquiv.ofEq _ _ (span_comb R k)),
    fun τ => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_comb R) τ)

/-- **The space of trees with `m` labelled legs has dimension `(m - 2)!`**, `m = k + 2`. -/
theorem finrank_treePart [Nontrivial R] (k : ℕ) :
    Module.finrank R (treePart R (k + 2)) = k.factorial := by
  obtain ⟨B, -⟩ := exists_basis_treePart R k
  rw [Module.finrank_eq_card_basis B, Fintype.card_perm, Fintype.card_fin]

end TreePart

end Checks.TreeBasis
