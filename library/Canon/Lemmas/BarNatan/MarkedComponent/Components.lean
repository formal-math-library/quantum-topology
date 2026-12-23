/-
Cobordisms given by their components, closed ones included.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Join
import Canon.Lemmas.BarNatan.ReidemeisterOne

/-!
# Cobordisms given by their components

A cobordism may be given by the finite set of all its components, those without boundary included,
the genus of each component, and the component of each port.  In this form a tube of the relation
`4Tu` joins two components, which may have no ports.

## Main definitions and results

* `BarNatan.Cobordism.ofComponents g P f`: the cobordism with the components `P`.
* `BarNatan.Cobordism.IsJoined g P p q Q u`: the set `Q` is `P` with `p` and `q` joined to `u`.
* `BarNatan.Cobordism.tube_comp_ofComponents`: a tube of `4Tu` joins two components.
-/

open Finset

namespace BarNatan

namespace Cobordism

open Checks.UpsideDown

variable {k n : ℕ} {O O' : Smoothing k} {T : Type} [DecidableEq T] {g : T → ℕ} {P Q : Finset T}

/-- The cobordism with the set of components `P`, the component `t` having genus `g t` and the port
`x` lying on the component `f x`; the components of `P` without ports are closed. -/
def ofComponents (g : T → ℕ) (P : Finset T) (f : Port O O' → T)
    (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) : Cobordism O O' :=
  { ofLabelGenus f g h h' with closed := (P.filter fun t => ∀ x, f x ≠ t).val.map g }

/-- The set of components `Q` is `P` with the components `p` and `q` joined to the component `u` by
a tube, which is a further handle when they are the same. -/
structure IsJoined (g : T → ℕ) (P : Finset T) (p q : T) (Q : Finset T) (u : T) : Prop where
  mem : u ∈ Q
  erase_eq : Q.erase u = P \ {p, q}
  genus_eq : g u = if p = q then g p + 1 else g p + g q

/-- The two components that are joined may be exchanged. -/
theorem IsJoined.symm {p q u : T} (h : IsJoined g P p q Q u) : IsJoined g P q p Q u := by
  refine ⟨h.mem, by rw [h.erase_eq, pair_comm], ?_⟩
  rw [h.genus_eq, add_comm (g q) (g p)]
  rcases eq_or_ne p q with rfl | hpq
  exacts [rfl, (if_neg hpq).trans (if_neg hpq.symm).symm]

/-- The component that a component belongs to after `p` and `q` are joined to `u`. -/
def joinedLabel (p q u t : T) : T := if t = p ∨ t = q then u else t

theorem joinedLabel_comm (p q u : T) : joinedLabel p q u = joinedLabel q p u :=
  funext fun t => by simp only [joinedLabel, or_comm]

/-- Every component of `P` belongs to a component of `Q`. -/
theorem IsJoined.joinedLabel_mem {p q u t : T} (hQ : IsJoined g P p q Q u) (ht : t ∈ P) :
    joinedLabel p q u t ∈ Q := by
  unfold joinedLabel
  split_ifs with h
  · exact hQ.mem
  · refine mem_of_mem_erase (a := u) ?_
    rw [hQ.erase_eq, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨ht, h⟩

/-- Filling the holes of a cobordism given by its components. -/
theorem disksOn_comp_ofComponents {f : Port (O.addLoops n) O' → T} (hf : ∀ x, f x ∈ P) (h h') :
    (disksOn O fun _ => 0).comp (ofComponents g P f h h') =
      ofComponents g P (fun x => f (oldPort n x)) h h' := by
  rw [disksOn_comp]
  refine ext' (fun x y => Iff.rfl) (fun x => ?_) ?_
  · change g (f (oldPort n x)) + ∑ j ∈ _, 0 = g (f (oldPort n x))
    rw [sum_const_zero, add_zero]
  · set C := ofComponents g P f h h'
    have h1 := Multiset.filter_add_not (fun t => ∀ x, f x ≠ t)
      (P.filter fun t => ∀ x, f (oldPort n x) ≠ t).val
    change C.closed + _ = (P.filter fun t => ∀ x, f (oldPort n x) ≠ t).val.map g
    rw [← h1, Multiset.map_add]
    congr 1
    · change (P.filter fun t => ∀ x, f x ≠ t).val.map g = _
      congr 1
      rw [← filter_val, filter_filter]
      exact congrArg Finset.val (filter_congr fun t _ =>
        ⟨fun h => ⟨fun x => h _, h⟩, fun h => h.2⟩)
    · rw [← filter_val]
      symm
      refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
        (fun t _ => univ.filter fun y => t = f y) (fun t ht => ?_) (fun t ht t' ht' htt => ?_)
        (fun K hK => ?_) fun t ht => ?_
      · obtain ⟨ht1, ht2⟩ := mem_filter.1 (show t ∈ filter _ _ from ht)
        obtain ⟨x, rfl⟩ := not_forall_not.1 ht2
        exact mem_filter.2 ⟨mem_image_of_mem C.cls (mem_univ x), fun y hy =>
          (mem_filter.1 ht1).2 y (mem_filter.1 hy).2.symm⟩
      · obtain ⟨x, rfl⟩ := not_forall_not.1 (mem_filter.1 (show t ∈ filter _ _ from ht)).2
        exact (mem_filter.1 ((Finset.ext_iff.1 htt x).1 (mem_filter.2 ⟨mem_univ x, rfl⟩))).2.symm
      · obtain ⟨hK1, hK2⟩ := mem_filter.1 (show K ∈ filter _ _ from hK)
        obtain ⟨x, -, rfl⟩ := mem_image.1 hK1
        exact ⟨f x, mem_filter.2 ⟨mem_filter.2 ⟨hf x, fun y hy =>
          hK2 y (mem_filter.2 ⟨mem_univ _, hy.symm⟩)⟩, fun h => h x rfl⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := not_forall_not.1 (mem_filter.1 (show t ∈ filter _ _ from ht)).2
        rw [sum_const_zero, add_zero]
        exact (C.sup_genus_cls x).symm

/-- A tube in a cobordism given by its components. -/
theorem join_ofComponents {f : Port O O' → T} (hf : ∀ x, f x ∈ P) (h h') {p q : Port O O'} {u : T}
    (hQ : IsJoined g P (f p) (f q) Q u) :
    (ofComponents g P f h h').join p q = ofComponents g Q (fun x => joinedLabel (f p) (f q) u (f x))
      (fun i => congrArg _ (h i)) (fun i => congrArg _ (h' i)) := by
  have hu : ∀ t ∈ P, t ≠ f p → t ≠ f q → t ∈ Q ∧ t ≠ u := fun t ht h1 h2 => by
    have : t ∈ Q.erase u := hQ.erase_eq ▸ mem_sdiff.2 ⟨ht, by simp [h1, h2]⟩
    exact ⟨(mem_erase.1 this).2, (mem_erase.1 this).1⟩
  refine ext' (fun x y => (join_rel _ p q x y).trans ?_) (fun x => (join_genus _ p q x).trans ?_)
    ((join_closed _ p q).trans (congrArg (fun A : Finset T => A.val.map g) (ext fun t => ?_)))
  · change f x = f y ∨ (f p = f x ∨ f q = f x) ∧ (f p = f y ∨ f q = f y) ↔
      joinedLabel (f p) (f q) u (f x) = joinedLabel (f p) (f q) u (f y)
    have hx := hu (f x) (hf x)
    have hy := hu (f y) (hf y)
    unfold joinedLabel
    grind
  · change (if f p = f x ∨ f q = f x then g (f p) + (if f p = f q then 1 else g (f q)) else
      g (f x)) = g (joinedLabel (f p) (f q) u (f x))
    have := hQ.genus_eq
    unfold joinedLabel
    grind
  · rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨ht, h1⟩
      obtain ⟨h2, h3⟩ := hu t ht (h1 p).symm (h1 q).symm
      refine ⟨h2, fun x hx => ?_⟩
      have := h1 x
      unfold joinedLabel at hx
      grind
    · rintro ⟨ht, h1⟩
      have h2 : t ≠ u := fun h => h1 p (h ▸ if_pos (Or.inl rfl))
      have h3 : t ∈ P \ {f p, f q} := hQ.erase_eq ▸ mem_erase.2 ⟨h2, ht⟩
      refine ⟨(mem_sdiff.1 h3).1, fun x hx => h1 x ?_⟩
      have h4 := (mem_sdiff.1 h3).2
      simp only [mem_insert, mem_singleton, not_or] at h4
      unfold joinedLabel
      grind

/-- A cobordism given by its components, turned upside down. -/
theorem turn_ofComponents {f : Port O O' → T} {f' : Port O' O → T}
    (hf : ∀ x, f' x = f (turnPort O' O x)) (h h' h₁ h₁') :
    turn (ofComponents g P f h h') = ofComponents g P f' h₁ h₁' := by
  obtain rfl : f' = fun x => f (turnPort O' O x) := funext hf
  refine ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_
  change (P.filter fun t => ∀ x, f x ≠ t).val.map g = (P.filter fun t => ∀ x, _ ≠ t).val.map g
  congr 2
  exact filter_congr fun t _ => (turnPort O' O).forall_congr_right.symm

/-- Filling the holes in the top of a cobordism given by its components. -/
theorem ofComponents_comp_turn_disksOn {f : Port O (O'.addLoops n) → T} {f' : Port O O' → T}
    (hf : ∀ x, f x ∈ P) (hf' : ∀ x, f' x = f (turnPort _ _ (oldPort n (turnPort O O' x))))
    (h h' h₁ h₁') : (ofComponents g P f h h').comp (turn (disksOn O' fun _ : Fin n => 0)) =
      ofComponents g P f' h₁ h₁' := by
  let F : Port (O'.addLoops n) O → T := fun x => f (turnPort _ _ x)
  have h2 : ∀ i, F (Sum.inl i) = F (Sum.inl ((O'.addLoops n).pair i)) := h'
  have h2' : ∀ i, F (Sum.inl i) = F (Sum.inl (O.pair i)) := h
  rw [← turn_turn (comp _ _), turn_comp, turn_turn,
    turn_ofComponents (f' := F) (fun _ => rfl) _ _ h2 h2',
    disksOn_comp_ofComponents (f := F) fun x => hf _]
  exact turn_ofComponents hf' _ _ _ _

/-- A tube of `4Tu` below a cobordism given by its components joins two of them. -/
theorem tube_comp_ofComponents {f : Port (O.addLoops 4) O' → T} {f' : Port O O' → T}
    (hf : ∀ x, f x ∈ P) (h h' h₁ h₁') {a b : Fin 4} (hab : a ≠ b) {u : T}
    (hQ : IsJoined g P (f (newPort O O' a)) (f (newPort O O' b)) Q u)
    (hf' : ∀ x, f' x = joinedLabel (f (newPort O O' a)) (f (newPort O O' b)) u (f (oldPort 4 x))) :
    (tube O a b).comp (ofComponents g P f h h') = ofComponents g Q f' h₁ h₁' := by
  let F : Port (O.addLoops 4) (O'.addLoops 4) → T := fun x =>
    portExt (fun y => f (turnPort _ _ y)) (fun j => f (newPort O O' j)) (turnPort _ _ x)
  have hF : ∀ x, F x ∈ P := fun x => by
    rcases exists_oldPort_or_newPort (turnPort _ _ x) with ⟨y, hy⟩ | ⟨j, hy⟩ <;>
      simp only [F, hy, portExt_oldPort, portExt_newPort, hf]
  have h2 : ∀ i, F (Sum.inl i) = F (Sum.inl ((O.addLoops 4).pair i)) := h
  have h2' : ∀ i, F (Sum.inl i) = F (Sum.inl ((O'.addLoops 4).pair i)) := h'
  have h3 : (ofComponents g P F h2 h2').comp (turn (disksOn O' fun _ : Fin 4 => 0)) =
      ofComponents g P f h h' :=
    ofComponents_comp_turn_disksOn hF (fun x => by rcases x with i | l | l <;> rfl) _ _ _ _
  let F' : Port O (O'.addLoops 4) → T := fun x => F (oldPort 4 x)
  have h4 : ∀ i, F' (Sum.inl i) = F' (Sum.inl (O.pair i)) := h
  have h4' : ∀ i, F' (Sum.inl i) = F' (Sum.inl ((O'.addLoops 4).pair i)) := h'
  have h5 : (disksOn O fun _ : Fin 4 => 0).comp (ofComponents g P F h2 h2') =
      ofComponents g P F' h4 h4' := disksOn_comp_ofComponents hF h2 h2'
  rw [← h3, ← comp_assoc, tube_eq_join O hab, join_comp (p' := Sum.inr (Sum.inr (O'.newLoop a)))
    (q' := Sum.inr (Sum.inr (O'.newLoop b))) _ _ ?_ ?_, h5,
    join_ofComponents (fun x => hF _) h4 h4' hQ]
  · refine ofComponents_comp_turn_disksOn (fun x => hQ.joinedLabel_mem (hF _)) (fun x => ?_) _ _ _ _
    rw [hf']
    rcases x with i | l | l <;> rfl
  · rw [glue_disksOn_iff, dropCap_keepPort]
    exact (rfl : F _ = F _)
  · rw [glue_disksOn_iff, dropCap_keepPort]
    exact (rfl : F _ = F _)

end Cobordism

end BarNatan
