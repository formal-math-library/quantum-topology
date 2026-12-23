/-
Cobordisms that consist of disks, and circles that are split off an arc and merged with it again.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Basis
import Canon.Lemmas.BarNatan.Underlying.Ports

/-!
# Disks, and circles that leave an arc and come back

## Main results

* `BarNatan.Cobordism.eq_gather_empty`: a cobordism each of whose components is bounded by one
  circle and has genus `0` consists of disks.
* `BarNatan.Cobordism.comp_eq_join`: a circle that is split off an arc and merged with it again
  leaves a handle.
-/

open Finset

namespace BarNatan.Cobordism

open Underlying (circleAt circleCount_eq eqvGen_neighbours_iff Neighbours)

variable {k : ℕ} {O O' : Smoothing k}

theorem circleOf_eq_circleOf_iff {x y : Port O O'} :
    circleOf x = circleOf y ↔ circleAt O O' x = circleAt O O' y := by
  rw [← eqvGen_neighbours_iff]
  constructor
  · intro h
    let Z : Cobordism O O' :=
      { rel := Relation.EqvGen.setoid (Neighbours O O')
        decRel := Classical.decRel _
        rel_pair := fun i => .rel _ _ ⟨i, rfl, Or.inl rfl⟩
        rel_pair' := fun i => .rel _ _ ⟨i, rfl, Or.inr rfl⟩
        genus := fun _ => 0
        genus_congr := fun _ _ _ => rfl
        closed := 0 }
    exact Z.rel_of_circleOf_eq h
  · refine fun h => Setoid.eqvGen_le (s := Setoid.ker circleOf) ?_ h
    rintro _ _ ⟨i, rfl, rfl | rfl⟩
    exacts [(circleOf_pair i).symm, (circleOf_pair' i).symm]

/-- **A cobordism that consists of disks**: every component is bounded by one circle and has
genus `0`. -/
theorem eq_gather_empty {C : Cobordism O O'} (h' : C.closed = 0)
    (h : ∀ x, C.genus x = 0 ∧ circleCount O O' (C.cls x) = 1) : C = gather ∅ 0 := by
  refine ext' (fun x y => ?_) (fun x => ?_) h'
  · rw [gather_rel]
    refine ⟨fun hxy => Or.inl ?_, fun hxy => C.rel_of_circleOf_eq (hxy.resolve_right (by simp))⟩
    have h1 := (h x).2
    rw [circleCount_eq, card_eq_one] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 : ∀ z, C.rel.r x z → circleAt O O' z = c := fun z hz =>
      mem_singleton.1 (hc ▸ mem_image_of_mem _ (C.mem_cls.2 hz))
    exact circleOf_eq_circleOf_iff.2 ((h2 x (C.rel.refl x)).trans (h2 y hxy).symm)
  · rw [(h x).1, gather_genus, ite_self]

/-- Without loops, the further loops bound disks in `disksOn`. -/
theorem disksOn_eq_gather [IsEmpty O.Loop] :
    disksOn O (fun _ : Fin 1 => 0) = gather ∅ 0 := by
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [gather_rel]
    refine ⟨fun h => Or.inl ?_,
      fun h => (disksOn O fun _ => 0).rel_of_circleOf_eq (h.resolve_right (by simp))⟩
    have h : capLabel O id x = capLabel O id y := h
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨a, rfl⟩
    · rcases capPort_cases y with ⟨j, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨b, rfl⟩
      · have h1 : (Cobordism.id O).rel.r (Sum.inl i) (Sum.inl j) :=
          congrArg (Sum.elim Sum.inl fun _ => Sum.inl i) h
        rcases (id_rel_inl_iff O i j).1 h1 with rfl | rfl
        exacts [rfl, (circleOf_pair i).symm]
      · exact isEmptyElim l
      · exact isEmptyElim l
      · simp at h
    · exact isEmptyElim l
    · exact isEmptyElim l
    · rcases capPort_cases y with ⟨j, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨b, rfl⟩
      · simp at h
      · exact isEmptyElim l
      · exact isEmptyElim l
      · rw [Subsingleton.elim a b]
  · rw [gather_genus, ite_self]
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨a, rfl⟩ <;> rfl

/-- **A circle that leaves an arc and comes back** leaves a handle, or a tube if it comes back to
another arc. -/
theorem comp_eq_join [IsEmpty O.Loop] {N : Cobordism O (O.addLoops 1)}
    {M : Cobordism (O.addLoops 1) O} (hN : N.comp (gather ∅ 0) = Cobordism.id O)
    (hM : (gather ∅ 0).comp M = Cobordism.id O) {i j : Fin k}
    (hi : N.rel.r (Sum.inr (Sum.inr (O.newLoop 0))) (Sum.inl i))
    (hj : M.rel.r (newPort O O 0) (Sum.inl j)) :
    N.comp M = (Cobordism.id O).join (Sum.inl i) (Sum.inl j) := by
  -- the cobordism `M` with its hole filled
  let R : Cobordism O O :=
    { rel := M.rel.comap (oldPort 1)
      decRel := fun x y => M.decRel (oldPort 1 x) (oldPort 1 y)
      rel_pair := fun i => M.rel_pair i
      rel_pair' := fun i => M.rel_pair' i
      genus := fun x => M.genus (oldPort 1 x)
      genus_congr := fun _ _ h => M.genus_congr _ _ h
      closed := M.closed }
  have hR : R.perforated (fun _ => Sum.inl j) = M := by
    have h1 : ∀ x, M.rel.r (oldPort 1 (nextTo (fun _ => (Sum.inl j : Port O O)) x)) x := fun x => by
      rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨l, rfl⟩
      · rw [nextTo_oldPort]
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        exact M.rel.symm hj
    refine ext' (fun x y => ?_) (fun x => M.genus_congr _ _ (h1 x)) rfl
    exact ⟨fun h => M.rel.trans (M.rel.symm (h1 x)) (M.rel.trans h (h1 y)),
      fun h => M.rel.trans (h1 x) (M.rel.trans h (M.rel.symm (h1 y)))⟩
  have hid : R = Cobordism.id O := by
    rw [← hM, ← hR, ← disksOn_eq_gather, disksOn_comp_perforated]
  have hM' : M = (gather ∅ 0).join (newPort O O 0) (Sum.inl j) := by
    have hold : ∀ a b : Fin k, circleOf (Sum.inl a : Port (O.addLoops 1) O) = circleOf (Sum.inl b) ↔
        (Cobordism.id O).rel.r (Sum.inl a) (Sum.inl b) := fun a b => by
      refine ⟨((Cobordism.id O).perforated fun _ => Sum.inl a).rel_of_circleOf_eq, fun h => ?_⟩
      rcases (id_rel_inl_iff O a b).1 h with rfl | rfl
      exacts [rfl, (circleOf_pair a).symm]
    have hnew : ∀ a : Fin k, circleOf (newPort O O (0 : Fin 1)) ≠ circleOf (Sum.inl a) := fun a h =>
      Sum.inr_ne_inl (circleOf_eq_circleOf_iff.1 h)
    have hcase (x : Port (O.addLoops 1) O) : (∃ a, x = Sum.inl a) ∨ x = newPort O O 0 := by
      rcases exists_oldPort_or_newPort x with ⟨a | l | l, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact isEmptyElim l
      · exact isEmptyElim l
      · exact Or.inr (congrArg _ (Subsingleton.elim l 0))
    rw [← hR, hid]
    have h0 : ((gather ∅ 0).join (newPort O O 0) (Sum.inl j) : Cobordism (O.addLoops 1) O).closed =
        0 := join_closed (gather ∅ 0) (newPort O O 0) (Sum.inl j)
    refine ext' (fun x y => ?_) (fun x => ?_) (Eq.trans ?_ h0.symm)
    · rw [join_rel]
      simp only [gather_rel, notMem_empty, false_and, or_false]
      rcases hcase x with ⟨a, rfl⟩ | rfl <;> rcases hcase y with ⟨b, rfl⟩ | rfl
      · change (Cobordism.id O).rel.r (Sum.inl a) (Sum.inl b) ↔ _
        simp only [hold, hnew, false_or]
        exact ⟨Or.inl, fun h => h.elim id fun h =>
          (Cobordism.id O).rel.trans ((Cobordism.id O).rel.symm h.1) h.2⟩
      · change (Cobordism.id O).rel.r (Sum.inl a) (Sum.inl j) ↔ _
        simp only [hold, hnew, (hnew _).symm, false_or, or_false, and_true]
        exact ⟨(Cobordism.id O).rel.symm, (Cobordism.id O).rel.symm⟩
      · change (Cobordism.id O).rel.r (Sum.inl j) (Sum.inl b) ↔ _
        simp only [hold, hnew, (hnew _).symm, false_or, or_false, true_and]
      · change (Cobordism.id O).rel.r (Sum.inl j) (Sum.inl j) ↔ _
        simp only [true_or, iff_true]
        exact (Cobordism.id O).rel.refl _
    · rw [join_genus]
      simp only [gather_rel, notMem_empty, false_and, or_false, hnew, gather_genus, if_false,
        add_zero, ite_self]
      rfl
    · rfl
  rw [hM', comp_join N (gather ∅ 0) (p' := Sum.inl i) (q' := Sum.inl j) ?_ ?_, hN]
  · exact glue_lowPort N (gather ∅ 0) hi
  · exact (N.glue (gather ∅ 0)).refl _

end BarNatan.Cobordism
