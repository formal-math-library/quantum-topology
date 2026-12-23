/-
A cobordism beside a surface with one boundary circle.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Independence
import Canon.Lemmas.BarNatan.MarkedComponent.Join

/-!
# A surface with one boundary circle beside a cobordism

A closed component of a cobordism is a surface that is bounded by a further loop of the bottom and
closed by a disk.  With the loop open, the relation `4Tu` can be applied to this surface.

## Main definitions and results

* `BarNatan.Cobordism.beside C g`: the cobordism `C` beside a surface of genus `g` with one boundary
  circle.
* `BarNatan.Cobordism.disksOn_comp_beside`: closing the surface gives a closed component.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k : ℕ} {O O' : Smoothing k}

namespace Cobordism

/-- The component of `C.beside g` through a port. -/
def besideLabel (C : Cobordism O O') : Port (O.addLoops 1) O' → Option (Finset (Port O O')) :=
  portExt (fun x => some (C.cls x)) fun _ => none

/-- The cobordism `C` beside a surface of genus `g` that is bounded by a further loop. -/
def beside (C : Cobordism O O') (g : ℕ) : Cobordism (O.addLoops 1) O' where
  rel := Setoid.ker C.besideLabel
  decRel := fun x y => inferInstanceAs (Decidable (C.besideLabel x = C.besideLabel y))
  rel_pair := fun i => congrArg some (C.cls_eq_of_rel (C.rel_pair i))
  rel_pair' := fun i => congrArg some (C.cls_eq_of_rel (C.rel_pair' i))
  genus := portExt C.genus fun _ => g
  genus_congr := fun x y h => by
    change C.besideLabel x = C.besideLabel y at h
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases exists_oldPort_or_newPort y with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [besideLabel, portExt_oldPort, portExt_newPort, Option.some.injEq,
        reduceCtorEq] at h ⊢
    exact C.genus_congr x y ((mem_cls C).1 (h ▸ (mem_cls C).2 (C.rel.refl y)))
  closed := C.closed

/-- The components of `C` stay. -/
theorem beside_rel_old (C : Cobordism O O') (g : ℕ) (x y : Port O O') :
    (C.beside g).rel.r (oldPort 1 x) (oldPort 1 y) ↔ C.rel.r x y := by
  change C.besideLabel _ = C.besideLabel _ ↔ _
  rw [besideLabel, portExt_oldPort, portExt_oldPort, Option.some.injEq, cls_eq_iff_mem, mem_cls]
  exact ⟨fun h => C.rel.symm h, fun h => C.rel.symm h⟩

/-- The further loop does not lie on a component of `C`. -/
theorem not_beside_rel (C : Cobordism O O') (g : ℕ) (j : Fin 1) (x : Port O O') :
    ¬ (C.beside g).rel.r (newPort O O' j) (oldPort 1 x) := by
  change ¬ none = C.besideLabel _
  rw [besideLabel, portExt_oldPort]
  simp

/-- The components of `C` do not meet the further loop. -/
theorem not_beside_rel' (C : Cobordism O O') (g : ℕ) (j : Fin 1) (x : Port O O') :
    ¬ (C.beside g).rel.r (oldPort 1 x) (newPort O O' j) :=
  fun h => C.not_beside_rel g j x ((C.beside g).rel.symm h)

/-- There is one further loop. -/
theorem beside_rel_new (C : Cobordism O O') (g : ℕ) (i j : Fin 1) :
    (C.beside g).rel.r (newPort O O' i) (newPort O O' j) := rfl

/-- The genera of the components of `C` stay. -/
theorem beside_genus_old (C : Cobordism O O') (g : ℕ) (x : Port O O') :
    (C.beside g).genus (oldPort 1 x) = C.genus x := portExt_oldPort _ _ _

/-- The genus of the further surface. -/
theorem beside_genus_new (C : Cobordism O O') (g : ℕ) (j : Fin 1) :
    (C.beside g).genus (newPort O O' j) = g := rfl

/-- Closing the further loop gives a closed component. -/
theorem disksOn_comp_beside (C : Cobordism O O') (g : ℕ) :
    (disksOn O fun _ => 0).comp (C.beside g) = C.addClosed g := by
  rw [disksOn_comp]
  refine ext' (fun x y => C.beside_rel_old g x y) (fun x => ?_) ?_
  · change (C.beside g).genus (oldPort 1 x) + ∑ j ∈ _, 0 = C.genus x
    rw [beside_genus_old, sum_const_zero, add_zero]
  · have h : (univ.image (C.beside g).cls).filter (fun K => ∀ x, oldPort 1 x ∉ K) =
        {(C.beside g).cls (newPort O O' 0)} := by
      ext K
      rw [mem_filter, mem_image, mem_singleton]
      constructor
      · rintro ⟨⟨y, -, rfl⟩, hy⟩
        rcases exists_oldPort_or_newPort y with ⟨y, rfl⟩ | ⟨i, rfl⟩
        · exact absurd ((mem_cls _).2 ((C.beside g).rel.refl _)) (hy y)
        · rw [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨⟨_, mem_univ _, rfl⟩, fun x hx => C.not_beside_rel g 0 x ((mem_cls _).1 hx)⟩
    change C.closed + _ = g ::ₘ C.closed
    rw [h, singleton_val, Multiset.map_singleton, sup_genus_cls, beside_genus_new, sum_const_zero,
      add_zero, add_comm, Multiset.singleton_add]

/-- A handle on the surface beside `C`. -/
theorem beside_join_new (C : Cobordism O O') (g : ℕ) :
    (C.beside g).join (newPort O O' 0) (newPort O O' 0) = C.beside (g + 1) := by
  refine ext' (fun x y => ?_) (fun x => ?_) (join_closed _ _ _)
  · rw [join_rel, or_self, or_self]
    exact ⟨fun h => h.elim id fun h => (C.beside g).rel.trans ((C.beside g).rel.symm h.1) h.2,
      Or.inl⟩
  · simp only [join_genus, or_self]
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [if_neg (C.not_beside_rel g 0 x), beside_genus_old, beside_genus_old]
    · rw [if_pos (C.beside_rel_new g 0 i), if_pos (C.beside_rel_new g 0 0)]
      rfl

/-- A tube beside a surface. -/
theorem beside_join_old (C : Cobordism O O') (g : ℕ) (p q : Port O O') :
    (C.beside g).join (oldPort 1 p) (oldPort 1 q) = (C.join p q).beside g := by
  refine ext' (fun x y => ?_) (fun x => ?_)
    ((join_closed (C.beside g) _ _).trans (join_closed C p q).symm)
  · rw [join_rel]
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases exists_oldPort_or_newPort y with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · simp only [beside_rel_old, join_rel]
    · simp only [not_beside_rel', or_self, and_false]
    · simp only [not_beside_rel, not_beside_rel', or_self, false_and]
    · exact iff_of_true (Or.inl (C.beside_rel_new g i j)) (beside_rel_new _ g i j)
  · rw [join_genus]
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · simp only [beside_rel_old, beside_genus_old, join_genus]
    · rw [if_neg fun h => h.elim (C.not_beside_rel' g i p) (C.not_beside_rel' g i q)]
      rfl

/-- A tube from the surface beside a cobordism to its gathered circles. -/
theorem gather_beside_join {s : Finset (BoundaryCircle O O')} {m : Port O O'}
    (hm : circleOf m ∈ s) (n g : ℕ) :
    ((gather s n).beside g).join (newPort O O' 0) (oldPort 1 m) =
      (gather s (n + g)).perforated ![m] := by
  refine ext' (fun x y => ?_) (fun x => ?_) (join_closed _ _ _)
  · change _ ↔ (gather s (n + g)).rel.r (nextTo ![m] x) (nextTo ![m] y)
    rw [join_rel]
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases exists_oldPort_or_newPort y with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · simp only [beside_rel_old, not_beside_rel, false_or, nextTo_oldPort]
      exact ⟨fun h => h.elim id fun h => (gather s n).rel.trans ((gather s n).rel.symm h.1) h.2,
        Or.inl⟩
    · rw [nextTo_oldPort, Subsingleton.elim j 0]
      exact ⟨fun h => h.elim (fun h => absurd h (not_beside_rel' _ g 0 x)) fun h =>
        (gather s n).rel.symm
          ((beside_rel_old _ g m x).1 (h.1.resolve_left (not_beside_rel _ g 0 x))),
        fun h => Or.inr ⟨Or.inr ((beside_rel_old _ g m x).2 ((gather s n).rel.symm h)),
          Or.inl (beside_rel_new _ g 0 0)⟩⟩
    · rw [nextTo_oldPort, Subsingleton.elim i 0]
      exact ⟨fun h => h.elim (fun h => absurd h (not_beside_rel _ g 0 y)) fun h =>
        (beside_rel_old _ g m y).1 (h.2.resolve_left (not_beside_rel _ g 0 y)),
        fun h => Or.inr ⟨Or.inl (beside_rel_new _ g 0 0), Or.inr ((beside_rel_old _ g m y).2 h)⟩⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact iff_of_true (Or.inl (beside_rel_new _ g 0 0)) ((gather s (n + g)).rel.refl _)
  · change _ = (gather s (n + g)).genus (nextTo ![m] x)
    rw [join_genus, if_neg (not_beside_rel _ g 0 m), beside_genus_new, beside_genus_old]
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · simp only [beside_rel_old, not_beside_rel, false_or, nextTo_oldPort, beside_genus_old,
        gather_rel_of_mem hm, gather_genus, if_pos hm, add_comm g]
      split_ifs <;> rfl
    · rw [if_pos (Or.inl (beside_rel_new _ g 0 i)), gather_genus, if_pos hm, add_comm,
        Subsingleton.elim i 0]
      exact ((gather_genus s (n + g) m).trans (if_pos hm)).symm

end Cobordism

end BarNatan
