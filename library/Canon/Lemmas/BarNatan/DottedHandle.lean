/-
A handle on a dotted cobordism is twice a dot.
-/
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# A handle is twice a dot

In the category `BarNatan.Cob3Dotl R k` of dotted cobordisms modulo the local relations, a
handle on a component of a dotted cobordism may be traded for two copies of the dotted
cobordism with one more dot on that component (`BarNatan.Cob3Dotl.homMk_addHandle`): cutting
the neck of the handle leaves two disks on the component, of which one carries a dot.  So
handles are removed over any ground ring.
-/

namespace BarNatan

open Finset
open Cobordism (oldPort newPort portExt)

variable {k : ℕ}

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- The dotted cobordism `C` with `n` more dots on the component through the port `x`. -/
def addDots (C : DottedCobordism O O') (x : Port O O') (n : ℕ) : DottedCobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := C.genus
  genus_congr := C.genus_congr
  dots := fun y => C.dots y + if C.rel.r x y then n else 0
  dots_congr := fun y z h => by
    rw [C.dots_congr y z h, if_congr ⟨fun h' => C.rel.trans h' h,
      fun h' => C.rel.trans h' (C.rel.symm h)⟩ rfl rfl]
  closed := C.closed

/-- The dotted cobordism `C` with one more handle on the component through the port `x`. -/
def addHandle (C : DottedCobordism O O') (x : Port O O') : DottedCobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := fun y => C.genus y + if C.rel.r x y then 1 else 0
  genus_congr := fun y z h => by
    rw [C.genus_congr y z h, if_congr ⟨fun h' => C.rel.trans h' h,
      fun h' => C.rel.trans h' (C.rel.symm h)⟩ rfl rfl]
  dots := C.dots
  dots_congr := C.dots_congr
  closed := C.closed

/-- The dotted cobordism `C` with two holes made in the component through the port `x`, bounded
by two further loops in the bottom boundary: the two ends of the neck of a handle that is cut
out of the component. -/
def withHoles (C : DottedCobordism O O') (x : Port O O') : DottedCobordism (O.addLoops 2) O' where
  rel := Setoid.ker (portExt (fun y => C.toCobordism.cls y) fun _ => C.toCobordism.cls x)
  decRel := fun p q => inferInstanceAs (Decidable
    (portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) p =
      portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) q))
  rel_pair := fun i => C.toCobordism.cls_eq_of_rel (C.rel_pair i)
  rel_pair' := fun i => C.toCobordism.cls_eq_of_rel (C.rel_pair' i)
  genus := portExt C.genus fun _ => C.genus x
  genus_congr := fun p q h => by
    have h' : portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) p =
      portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) q := h
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Cobordism.exists_oldPort_or_newPort q with ⟨z, rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort] at h' ⊢ <;>
      exact C.genus_congr _ _ (C.rel.symm ((Cobordism.mem_cls _).1
        ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h')))
  dots := portExt C.dots fun _ => C.dots x
  dots_congr := fun p q h => by
    have h' : portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) p =
      portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) q := h
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Cobordism.exists_oldPort_or_newPort q with ⟨z, rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort] at h' ⊢ <;>
      exact C.dots_congr _ _ (C.rel.symm ((Cobordism.mem_cls _).1
        ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h')))
  closed := C.closed

/-- The components of `C` are kept when the two holes are made. -/
theorem withHoles_rel_old (C : DottedCobordism O O') (x y z : Port O O') :
    (C.withHoles x).rel.r (oldPort 2 y) (oldPort 2 z) ↔ C.rel.r y z := by
  change portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) (oldPort 2 y) =
    portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) (oldPort 2 z) ↔ _
  simp only [Cobordism.portExt_oldPort]
  exact ⟨fun h => C.rel.symm ((Cobordism.mem_cls _).1
    ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h)), fun h => C.toCobordism.cls_eq_of_rel h⟩

/-- The two new loops lie on the component through `x`. -/
theorem withHoles_rel_new_old (C : DottedCobordism O O') (x y : Port O O') (j : Fin 2) :
    (C.withHoles x).rel.r (newPort O O' j) (oldPort 2 y) ↔ C.rel.r x y := by
  change portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) (newPort O O' j) =
    portExt (fun y => C.toCobordism.cls y) (fun _ => C.toCobordism.cls x) (oldPort 2 y) ↔ _
  simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort]
  exact ⟨fun h => C.rel.symm ((Cobordism.mem_cls _).1
    ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h)), fun h => C.toCobordism.cls_eq_of_rel h⟩

/-- The two new loops lie on one component. -/
theorem withHoles_rel_new (C : DottedCobordism O O') (x : Port O O') (j j' : Fin 2) :
    (C.withHoles x).rel.r (newPort O O' j) (newPort O O' j') :=
  rfl

/-- The old ports on the components through the two new loops are the ports of the component
of `x`. -/
theorem onNeck_withHoles_iff (C : DottedCobordism O O') (x y : Port O O') :
    (C.withHoles x).toCobordism.OnNeck (oldPort 2 y) ↔ C.rel.r x y :=
  ⟨fun h => h.elim (withHoles_rel_new_old C x y 0).1 (withHoles_rel_new_old C x y 1).1,
    fun h => Or.inl ((withHoles_rel_new_old C x y 0).2 h)⟩

/-- Gluing a tube to the two holes gives a handle on the component through `x`. -/
theorem neckOff_withHoles (C : DottedCobordism O O') (x : Port O O') :
    (C.withHoles x).neckOff = C.addHandle x := by
  have hg : (C.withHoles x).toCobordism.neckGenus = C.genus x + 1 :=
    congrArg (C.genus x + ·) (if_pos (withHoles_rel_new C x 0 1))
  have hd : (C.withHoles x).neckDots = C.dots x :=
    (congrArg (C.dots x + ·) (if_pos (withHoles_rel_new C x 0 1))).trans (add_zero _)
  refine ext' (fun y z => ?_) (fun y => ?_) (fun y => ?_) ?_
  · change (C.withHoles x).rel.r (oldPort 2 y) (oldPort 2 z) ∨
      ((C.withHoles x).toCobordism.OnNeck (oldPort 2 y) ∧
        (C.withHoles x).toCobordism.OnNeck (oldPort 2 z)) ↔ C.rel.r y z
    rw [withHoles_rel_old, onNeck_withHoles_iff, onNeck_withHoles_iff]
    exact ⟨fun h => h.elim id fun h' => C.rel.trans (C.rel.symm h'.1) h'.2, Or.inl⟩
  · change (if (C.withHoles x).toCobordism.OnNeck (oldPort 2 y) then
      (C.withHoles x).toCobordism.neckGenus else (C.withHoles x).genus (oldPort 2 y)) =
      C.genus y + if C.rel.r x y then 1 else 0
    rw [hg]
    by_cases hxy : C.rel.r x y
    · rw [if_pos ((onNeck_withHoles_iff C x y).2 hxy), if_pos hxy, C.genus_congr x y hxy]
    · rw [if_neg fun h => hxy ((onNeck_withHoles_iff C x y).1 h), if_neg hxy, add_zero]
      exact Cobordism.portExt_oldPort _ _ y
  · change (if (C.withHoles x).toCobordism.OnNeck (oldPort 2 y) then (C.withHoles x).neckDots
      else (C.withHoles x).dots (oldPort 2 y)) = C.dots y
    rw [hd]
    by_cases hxy : C.rel.r x y
    · rw [if_pos ((onNeck_withHoles_iff C x y).2 hxy), C.dots_congr x y hxy]
    · rw [if_neg fun h => hxy ((onNeck_withHoles_iff C x y).1 h)]
      exact Cobordism.portExt_oldPort _ _ y
  · change C.closed + (if ∀ y, ¬ (C.withHoles x).toCobordism.OnNeck (oldPort 2 y) then
      {((C.withHoles x).toCobordism.neckGenus, (C.withHoles x).neckDots)} else 0) = C.closed
    rw [if_neg fun h => h x ((onNeck_withHoles_iff C x x).2 (C.rel.refl x)), add_zero]

/-- Capping off the two holes by disks puts the dots of the disks on the component through
`x`. -/
theorem capOff_withHoles (C : DottedCobordism O O') (x : Port O O') (e : Fin 2 → ℕ) :
    (C.withHoles x).capOff e = C.addDots x (e 0 + e 1) := by
  refine ext' (fun y z => ?_) (fun y => ?_) (fun y => ?_) ?_
  · exact withHoles_rel_old C x y z
  · exact Cobordism.portExt_oldPort _ _ y
  · change (C.withHoles x).dots (oldPort 2 y) + ∑ j ∈ univ.filter (fun j : Fin 2 =>
      newPort O O' j ∈ (C.withHoles x).toCobordism.cls (oldPort 2 y)), e j =
      C.dots y + if C.rel.r x y then e 0 + e 1 else 0
    have h1 : (C.withHoles x).dots (oldPort 2 y) = C.dots y := Cobordism.portExt_oldPort _ _ y
    rw [h1]
    by_cases hxy : C.rel.r x y
    · rw [if_pos hxy, filter_true_of_mem fun j _ => (Cobordism.mem_cls _).2
        ((C.withHoles x).rel.symm ((withHoles_rel_new_old C x y j).2 hxy)), Fin.sum_univ_two]
    · rw [if_neg hxy, filter_false_of_mem fun j _ hj => hxy ((withHoles_rel_new_old C x y j).1
        ((C.withHoles x).rel.symm ((Cobordism.mem_cls _).1 hj))), sum_empty]
  · have hfil : ((univ.image (C.withHoles x).toCobordism.cls).filter
        fun K => ∀ y, oldPort 2 y ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK hK' => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hK
      rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
      · exact hK' y ((Cobordism.mem_cls _).2 ((C.withHoles x).rel.refl _))
      · exact hK' x ((Cobordism.mem_cls _).2
          ((withHoles_rel_new_old C x x j).2 (C.rel.refl x)))
    change C.closed + Multiset.map _ (Finset.val _) = C.closed
    rw [hfil, Finset.empty_val, Multiset.map_zero, add_zero]

end DottedCobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R] {O O' : Smoothing k}

/-- **A handle is twice a dot.**  In `Cob3Dotl R k`, a dotted cobordism with one more handle on
the component through a port is twice the dotted cobordism with one more dot on that
component. -/
theorem homMk_addHandle (C : DottedCobordism O O') (x : Port O O') :
    Cob3Dotl.homMk R (C.addHandle x) = (2 : R) • Cob3Dotl.homMk R (C.addDots x 1) := by
  rw [← DottedCobordism.neckOff_withHoles, homMk_neckOff, DottedCobordism.capOff_withHoles,
    DottedCobordism.capOff_withHoles, two_smul]
  rfl

end Cob3Dotl

end BarNatan
