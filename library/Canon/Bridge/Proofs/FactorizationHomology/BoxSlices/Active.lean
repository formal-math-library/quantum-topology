/-
Disjoint boxes inside the members of a family of opens are final among the boxes over it.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxesIn
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The active part of the boxes over a family of opens

Let `L` be a set of boxes. A choice, for each member of a family of opens of `ℝⁿ`, of disjoint boxes
of `L` inside it gives a family of boxes with an active morphism to the family of opens. These
choices are final among the families of boxes of `L` over the family of opens: below a morphism the
least choice forgets the boxes sent to the base point.

## Main definitions

* `FactorizationHomology.boundSet W`: an open subset read in `ℝⁿ`.
* `FactorizationHomology.BoxTuple.toOpens L`: the families of boxes of `L` as families of opens.
* `FactorizationHomology.ActiveBoxes L x`, `FactorizationHomology.ActiveBoxes.toComma`

## Main results

* `FactorizationHomology.ActiveBoxes.isWeakEquivalence_structuredArrow_toComma`
-/

universe u

open CategoryTheory TopologicalSpace Limits

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)}

/-- An open subset of `ℝⁿ` in any universe, as a subset of `ℝⁿ`. -/
def boundSet (W : Opens (ULift.{u} (Fin n → ℝ))) : Set (Fin n → ℝ) :=
  ULift.up ⁻¹' W

/-- The subset of an open is open. -/
theorem isOpen_boundSet (W : Opens (ULift.{u} (Fin n → ℝ))) : IsOpen (boundSet W) :=
  W.isOpen.preimage continuous_uliftUp

/-- A box lies in an open exactly when its points lie in its subset. -/
theorem openSet_le_iff {a : RnBox n} {W : Opens (ULift.{u} (Fin n → ℝ))} :
    a.openSet ≤ W ↔ a.set ⊆ boundSet W :=
  ⟨fun h _ hy => h (show ULift.up _ ∈ a.openSet from hy), fun h _ hy => h hy⟩

/-- Families of boxes are distinct as families of opens. -/
theorem BoxTuple.injective_toOpenFam_obj : Function.Injective (BoxTuple.toOpenFam.{u} n).obj := by
  rintro ⟨c, a⟩ ⟨c', a'⟩ h
  simp only [BoxTuple.toOpenFam, BoxTuple.opens, OpenFam.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  refine congrArg (fun b : Fin c → RnBox n => BoxTuple.of b)
    (funext fun i => RnBox.set_injective ?_)
  have hi : (a i).openSet.{u} = (a' i).openSet := congrFun (eq_of_heq h) i
  exact le_antisymm ((openSet_le_iff).1 hi.le) ((openSet_le_iff).1 hi.ge)

/-- The families of boxes of `L` as families of opens. -/
abbrev BoxTuple.toOpens (L : Set (RnBox n)) :
    (BoxTuple.allIn L).FullSubcategory ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) :=
  (BoxTuple.allIn L).ι ⋙ BoxTuple.toOpenFam n

/-- Families of boxes of `L` are distinct as families of opens. -/
theorem BoxTuple.injective_toOpens_obj : Function.Injective (BoxTuple.toOpens.{u} L).obj :=
  fun _ _ h => ObjectProperty.FullSubcategory.ext (BoxTuple.injective_toOpenFam_obj h)

/-- Disjoint boxes of `L` inside each member of a family of opens. -/
def ActiveBoxes (L : Set (RnBox n)) (x : OpenFam (ULift.{u} (Fin n → ℝ))) : Type :=
  ∀ b : Fin x.card, BoxesIn (boxesInside L (boundSet (x.mem b)))

namespace ActiveBoxes

variable {x : OpenFam (ULift.{u} (Fin n → ℝ))}

/-- Choices are preordered member by member. -/
instance : Preorder (ActiveBoxes L x) :=
  inferInstanceAs (Preorder (∀ b : Fin x.card, BoxesIn (boxesInside L (boundSet (x.mem b)))))

/-- Choices are compared member by member. -/
theorem le_def {s t : ActiveBoxes L x} : s ≤ t ↔ ∀ b, s b ≤ t b :=
  Iff.rfl

/-- The number of boxes in each member. -/
abbrev cards (s : ActiveBoxes L x) (b : Fin x.card) : ℕ := (s b).tuple.card

/-- The member and the place in it of a box of a choice. -/
abbrev place (s : ActiveBoxes L x) : (Σ b : Fin x.card, Fin (cards s b)) ≃ Fin (∑ b, cards s b) :=
  finSigmaFinEquiv

/-- All boxes of a choice as one family. -/
def tuple (s : ActiveBoxes L x) : BoxTuple n :=
  ⟨∑ b, cards s b, fun a => (s ((place s).symm a).1).tuple.box ((place s).symm a).2⟩

/-- The box at a place of a choice. -/
theorem box_place (s : ActiveBoxes L x) (z : Σ b : Fin x.card, Fin (cards s b)) :
    (tuple s).box (place s z) = (s z.1).tuple.box z.2 := by
  show (s ((place s).symm (place s z)).1).tuple.box ((place s).symm (place s z)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The boxes of a choice belong to the set. -/
theorem tuple_mem (s : ActiveBoxes L x) : BoxTuple.allIn L (tuple s) :=
  fun a => ((s ((place s).symm a).1).mem ((place s).symm a).2).1

/-- Boxes sent to one member are disjoint. -/
theorem disjoint_tuple (s : ActiveBoxes L x) {a a' : Fin (tuple s).card}
    (h : ((place s).symm a).1 = ((place s).symm a').1) (hne : a ≠ a') :
    Disjoint ((tuple s).box a).set ((tuple s).box a').set := by
  obtain ⟨z, rfl⟩ := (place s).surjective a
  obtain ⟨⟨b', c'⟩, rfl⟩ := (place s).surjective a'
  simp only [Equiv.symm_apply_apply] at h
  obtain ⟨b, c⟩ := z
  obtain rfl : b = b' := h
  rw [box_place, box_place]
  exact (s b).disjoint fun (e : c = c') => hne (congrArg (fun i => place s ⟨b, i⟩) e)

/-- The morphism of all boxes of a choice to the family of opens. -/
def toMembers (s : ActiveBoxes L x) : (BoxTuple.toOpenFam.{u} n).obj (tuple s) ⟶ x :=
  ⟨fun a : Fin (tuple s).card => some ((place s).symm a).1, fun a b h => by
      obtain rfl := Option.some_injective _ h
      exact openSet_le_iff.2 ((s _).mem _).2,
    fun a a' b h h' hne => by
      have hd := disjoint_tuple s
        ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne
      exact hd.preimage ULift.down⟩

/-- Refining member by member, as a map of indices. -/
def indexMap {s t : ActiveBoxes L x} (h : s ≤ t) (a : Fin (tuple s).card) : Fin (tuple t).card :=
  place t ⟨((place s).symm a).1, BoxesIn.index (le_def.1 h _) ((place s).symm a).2⟩

/-- Refining member by member keeps the member. -/
theorem place_symm_indexMap {s t : ActiveBoxes L x} (h : s ≤ t) (a : Fin (tuple s).card) :
    ((place t).symm (indexMap h a)).1 = ((place s).symm a).1 := by
  rw [indexMap, Equiv.symm_apply_apply]

/-- Refining member by member at a place. -/
theorem indexMap_place {s t : ActiveBoxes L x} (h : s ≤ t)
    (z : Σ b : Fin x.card, Fin (cards s b)) :
    indexMap h (place s z) = place t ⟨z.1, BoxesIn.index (le_def.1 h z.1) z.2⟩ :=
  congrArg (fun w : Σ b : Fin x.card, Fin (cards s b) =>
    place t ⟨w.1, BoxesIn.index (le_def.1 h w.1) w.2⟩) ((place s).symm_apply_apply z)

/-- Refining member by member is a morphism of families of boxes. -/
def refine' {s t : ActiveBoxes L x} (h : s ≤ t) : tuple s ⟶ tuple t :=
  ⟨fun a => some (indexMap h a), fun a b e => by
      obtain rfl := Option.some_injective _ e
      rw [indexMap, box_place]
      exact BoxesIn.le_index _ _,
    fun a a' b e e' hne => disjoint_tuple s (by
      rw [← place_symm_indexMap h a, ← place_symm_indexMap h a',
        Option.some_injective _ e, Option.some_injective _ e']) hne⟩

/-- A morphism of families of boxes over the family of opens is determined by its map of indices. -/
theorem hom_ext {d e : CostructuredArrow (BoxTuple.toOpens.{u} L) x} {f g : d ⟶ e}
    (h : f.left.hom.1 = g.left.hom.1) : f = g :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (BoxTuple.hom_ext h))

/-- The choices as families of boxes over the family of opens. -/
def toComma (L : Set (RnBox n)) (x : OpenFam (ULift.{u} (Fin n → ℝ))) :
    ActiveBoxes L x ⥤ CostructuredArrow (BoxTuple.toOpens.{u} L) x where
  obj s := CostructuredArrow.mk (S := BoxTuple.toOpens L)
    (Y := (⟨tuple s, tuple_mem s⟩ : (BoxTuple.allIn L).FullSubcategory)) (toMembers s)
  map {s t} h := CostructuredArrow.homMk (ObjectProperty.homMk (refine' (leOfHom h)))
    (Subtype.ext (funext fun a => congrArg some (place_symm_indexMap (leOfHom h) a)))
  map_id s := hom_ext (funext fun a => by
    show some (indexMap _ a) = some a
    rw [indexMap, BoxesIn.index_eq _ le_rfl]
    exact congrArg some ((place s).apply_symm_apply a))
  map_comp {s t r} h h' := hom_ext (funext fun a => by
    show some (indexMap _ a) = some (indexMap _ (indexMap _ a))
    obtain ⟨z, rfl⟩ := (place s).surjective a
    rw [indexMap_place, indexMap_place, indexMap_place]
    refine congrArg (fun i => some (place r ⟨z.1, i⟩)) (BoxesIn.index_eq _ ?_)
    exact (BoxesIn.le_index (le_def.1 (leOfHom h) _) _).trans
      (BoxesIn.le_index (le_def.1 (leOfHom h') _) _))

section Least

variable (d : CostructuredArrow (BoxTuple.toOpens.{u} L) x)

/-- The boxes of a family over the family of opens sent to one member. -/
abbrev Sent (b : Fin x.card) : Type := {a : Fin d.left.obj.card // d.hom.1 a = some b}

/-- The boxes sent to one member, numbered. -/
abbrev sentEquiv (b : Fin x.card) : Fin (Nat.card (Sent d b)) ≃ Sent d b :=
  (Finite.equivFin _).symm

/-- The least choice above a family of boxes over the family of opens. -/
def least : ActiveBoxes L x := fun b =>
  { tuple := ⟨Nat.card (Sent d b), fun i => d.left.obj.box (sentEquiv d b i).1⟩
    mem := fun i => ⟨d.left.property _, openSet_le_iff.1 (d.hom.2.1 _ b (sentEquiv d b i).2)⟩
    disjoint := fun i j hne => by
      have h := d.hom.2.2 _ _ b (sentEquiv d b i).2 (sentEquiv d b j).2
        fun e => hne ((sentEquiv d b).injective (Subtype.ext e))
      exact Set.disjoint_left.2 fun y hy hy' =>
        Set.disjoint_left.1 h (show ULift.up y ∈ _ from hy) hy' }

/-- The place of a box in the least choice. -/
def leastIndex (a : Fin d.left.obj.card) : Option (Fin (tuple (least d)).card) :=
  if h : (d.hom.1 a).isSome then
    some (place (least d) ⟨(d.hom.1 a).get h, (sentEquiv d _).symm ⟨a, (Option.some_get h).symm⟩⟩)
  else none

/-- A box sent to a member is that box of the least choice. -/
theorem leastIndex_of_eq_some {a : Fin d.left.obj.card} {b : Fin x.card}
    (h : d.hom.1 a = some b) :
    leastIndex d a = some (place (least d) ⟨b, (sentEquiv d b).symm ⟨a, h⟩⟩) := by
  have hs : (d.hom.1 a).isSome := by rw [h]; rfl
  rw [leastIndex, dif_pos hs]
  obtain rfl : (d.hom.1 a).get hs = b := Option.get_of_mem hs h
  rfl

/-- A box sent to the base point has no place. -/
theorem leastIndex_of_eq_none {a : Fin d.left.obj.card} (h : d.hom.1 a = none) :
    leastIndex d a = none :=
  dif_neg (by simp [h])

/-- A family of boxes over the family of opens maps to its least choice. -/
def toLeast : d ⟶ (toComma L x).obj (least d) :=
  CostructuredArrow.homMk (ObjectProperty.homMk (⟨leastIndex d, fun a i h => by
      rcases ha : d.hom.1 a with _ | b
      · rw [leastIndex_of_eq_none d ha] at h; exact absurd h (Option.some_ne_none i).symm
      · rw [leastIndex_of_eq_some d ha] at h
        obtain rfl := Option.some_injective _ h
        show d.left.obj.box a ≤ (tuple (least d)).box _
        rw [box_place]
        show d.left.obj.box a ≤ d.left.obj.box (sentEquiv d b ((sentEquiv d b).symm ⟨a, ha⟩)).1
        rw [Equiv.apply_symm_apply],
    fun a a' i h h' hne => by
      rcases ha : d.hom.1 a with _ | b
      · rw [leastIndex_of_eq_none d ha] at h; exact absurd h (Option.some_ne_none i).symm
      rcases ha' : d.hom.1 a' with _ | b'
      · rw [leastIndex_of_eq_none d ha'] at h'; exact absurd h' (Option.some_ne_none i).symm
      rw [leastIndex_of_eq_some d ha] at h
      rw [leastIndex_of_eq_some d ha'] at h'
      have e := (place (least d)).injective
        ((Option.some_injective _ h).trans (Option.some_injective _ h').symm)
      obtain rfl : b = b' := congrArg Sigma.fst e
      exact absurd (congrArg Subtype.val ((sentEquiv d b).symm.injective
        (eq_of_heq (Sigma.mk.inj e).2))) hne⟩ : d.left.obj ⟶ tuple (least d)))
    (Subtype.ext (funext fun a => by
      show (leastIndex d a).bind _ = d.hom.1 a
      rcases ha : d.hom.1 a with _ | b
      · rw [leastIndex_of_eq_none d ha]; rfl
      · rw [leastIndex_of_eq_some d ha]
        exact congrArg some (congrArg Sigma.fst (Equiv.symm_apply_apply _ _))))

/-- A morphism to a choice sends each box to its member. -/
theorem exists_place_of_hom {s : ActiveBoxes L x} (f : d ⟶ (toComma L x).obj s)
    (a : Fin d.left.obj.card) :
    (f.left.hom.1 a).map (fun i => ((place s).symm i).1) = d.hom.1 a := by
  have h := congrFun (congrArg Subtype.val (CostructuredArrow.w f)) a
  exact Option.map_eq_bind.trans h

/-- The least choice is below every choice that the family maps to. -/
theorem least_le {s : ActiveBoxes L x} (f : d ⟶ (toComma L x).obj s) : least d ≤ s :=
  le_def.2 fun b i => by
    have ha := (sentEquiv d b i).2
    rw [← exists_place_of_hom d f] at ha
    obtain ⟨j, hj, hjb⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨⟨b', c⟩, rfl⟩ := (place s).surjective j
    simp only [Equiv.symm_apply_apply] at hjb
    subst hjb
    exact ⟨c, (f.left.hom.2.1 _ _ hj).trans_eq (box_place s ⟨b', c⟩)⟩

/-- The least choice is initial below the family of boxes. -/
def isInitialToLeast : IsInitial (StructuredArrow.mk (toLeast d)) :=
  IsInitial.ofUniqueHom
    (fun y => StructuredArrow.homMk (homOfLE (least_le d y.hom))
      (hom_ext (funext fun a => by
        have hw := exists_place_of_hom d y.hom a
        show (leastIndex d a).bind (fun i => some (indexMap _ i)) = y.hom.left.hom.1 a
        rcases ha : d.hom.1 a with _ | b
        · rw [ha] at hw
          rw [leastIndex_of_eq_none d ha, Option.map_eq_none_iff.1 hw]
          rfl
        · rw [ha] at hw
          obtain ⟨j, hj, hjb⟩ := Option.map_eq_some_iff.1 hw
          obtain ⟨⟨b', c⟩, rfl⟩ := (place y.right).surjective j
          simp only [Equiv.symm_apply_apply] at hjb
          subst hjb
          rw [leastIndex_of_eq_some d ha, hj]
          show some (indexMap _ (place (least d) _)) = _
          rw [indexMap_place]
          refine congrArg (fun i => some (place y.right ⟨b', i⟩)) (BoxesIn.index_eq _ ?_)
          show d.left.obj.box (sentEquiv d b' ((sentEquiv d b').symm ⟨a, ha⟩)).1 ≤ _
          rw [Equiv.apply_symm_apply]
          exact (y.hom.left.hom.2.1 _ _ hj).trans_eq (box_place y.right ⟨b', c⟩))))
    fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

/-- **The choices are final among the families of boxes over the family of opens.** -/
theorem isWeakEquivalence_structuredArrow_toComma :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow d (toComma L x)))) :=
  Canon.isWeakEquivalence_terminalFrom_nerve_of_isInitial (isInitialToLeast d)

end Least

end ActiveBoxes

end FactorizationHomology

end
