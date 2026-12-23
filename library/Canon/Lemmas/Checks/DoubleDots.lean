/-
The double dot relation in Wehrli's category of dotted cobordisms.
-/
import Canon.Lemmas.StatementNotions.Mutation.DiskSpan

/-!
# The double dot relation

In `KhovanovB.Wehrli.CobEll` two dots on one component may be removed at the cost of a sphere with
three dots beside the cobordism.  The relation follows from the three relations that define the
category: a tube cuts a small sphere with two dots off the component.

## Main results

* `Checks.DoubleDots.homMk_addDots`: neck cutting of a small sphere with dots.
* `Checks.DoubleDots.homMk_addDots_two`: the relation for a component with boundary.
* `Checks.DoubleDots.homMk_addClosed_add_two`: the relation for a component without boundary.
-/

open CategoryTheory BarNatan Finset
open BarNatan.Cobordism (oldPort newPort portExt)

namespace Checks.DoubleDots

variable {k : ℕ} {O O' : Smoothing k}

/-- The dotted cobordism `C` with `d` more dots on the component through the port `x`. -/
def addDots (C : DottedCobordism O O') (x : Port O O') (d : ℕ) : DottedCobordism O O' :=
  { C with
    dots := fun y => C.dots y + if C.rel.r x y then d else 0
    dots_congr := fun y z h => by
      have hiff : C.rel.r x y ↔ C.rel.r x z :=
        ⟨fun h' => C.rel.trans h' h, fun h' => C.rel.trans h' (C.rel.symm h)⟩
      rw [C.dots_congr y z h, if_congr hiff rfl rfl] }

/-- The names of the pieces of `withBubble`: the components of `C` and the new disk. -/
def bubbleLabel (C : DottedCobordism O O') (x : Port O O') :
    Port (O.addLoops 2) O' → Option (Finset (Port O O')) :=
  portExt (fun y => some (C.toCobordism.cls y)) ![some (C.toCobordism.cls x), none]

/-- Two ports have the same class exactly when they lie on one component. -/
theorem cls_eq_iff (C : DottedCobordism O O') (x y : Port O O') :
    C.toCobordism.cls x = C.toCobordism.cls y ↔ C.rel.r x y :=
  ⟨fun h => C.rel.symm ((Cobordism.mem_cls _).1 ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h)),
    fun h => C.toCobordism.cls_eq_of_rel h⟩

/-- A function on the pieces of `withBubble` that is constant on the components of `C`. -/
theorem portExt_congr (C : DottedCobordism O O') (x : Port O O') {f : Port O O' → ℕ} (e : ℕ)
    (hf : ∀ y z, C.rel.r y z → f y = f z) (p q : Port (O.addLoops 2) O')
    (h : bubbleLabel C x p = bubbleLabel C x q) :
    portExt f ![f x, e] p = portExt f ![f x, e] q := by
  unfold bubbleLabel at h
  rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases Cobordism.exists_oldPort_or_newPort q with ⟨z, rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort] at h ⊢
  · exact hf y z ((cls_eq_iff C y z).1 (Option.some.inj h))
  · fin_cases j'
    · exact hf y x ((cls_eq_iff C y x).1 (Option.some.inj h))
    · exact absurd h (by simp)
  · fin_cases j
    · exact hf x z ((cls_eq_iff C x z).1 (Option.some.inj h))
    · exact absurd h (by simp)
  · fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by simp)

/-- The dotted cobordism `C` with two further loops in its bottom boundary: the first bounds a
hole in the component through `x`, the second a disk with `d` dots. -/
def withBubble (C : DottedCobordism O O') (x : Port O O') (d : ℕ) :
    DottedCobordism (O.addLoops 2) O' where
  rel := Setoid.ker (bubbleLabel C x)
  decRel := fun p q => inferInstanceAs (Decidable (bubbleLabel C x p = bubbleLabel C x q))
  rel_pair := fun i => congrArg some (C.toCobordism.cls_eq_of_rel (C.rel_pair i))
  rel_pair' := fun i => congrArg some (C.toCobordism.cls_eq_of_rel (C.rel_pair' i))
  genus := portExt C.genus ![C.genus x, 0]
  genus_congr := fun p q h => portExt_congr C x 0 C.genus_congr p q h
  dots := portExt C.dots ![C.dots x, d]
  dots_congr := fun p q h => portExt_congr C x d C.dots_congr p q h
  closed := C.closed

variable (C : DottedCobordism O O') (x : Port O O') (d : ℕ)

/-- The old ports are connected in `withBubble` exactly as in `C`. -/
theorem withBubble_rel_old (y z : Port O O') :
    (withBubble C x d).rel.r (oldPort 2 y) (oldPort 2 z) ↔ C.rel.r y z := by
  change bubbleLabel C x (oldPort 2 y) = bubbleLabel C x (oldPort 2 z) ↔ _
  unfold bubbleLabel
  rw [Cobordism.portExt_oldPort, Cobordism.portExt_oldPort, Option.some.injEq, cls_eq_iff]

/-- The first new loop lies on the component of `x`. -/
theorem withBubble_rel_zero (y : Port O O') :
    (withBubble C x d).rel.r (newPort O O' 0) (oldPort 2 y) ↔ C.rel.r x y := by
  change bubbleLabel C x (newPort O O' 0) = bubbleLabel C x (oldPort 2 y) ↔ _
  unfold bubbleLabel
  rw [Cobordism.portExt_oldPort, Cobordism.portExt_newPort]
  exact (Option.some.injEq _ _).to_iff.trans (cls_eq_iff C x y)

/-- The second new loop is on no component of `C`. -/
theorem withBubble_not_rel_one (y : Port O O') :
    ¬ (withBubble C x d).rel.r (newPort O O' 1) (oldPort 2 y) := by
  change ¬ bubbleLabel C x (newPort O O' 1) = bubbleLabel C x (oldPort 2 y)
  unfold bubbleLabel
  rw [Cobordism.portExt_oldPort, Cobordism.portExt_newPort]
  exact fun h => absurd h (by simp)

/-- The two new loops lie on different components. -/
theorem withBubble_not_rel_new :
    ¬ (withBubble C x d).rel.r (newPort O O' 0) (newPort O O' 1) := by
  change ¬ bubbleLabel C x (newPort O O' 0) = bubbleLabel C x (newPort O O' 1)
  unfold bubbleLabel
  rw [Cobordism.portExt_newPort, Cobordism.portExt_newPort]
  exact fun h => absurd h (by simp)

/-- The old ports on a component that contains one of the new loops are those on the component of
`x`. -/
theorem withBubble_onNeck (y : Port O O') :
    (withBubble C x d).toCobordism.OnNeck (oldPort 2 y) ↔ C.rel.r x y :=
  ⟨fun h => h.elim (withBubble_rel_zero C x d y).1
    fun h' => absurd h' (withBubble_not_rel_one C x d y),
    fun h => Or.inl ((withBubble_rel_zero C x d y).2 h)⟩

/-- A tube between the hole and the disk: the dots of the disk come to the component. -/
theorem neckOff_withBubble : (withBubble C x d).neckOff = addDots C x d := by
  have hno := withBubble_not_rel_new C x d
  refine DottedCobordism.ext' (fun y z => ?_) (fun y => ?_) (fun y => ?_) ?_
  · change (withBubble C x d).rel.r (oldPort 2 y) (oldPort 2 z) ∨
      ((withBubble C x d).toCobordism.OnNeck (oldPort 2 y) ∧
        (withBubble C x d).toCobordism.OnNeck (oldPort 2 z)) ↔ C.rel.r y z
    rw [withBubble_rel_old, withBubble_onNeck, withBubble_onNeck]
    exact ⟨fun h => h.elim id fun h' => C.rel.trans (C.rel.symm h'.1) h'.2, Or.inl⟩
  · change (if (withBubble C x d).toCobordism.OnNeck (oldPort 2 y) then
      C.genus x + (if (withBubble C x d).rel.r (newPort O O' 0) (newPort O O' 1) then 1 else 0)
      else portExt C.genus ![C.genus x, 0] (oldPort 2 y)) = C.genus y
    rw [if_neg hno, Cobordism.portExt_oldPort, add_zero]
    split_ifs with h
    · exact C.genus_congr _ _ ((withBubble_onNeck C x d y).1 h)
    · rfl
  · change (if (withBubble C x d).toCobordism.OnNeck (oldPort 2 y) then
      C.dots x + (if (withBubble C x d).rel.r (newPort O O' 0) (newPort O O' 1) then 0 else d)
      else portExt C.dots ![C.dots x, d] (oldPort 2 y)) =
        C.dots y + if C.rel.r x y then d else 0
    rw [if_neg hno, Cobordism.portExt_oldPort, if_congr (withBubble_onNeck C x d y) rfl rfl]
    split_ifs with h
    · rw [C.dots_congr _ _ h]
    · rfl
  · change C.closed + (if ∀ y, ¬ (withBubble C x d).toCobordism.OnNeck (oldPort 2 y) then _
      else 0) = C.closed
    rw [if_neg fun h => h x ((withBubble_onNeck C x d x).2 (C.rel.refl x)), add_zero]

/-- Two disks in place of the tube: dots come to the component, and the disk becomes a sphere. -/
theorem capOff_withBubble (e : Fin 2 → ℕ) :
    (withBubble C x d).capOff e = (addDots C x (e 0)).addClosed 0 (d + e 1) := by
  refine DottedCobordism.ext' (fun y z => withBubble_rel_old C x d y z)
    (fun y => Cobordism.portExt_oldPort _ _ y) (fun y => ?_) ?_
  · change portExt C.dots ![C.dots x, d] (oldPort 2 y) + _ =
      C.dots y + if C.rel.r x y then e 0 else 0
    rw [Cobordism.portExt_oldPort]
    congr 1
    have hmem : ∀ j : Fin 2, newPort O O' j ∈ (withBubble C x d).toCobordism.cls (oldPort 2 y) ↔
        j = 0 ∧ C.rel.r x y := by
      intro j
      rw [Cobordism.mem_cls]
      fin_cases j
      · exact ⟨fun h => ⟨rfl, (withBubble_rel_zero C x d y).1 ((withBubble C x d).rel.symm h)⟩,
          fun h => (withBubble C x d).rel.symm ((withBubble_rel_zero C x d y).2 h.2)⟩
      · exact ⟨fun h => absurd ((withBubble C x d).rel.symm h) (withBubble_not_rel_one C x d y),
          fun h => absurd h.1 (by decide)⟩
    rw [Finset.sum_filter, Fin.sum_univ_two, if_congr (hmem 0) rfl rfl, if_congr (hmem 1) rfl rfl]
    simp
  · have hfil : ((univ.image (withBubble C x d).toCobordism.cls).filter
        fun K => ∀ y, oldPort 2 y ∉ K) = {(withBubble C x d).toCobordism.cls (newPort O O' 1)} := by
      ext K
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
        · exact absurd ((Cobordism.mem_cls _).2 ((withBubble C x d).rel.refl _)) (hp y)
        · fin_cases j
          · exact absurd ((Cobordism.mem_cls _).2
              ((withBubble_rel_zero C x d x).2 (C.rel.refl x))) (hp x)
          · rfl
      · rintro rfl
        exact ⟨⟨_, rfl⟩, fun y hy => withBubble_not_rel_one C x d y ((Cobordism.mem_cls _).1 hy)⟩
    have hnew : (univ.filter fun j : Fin 2 => newPort O O' j ∈
        (withBubble C x d).toCobordism.cls (newPort O O' 1)) = {1} := by
      ext j
      rw [mem_filter, Cobordism.mem_cls, mem_singleton]
      fin_cases j
      · exact ⟨fun h => absurd ((withBubble C x d).rel.symm h.2) (withBubble_not_rel_new C x d),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ => ⟨mem_univ _, (withBubble C x d).rel.refl _⟩⟩
    change C.closed + Multiset.map _ (Finset.val _) = (0, d + e 1) ::ₘ C.closed
    rw [hfil, add_comm]
    change Multiset.map _ {_} + C.closed = _
    rw [Multiset.map_singleton, Multiset.singleton_add, hnew, sum_singleton,
      DottedCobordism.sup_dots_cls]
    have hg : ((withBubble C x d).toCobordism.cls (newPort O O' 1)).sup (withBubble C x d).genus =
        0 := Cobordism.sup_genus_cls (withBubble C x d).toCobordism (newPort O O' 1)
    rw [hg]
    rfl

open KhovanovB.Wehrli

/-- **A small sphere with dots is cut off**: `d` dots on a component are one dot there beside a
sphere with `d` dots, plus a sphere with `d + 1` dots. -/
theorem homMk_addDots :
    CobEll.homMk (addDots C x d) =
      CobEll.homMk ((addDots C x 1).addClosed 0 d) + CobEll.homMk (C.addClosed 0 (d + 1)) := by
  have h0 : addDots C x 0 = C :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl)
      (fun y => by show C.dots y + (if C.rel.r x y then 0 else 0) = C.dots y; simp) rfl
  have h := CobEll.homMk_neckOff (withBubble C x d)
  rw [neckOff_withBubble, capOff_withBubble, capOff_withBubble] at h
  simpa [h0] using h

/-- A sphere with two dots kills a cobordism with boundary. -/
theorem homMk_addClosed_zero_two (y : Port O O') : CobEll.homMk (C.addClosed 0 2) = 0 := by
  have h := homMk_addDots C y 1
  rw [CobEll.homMk_addClosed_zero_one] at h
  exact left_eq_add.1 h

/-- **The double dot relation**: two dots on a component with boundary may be removed at the cost of
a sphere with three dots. -/
theorem homMk_addDots_two :
    CobEll.homMk (addDots C x 2) = CobEll.homMk (C.addClosed 0 3) := by
  rw [homMk_addDots, homMk_addClosed_zero_two _ x, zero_add]

/-- The order in which two closed components are added does not matter. -/
theorem addClosed_comm (g g' d' : ℕ) :
    (C.addClosed g d).addClosed g' d' = (C.addClosed g' d').addClosed g d :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)
    (Multiset.cons_swap _ _ _)

/-- Adding `d` dots and then `e` dots to a component adds `d + e` dots. -/
theorem addDots_addDots (e : ℕ) : addDots (addDots C x d) x e = addDots C x (d + e) :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun y => by
    show C.dots y + (if C.rel.r x y then d else 0) + (if C.rel.r x y then e else 0) =
      C.dots y + if C.rel.r x y then d + e else 0
    split_ifs <;> omega) rfl

/-- **The double dot relation on a component without boundary** of a cobordism that has a
boundary. -/
theorem homMk_addClosed_add_two (g : ℕ) (y : Port O O') :
    CobEll.homMk (C.addClosed g (d + 2)) = CobEll.homMk ((C.addClosed g d).addClosed 0 3) := by
  rcases g with _ | g
  · induction d generalizing C with
    | zero =>
      rw [homMk_addClosed_zero_two C y, addClosed_comm]
      exact (CobEll.homMk_eq_zero_of_sphere _ (Multiset.mem_cons_self _ _)).symm
    | succ d ih =>
      have h1 := homMk_addDots C y (d + 2)
      rw [ih, ← addDots_addDots, homMk_addDots_two] at h1
      have h2 := homMk_addDots (C.addClosed 0 3) y d
      rw [addClosed_comm _ (d + 1)]
      have h3 := h1.symm.trans h2
      rw [show addDots (C.addClosed 0 3) y 1 = (addDots C y 1).addClosed 0 3 from rfl,
        addClosed_comm _ 3] at h3
      exact add_left_cancel h3
  · rw [CobEll.homMk_addClosed_succ, addClosed_comm, CobEll.homMk_addClosed_succ]

end Checks.DoubleDots
