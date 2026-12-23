/-
The circle in the dotted cobordisms modulo the local relations: the disks bounded by it and the
relations between them.
-/
import Canon.BarNatan.DottedKob
import Canon.BarNatan.ElementaryCobordism
import Canon.Lemmas.BarNatan.DottedRepresentable

/-!
# The disks bounded by a circle

In the category `BarNatan.Cob3Dotl R 0` of dotted cobordisms modulo the local relations, the
disk bounded by the circle `○`, without a dot and with one dot, gives two morphisms from `○` to
the empty smoothing `∅` and two morphisms from `∅` to `○`.  By the relations of the sphere, of
the dotted sphere, of the two dots and of neck cutting

* the disk atop the dotted disk and the dotted disk atop the disk are the identity of `∅`,
* the disk atop the disk and the dotted disk atop the dotted disk are zero,
* the identity of `○` is the sum of the two ways of placing a disk below a disk with a dot on
  one of the two.

So the circle is the direct sum of two copies of the empty smoothing in `Cob3Dotl R 0`.  A disk
has degree `1` and a dotted disk has degree `-1`.
-/

open CategoryTheory

namespace BarNatan

namespace DottedCobordism

/-- The disk bounded by the circle with `d` dots, as a dotted cobordism from the circle to the
empty smoothing. -/
def cap (d : ℕ) : DottedCobordism (Smoothing.circles 1) (Smoothing.circles 0) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The disk bounded by the circle with `d` dots, as a dotted cobordism from the empty smoothing
to the circle. -/
def cup (d : ℕ) : DottedCobordism (Smoothing.circles 0) (Smoothing.circles 1) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The dotted cobordism from the circle with two further loops to the circle made of two tubes:
one joins the circle at the bottom to the first new loop, the other joins the second new loop to
the circle at the top.  Capping the two new loops by a tube gives the tube over the circle. -/
def uTurn : DottedCobordism ((Smoothing.circles 1).addLoops 2) (Smoothing.circles 1) where
  rel := Setoid.ker (Sum.elim (fun i => i.elim0)
    (Sum.elim (Sum.elim (fun _ => (0 : Fin 2)) ![0, 1]) fun _ => 1))
  decRel := fun _ _ => inferInstanceAs (Decidable (_ = _))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The disk without dots from the circle to the empty smoothing has degree `1`. -/
theorem deg_cap_zero : (cap 0).deg = 1 := by decide

/-- The disk with one dot from the circle to the empty smoothing has degree `-1`. -/
theorem deg_cap_one : (cap 1).deg = -1 := by decide

/-- The disk without dots from the empty smoothing to the circle has degree `1`. -/
theorem deg_cup_zero : (cup 0).deg = 1 := by decide

/-- The disk with one dot from the empty smoothing to the circle has degree `-1`. -/
theorem deg_cup_one : (cup 1).deg = -1 := by decide

end DottedCobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R]

open DottedCobordism

/-- The dotted disk atop the disk is the identity of the empty smoothing: a sphere with one dot
may be removed. -/
theorem homMk_cup_zero_comp_homMk_cap_one :
    Cob3Dotl.homMk R (cup 0) ≫ Cob3Dotl.homMk R (cap 1) =
      𝟙 (Cob3Dotl.of R (Smoothing.circles 0)) := by
  have h : (cup 0).comp (cap 1) = (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 1 := by
    decide
  rw [Cob3Dotl.homMk_comp, h, Cob3Dotl.homMk_addClosed_zero_one, Cob3Dotl.homMk_id]

/-- The disk atop the dotted disk is the identity of the empty smoothing: a sphere with one dot
may be removed. -/
theorem homMk_cup_one_comp_homMk_cap_zero :
    Cob3Dotl.homMk R (cup 1) ≫ Cob3Dotl.homMk R (cap 0) =
      𝟙 (Cob3Dotl.of R (Smoothing.circles 0)) := by
  have h : (cup 1).comp (cap 0) = (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 1 := by
    decide
  rw [Cob3Dotl.homMk_comp, h, Cob3Dotl.homMk_addClosed_zero_one, Cob3Dotl.homMk_id]

/-- The disk atop the disk is zero: it is a sphere without dots. -/
theorem homMk_cup_zero_comp_homMk_cap_zero :
    Cob3Dotl.homMk R (cup 0) ≫ Cob3Dotl.homMk R (cap 0) = 0 := by
  have h : ((0, 0) : ℕ × ℕ) ∈ ((cup 0).comp (cap 0)).closed := by decide
  rw [Cob3Dotl.homMk_comp]
  exact Cob3Dotl.homMk_eq_zero_of_sphere R _ h

/-- The dotted disk atop the dotted disk is zero: it is a sphere with two dots. -/
theorem homMk_cup_one_comp_homMk_cap_one :
    Cob3Dotl.homMk R (cup 1) ≫ Cob3Dotl.homMk R (cap 1) = 0 := by
  have h : ((0, 2) : ℕ × ℕ) ∈ ((cup 1).comp (cap 1)).closed := by decide
  rw [Cob3Dotl.homMk_comp]
  exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R _ _ h le_rfl

/-- Neck cutting on the tube over the circle: the identity of the circle is the sum of the two
ways of placing a disk below a disk, with a dot on the lower or on the upper one. -/
theorem homMk_cap_comp_homMk_cup_add :
    Cob3Dotl.homMk R (cap 1) ≫ Cob3Dotl.homMk R (cup 0) +
        Cob3Dotl.homMk R (cap 0) ≫ Cob3Dotl.homMk R (cup 1) =
      𝟙 (Cob3Dotl.of R (Smoothing.circles 1)) := by
  have h := Cob3Dotl.homMk_neck_comp R uTurn
  have h0 : (DottedCobordism.neck (Smoothing.circles 1)).comp uTurn =
      DottedCobordism.id (Smoothing.circles 1) := by
    decide
  have h1 : (DottedCobordism.caps (Smoothing.circles 1) ![1, 0]).comp uTurn =
      (cap 1).comp (cup 0) := by
    decide
  have h2 : (DottedCobordism.caps (Smoothing.circles 1) ![0, 1]).comp uTurn =
      (cap 0).comp (cup 1) := by
    decide
  rw [h0, h1, h2, Cob3Dotl.homMk_id, ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp] at h
  exact h.symm

/-- Over a ring that is not zero, the disk without dots bounded by the circle is not zero. -/
theorem homMk_cup_ne_zero [Nontrivial R] : Cob3Dotl.homMk R (cup 0) ≠ 0 := fun h =>
  Cob3Dotl.id_ne_zero R (Smoothing.circles 0) (by
    rw [← homMk_cup_zero_comp_homMk_cap_one, h, Limits.zero_comp])

end Cob3Dotl

end BarNatan
