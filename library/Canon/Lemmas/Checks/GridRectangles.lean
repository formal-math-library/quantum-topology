/-
Rectangles that connect two states of a toroidal grid.
-/
import Canon.Grid.Rect
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.Circular

/-!
# Rectangles between two grid states

Two states of a toroidal grid are connected by exactly two rectangles when they agree along all but
two horizontal circles, and by none otherwise. The empty ones among them are the elements of
`Grid.EmptyRectB`.

## Main statements

* `Checks.GridRectangles.exists_emptyRect_iff`: the empty rectangles are the connecting ones
  without a point of the first state inside.
* `Checks.GridRectangles.card_connects`: there are exactly two connecting rectangles, or none.
-/

namespace Checks.GridRectangles

open Grid

variable {n : ℕ}

/-- The horizontal circles along which two grid states differ. -/
def differing (x y : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  {j | x.symm j ≠ y.symm j}

/-- The rectangle `r` connects `x` to `y`: the states agree along all but two horizontal circles,
and each horizontal side of `r`, in the direction of the boundary (the lower side from the left to
the right, the upper one from the right to the left), goes from a point of `x` to one of `y`. -/
def Connects (x y : Equiv.Perm (Fin n)) (r : RectB n) : Prop :=
  (differing x y).card = 2 ∧ (x r.left = r.bottom ∧ y r.right = r.bottom) ∧
    (x r.right = r.top ∧ y r.left = r.top)

instance (x y : Equiv.Perm (Fin n)) : DecidablePred (Connects x y) := fun _ => by
  unfold Connects; infer_instance

/-- The horizontal circles along which two states differ are the ones met by the first state on the
vertical circles where they differ. -/
theorem differing_eq_map (x y : Equiv.Perm (Fin n)) :
    differing x y = (x⁻¹ * y).support.map x.toEmbedding := by
  ext j
  obtain ⟨i, rfl⟩ := x.surjective j
  simp [differing, Equiv.eq_symm_apply, eq_comm]

/-- The open cyclic intervals of vertical or horizontal circles are those of the cyclic order. -/
theorem inOpenArc_iff_sbtw (a b i : Fin n) :
    InOpenArc a b i ↔ (LinearOrder.toCircularOrder (Fin n)).sbtw a i b := by
  change _ ↔ a < i ∧ i < b ∨ i < b ∧ b < a ∨ b < a ∧ a < i
  unfold InOpenArc
  tauto

/-- A rectangle is determined by its four sides. -/
theorem eq_of_sides {r s : RectB n} (hl : r.left = s.left) (hr : r.right = s.right)
    (hb : r.bottom = s.bottom) (ht : r.top = s.top) : r = s := by
  cases r
  cases s
  simp_all

/-- The vertical circles along which two states differ are the two sides of any rectangle that
connects them. -/
theorem Connects.support_eq {x y : Equiv.Perm (Fin n)} {r : RectB n} (h : Connects x y r) :
    (x⁻¹ * y).support = {r.left, r.right} := by
  obtain ⟨hc, ⟨hl, hr'⟩, hr, hl'⟩ := h
  rw [differing_eq_map, Finset.card_map] at hc
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Equiv.Perm.mem_support,
      Equiv.Perm.mul_apply, ne_eq, Equiv.Perm.inv_eq_iff_eq, hl, hl', hr, hr']
    exact ⟨r.bottom_ne_top.symm, r.bottom_ne_top⟩
  · rw [hc, Finset.card_pair r.left_ne_right]

/-- **Empty rectangles.** A rectangle is an empty rectangle from `x` to `y` exactly when it connects
`x` to `y` and no point of `x` lies in its interior. -/
theorem exists_emptyRect_iff (x y : Equiv.Perm (Fin n)) (r : RectB n) :
    (∃ e : EmptyRectB n, e.src = x ∧ e.tgt = y ∧ e.rect = r) ↔
      Connects x y r ∧
        ∀ i, InOpenArc r.left r.right i → ¬InOpenArc r.bottom r.top (x i) := by
  constructor
  · rintro ⟨e, rfl, rfl, rfl⟩
    have hs : (e.src⁻¹ * e.tgt).support = {e.rect.left, e.rect.right} := by
      ext i
      simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, ne_eq, Equiv.Perm.inv_eq_iff_eq,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ?_, ?_⟩
      · by_contra hi
        rw [not_or] at hi
        exact h (e.agree i hi.1 hi.2)
      · rintro (rfl | rfl)
        · rw [e.tgt_left, e.src_left]
          exact e.rect.bottom_ne_top.symm
        · rw [e.tgt_right, e.src_right]
          exact e.rect.bottom_ne_top
    exact ⟨⟨by rw [differing_eq_map, Finset.card_map, hs, Finset.card_pair e.rect.left_ne_right],
      ⟨e.src_left, e.tgt_right⟩, e.src_right, e.tgt_left⟩, e.empty⟩
  · rintro ⟨h, he⟩
    refine ⟨⟨x, y, r, h.2.1.1, h.2.2.1, h.2.2.2, h.2.1.2, fun i hl hr => ?_, he⟩, rfl, rfl, rfl⟩
    have hi : i ∉ (x⁻¹ * y).support := by simp [h.support_eq, hl, hr]
    rwa [Equiv.Perm.notMem_support, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hi

/-- **The number of connecting rectangles.** Two states that agree along all but two horizontal
circles are connected by exactly two rectangles, any other two by none. -/
theorem card_connects (x y : Equiv.Perm (Fin n)) :
    Fintype.card {r // Connects x y r} = if (differing x y).card = 2 then 2 else 0 := by
  split_ifs with h
  · have hs : (x⁻¹ * y).support.card = 2 := by rwa [differing_eq_map, Finset.card_map] at h
    have key : Fintype.card {r // Connects x y r} = Fintype.card (x⁻¹ * y).support := by
      refine Fintype.card_of_bijective
        (f := fun r => ⟨r.1.left, by simp [r.2.support_eq]⟩) ⟨fun r s hrs => ?_, fun i => ?_⟩
      · have hl : r.1.left = s.1.left := congrArg Subtype.val hrs
        have hr : r.1.right = s.1.right := by
          have : r.1.right ∈ ({s.1.left, s.1.right} : Finset (Fin n)) := by
            rw [← s.2.support_eq, r.2.support_eq]; simp
          simpa [← hl, r.1.left_ne_right.symm] using this
        exact Subtype.ext (eq_of_sides hl hr (by rw [← r.2.2.1.1, ← s.2.2.1.1, hl])
          (by rw [← r.2.2.2.1, ← s.2.2.2.1, hr]))
      · obtain ⟨i, hi⟩ := i
        obtain ⟨a, b, hab, hx⟩ := Equiv.Perm.card_support_eq_two.1 hs
        have hy : y = x * Equiv.swap a b := by rw [← hx, mul_inv_cancel_left]
        rw [hx, Equiv.Perm.support_swap hab] at hi
        have hya : y a = x b := by simp [hy]
        have hyb : y b = x a := by simp [hy]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨⟨⟨i, b, x i, x b, hab, x.injective.ne hab⟩, h, ⟨rfl, hyb⟩, rfl, hya⟩, rfl⟩
        · obtain rfl := Finset.mem_singleton.1 hi
          exact ⟨⟨⟨i, a, x i, x a, hab.symm, x.injective.ne hab.symm⟩, h, ⟨rfl, hya⟩, rfl, hyb⟩,
            rfl⟩
    rw [key, Fintype.card_coe, hs]
  · exact Fintype.card_eq_zero_iff.2 ⟨fun r => h r.2.1⟩

end Checks.GridRectangles
