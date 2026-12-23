/-
The corners of a lifted triangulation at one cusp form a chain.
-/
import Canon.Lemmas.FareySet.Faces
import Canon.Lemmas.FareySet.SurfaceLift
import Mathlib.Order.WellFoundedSet

/-!
# The fan of corners at a cusp

Let `label` give an index to some pairs of points of a cyclically ordered set `C`, the lifts of
the edges of an ideal triangulation: pairs with an index do not cross, a pair crosses only
finitely many of them, and every other pair of distinct points crosses one.  The corners at a
cusp `v` are the triangles `v x y` of cusps, counterclockwise, whose three sides have an index.
Two corners `v x y` and `v y z` are adjacent: they lie on the two sides of the pair `{v, y}`.

This file shows that any two corners at `v` are joined by a chain of adjacent corners: between
two corners at `v` only finitely many pairs `{v, w}` have an index, and every one of them is a
side of a corner on each of its sides.  So the lifted faces around a cusp form a fan, and the
neighbourhoods of the cusp in the universal cover are connected.

## Main statements

* `FareySet.IdealTriangulation.reflTransGen_isCorner`: two corners at the same cusp are joined
  by a chain of adjacent corners.
-/

namespace FareySet

namespace IdealTriangulation

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

/-- The corners `v a.1 a.2` and `v b.1 b.2` at the cusp `v` are *adjacent*: the second side at
`v` of one is the first side at `v` of the other. -/
def CornerAdj (label : Sym2 C → Option ι) (v : C) (a b : C × C) : Prop :=
  IsCorner label v a.1 a.2 ∧ IsCorner label v b.1 b.2 ∧ (a.2 = b.1 ∨ b.2 = a.1)

/-- Adjacency of corners at a cusp is symmetric. -/
theorem CornerAdj.symm {v : C} {a b : C × C} (h : CornerAdj label v a b) :
    CornerAdj label v b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- A chain of adjacent corners can be run through backwards. -/
theorem reflTransGen_cornerAdj_symm {v : C} {a b : C × C}
    (h : Relation.ReflTransGen (CornerAdj label v) a b) :
    Relation.ReflTransGen (CornerAdj label v) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

variable (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
  (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
    ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)

include not_crosses finite_crosses exists_crosses

/-- Two corners at the cusp `v`, the first before the second counterclockwise from `v`, are
joined by a chain of adjacent corners. -/
theorem reflTransGen_isCorner_of_le {v x y x' y' : C} (h : IsCorner label v x y)
    (h' : IsCorner label v x' y')
    (hle : y = x' ∨ sbtw v y x') :
    Relation.ReflTransGen (CornerAdj label v) (x, y) (x', y') := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hvx := hbot x
  have hvy := hbot y
  have hvx' := hbot x'
  have hvy' := hbot y'
  have hxy : x < y := by
    have := h.1
    simp only [hL] at this
    grind
  have hxy' : x' < y' := by
    have := h'.1
    simp only [hL] at this
    grind
  have hvltx : v < x := by
    have := h.1
    simp only [hL] at this
    grind
  have hyx' : y ≤ x' := by
    rcases hle with rfl | hle
    · exact le_rfl
    · simp only [hL] at hle
      grind
  -- the cusps `w` between `y` and `x'` for which `{v, w}` has an index
  set W : Set C := {w | (label s(v, w)).isSome ∧ y ≤ w ∧ w ≤ x'} with hW
  have hWfin : W.Finite := by
    have hfin := finite_crosses s(x, y')
    refine Set.Finite.of_injOn (f := fun w => s(v, w))
      (t := {t : Sym2 C | (label t).isSome ∧ Crosses s(x, y') t}) ?_ ?_ hfin
    · rintro w ⟨hw, hyw, hwx'⟩
      refine ⟨hw, ?_⟩
      rw [crosses_iff]
      simp only [hL]
      have := hbot w
      grind
    · intro w _ w' _ e
      simp only [Sym2.eq_iff] at e
      rcases e with ⟨-, e⟩ | ⟨e1, e2⟩
      · exact e
      · exact e2.trans e1
  have hyW : y ∈ W := ⟨by rw [Sym2.eq_swap]; exact h.2.2.2, le_rfl, hyx'⟩
  have hx'W : x' ∈ W := ⟨h'.2.1, hyx', le_rfl⟩
  -- every such `w` is the last cusp of a corner joined to the first corner
  have key : ∀ w ∈ W, ∃ a, IsCorner label v a w ∧
      Relation.ReflTransGen (CornerAdj label v) (x, y) (a, w) := by
    intro w hw
    refine (hWfin.wellFoundedOn (r := (· < ·))).induction
      (P := fun w => ∃ a, IsCorner label v a w ∧
        Relation.ReflTransGen (CornerAdj label v) (x, y) (a, w)) hw fun w hw ih => ?_
    obtain ⟨hvw, hyw, hwx'⟩ := hw
    rcases hyw.eq_or_lt with rfl | hyw
    · exact ⟨x, h, Relation.ReflTransGen.refl⟩
    · have hsb : sbtw v y w := by
        simp only [hL]
        grind
      obtain ⟨z, hz, hvz, hzw⟩ := exists_face_of_label not_crosses finite_crosses exists_crosses
        hvw hsb
      have hc : IsCorner label v z w := ⟨hz, hvz, hzw, by rw [Sym2.eq_swap]; exact hvw⟩
      have hvz' := hbot z
      have hvw' := hbot w
      have hzw' : z < w := by
        simp only [hL] at hz
        grind
      have hyz : y ≤ z := by
        by_contra hcon
        have hcr := not_crosses _ _ hzw (by rw [Sym2.eq_swap]; exact h.2.2.2 :
          (label s(v, y)).isSome)
        rw [crosses_iff] at hcr
        simp only [hL] at hcr hz
        grind
      obtain ⟨a, ha, hchain⟩ := ih z ⟨hvz, hyz, le_trans hzw'.le hwx'⟩ hzw'
      exact ⟨z, hc, hchain.tail ⟨ha, hc, Or.inl rfl⟩⟩
  obtain ⟨a, ha, hchain⟩ := key x' hx'W
  exact hchain.tail ⟨ha, h', Or.inl rfl⟩

/-- **The corners at a cusp form a chain.**  In a labelling in which pairs with an index do not
cross, a pair crosses finitely many of them, and a pair of distinct cusps without index crosses
one, any two corners at the same cusp are joined by a chain of adjacent corners. -/
theorem reflTransGen_isCorner {v x y x' y' : C} (h : IsCorner label v x y)
    (h' : IsCorner label v x' y') :
    Relation.ReflTransGen (CornerAdj label v) (x, y) (x', y') := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hvx := hbot x
  have hvy := hbot y
  have hvx' := hbot x'
  have hvy' := hbot y'
  have h1 := h.1
  have h1' := h'.1
  simp only [hL] at h1 h1'
  rcases lt_trichotomy x x' with hlt | rfl | hgt
  · refine reflTransGen_isCorner_of_le not_crosses finite_crosses exists_crosses h h' ?_
    have hcr := not_crosses _ _ h.2.2.1 h'.2.1
    rw [crosses_iff] at hcr
    simp only [hL] at hcr ⊢
    grind
  · obtain rfl : y = y' := IsCorner.unique not_crosses h h'
    exact Relation.ReflTransGen.refl
  · refine reflTransGen_cornerAdj_symm
      (reflTransGen_isCorner_of_le not_crosses finite_crosses exists_crosses h' h ?_)
    have hcr := not_crosses _ _ h'.2.2.1 h.2.1
    rw [crosses_iff] at hcr
    simp only [hL] at hcr ⊢
    grind

end IdealTriangulation

end FareySet
