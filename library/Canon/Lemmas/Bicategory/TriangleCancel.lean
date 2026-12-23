/-
The last cell of a pasting over an object of a bicategory.
-/
import Canon.Lemmas.Bicategory.PushCancel

/-!
# The last cell of a pasting over an object of a bicategory

A pasting of 2-cells lies over an object `z` if its cells do so. If a pasting and all of its cells
but one lie over `z`, then so does the last cell.

* `CategoryTheory.Bicategory.TriangleComm.of_comp`,
  `CategoryTheory.Bicategory.TriangleComm.of_comp_left`: a part of a composite.
* `CategoryTheory.Bicategory.TriangleComm.of_whiskerRight`,
  `CategoryTheory.Bicategory.TriangleComm.of_whiskerLeft`: a 2-cell from its whiskerings.
* `CategoryTheory.Bicategory.TriangleComm.elim_comp`,
  `CategoryTheory.Bicategory.TriangleComm.elim_comp_right`: a part of a composite up to
  associativity.
-/

universe w v u

namespace CategoryTheory.Bicategory.TriangleComm

variable {B : Type u} [Bicategory.{w, v} B] {a b c z : B} {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z}
  {u u' u'' : a ⟶ b} {v : b ⟶ c} {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {n'' : u'' ≫ y ≅ x}

/-- The first of two composable 2-cells lies over `z` if the second and the composite do so. -/
theorem of_comp {t : u ⟶ u'} {t' : u' ⟶ u''} (h : TriangleComm n n'' (t ≫ t'))
    (h' : TriangleComm n' n'' t') : TriangleComm n n' t := by
  unfold TriangleComm at *
  rw [← h, ← h', comp_whiskerRight, Category.assoc]

/-- The second of two composable 2-cells lies over `z` if the first and the composite do so. -/
theorem of_comp_left {t : u ⟶ u'} [IsIso t] {t' : u' ⟶ u''} (h : TriangleComm n n'' (t ≫ t'))
    (h' : TriangleComm n n' t) : TriangleComm n' n'' t' := by
  unfold TriangleComm at *
  rw [← cancel_epi (t ▷ y), h', ← h, comp_whiskerRight, Category.assoc]

/-- The second of two 2-cells, for use with `apply`. -/
theorem elim {t : u ⟶ u'} {t' : u' ⟶ u''} [IsIso t] {P : Prop} (h : TriangleComm n n'' (t ≫ t'))
    (ht : TriangleComm n n' t) (k : TriangleComm n' n'' t' → P) : P :=
  k (of_comp_left h ht)

/-- The second of two 2-cells up to associativity, for use with `apply`. -/
theorem elim_comp {u₂ : a ⟶ b} {n₂ : u₂ ≫ y ≅ x} {t : u ⟶ u'} [BicategoricalCoherence u' u₂]
    {t' : u₂ ⟶ u''} [IsIso t] {P : Prop} (h : TriangleComm n n'' (t ⊗≫ t'))
    (ht : TriangleComm n n' t)
    (hc : TriangleComm n' n₂ (BicategoricalCoherence.iso (f := u') (g := u₂)).hom)
    (k : TriangleComm n₂ n'' t' → P) : P :=
  k (of_comp_left (of_comp_left h ht) hc)

/-- The first of two 2-cells up to associativity, for use with `apply`. -/
theorem elim_comp_right {u₂ : a ⟶ b} {n₂ : u₂ ≫ y ≅ x} {t : u ⟶ u'} [BicategoricalCoherence u' u₂]
    {t' : u₂ ⟶ u''} {P : Prop} (h : TriangleComm n n'' (t ⊗≫ t')) (ht : TriangleComm n₂ n'' t')
    (hc : TriangleComm n₂ n' (BicategoricalCoherence.iso (f := u') (g := u₂)).inv)
    (k : TriangleComm n n' t → P) : P :=
  k (of_comp h ((inv (t := (BicategoricalCoherence.iso (f := u') (g := u₂)).symm) hc).comp ht))

/-- A 2-cell lies over `z` if its whiskering on the right does so. -/
theorem of_whiskerRight {t : u ⟶ u'} {m : v ≫ w ≅ y}
    (h : TriangleComm (compTri n m) (compTri n' m) (t ▷ v)) : TriangleComm n n' t := by
  unfold TriangleComm at *
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom] at h
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, cancel_epi, cancel_epi] at h
  exact h

/-- A 2-cell lies over `z` if its whiskering on the left by an equivalence does so. -/
theorem of_whiskerLeft (hu : Bicategory.IsEquivalence u) {v' : b ⟶ c} {m : v ≫ w ≅ y}
    {m' : v' ≫ w ≅ y} {t : v ⟶ v'} (h : TriangleComm (compTri n m) (compTri n m') (u ◁ t)) :
    TriangleComm m m' t := by
  unfold TriangleComm at *
  refine hu.whiskerLeft_cancel ((cancel_mono n.hom).1 ?_)
  simpa [compTri] using h

end CategoryTheory.Bicategory.TriangleComm
