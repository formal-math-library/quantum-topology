/-
A morphism from the unit to the unit cut open at a point of one of its lines.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.Lasso

/-!
# Cutting open at a point

In a braided category let `L` lead from the unit to a line `x ⊗ (a ⊗ y)` and `H` from it to the
unit, and let `e` pair `b` with `a`.  The strand at the point `a` is cut and both ends are led
over `x` down to the bottom left.  The file says how the result changes when the point moves along
its strand: not at all beside a piece or through a crossing, and by a half turn of the two ends at
a turning point.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.cutOpen_slide_left`, `BorderedKnot.cutOpen_slide_right`: beside a piece.
* `BorderedKnot.cutOpen_crossing`, `BorderedKnot.cutOpen_crossing'`: through a crossing.
* `BorderedKnot.cutOpen_cup`, `BorderedKnot.cutOpen_cap`: at a turning point.
-/

open CategoryTheory MonoidalCategory

namespace BorderedKnot

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The morphism cut open at the point `a` of the line `x ⊗ (a ⊗ y)`, both ends led over `x`. -/
def cutOpen {a b : C} (e : b ⊗ a ⟶ 𝟙_ C) {x y : C} (L : 𝟙_ C ⟶ x ⊗ (a ⊗ y))
    (H : x ⊗ (a ⊗ y) ⟶ 𝟙_ C) : a ⊗ b ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ (a ⊗ y) ⊗≫ x ◁ (a ◁ e) ▷ y ⊗≫ H

variable {a b : C} (e : b ⊗ a ⟶ 𝟙_ C) {x x' y y' q : C}

/-- A piece to the left of the point may be passed. -/
theorem cutOpen_slide_left (L : 𝟙_ C ⟶ x ⊗ (a ⊗ y)) (f : x ⟶ x') (H : x' ⊗ (a ⊗ y) ⟶ 𝟙_ C) :
    cutOpen e (L ≫ f ▷ (a ⊗ y)) H = cutOpen e L (f ▷ (a ⊗ y) ≫ H) := by
  unfold cutOpen
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫
        ((a ⊗ b) ◁ f ≫ (β_ (a ⊗ b) x').hom) ▷ (a ⊗ y) ⊗≫ x' ◁ (a ◁ e) ▷ y ⊗≫ H := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ (a ⊗ y) ⊗≫
        (f ▷ ((a ⊗ b) ⊗ a) ≫ x' ◁ (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a)) ▷ y ⊗≫ H := by
      rw [BraidedCategory.braiding_naturality_right]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A piece to the right of the point may be passed. -/
theorem cutOpen_slide_right (L : 𝟙_ C ⟶ x ⊗ (a ⊗ y)) (f : y ⟶ y') (H : x ⊗ (a ⊗ y') ⟶ 𝟙_ C) :
    cutOpen e (L ≫ x ◁ a ◁ f) H = cutOpen e L (x ◁ a ◁ f ≫ H) := by
  unfold cutOpen
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫
        ((((a ⊗ b) ⊗ x) ⊗ a) ◁ f ≫
          ((β_ (a ⊗ b) x).hom ▷ a ⊗≫ x ◁ (a ◁ e) ⊗≫ 𝟙 (x ⊗ a)) ▷ y') ⊗≫ H := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

section Lasso

variable [RightRigidCategory C] (t : ∀ X : C, X ⟶ X)
  (hnat : ∀ {X Y : C} (g : X ⟶ Y), g ≫ t Y = t X ≫ g) (hone : t (𝟙_ C) = 𝟙 (𝟙_ C))
  (htensor : ∀ X Y : C, t (X ⊗ Y) = Pivotal.monodromy X Y ≫ (t X ⊗ₘ t Y))
  (hdual : ∀ X : C, rightAdjointMate (t X) = t Xᘁ)

include hnat hone htensor hdual

/-- The ends may be led under `x` as well. -/
theorem cutOpen_eq_under [∀ X, IsIso (t X)] (L : 𝟙_ C ⟶ x ⊗ (a ⊗ y))
    (H : x ⊗ (a ⊗ y) ⟶ 𝟙_ C) : cutOpen e L H =
      𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ x (a ⊗ b)).inv ▷ (a ⊗ y) ⊗≫ x ◁ (a ◁ e) ▷ y ⊗≫ H := by
  have h := braiding_lasso t hnat hone htensor hdual (a ⊗ b) x (a ⊗ y) L
    (𝟙 ((x ⊗ (a ⊗ b)) ⊗ (a ⊗ y)) ⊗≫ x ◁ (a ◁ e) ▷ y ⊗≫ H)
  unfold cutOpen
  refine Eq.trans ?_ (h.trans ?_) <;> monoidal

/-- The point passes under a strand. -/
theorem cutOpen_crossing' [∀ X, IsIso (t X)] (L : 𝟙_ C ⟶ x ⊗ (a ⊗ q ⊗ y))
    (H : (x ⊗ q) ⊗ (a ⊗ y) ⟶ 𝟙_ C) :
    cutOpen e (L ⊗≫ x ◁ (β_ q a).inv ▷ y ⊗≫ 𝟙 _) H =
      cutOpen e L (𝟙 _ ⊗≫ x ◁ (β_ q a).inv ▷ y ⊗≫ H) := by
  rw [cutOpen_eq_under e t hnat hone htensor hdual, cutOpen_eq_under e t hnat hone htensor hdual,
    BraidedCategory.braiding_tensor_left_inv]
  have key : 𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ⊗ b) ◁ (β_ q a).inv ⊗≫ (β_ q (a ⊗ b)).inv ▷ a ⊗≫
      q ◁ (a ◁ e) ⊗≫ 𝟙 (q ⊗ a) =
      (𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ◁ e) ▷ q ⊗≫ (β_ q a).inv) := by
    have h : (β_ q ((a ⊗ b) ⊗ a)).inv ≫ q ◁ (𝟙 _ ⊗≫ a ◁ e ⊗≫ 𝟙 a) =
        (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) ▷ q ≫ (β_ q a).inv := by
      rw [← BraidedCategory.braiding_inv_naturality_left]
    rw [BraidedCategory.braiding_tensor_right_inv] at h
    calc _ = 𝟙 _ ⊗≫ ((α_ (a ⊗ b) a q).hom ≫ (a ⊗ b) ◁ (β_ q a).inv ≫ (α_ (a ⊗ b) q a).inv ≫
          (β_ q (a ⊗ b)).inv ▷ a ≫ (α_ q (a ⊗ b) a).hom) ≫
            q ◁ (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) ▷ q ≫ (β_ q a).inv := by
        rw [← h]
      _ = _ := by monoidal
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (((a ⊗ b) ⊗ x) ◁ ((β_ q a).inv ▷ y) ≫
          (β_ x (a ⊗ b)).inv ▷ ((q ⊗ a) ⊗ y)) ⊗≫
        x ◁ (𝟙 ((a ⊗ b) ⊗ q ⊗ a) ⊗≫ (β_ q (a ⊗ b)).inv ▷ a ⊗≫ q ◁ (a ◁ e) ⊗≫
          𝟙 (q ⊗ a)) ▷ y ⊗≫ H := by
        monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ x (a ⊗ b)).inv ▷ ((a ⊗ q) ⊗ y) ⊗≫
        x ◁ (𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ⊗ b) ◁ (β_ q a).inv ⊗≫ (β_ q (a ⊗ b)).inv ▷ a ⊗≫ q ◁ (a ◁ e) ⊗≫
          𝟙 (q ⊗ a)) ▷ y ⊗≫ H := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [key]; monoidal

end Lasso

/-- The point passes over a strand. -/
theorem cutOpen_crossing (L : 𝟙_ C ⟶ x ⊗ (a ⊗ q ⊗ y)) (H : (x ⊗ q) ⊗ (a ⊗ y) ⟶ 𝟙_ C) :
    cutOpen e (L ⊗≫ x ◁ (β_ a q).hom ▷ y ⊗≫ 𝟙 _) H =
      cutOpen e L (𝟙 _ ⊗≫ x ◁ (β_ a q).hom ▷ y ⊗≫ H) := by
  unfold cutOpen
  rw [BraidedCategory.braiding_tensor_right_hom]
  have key : 𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ⊗ b) ◁ (β_ a q).hom ⊗≫ (β_ (a ⊗ b) q).hom ▷ a ⊗≫
      q ◁ (a ◁ e) ⊗≫ 𝟙 (q ⊗ a) =
      (𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ◁ e) ▷ q ⊗≫ (β_ a q).hom) := by
    have h : (β_ ((a ⊗ b) ⊗ a) q).hom ≫ q ◁ (𝟙 _ ⊗≫ a ◁ e ⊗≫ 𝟙 a) =
        (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) ▷ q ≫ (β_ a q).hom := by
      rw [← BraidedCategory.braiding_naturality_left]
    rw [BraidedCategory.braiding_tensor_left_hom] at h
    calc _ = 𝟙 _ ⊗≫ ((α_ (a ⊗ b) a q).hom ≫ (a ⊗ b) ◁ (β_ a q).hom ≫ (α_ (a ⊗ b) q a).inv ≫
          (β_ (a ⊗ b) q).hom ▷ a ≫ (α_ q (a ⊗ b) a).hom) ≫
            q ◁ (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 ((a ⊗ b) ⊗ a) ⊗≫ a ◁ e ⊗≫ 𝟙 a) ▷ q ≫ (β_ a q).hom := by
        rw [← h]
      _ = _ := by monoidal
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (((a ⊗ b) ⊗ x) ◁ ((β_ a q).hom ▷ y) ≫
          (β_ (a ⊗ b) x).hom ▷ ((q ⊗ a) ⊗ y)) ⊗≫
        x ◁ (𝟙 ((a ⊗ b) ⊗ q ⊗ a) ⊗≫ (β_ (a ⊗ b) q).hom ▷ a ⊗≫ q ◁ (a ◁ e) ⊗≫
          𝟙 (q ⊗ a)) ▷ y ⊗≫ H := by
        monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ ((a ⊗ q) ⊗ y) ⊗≫
        x ◁ (𝟙 (((a ⊗ b) ⊗ a) ⊗ q) ⊗≫ (a ⊗ b) ◁ (β_ a q).hom ⊗≫ (β_ (a ⊗ b) q).hom ▷ a ⊗≫ q ◁ (a ◁ e) ⊗≫
          𝟙 (q ⊗ a)) ▷ y ⊗≫ H := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [key]; monoidal

/-- At the left end of a cup the cut is the morphism from the ends to the unit with the ends
joined to the two strands of the cup. -/
theorem cutOpen_cup (η : 𝟙_ C ⟶ a ⊗ b) (h : 𝟙 b ⊗≫ b ◁ η ⊗≫ e ▷ b ⊗≫ 𝟙 b = 𝟙 b)
    (L : 𝟙_ C ⟶ x ⊗ y) (H : x ⊗ (a ⊗ b ⊗ y) ⟶ 𝟙_ C) :
    cutOpen e (L ⊗≫ x ◁ η ▷ y ⊗≫ 𝟙 _) H =
      𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ y ⊗≫ H := by
  unfold cutOpen
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫
        (((a ⊗ b) ⊗ x) ◁ η ≫ (β_ (a ⊗ b) x).hom ▷ (a ⊗ b)) ▷ y ⊗≫ x ◁ (a ◁ e) ▷ (b ⊗ y) ⊗≫
          H := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ y ⊗≫
        (x ⊗ a) ◁ (𝟙 b ⊗≫ b ◁ η ⊗≫ e ▷ b ⊗≫ 𝟙 b) ▷ y ⊗≫ H := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- At the right end of a cup the two ends are turned and the strand gets a curl. -/
theorem cutOpen_cup_right (e' : a ⊗ b ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ a ⊗ b) (L : 𝟙_ C ⟶ x ⊗ y)
    (H : (x ⊗ a) ⊗ (b ⊗ y) ⟶ 𝟙_ C) :
    cutOpen e' (L ⊗≫ x ◁ η ▷ y ⊗≫ 𝟙 _) H =
      (b ◁ (𝟙 a ⊗≫ a ◁ η ⊗≫ (β_ a a).hom ▷ b ⊗≫ a ◁ e' ⊗≫ 𝟙 a) ≫ (β_ b a).hom) ≫
        (𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ y ⊗≫ H) := by
  unfold cutOpen
  set k := b ◁ (𝟙 a ⊗≫ a ◁ η ⊗≫ (β_ a a).hom ▷ b ⊗≫ a ◁ e' ⊗≫ 𝟙 a) ≫ (β_ b a).hom with hk
  have key : 𝟙 (b ⊗ a) ⊗≫ (b ⊗ a) ◁ η ⊗≫ (β_ (b ⊗ a) a).hom ▷ b ⊗≫ a ◁ (b ◁ e') ⊗≫ 𝟙 (a ⊗ b) = k := by
    rw [hk, BraidedCategory.braiding_tensor_left_hom]
    calc _ = 𝟙 _ ⊗≫ b ◁ (𝟙 a ⊗≫ a ◁ η ⊗≫ (β_ a a).hom ▷ b ⊗≫ 𝟙 (a ⊗ a ⊗ b)) ⊗≫
          ((β_ b a).hom ▷ (a ⊗ b) ≫ (a ⊗ b) ◁ e') ⊗≫ 𝟙 (a ⊗ b) := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ (b ⊗ a) ◁ L ⊗≫ (((b ⊗ a) ⊗ x) ◁ η ≫ (β_ (b ⊗ a) x).hom ▷ (a ⊗ b)) ▷ y ⊗≫
        x ◁ (𝟙 ((b ⊗ a) ⊗ (a ⊗ b)) ⊗≫ (β_ (b ⊗ a) a).hom ▷ b ⊗≫ a ◁ (b ◁ e') ⊗≫ 𝟙 (a ⊗ b)) ▷ y ⊗≫ H := by
        monoidal
    _ = 𝟙 _ ⊗≫ (b ⊗ a) ◁ L ⊗≫ ((β_ (b ⊗ a) x).hom ≫ x ◁ k) ▷ y ⊗≫ H := by
        rw [whisker_exchange, ← key]; monoidal
    _ = 𝟙 _ ⊗≫ ((b ⊗ a) ◁ L ≫ k ▷ (x ⊗ y)) ⊗≫ (β_ (a ⊗ b) x).hom ▷ y ⊗≫ H := by
        rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- At a cap the point passes to the other end: the two ends are turned and one gets the turn
`v` by which the caps differ. -/
theorem cutOpen_cap (e' : a ⊗ b ⟶ 𝟙_ C) (v : a ⟶ a) (hv : (β_ a b).hom ≫ e = v ▷ b ≫ e')
    (L : 𝟙_ C ⟶ (x ⊗ b) ⊗ (a ⊗ y)) (H : x ⊗ y ⟶ 𝟙_ C) :
    cutOpen e L (𝟙 _ ⊗≫ x ◁ e ▷ y ⊗≫ H) =
      (v ▷ b ≫ (β_ b a).inv) ≫ cutOpen e' (L ⊗≫ 𝟙 _) (𝟙 (x ⊗ (b ⊗ a ⊗ y)) ⊗≫ x ◁ e ▷ y ⊗≫ H) := by
  unfold cutOpen
  rw [BraidedCategory.braiding_tensor_right_hom]
  have hw : (β_ b a).inv ▷ b ⊗≫ b ◁ e' =
      𝟙 ((a ⊗ b) ⊗ b) ⊗≫ a ◁ (β_ b b).hom ⊗≫ e' ▷ b ⊗≫ 𝟙 (b ⊗ 𝟙_ C) := by
    have h : (β_ b (a ⊗ b)).inv ≫ b ◁ e' = e' ▷ b ≫ (β_ b (𝟙_ C)).inv :=
      (BraidedCategory.braiding_inv_naturality_left e' b).symm
    rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
    calc _ = (𝟙 ((a ⊗ b) ⊗ b) ⊗≫ a ◁ ((β_ b b).hom ≫ (β_ b b).inv) ⊗≫ 𝟙 ((a ⊗ b) ⊗ b)) ≫
          (β_ b a).inv ▷ b ⊗≫ b ◁ e' := by rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ a ◁ (β_ b b).hom ⊗≫ (e' ▷ b ≫ (λ_ b).hom ≫ (ρ_ b).inv) := by
          rw [← h]; monoidal
      _ = _ := by monoidal
  have key : 𝟙 ((a ⊗ b) ⊗ (b ⊗ a)) ⊗≫ (β_ (a ⊗ b) b).hom ▷ a ⊗≫ b ◁ (a ◁ e) ⊗≫ e =
      (v ▷ b ≫ (β_ b a).inv) ▷ (b ⊗ a) ⊗≫ b ◁ e' ▷ a ⊗≫ e := by
    calc _ = 𝟙 _ ⊗≫ a ◁ (β_ b b).hom ▷ a ⊗≫ (((β_ a b).hom ▷ (b ⊗ a) ≫ (b ⊗ a) ◁ e) ⊗≫ e) := by
          rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ a ◁ (β_ b b).hom ▷ a ⊗≫ ((a ⊗ b) ◁ e ⊗≫ ((β_ a b).hom ≫ e)) := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ a ◁ (β_ b b).hom ▷ a ⊗≫ ((a ⊗ b) ◁ e ≫ v ▷ b ▷ 𝟙_ C) ⊗≫ e' := by
          rw [hv]; monoidal
      _ = 𝟙 _ ⊗≫ (a ◁ (β_ b b).hom ≫ v ▷ (b ⊗ b)) ▷ a ⊗≫ ((a ⊗ b) ◁ e ≫ e' ▷ 𝟙_ C) ⊗≫
          𝟙 (𝟙_ C) := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ v ▷ (b ⊗ b ⊗ a) ⊗≫
          (𝟙 ((a ⊗ b) ⊗ b) ⊗≫ a ◁ (β_ b b).hom ⊗≫ e' ▷ b ⊗≫ 𝟙 (b ⊗ 𝟙_ C)) ▷ a ⊗≫ e := by
          rw [whisker_exchange, whisker_exchange]; monoidal
      _ = _ := by rw [← hw]; monoidal
  calc _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ (β_ (a ⊗ b) x).hom ▷ (b ⊗ a ⊗ y) ⊗≫
        x ◁ (𝟙 ((a ⊗ b) ⊗ (b ⊗ a)) ⊗≫ (β_ (a ⊗ b) b).hom ▷ a ⊗≫ b ◁ (a ◁ e) ⊗≫
          e) ▷ y ⊗≫ H := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ b) ◁ L ⊗≫ ((β_ (a ⊗ b) x).hom ≫ x ◁ (v ▷ b ≫ (β_ b a).inv)) ▷
        (b ⊗ a ⊗ y) ⊗≫ x ◁ (b ◁ e' ▷ a ⊗≫ e) ▷ y ⊗≫ H := by rw [key]; monoidal
    _ = 𝟙 _ ⊗≫ ((a ⊗ b) ◁ L ≫ (v ▷ b ≫ (β_ b a).inv) ▷ ((x ⊗ b) ⊗ (a ⊗ y))) ⊗≫
        (β_ (b ⊗ a) x).hom ▷ (b ⊗ a ⊗ y) ⊗≫ x ◁ (b ◁ e' ▷ a ⊗≫ e) ▷ y ⊗≫ H := by
      rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end BorderedKnot
