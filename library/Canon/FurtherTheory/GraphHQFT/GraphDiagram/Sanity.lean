/-
Tests of the diagrams of coloured G-graphs, of their isotopy and of their values.
-/
import Canon.FurtherTheory.GraphHQFT.GraphDiagram
import Canon.Lemmas.FurtherTheory.CrossedRibbon.ChargedLines
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Crossing
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.OfRibbon
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Invariants
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.OfRibbon
import Mathlib.Data.Fintype.Perm

/-!
# Tests for diagrams of coloured `G`-graphs

The examples are coloured by *lines*, one-dimensional spaces with a degree in the group of the
permutations of three letters, which acts by conjugation, and a charge in `ℤ`.  Lines of charges `m`
and `n` cross with the scalar `2 ^ (m n)`, and a line of charge `n` has the dimension `(-1) ^ n`.  So
the two crossings, the framing and the linking of a graph show in its value.

* Colours: a strand that passes behind others comes out with a conjugate colour; the arcs of a trefoil
  have the three transpositions as their degrees.
* The value is invariant under isotopy, for every `G`-ribbon category, and under the insertion of a
  coupon coloured by the identity.
* Values on lines: of the two crossings, a curl, the unknot, the Hopf link and a trefoil with a coupon.
* Isotopies: the third Reidemeister move, a closure that is cut in another place.  Graphs with
  different values, with other objects or with other numbers of coupons are not isotopic.
* Conjugation: by the unit, by a product, of isotopic graphs, and its effect on the value.
* Degrees: a graph without coupons has the same degree at both ends, and a coupon that changes the
  degree has the colour `0`.
* The graphs coloured by a braided category with trivial action are the coloured ribbon graphs, with
  the same values.  Isotopic ribbon graphs are isotopic as `G`-graphs.
-/

namespace FurtherTheory.GraphHQFT.GraphDiagramSanity

open CategoryTheory MonoidalCategory TensorCat CrossedRibbon
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Equiv (swap)
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

/-! ### Any crossed category -/

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-- A graph between rows of different degrees has a coupon. -/
theorem numCoupons_ne_zero {X Y : Row S} (h : rowDegree X ≠ rowDegree Y)
    (f : GraphDiagram S X Y) : f.numCoupons ≠ 0 :=
  fun hf => h (GraphDiagram.rowDegree_eq_of_numCoupons f hf)

/-- A coupon with sides of different degrees has the colour `0`. -/
theorem coupon_eq_coupon_zero {X Y : Row S} (h : rowDegree X ≠ rowDegree Y)
    (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y) :
    GraphDiagram.coupon X Y f = .coupon X Y 0 :=
  congrArg _ (S.grading.eq_zero_of_ne h (component_rowDegree X) (component_rowDegree Y) f)

omit [RightRigidCategory C] in
/-- The colours of three rows that cross do not depend on the order of the crossings. -/
theorem moveRow_braid (X Y Z : Row S) :
    (moveRow S (rowDegree X)).obj ((moveRow S (rowDegree Y)).obj Z) =
      (moveRow S (rowDegree ((moveRow S (rowDegree X)).obj Y))).obj
        ((moveRow S (rowDegree X)).obj Z) := by
  rw [rowDegree_moveRow, moveRow_moveRow, moveRow_moveRow, inv_mul_cancel_right]

/-- Three rows change places, and the first two cross first. -/
def braidLeft (X Y Z : Row S) : GraphDiagram S ((X.tensor Y).tensor Z)
    (((moveRow S (rowDegree ((moveRow S (rowDegree X)).obj Y))).obj
      ((moveRow S (rowDegree X)).obj Z)).tensor (((moveRow S (rowDegree X)).obj Y).tensor X)) :=
  ((GraphDiagram.crossing X Y _ rfl).tensor (.id Z)).comp <|
    (GraphDiagram.strands (α_ ((moveRow S (rowDegree X)).obj Y) X Z).hom).comp <|
    ((GraphDiagram.id _).tensor (.crossing X Z _ rfl)).comp <|
    (GraphDiagram.strands (α_ ((moveRow S (rowDegree X)).obj Y)
      ((moveRow S (rowDegree X)).obj Z) X).inv).comp <|
    ((GraphDiagram.crossing _ _ _ rfl).tensor (.id X)).comp <|
      .strands (α_ _ ((moveRow S (rowDegree X)).obj Y) X).hom

/-- Three rows change places, and the last two cross first. -/
def braidRight (X Y Z : Row S) : GraphDiagram S ((X.tensor Y).tensor Z)
    (((moveRow S (rowDegree ((moveRow S (rowDegree X)).obj Y))).obj
      ((moveRow S (rowDegree X)).obj Z)).tensor (((moveRow S (rowDegree X)).obj Y).tensor X)) :=
  (GraphDiagram.strands (α_ X Y Z).hom).comp <|
    ((GraphDiagram.id X).tensor (.crossing Y Z _ rfl)).comp <|
    (GraphDiagram.strands (α_ X ((moveRow S (rowDegree Y)).obj Z) Y).inv).comp <|
    ((GraphDiagram.crossing X _ _ (moveRow_braid X Y Z)).tensor (.id Y)).comp <|
    (GraphDiagram.strands (α_ _ X Y).hom).comp <| (GraphDiagram.id _).tensor (.crossing X Y _ rfl)

/-- The **third Reidemeister move**. -/
theorem isotopic_braid (X Y Z : Row S) : (braidLeft X Y Z).Isotopic (braidRight X Y Z) :=
  GraphCat.homMk_eq_iff.1
    (GraphCat.yang_baxter (S := S) X Y _ Z _ _ _ rfl rfl rfl (moveRow_braid X Y Z) rfl)

/-- A closure may be cut in another place. -/
theorem isotopic_closure {X Y : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S Y X) :
    (f.comp g).closure.Isotopic (g.comp f).closure :=
  f.closure_comp_comm g

/-- A coupon coloured by the identity is not a piece of parallel strands, although the two have the
same value. -/
theorem not_isotopic_coupon_id (X : Row S) :
    ¬ (GraphDiagram.coupon X X (𝟙 _)).Isotopic (.id X) :=
  fun h => absurd h.numCoupons_eq (by simp [GraphDiagram.numCoupons])

/-- Two coupons in a row are not the coupon of the composite, although the two have the same
value. -/
theorem not_isotopic_coupon_comp {X Y Z : Row S} (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y)
    (g : (rowFunctor S).obj Y ⟶ (rowFunctor S).obj Z) :
    ¬ ((GraphDiagram.coupon X Y f).comp (.coupon Y Z g)).Isotopic (.coupon X Z (f ≫ g)) :=
  fun h => absurd h.numCoupons_eq (by simp [GraphDiagram.numCoupons])

/-- A coupon on a strand of a cup does not disappear. -/
theorem not_isotopic_cup (X : Row S) (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj X) :
    ¬ ((GraphDiagram.cup (dualRow X) X (dualRow_dualRow X)).comp
        ((GraphDiagram.id (dualRow X)).tensor (.coupon X X f))).Isotopic
      ((GraphDiagram.cup (dualRow X) X (dualRow_dualRow X)).comp
        ((GraphDiagram.id (dualRow X)).tensor (.id X))) :=
  fun h => absurd h.numCoupons_eq (by simp [GraphDiagram.numCoupons])

/-- Unknots of different objects are not isotopic. -/
theorem not_isotopic_unknot {d : G} {U V : C} (hU : S.grading.component d U)
    (hV : S.grading.component d V) (h : U ≠ V) :
    ¬ (GraphDiagram.id (.of ((1, ⟨d, U, hU⟩), true) : Row S)).closure.Isotopic
      (GraphDiagram.id (.of ((1, ⟨d, V, hV⟩), true))).closure := fun hi => h <| by
  simpa [GraphDiagram.closure, GraphDiagram.objects, rowObjects, rowObjects_tensorObj,
    rowObjects_tensorUnit, dualRow] using hi.objects_eq

/-- Conjugation by the unit element changes nothing. -/
theorem conj_one {X Y : Row S} (f : GraphDiagram S X Y) : HEq (f.conj 1) f :=
  f.conj_one

/-- Conjugation by a product is repeated conjugation. -/
theorem conj_conj (g h : G) {X Y : Row S} (f : GraphDiagram S X Y) :
    HEq ((f.conj h).conj g) (f.conj (g * h)) :=
  f.conj_conj g h

/-- The conjugates of isotopic graphs are isotopic. -/
theorem isotopic_conj (g : G) {X Y : Row S} {f f' : GraphDiagram S X Y} (h : f.Isotopic f') :
    (f.conj g).Isotopic (f'.conj g) :=
  h.conj g

/-! ### Values in any crossed category -/

variable [PivotalCategoryB C]

/-- **Isotopic graphs have the same value** if the category is `G`-ribbon. -/
theorem eval_eq_of_isotopic (hS : S.IsGRibbon) {X Y : Row S} {f f' : GraphDiagram S X Y}
    (h : f.Isotopic f') : f.eval = f'.eval :=
  GraphDiagram.eval_eq_of_isotopic hS h

/-- **Stabilisation.**  A coupon that is inserted into the strands and has the identity as its colour
does not change the value. -/
theorem eval_comp_coupon_id {X Y Z : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S Y Z) :
    (f.comp ((GraphDiagram.coupon Y Y (𝟙 _)).comp g)).eval = (f.comp g).eval :=
  congrArg (f.eval ≫ ·) (Category.id_comp _)

/-- Two coupons in a row have the value of the coupon of the composite. -/
theorem eval_coupon_comp {X Y Z : Row S} (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y)
    (g : (rowFunctor S).obj Y ⟶ (rowFunctor S).obj Z) :
    ((GraphDiagram.coupon X Y f).comp (.coupon Y Z g)).eval =
      (GraphDiagram.coupon X Z (f ≫ g)).eval :=
  rfl

end General

/-! ### Graphs coloured by lines -/

section Lines

/-- The permutations of three letters. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

attribute [local instance] chargePivotal

/-- The colour of an arc of charge `n`: the chosen track has the degree `a`, and the straight track
is that one after a detour of element `g`. -/
def colour (g a : S₃) (n : ℤ) : Colour lines :=
  (g, ⟨a, ⟨⟨(a, .ofAdd n)⟩, rfl⟩⟩)

/-- One strand with such a colour. -/
def strand (g a : S₃) (n : ℤ) : Row lines :=
  .of (colour g a n, true)

/-- The straight track has the degree `g a g⁻¹`. -/
theorem obj_colour (g a : S₃) (n : ℤ) : (colour g a n).obj = ⟨(g * a * g⁻¹, .ofAdd n)⟩ :=
  rfl

/-- The strand `(1 2)` passes behind the strand `(0 1)` and comes out as `(0 2)`. -/
theorem obj_behind : ((rowFunctor lines).obj ((moveRow lines (rowDegree (strand 1 (swap 0 1) 1))).obj
    (strand 1 (swap 1 2) 1))).as.1 = swap 0 2 := by
  decide

/-- A cycle of three letters. -/
def cycle : S₃ := swap 0 1 * swap 1 2

/-- Behind a strand with the sign `false` the colour is conjugated by the inverse of the degree. -/
theorem obj_behind_dual : ((rowFunctor lines).obj
    ((moveRow lines (rowDegree (.of (colour 1 cycle 1, false)))).obj (strand 1 (swap 0 1) 1))).as.1 =
      cycle⁻¹ * swap 0 1 * cycle := by
  decide

/-- Behind two strands the colour is conjugated by the product of their degrees, in their order. -/
theorem obj_behind_two : ((rowFunctor lines).obj ((moveRow lines (rowDegree
    ((strand 1 (swap 0 1) 1).tensor (strand 1 (swap 1 2) 1)))).obj (strand 1 (swap 0 1) 1))).as.1 =
      cycle * swap 0 1 * cycle⁻¹ := by
  decide

/-! ### Values on lines -/

/-- A composite of graphs has the product of the values. -/
theorem val_comp {X Y Z : Row lines} (f : GraphDiagram lines X Y) (g : GraphDiagram lines Y Z) :
    (f.comp g).eval.1 = f.eval.1 * g.eval.1 :=
  rfl

/-- Two graphs side by side have the product of the values. -/
theorem val_tensor {X Y X' Y' : Row lines} (f : GraphDiagram lines X Y)
    (g : GraphDiagram lines X' Y') : (f.tensor g).eval.1 = f.eval.1 * g.eval.1 :=
  rfl

/-- Parallel strands have the value `1`. -/
theorem val_id (X : Row lines) : (GraphDiagram.id X).eval.1 = 1 :=
  rfl

/-- A strand passes in front of another one, for which the detour becomes `t`. -/
def cross (g a h b t : S₃) (m n : ℤ) (e : g * a * g⁻¹ * h = t) :
    GraphDiagram lines ((strand g a m).tensor (strand h b n))
      ((strand t b n).tensor (strand g a m)) :=
  .crossing (strand g a m) (strand h b n) (strand t b n) (congrArg (strand · b n) e)

/-- A crossing of strands of charges `m` and `n` has the value `2 ^ (m n)`. -/
theorem val_cross (g a h b t : S₃) (m n : ℤ) (e : g * a * g⁻¹ * h = t) :
    (cross g a h b t m n e).eval.1 = 2 ^ (m * n) :=
  (GraphDiagram.eval_crossing_val _ _ _ _ _ _ _ _ _ _ _ _).trans
    (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : ℚ) two_ne_zero) (m * n))

/-- The opposite crossing has the inverse value. -/
theorem val_crossingInv (m n : ℤ) : (GraphDiagram.crossingInv (strand 1 1 m) (strand 1 1 n)
    (strand 1 1 n) rfl).eval.1 = (2 ^ (m * n))⁻¹ :=
  (GraphDiagram.eval_crossingInv_val _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((Units.val_inv_eq_inv_val _).trans (congrArg _
      (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : ℚ) two_ne_zero) (m * n))))

/-- A closure has the value of the graph times the dimension `(-1) ^ n` of its row of charge `n`. -/
theorem val_closure {X : Row lines} (f : GraphDiagram lines X X) {n : ℤ}
    (h : ((rowFunctor lines).obj X).as.2 = .ofAdd n) : f.closure.eval.1 = (-1) ^ n * f.eval.1 := by
  refine (GraphDiagram.eval_closure_val _ _ _ _ _ _ _ _ f).trans (congrArg (· * f.eval.1) ?_)
  have e : chargeSign ℚ S₃ ((rowFunctor lines).obj X).as = (-1) ^ n :=
    congrArg (zpowersHom ℚˣ (-1)) h
  refine (congrArg (fun r : ℚˣ => ((r⁻¹ : ℚˣ) : ℚ)) e).trans ?_
  rw [← inv_zpow]
  simp

/-- The unknot of charge `1` has the value `-1`. -/
theorem val_unknot (a : S₃) : (GraphDiagram.id (strand 1 a 1)).closure.eval.1 = -1 :=
  (val_closure _ (n := 1) rfl).trans (by norm_num [val_id])

/-- The value of a positive curl: a crossing and the dimension of the loop. -/
theorem val_curl (g a : S₃) (n : ℤ) :
    (GraphDiagram.curl (colour g a n) _ rfl).eval.1 = 2 ^ (n * n) * (-1) ^ n := by
  refine (congrArg Subtype.val (GraphDiagram.eval_curl (colour g a n))).trans
    ((congrArg (_ * ·) (moveIso_inv_val _ _ _ _ _ _ _ _ _ (strand g a n))).trans
      ((mul_one _).trans ((crossedTwist_pointed _ _ _ _ _ _ _ _ (chargeSign ℚ S₃) _ _ _).trans
        (congrArg₂ (· * ·) (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : ℚ) two_ne_zero) (n * n))
          ((Units.val_zpow_eq_zpow_val (-1) n).trans (by simp))))))

/-- Two strands of degree `1` that wind round each other once. -/
def fullTwist (m n : ℤ) : GraphDiagram lines ((strand 1 1 m).tensor (strand 1 1 n))
    ((strand 1 1 m).tensor (strand 1 1 n)) :=
  (cross 1 1 1 1 1 m n (by simp)).comp (cross 1 1 1 1 1 n m (by simp))

/-- The value of the Hopf link. -/
theorem val_hopf (m n : ℤ) : (fullTwist m n).closure.eval.1 = (-1) ^ (m + n) * 4 ^ (m * n) := by
  refine (val_closure _ (n := m + n) rfl).trans (congrArg (_ * ·) ?_)
  rw [fullTwist, val_comp, val_cross, val_cross, mul_comm n m, ← mul_zpow]
  norm_num

/-- A trefoil whose three arcs have the degrees `(0 1)`, `(0 2)` and `(1 2)`.  Along the knot the
colour comes back after a detour of element `(0 1)`; a coupon takes it to the colour at the start. -/
def trefoil (f : (rowFunctor lines).obj (strand (swap 0 1) (swap 0 1) 1) ⟶
    (rowFunctor lines).obj (strand 1 (swap 0 1) 1)) : GraphDiagram lines .unit .unit :=
  GraphDiagram.closure <|
    (cross 1 (swap 0 1) (swap 0 2) (swap 0 1) (swap 0 1 * swap 0 2) 1 1 (by decide)).comp <|
    (cross _ _ _ _ (swap 0 2) 1 1 (by decide)).comp <|
    (cross _ _ _ _ (swap 0 1) 1 1 (by decide)).comp <| (GraphDiagram.coupon _ _ f).tensor (.id _)

/-- The value of the trefoil. -/
theorem val_trefoil (f) : (trefoil f).eval.1 = 8 * f.1 := by
  refine (val_closure _ (n := 2) rfl).trans ?_
  simp only [val_comp, val_tensor, val_id, val_cross]
  change _ * (_ * (_ * (_ * (f.1 * 1)))) = _
  ring

/-- A graph and its conjugate have the same value. -/
theorem val_conj (g : S₃) {X Y : Row lines} (f : GraphDiagram lines X Y) :
    (f.conj g).eval.1 = f.eval.1 := by
  have h : (f.conj g).eval.1 * (moveIso g Y).hom.1 = (moveIso g X).hom.1 * f.eval.1 :=
    congrArg Subtype.val
      (GraphDiagram.eval_conj (isGRibbon_chargedLines ℚ S₃ _).isPivotalFunctor g f)
  have hX : (moveIso g X).hom.1 = 1 := moveIso_hom_val _ _ _ _ _ _ _ _ g X
  have hY : (moveIso g Y).hom.1 = 1 := moveIso_hom_val _ _ _ _ _ _ _ _ g Y
  rwa [hX, hY, mul_one, one_mul] at h

/-! ### Graphs that are not isotopic -/

/-- The two crossings are not isotopic. -/
theorem not_isotopic_cross : ¬ (cross 1 1 1 1 1 1 1 (by simp)).Isotopic
    (.crossingInv (strand 1 1 1) (strand 1 1 1) (strand 1 1 1) rfl) := fun h => by
  have e := congrArg Subtype.val
    (GraphDiagram.eval_eq_of_isotopic (isGRibbon_chargedLines ℚ S₃ _) h)
  rw [val_cross, val_crossingInv] at e
  norm_num at e

/-- The framing matters: a curl is not isotopic to a strand. -/
theorem not_isotopic_curl : ¬ (GraphDiagram.curl (colour 1 1 1) (colour 1 1 1) rfl).Isotopic
    (.id (strand 1 1 1)) := fun h => by
  have e := congrArg Subtype.val
    (GraphDiagram.eval_eq_of_isotopic (isGRibbon_chargedLines ℚ S₃ _) h)
  have e' := (val_curl 1 1 1).symm.trans (e.trans (val_id _))
  norm_num at e'

/-- Strands that wind round each other are not isotopic to parallel strands. -/
theorem not_isotopic_fullTwist : ¬ (fullTwist 1 1).Isotopic (.id _) := fun h => by
  have e := congrArg Subtype.val
    (GraphDiagram.eval_eq_of_isotopic (isGRibbon_chargedLines ℚ S₃ _) h)
  rw [fullTwist, val_comp, val_cross, val_id] at e
  norm_num at e

/-- The Hopf link is not isotopic to two separate unknots. -/
theorem not_isotopic_hopf : ¬ (fullTwist 1 1).closure.Isotopic
    ((GraphDiagram.id (strand 1 1 1)).closure.comp (GraphDiagram.id (strand 1 1 1)).closure) :=
  fun h => by
    have e := congrArg Subtype.val
      (GraphDiagram.eval_eq_of_isotopic (isGRibbon_chargedLines ℚ S₃ _) h)
    rw [val_hopf, val_comp, val_unknot] at e
    norm_num at e

end Lines

/-! ### Coloured ribbon graphs -/

section Ribbon

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {γ : Grading G C}
  {hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X}

/-- **Coloured ribbon graphs** are the `G`-graphs coloured by a braided category whose objects all
have degree `1`, with the trivial action, and the two have the same value. -/
theorem eval_ofRibbon (h₁ : ∀ X, γ.component 1 X) {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) :
    (GraphDiagram.ofRibbon (k := k) (hγ := hγ) h₁ D).eval ≫ (ofRowIso k hγ h₁ Y).hom =
      (ofRowIso k hγ h₁ X).hom ≫
        RibbonDiagramB.eval (pivotalTwist C pivotalIso pivotalIso_naturality) D :=
  GraphDiagram.eval_ofRibbon h₁ D

omit [PivotalCategoryB C] in
/-- Isotopic coloured ribbon graphs are isotopic as `G`-graphs. -/
theorem isotopic_ofRibbon (h₁ : ∀ X, γ.component 1 X) {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : RibbonDiagramB C X Y} (h : RibbonDiagramB.IsotopicB D D') :
    (GraphDiagram.ofRibbon (k := k) (hγ := hγ) h₁ D).Isotopic (GraphDiagram.ofRibbon h₁ D') :=
  GraphDiagram.isotopic_ofRibbon h₁ h

end Ribbon

end

end FurtherTheory.GraphHQFT.GraphDiagramSanity
