import Canon.Bordism.Higher.ColouredPoint.Sanity
import Canon.CobordismProgram.FreeBoundary.Sanity
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.BoundaryTheory.HalfInterval.Sanity
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.FurtherTheory.FreeBoundaryObjects
import Canon.Lemmas.FurtherTheory.HalfIntervalPlace
import Canon.Lemmas.FurtherTheory.HalfIntervalValues
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.CurveTimesHalfInterval
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar
import Canon.Lemmas.HigherFusion.GappedBoundary.SuspendedCategory
import Canon.Lemmas.HigherFusion.GappedBoundary.TorusTimesHalfInterval
import Canon.Lemmas.FurtherNotions.SuspendedMorphism
import Canon.Lemmas.FurtherNotions.UnitScalar
import Canon.TensorCat.TC.Presentation.Sanity
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the values of a boundary theory

* The framed circle is a closed cell of dimension one, also among the framed surfaces, thickened by
  a line; the torus is one of dimension two; the point is one of dimension zero and of no other
  dimension; a cell whose manifold meets one of its two intervals is none, such as the identity
  bordism of a point.
* Every theory has a value at the point, the identity functor the half-interval, from the empty
  manifold to the point, and two values of one theory are equivalent; a constant theory on two
  points takes one of them, not the other.  In a complete symmetric monoidal target the value runs
  from a unit to the value at the end of the half-interval.
* A bimodule functor with a nonidentity transformation to itself is nonzero, and so is a
  transformation that one of its source changes.  In the delooping of a monoid nonzero means
  moved by adding: `⊤` of `ℕ∞` is zero, the unit nonzero, and in that of the multiplicative
  monoid of `ℂ` nonzero means not `0`.
* In the double suspension of a preadditive category the 2-morphism of an object is nonzero
  exactly when the object is not a zero object.  In that of the category of finite sets a point of a
  set of two points is zero, as only the identity acts on its source.
* The circle and the torus have products with a half-interval, so a theory with values in the
  delooping of a monoid is nonzero exactly when the monoid is nontrivial, also as a symmetric
  monoidal target; so such theories exist, and the theory constant at the unit is one in every
  target with a scalar besides one.  Beside a zero part the theory in the delooping is nonzero and
  the one in the zero part is zero.  In any target one nonzero value, at the thickened circle or at
  some closed surface, makes a theory nonzero, and a theory that is zero off the empty bordisms is
  not nonzero.
* With values in a Segal object being nonzero does not depend on the number that the vector of the
  half-interval has in the frame.
-/

namespace HigherFusion.BoundaryTheorySanity

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherBord CobordismProgram FurtherNotions.HalfIntervalSanity

noncomputable section

variable {n : ℕ}

/-! ### Closed cells -/

/-- The framed circle is a nonempty closed 1-dimensional manifold. -/
theorem isClosedCell_circle :
    IsClosedCell (n := 1) (K := fun _ : Fin 1 => SimplexCategory.mk 1) 1 PBordStrGamma.circle := by
  refine ⟨le_rfl, fun i => by rw [Fin.fin_one_eq_zero i]; rfl, ?_, fun z hz i _ => ?_⟩
  · have hx : ((fun _ => 1 / 8, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 1 1 0) ∈
        circleSet := by
      show (1 / 8 : ℝ) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = 1 / 64
      norm_num
    exact ⟨_, ⟨⟨((fun _ => 1 / 8, fun _ => 1 / 2, ExtSimplex.vertex 0), 0), hx,
      Submodule.zero_mem _⟩, rfl⟩⟩
  · obtain ⟨q, rfl⟩ := hz
    rw [Fin.fin_one_eq_zero i]
    obtain ⟨h1, h2⟩ := circleSet_height q.2.1
    exact ⟨show (1 / 4 : ℝ) < q.1.1.2.1 0 by linarith,
      show q.1.1.2.1 0 < (3 / 4 : ℝ) by linarith⟩

/-- The circle thickened by a line is a nonempty closed 1-dimensional manifold among the
2-framed ones. -/
theorem isClosedCell_thickened_circle :
    IsClosedCell (n := 2) 1 CurveTimesHalfInterval.curve := by
  refine ⟨by norm_num, fun i => by fin_cases i <;> rfl, CurveTimesHalfInterval.nonempty_curve,
    fun z hz i hi => ?_⟩
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
  rw [CurveTimesHalfInterval.curve_intervals]
  exact CurveTimesHalfInterval.lt_of_mem_curve hz

/-- The torus, framed by the tangents of its two circles, is a nonempty closed 2-dimensional
manifold. -/
theorem isClosedCell_two_torus : IsClosedCell (n := 2) 2 TorusTimesHalfInterval.torus :=
  TorusTimesHalfInterval.isClosedCell_torus

/-- The torus is no closed curve: a curve has no step in the second direction. -/
theorem not_isClosedCell_one_torus : ¬ IsClosedCell (n := 2) 1 TorusTimesHalfInterval.torus :=
  fun h => absurd (h.2.1 1) (by decide)

/-- The point is a nonempty closed 0-dimensional manifold. -/
theorem isClosedCell_point (n : ℕ) :
    IsClosedCell (K := zeroIndex n) 0 (PBordFrGamma.point n) := by
  refine ⟨Nat.zero_le _, fun i => ?_, ?_, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [if_neg (Nat.not_lt_zero _)]
  · refine ⟨((((0 : ℕ → ℝ), fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)),
      ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm 0⟩), ?_⟩
    refine (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun i => ?_, rfl, rfl⟩
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The point is not a closed curve. -/
theorem not_isClosedCell_point_one (n : ℕ) :
    ¬ IsClosedCell (K := zeroIndex (n + 1)) 1 (PBordFrGamma.point (n + 1)) := by
  rintro ⟨-, h, -, -⟩
  have h0 := h 0
  rw [if_pos (show ((0 : Fin (n + 1)) : ℕ) < 1 from Nat.zero_lt_one)] at h0
  exact Nat.zero_ne_one h0

/-- The framed circle is no closed surface: a dimension above that of the framings is none. -/
theorem not_isClosedCell_circle_two :
    ¬ IsClosedCell (n := 1) (K := fun _ : Fin 1 => SimplexCategory.mk 1) 2
      PBordStrGamma.circle :=
  fun h => absurd h.1 (by decide)

/-- The framed circle is no closed 0-manifold: a 0-cell has no step in any direction. -/
theorem not_isClosedCell_circle_zero :
    ¬ IsClosedCell (n := 1) (K := fun _ : Fin 1 => SimplexCategory.mk 1) 0
      PBordStrGamma.circle :=
  fun h => Nat.one_ne_zero (h.2.1 0)

/-- An empty bordism is no closed cell. -/
theorem not_isClosedCell_of_empty {K : Fin n → SimplexCategory} (k : ℕ)
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (h : q.1.2 0 = ∅) :
    ¬ IsClosedCell k q := by
  rintro ⟨-, -, ⟨z, hz⟩, -⟩
  rw [h] at hz
  exact hz

/-- A bordism that reaches into its first interval in one of the first `k` directions, so that
its source there is not empty, is no closed cell. -/
theorem not_isClosedCell_of_meets_source {K : Fin n → SimplexCategory} (k : ℕ)
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) {z} (hz : z ∈ q.1.2 0) {i : Fin n}
    (hi : (i : ℕ) < k) (h : z.1.1.2.1 i ≤ (q.1.1 i).b 0 (ExtSimplex.vertex 0)) :
    ¬ IsClosedCell k q :=
  fun hc => absurd (hc.2.2.2 z hz i hi).1 h.not_gt

/-- A bordism that reaches into its last interval in one of the first `k` directions, so that
its target there is not empty, is no closed cell. -/
theorem not_isClosedCell_of_meets_target {K : Fin n → SimplexCategory} (k : ℕ)
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) {z} (hz : z ∈ q.1.2 0) {i : Fin n}
    (hi : (i : ℕ) < k) (h : (q.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0) ≤ z.1.1.2.1 i) :
    ¬ IsClosedCell k q :=
  fun hc => absurd (hc.2.2.2 z hz i hi).2 h.not_gt

/-- The identity bordism of a point, of the level of a curve and not empty, is no closed curve:
it meets both of its intervals. -/
theorem exists_not_isClosedCell_one :
    ∃ q : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌,
      (q.1.2 0).Nonempty ∧ ¬ IsClosedCell 1 q := by
  let I : ∀ i : Fin 1, IntSimplex ((fun _ : Fin 1 => ⦋1⦌) i).len 0 :=
    fun _ => IntSimplex.unitFamily 1 0
  let q : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
    ⟨(I, fun _ => (StrSimplex.box I PUnit.unit
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  have hz : ((((0 : ℕ → ℝ), fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)),
      ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm 0⟩) ∈ q.1.2 0 := by
    refine (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun i => ?_, rfl, rfl⟩
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  exact ⟨q, ⟨_, hz⟩, not_isClosedCell_of_meets_source 1 q hz (i := 0) Nat.zero_lt_one
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)⟩

/-! ### The value at the point -/

section BoundaryValue

open FurtherTheory.FreeBoundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- Every theory with free boundary has a value at the point: an arrow between the images of the
two ends of the half-interval. -/
theorem exists_isBoundaryValue (Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj) :
    ∃ (x y : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj),
      IsBoundaryValue Zb f := by
  obtain ⟨x, y, f, hf⟩ := exists_homSpaceArrow_eq (C.obj (1 : ℕ))
    ((symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb)
  refine ⟨x, y, f, ?_⟩
  unfold IsBoundaryValue
  rw [show NUpleSimplicialSpace.objMap (TensorCat.TCPresentation.homSpaceArrow _ x y) f =
    (symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb from hf]
  exact IsEquivalentObj.refl _ _

/-- The identity functor of the bordisms with free boundary has as its value at the point an
arrow over the half-interval whose source has the empty manifold and whose target, the point, has
a nonempty one: the value runs from the unit to the point and not back. -/
theorem exists_isBoundaryValue_id (n : ℕ) :
    ∃ (x y : ((freeBoundaryBord n).obj (1 : ℕ)).Obj)
      (f : (((freeBoundaryBord n).obj (1 : ℕ)).homSpace x y).Obj),
      x.1.1.2 0 = ∅ ∧ (y.1.1.2 0).Nonempty ∧
      NUpleSimplicialSpace.arrowVertex f = halfInterval n ∧
        IsBoundaryValue (symmMonoidalFun.ofNatTrans (𝟙 (freeBoundaryBord n))) f := by
  obtain ⟨f, hf⟩ := exists_homSpaceArrow_eq_of_ends ((freeBoundaryBord n).obj (1 : ℕ))
    (halfInterval n) (sourceHom n) (fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)) rfl rfl
  refine ⟨_, _, f, FreeBoundarySanity.source_empty,
    ⟨_, FreeBoundarySanity.targetEnd_mem (n := n)
      (fun _ => 7 / 8 - 1 / 2, fun _ => 7 / 8, ExtSimplex.vertex 0) 0
      (fun _ => ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)⟩, hf, ?_⟩
  unfold IsBoundaryValue
  rw [MonoidalFunSanity.evalAt_ofNatTrans_id, hf]
  exact IsEquivalentObj.refl _ _

/-- In dimension one every value at the point of the identity functor runs from the empty manifold
to one that is not empty: the value is read at the half-interval and at no identity bordism. -/
theorem ends_of_isBoundaryValue_id {x y : ((freeBoundaryBord 0).obj (1 : ℕ)).Obj}
    {f : (((freeBoundaryBord 0).obj (1 : ℕ)).homSpace x y).Obj}
    (h : IsBoundaryValue (symmMonoidalFun.ofNatTrans (𝟙 (freeBoundaryBord 0))) f) :
    x.1.1.2 0 = ∅ ∧ (y.1.1.2 0).Nonempty := by
  let X := (freeBoundaryBord 0).obj (1 : ℕ)
  have h0 : SSet.π₀.mk (halfInterval 0) = SSet.π₀.mk (X := X.obj (op (arrowIndex 0)))
      (NUpleSimplicialSpace.objMap (TensorCat.TCPresentation.homSpaceArrow X x y) f) :=
    (congrArg SSet.π₀.mk (MonoidalFunSanity.evalAt_ofNatTrans_id _ _ _)).symm.trans h
  have hmap : ∀ φ : X.obj (op (arrowIndex 0)) ⟶ X.core, _ = _ := fun φ =>
    ((SSet.mapπ₀_mk φ _).symm.trans (congrArg (SSet.mapπ₀ φ) h0)).trans (SSet.mapπ₀_mk φ _)
  have he := π₀_ends_homSpaceArrow X f (fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)) rfl
  refine ⟨(eq_empty_iff_of_π₀_mk_eq (K := zeroIndex 1) rfl ((hmap (sourceMap X)).trans he.1) 0).1
    FreeBoundarySanity.source_empty, Set.nonempty_iff_ne_empty.2 fun hy => ?_⟩
  have ht := (eq_empty_iff_of_π₀_mk_eq (K := zeroIndex 1) rfl ((hmap _).trans he.2) 0).2 hy
  have hz := FreeBoundarySanity.targetEnd_mem (n := 0)
    (fun _ => 7 / 8 - 1 / 2, fun _ => 7 / 8, ExtSimplex.vertex 0) 0
    (fun _ => ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  rw [show (FreeBoundarySanity.targetEnd 0).1.1.2 0 = ∅ from ht] at hz
  exact hz

/-- With values in an `(n + 1)`-fold Segal space two values at the point of one theory are
equivalent arrows. -/
theorem isEquivalentObj_of_isBoundaryValue (hC : IsNFoldSegal (C.obj (1 : ℕ)))
    {Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj} {x y x' y' : (C.obj (1 : ℕ)).Obj}
    {f : ((C.obj (1 : ℕ)).homSpace x y).Obj} {g : ((C.obj (1 : ℕ)).homSpace x' y').Obj}
    (hf : IsBoundaryValue Zb f) (hg : IsBoundaryValue Zb g) :
    IsEquivalentObj ((NUpleSimplicialSpace.curry (C.obj (1 : ℕ))).obj (op ⦋1⦌))
      (NUpleSimplicialSpace.arrowVertex f) (NUpleSimplicialSpace.arrowVertex g) :=
  IsEquivalentObj.trans_of_isNFoldSegal (hC.curry_obj ⦋1⦌) hf.symm hg

/-- With values in the constant space on a Kan complex `K` the identity arrow of `w` is the value
at the point of the constant theory at `v` exactly when `v` and `w` lie in one component. -/
theorem isBoundaryValue_constObj_iff {K : SSet.{0}} [SSet.KanComplex K] (v w : K _⦋0⦌) :
    IsBoundaryValue (C := constSSetGamma (n + 1) K)
        (symmMonoidalFun.constObj (freeBoundaryBord n) v)
        ((NUpleSimplicialSpace.const (n + 1) K).idHom w) ↔
      SSet.π₀.mk v = SSet.π₀.mk w := by
  have hv := symmMonoidalFun.evalAt_constObj (freeBoundaryBord n) v (op (arrowIndex n))
    (halfInterval n)
  exact (iff_of_eq (congrArg₂ (IsEquivalentObj ((NUpleSimplicialSpace.curry
      (NUpleSimplicialSpace.const (n + 1) K)).obj (op ⦋1⦌))) hv
    (ColouredPointSanity.arrowVertex_idHom_const K w))).trans
      (isEquivalentObj_const_iff n K v w)

/-- A theory determines its value at the point: with values in the constant space on two points
the constant theory at one point does not take the identity arrow of the other as its value. -/
theorem exists_not_isBoundaryValue (n : ℕ) :
    ∃ (v w : Bool), ¬ IsBoundaryValue (C := constSSetGamma (n + 1) (discrete.obj Bool))
      (symmMonoidalFun.constObj (freeBoundaryBord n) (K := discrete.obj Bool) v)
      ((NUpleSimplicialSpace.const (n + 1) (discrete.obj Bool)).idHom w) := by
  have : SSet.KanComplex (discrete.obj Bool) := discrete_kanComplex _
  refine ⟨false, true, fun h => ?_⟩
  have h' := congrArg (π₀DiscreteEquiv Bool) ((isBoundaryValue_constObj_iff _ _).1 h)
  exact Bool.false_ne_true ((π₀DiscreteEquiv_mk _).symm.trans (h'.trans (π₀DiscreteEquiv_mk _)))

/-- In a complete target the value at the point is given by a component of the space of arrows. -/
theorem isBoundaryValue_iff_π₀ (hC : IsSymmetricMonoidalComplete C)
    (Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj) {x y : (C.obj (1 : ℕ)).Obj}
    (f : ((C.obj (1 : ℕ)).homSpace x y).Obj) :
    IsBoundaryValue Zb f ↔
      SSet.π₀.mk ((symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb) =
        SSet.π₀.mk (X := (C.obj (1 : ℕ)).obj (op (arrowIndex n)))
          (NUpleSimplicialSpace.objMap (TensorCat.TCPresentation.homSpaceArrow _ x y) f) :=
  have h := hC.2 (1 : ℕ)
  isEquivalentObj_iff_of_isCompleteNFoldSegal
    ⟨h.1.curry_obj ⦋1⦌, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj _⟩ _ _

/-- In a complete symmetric monoidal target the value at the point runs from a unit object to the
value of the theory at the end of the half-interval. -/
theorem ends_of_isBoundaryValue (hC : IsSymmetricMonoidalComplete C)
    {Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj} {x y : (C.obj (1 : ℕ)).Obj}
    {f : ((C.obj (1 : ℕ)).homSpace x y).Obj} (hf : IsBoundaryValue Zb f) :
    TensorCat.IsUnitObj C x ∧ IsEquivalentObj (C.obj (1 : ℕ)) y
      ((symmMonoidalFun.evalAt C (op (zeroIndex (n + 1)))
        (FreeBoundarySanity.targetEnd n)).app (op ⦋0⦌) Zb) := by
  have h := (isBoundaryValue_iff_π₀ hC Zb f).1 hf
  have he := π₀_ends_homSpaceArrow _ f (fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)) rfl
  have hmap : ∀ φ : (C.obj (1 : ℕ)).obj (op (arrowIndex n)) ⟶ (C.obj (1 : ℕ)).core, _ = _ :=
    fun φ => ((SSet.mapπ₀_mk φ _).symm.trans (congrArg (SSet.mapπ₀ φ) h)).trans (SSet.mapπ₀_mk φ _)
  obtain ⟨e, hs⟩ := exists_π₀_mk_source_evalAt_halfInterval Zb
  refine ⟨⟨hC.1, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).2 ?_⟩,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).2 ?_⟩
  · exact hs.symm.trans ((hmap (sourceMap (C.obj (1 : ℕ)))).trans he.1)
  · exact he.2.symm.trans ((hmap _).symm.trans (π₀_mk_map_evalAt _ (halfInterval n) Zb))

end BoundaryValue

/-! ### Invariance under equivalence -/

/-- In a Segal object a 2-morphism equivalent to a nonzero one is nonzero. -/
theorem isNonzeroTwoMorphism_congr {X : NUpleSimplicialSpace.{0} 3} (hX : IsNFoldSegal X)
    {p p' : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj}
    (e : IsEquivalentObj ((X.curry _⦋1⦌).curry _⦋1⦌) p p') (h : IsNonzeroTwoMorphism X p) :
    IsNonzeroTwoMorphism X p' := by
  obtain ⟨a, b, f, g, θ, hθ, hη⟩ := h
  exact ⟨a, b, f, g, θ,
    IsEquivalentObj.trans_of_isNFoldSegal ((hX.curry_obj ⦋1⦌).curry_obj ⦋1⦌) hθ e, hη⟩

/-- In a Segal object a 3-morphism equivalent to a nonzero one is nonzero. -/
theorem isNonzeroThreeMorphism_congr {X : NUpleSimplicialSpace.{0} 3} (hX : IsNFoldSegal X)
    {p p' : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (e : IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) p p')
    (h : IsNonzeroThreeMorphism X p) : IsNonzeroThreeMorphism X p' := by
  obtain ⟨a, b, f, g, θ, θ', v, hv, hs⟩ := h
  exact ⟨a, b, f, g, θ, θ', v, IsEquivalentObj.trans_of_isNFoldSegal
    (((hX.curry_obj ⦋1⦌).curry_obj ⦋1⦌).curry_obj ⦋1⦌) hv e, hs⟩

/-- The value of a theory with free boundary at the bordism `p`. -/
abbrev valueAt {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj) {K' : Fin (n + 1) → SimplexCategory}
    (p : FreeBordism K') : ((C.obj (1 : ℕ)).obj (op K')) _⦋0⦌ :=
  (symmMonoidalFun.evalAt C (op K') p).app (op ⦋0⦌) Zb

/-- The bordism `p` is not empty and lies strictly between its intervals in the first
direction. -/
def IsNonemptyBetween {K' : Fin (n + 1) → SimplexCategory} (p : FreeBordism K') : Prop :=
  (p.1.1.2 0).Nonempty ∧ ∀ z ∈ p.1.1.2 0, (p.1.1.1 0).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 0 ∧
    z.1.1.2.1 0 < (p.1.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)

section Place

open FurtherTheory.FreeBoundary HigherCat.NUpleSimplicialSpace

/-- With values in a Segal object the values of a theory at vertices of one component are joined by
an edge. -/
theorem nonempty_edge_evalAt {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsNFoldSegal (C.obj (1 : ℕ))) (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    {K : Fin 3 → SimplexCategory} {p p' : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') :
    Nonempty (SSet.Edge ((symmMonoidalFun.evalAt C (op K) p).app (op ⦋0⦌) Zb)
      ((symmMonoidalFun.evalAt C (op K) p').app (op ⦋0⦌) Zb)) :=
  have := hC.kanComplex_level (op K)
  nonempty_edge_of_π₀_mk_eq (K := (C.obj (1 : ℕ)).obj (op K)) (π₀_mk_evalAt_congr h Zb)

/-- Being nonzero does not depend on the number of the vector of the half-interval: with values in a
Segal object the products with the numbering of the source, `j = 1`, whose frame the source turns by
a quarter turn along the free boundary, give the same nonzero theories. -/
theorem isNonzeroBoundaryTheory_iff_turned {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsNFoldSegal (C.obj (1 : ℕ))) (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (j : Fin 2) :
    IsNonzeroBoundaryTheory Zb ↔
      (∃ (q : FramedBordism (loopIndex 1 (zeroIndex 1)))
          (p : FreeBordism (loopIndex 2 (zeroIndex 1))),
        IsClosedCell 1 q ∧ IsTurnedProduct j 1 q p ∧
          IsNonzeroTwoMorphism (C.obj (1 : ℕ)) (valueAt Zb p)) ∨
      ∃ (q : FramedBordism (loopIndex 2 (zeroIndex 0)))
          (p : FreeBordism (loopIndex 3 (zeroIndex 0))),
        IsClosedCell 2 q ∧ IsTurnedProduct j 2 q p ∧
          IsNonzeroThreeMorphism (C.obj (1 : ℕ)) (valueAt Zb p) :=
  or_congr
    (exists_closedCell_turned_iff (n := 1) 1 j fun _ _ h => isNonzeroTwoMorphism_congr hC
      (isEquivalentObj_of_edge _ (nonempty_edge_evalAt hC Zb h).some))
    (exists_closedCell_turned_iff (n := 1) 2 j fun _ _ h => isNonzeroThreeMorphism_congr hC
      (isEquivalentObj_of_edge _ (nonempty_edge_evalAt hC Zb h).some))

end Place

/-! ### Nonzero cells in the category of finite tensor categories -/

section Presentation

open TensorCat TensorCat.TCPresentation

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {B D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k B D}

/-- A bimodule functor with a transformation to itself other than the identity labels a nonzero
2-morphism. -/
theorem isNonzeroTwoMorphism_two (f : M ⟶ N) (η : f ⟶ f) (hη : η ≠ 𝟙 f) :
    IsNonzeroTwoMorphism (A.obj (1 : ℕ))
      (NUpleSimplicialSpace.objMap (doubleArrowMap _ (P.one M) (P.one N)) (P.two f)) :=
  ⟨_, _, _, _, P.two f, IsEquivalentObj.refl _ _, P.three η,
    fun h => hη (P.eq_id_of_isEquivalentObj_idHom η h)⟩

/-- A bimodule transformation `η` that is changed by some transformation of its source to itself
labels a nonzero 3-morphism. -/
theorem isNonzeroThreeMorphism_three {f g : M ⟶ N} (η : f ⟶ g) (ζ : f ⟶ f) (hζ : ζ ≫ η ≠ η) :
    IsNonzeroThreeMorphism (A.obj (1 : ℕ))
      (NUpleSimplicialSpace.objMap (homSpaceArrow _ _ _)
        (NUpleSimplicialSpace.objMap (NUpleSimplicialSpace.homSpaceMap
          (doubleArrowMap _ (P.one M) (P.one N)) (P.two f) (P.two g)) (P.three η))) :=
  ⟨_, _, _, _, P.two f, P.two g, P.three η, IsEquivalentObj.refl _ _, P.three ζ,
    fun h => hζ (P.three_injective _ _ (isEquivalentObj_of_isCompositeArrow_of_complete
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _)
      (P.three_comp ζ η) h))⟩

/-- The identity functor of the vector spaces, as a 2-morphism, is nonzero, and so is its
identity transformation. -/
theorem isNonzero_id_vect :
    let v := P.one (.regular (.vect k))
    let d := doubleArrowMap _ v v
    let f := P.two (𝟙 (FinBimodCat.regular (.vect k)))
    IsNonzeroTwoMorphism (A.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap d f) ∧
      IsNonzeroThreeMorphism (A.obj (1 : ℕ))
        (NUpleSimplicialSpace.objMap (homSpaceArrow _ _ _) (NUpleSimplicialSpace.objMap
          (NUpleSimplicialSpace.homSpaceMap d f f) (P.three (𝟙 (𝟙 _))))) := by
  dsimp only
  obtain ⟨η, hη⟩ := exists_ne_id_hom_regular_vect (k := k)
  exact ⟨isNonzeroTwoMorphism_two P _ η hη,
    isNonzeroThreeMorphism_three P _ η (by rwa [Category.comp_id])⟩

end Presentation

/-! ### Nonzero cells in the bar construction -/

section Bar

open BarNonzero FurtherNotions.UnitScalar

variable {A : Type} [AddCommMonoid A]

/-- In the threefold delooping of a monoid the only 2-morphism is nonzero exactly when the monoid
is nontrivial. -/
theorem isNonzeroTwoMorphism_bar (p : (((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroTwoMorphism (bar 3 A) p ↔ Nontrivial A :=
  isNonzeroTwoMorphism_bar_iff p

/-- In the threefold delooping of a monoid the 3-morphisms are the elements, and an element is
nonzero exactly when adding some element changes it. -/
theorem isNonzeroThreeMorphism_bar (p : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroThreeMorphism (bar 3 A) p ↔ ∃ s, s + label A p ≠ label A p :=
  isNonzeroThreeMorphism_bar_iff p

/-- In the threefold delooping of the multiplicative monoid of `ℂ`, or of any monoid with zero,
the 3-morphisms are the elements, and an element is nonzero exactly when it is not `0`: nonzero
3-morphisms are nonzero vectors. -/
theorem isNonzeroThreeMorphism_bar_mul_iff {M : Type} [CommMonoidWithZero M]
    (p : ((((bar 3 (Additive M)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroThreeMorphism (bar 3 (Additive M)) p ↔ (label (Additive M) p).toMul ≠ 0 := by
  rw [isNonzeroThreeMorphism_bar_iff]
  constructor
  · rintro ⟨s, hs⟩ h
    exact hs (Additive.toMul.injective (by rw [toMul_add, h, mul_zero]))
  · intro h
    exact ⟨Additive.ofMul 0, fun e => h (by
      simpa [toMul_add] using (congrArg Additive.toMul e).symm)⟩

/-- In the threefold delooping of `ℕ∞` one 3-morphism is zero, the absorbing element `⊤`, and
another, the identity `0`, is nonzero. -/
theorem exists_zero_and_nonzero_bar :
    ∃ p q, ¬ IsNonzeroThreeMorphism (bar 3 ℕ∞) p ∧ IsNonzeroThreeMorphism (bar 3 ℕ∞) q := by
  obtain ⟨p, hp⟩ := (bijective_label ℕ∞).2 ⊤
  obtain ⟨q, hq⟩ := (bijective_label ℕ∞).2 0
  refine ⟨p, q, fun h => ?_, (isNonzeroThreeMorphism_bar_iff q).2 ⟨1, by simp [hq]⟩⟩
  obtain ⟨s, hs⟩ := (isNonzeroThreeMorphism_bar_iff p).1 h
  exact hs (by simp [hp])

/-- Being nonzero depends on the 2-morphism: beside the delooping of `ZMod 2`, a part with only
identities of top dimension has a zero 2-morphism, while the delooping keeps a nonzero one. -/
theorem exists_zero_and_nonzero_twoMorphism :
    ∃ (X : NUpleSimplicialSpace.{0} 3) (p q : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj),
      ¬ IsNonzeroTwoMorphism X p ∧ IsNonzeroTwoMorphism X q := by
  obtain ⟨p, hp⟩ := SplitBar.exists_bit_eq_false (A := ZMod 2)
  obtain ⟨q, hq⟩ := SplitBar.exists_isNonzeroTwoMorphism (A := ZMod 2)
  exact ⟨_, p, q, SplitBar.not_isNonzeroTwoMorphism p hp, hq⟩

/-- Where the 2-morphisms are the objects of a preadditive category and the 3-morphisms its
morphisms, nonzero means not a zero object: the double suspension gives back the notion of
linear categories. -/
theorem isNonzeroTwoMorphism_suspension_iff {C : Type} [SmallCategory C] [Preadditive C]
    (o X : C) :
    IsNonzeroTwoMorphism (SuspendedCategory.space C o) (SuspendedCategory.cell o X) ↔
      ¬ Limits.IsZero X :=
  ⟨fun h hX => SuspendedCategory.not_isNonzeroTwoMorphism_cell o hX h, fun h =>
    SuspendedCategory.isNonzeroTwoMorphism_cell o (u := (0 : X ⟶ X)) (v := 𝟙 X)
      fun e => h ((Limits.IsZero.iff_id_eq_zero X).2 e.symm)⟩

/-- In the double suspension of a preadditive category the 3-morphism given by a morphism `u` is
nonzero exactly when `u` is not `0`. -/
theorem isNonzeroThreeMorphism_suspension_iff {C : Type} [SmallCategory C] [Preadditive C]
    (o : C) {A B : C} (u : A ⟶ B) :
    IsNonzeroThreeMorphism (SuspendedCategory.space C o)
      ((FurtherNotions.SuspendedMorphism.reading o).morphism u) ↔ u ≠ 0 :=
  FurtherNotions.SuspendedMorphism.isNonzeroThreeMorphism_iff_ne_zero o u

/-- The endomorphism that changes a nonzero 3-morphism is one of its source, not of its target: in
the double suspension of the category of finite sets a map from one point to two points is zero,
although an endomorphism of the two points changes it. -/
theorem exists_not_isNonzeroThreeMorphism_point :
    ∃ (u : FintypeCat.Skeleton.mk.{0} 1 ⟶ FintypeCat.Skeleton.mk 2)
      (t : FintypeCat.Skeleton.mk 2 ⟶ FintypeCat.Skeleton.mk 2), u ≫ t ≠ u ∧
      ¬ IsNonzeroThreeMorphism (SuspendedCategory.space _ (FintypeCat.Skeleton.mk 1))
        ((FurtherNotions.SuspendedMorphism.reading _).morphism u) := by
  refine ⟨fun _ => ⟨(0 : Fin 2)⟩, fun _ => ⟨(1 : Fin 2)⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg ULift.down (congrFun h ⟨(0 : Fin 1)⟩)) (by decide)
  · obtain ⟨s, hs⟩ := (FurtherNotions.SuspendedMorphism.isNonzeroThreeMorphism_iff _ _).1 h
    exact hs rfl

/-- With values in the trivial 3-category no boundary theory is nonzero. -/
theorem not_isNonzeroBoundaryTheory_of_subsingleton [Subsingleton A]
    (Zb : (symmMonoidalFun (freeBoundaryBord 2)
      ((Functor.const SegalGamma).obj (bar 3 A))).Obj) :
    ¬ IsNonzeroBoundaryTheory Zb := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩)
  · exact not_nontrivial A ((isNonzeroTwoMorphism_bar_iff _).1 h)
  · obtain ⟨s, hs⟩ := (isNonzeroThreeMorphism_bar_iff _).1 h
    exact hs (Subsingleton.elim _ _)

/-- With values in the delooping of a monoid a boundary theory is nonzero, at the circle, exactly
when the monoid is nontrivial. -/
theorem isNonzeroBoundaryTheory_bar_iff (Zb : (symmMonoidalFun (freeBoundaryBord 2)
      ((Functor.const SegalGamma).obj (bar 3 A))).Obj) :
    IsNonzeroBoundaryTheory Zb ↔ Nontrivial A := by
  refine ⟨fun h => not_subsingleton_iff_nontrivial.1 fun _ =>
    not_isNonzeroBoundaryTheory_of_subsingleton Zb h, fun h => ?_⟩
  exact Or.inl ⟨_, _, isClosedCell_thickened_circle, isTimesHalfInterval_thickened_circle,
    (isNonzeroTwoMorphism_bar_iff _).2 h⟩

/-- One curve is enough: with values in any target a theory whose value at the thickened circle
times a half-interval is a nonzero 2-morphism is nonzero, whatever its values at the other curves
and at the surfaces are. -/
theorem isNonzeroBoundaryTheory_of_circle {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (h : IsNonzeroTwoMorphism (C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C
      (op CurveTimesHalfInterval.halfCurveLevel) CurveTimesHalfInterval.halfCurve).app (op ⦋0⦌)
        Zb)) :
    IsNonzeroBoundaryTheory Zb :=
  Or.inl ⟨_, _, isClosedCell_thickened_circle, isTimesHalfInterval_thickened_circle, h⟩

/-- One surface is enough: with values in any target a theory whose value at some nonempty closed
surface times a half-interval is a nonzero 3-morphism is nonzero, even if its values at all the
curves are zero. -/
theorem isNonzeroBoundaryTheory_of_surface {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj
      (op (NUpleSimplicialSpace.loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj
      (op (NUpleSimplicialSpace.loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (hq : IsClosedCell 2 q)
    (hp : IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0))
    (h : IsNonzeroThreeMorphism (C.obj (1 : ℕ))
      ((symmMonoidalFun.evalAt C (op (NUpleSimplicialSpace.loopIndex 3 (zeroIndex 0))) p).app
        (op ⦋0⦌) Zb)) :
    IsNonzeroBoundaryTheory Zb :=
  Or.inr ⟨q, p, hq, hp, h⟩

/-- The torus is such a surface: with values in any target a theory whose value at the torus times
a half-interval is a nonzero 3-morphism is nonzero. -/
theorem isNonzeroBoundaryTheory_of_torus {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (h : IsNonzeroThreeMorphism (C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C
      (op TorusTimesHalfInterval.halfTorusLevel) TorusTimesHalfInterval.halfTorus).app (op ⦋0⦌)
        Zb)) :
    IsNonzeroBoundaryTheory Zb :=
  isNonzeroBoundaryTheory_of_surface Zb isClosedCell_two_torus isTimesHalfInterval_torus h

/-- The empty manifold does not count, nor do manifolds with boundary: a theory whose values are
zero at all nonempty bordisms with free boundary that lie strictly between their intervals in the
first direction is not nonzero, although its value at the empty bordism may be the unit, which
is nonzero.  This is the zero theory of the source. -/
theorem not_isNonzeroBoundaryTheory_of_zero_off_empty
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (h₁ : ∀ p : FreeBordism (NUpleSimplicialSpace.loopIndex 2 (zeroIndex 1)),
      IsNonemptyBetween p → ¬ IsNonzeroTwoMorphism (C.obj (1 : ℕ)) (valueAt Zb p))
    (h₂ : ∀ p : FreeBordism (NUpleSimplicialSpace.loopIndex 3 (zeroIndex 0)),
      IsNonemptyBetween p → ¬ IsNonzeroThreeMorphism (C.obj (1 : ℕ)) (valueAt Zb p)) :
    ¬ IsNonzeroBoundaryTheory Zb := by
  rintro (⟨q, p, hq, hp, h⟩ | ⟨q, p, hq, hp, h⟩)
  · obtain ⟨w, hw⟩ := hq.2.2.1
    obtain ⟨z, hz, -⟩ := exists_mem_freeEnd hp hw
    refine h₁ p ⟨⟨z, hz⟩, fun z hz => ?_⟩ h
    obtain ⟨ha, hb⟩ := hq.2.2.2 _ (dropHalfInterval_mem hp (z := z) hz) 0 (by norm_num)
    exact ⟨((hp.2.2.2.1 0 0 0 rfl).2).trans_lt ha,
      hb.trans_eq ((hp.2.2.2.1 0 (Fin.last _) (Fin.last _) (hp.2.1 0)).1).symm⟩
  · obtain ⟨w, hw⟩ := hq.2.2.1
    obtain ⟨z, hz, -⟩ := exists_mem_freeEnd hp hw
    refine h₂ p ⟨⟨z, hz⟩, fun z hz => ?_⟩ h
    obtain ⟨ha, hb⟩ := hq.2.2.2 _ (dropHalfInterval_mem hp (z := z) hz) 0 (by norm_num)
    exact ⟨((hp.2.2.2.1 0 0 0 rfl).2).trans_lt ha,
      hb.trans_eq ((hp.2.2.2.1 0 (Fin.last _) (Fin.last _) (hp.2.1 0)).1).symm⟩

/-- The theory constant at the unit is nonzero in every target with a scalar besides one, an
endomorphism of the identity of the identity of the unit, so in every linear one: the trivial
boundary theory of the trivial theory is nonzero. -/
theorem isNonzeroBoundaryTheory_unitObj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (e : (C.obj (0 : ℕ)).Obj)
    (h : ∃ η, ¬ IsEquivalentObj ((TensorCat.twoHom (C.obj (1 : ℕ)) _ _).homSpace _ _) η
      ((TensorCat.twoHom (C.obj (1 : ℕ)) _ _).idHom (unitTwo C e))) :
    IsNonzeroBoundaryTheory (symmMonoidalFun.unitObj (freeBoundaryBord 2) C e) :=
  isNonzeroBoundaryTheory_of_circle _ (by
    rw [symmMonoidalFun.evalAt_unitObj]
    exact isNonzeroTwoMorphism_unitCell C e h)

/-- With values in the threefold delooping of a monoid, a symmetric monoidal target, a boundary
theory is nonzero exactly when the monoid is nontrivial. -/
theorem isNonzeroBoundaryTheory_deloopedMonoid_iff
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) (deloopedMonoid A)).Obj) :
    IsNonzeroBoundaryTheory Zb ↔ Nontrivial A := by
  refine ⟨?_, fun h => isNonzeroBoundaryTheory_of_circle Zb
    ((isNonzeroTwoMorphism_deloopedMonoid_iff _).2 h)⟩
  rintro (⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩)
  · exact (isNonzeroTwoMorphism_deloopedMonoid_iff _).1 h
  · exact nontrivial_of_isNonzeroThreeMorphism h

/-- There are nonzero boundary theories with values in a complete symmetric monoidal target, such
as the one constant at the unit of the delooping of `ℕ`. -/
theorem exists_isNonzeroBoundaryTheory :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete C ∧
      ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj, IsNonzeroBoundaryTheory Zb :=
  ⟨deloopedMonoid ℕ,
    isSymmetricMonoidalComplete_deloopedMonoid fun _ _ => Nat.eq_zero_of_add_eq_zero_right,
    symmMonoidalFun.unitObj _ _ fun _ => 0,
      (isNonzeroBoundaryTheory_deloopedMonoid_iff _).2 inferInstance⟩

/-- The theory with all values zero in the part `b` of the delooping of `ZMod 2` beside a zero
part. -/
def splitTheory (b : Bool) : (symmMonoidalFun (freeBoundaryBord 2)
    ((Functor.const SegalGamma).obj (SplitBar.split (ZMod 2)))).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun j =>
        { app := fun m => SSet.const ⟨(b, barSet.zero (ZMod 2) m.unop), fun _ => rfl⟩
          naturality := fun _ _ _ => by
            ext _ _
            exact Subtype.ext (Prod.ext rfl (Subtype.ext rfl)) }
      naturality := fun _ _ _ => by
        ext _ _ _
        rfl }

/-- Being nonzero depends on the boundary theory: with values in the delooping of `ZMod 2` beside
a zero part, the theory in the delooping is nonzero at the circle, and the one in the zero part
is zero on all curves and surfaces. -/
theorem exists_zero_and_nonzero_boundaryTheory :
    ∃ (X : NUpleSimplicialSpace.{0} 3) (Zb Zb' : (symmMonoidalFun (freeBoundaryBord 2)
      ((Functor.const SegalGamma).obj X)).Obj),
      ¬ IsNonzeroBoundaryTheory Zb ∧ IsNonzeroBoundaryTheory Zb' := by
  refine ⟨_, splitTheory false, splitTheory true, ?_, ?_⟩
  · rintro (⟨q, p, -, -, h⟩ | ⟨q, p, -, -, h⟩)
    · refine SplitBar.not_isNonzeroTwoMorphism _ ?_ h
      rw [splitTheory, MonoidalFunSanity.evalAt_ofNatTrans]
      rfl
    · refine SplitBar.not_isNonzeroThreeMorphism _ ?_ h
      rw [splitTheory, MonoidalFunSanity.evalAt_ofNatTrans]
      rfl
  · refine Or.inl ⟨_, _, isClosedCell_thickened_circle, isTimesHalfInterval_thickened_circle,
      SplitBar.isNonzeroTwoMorphism_of_bit_eq_true _ ?_⟩
    rw [splitTheory, MonoidalFunSanity.evalAt_ofNatTrans]
    rfl

end Bar

end

end HigherFusion.BoundaryTheorySanity
