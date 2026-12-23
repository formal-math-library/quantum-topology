import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Mathlib.Analysis.Complex.Circle

/-!
# Tied loops and the circle

Small rewritings of tied loops and of the parametrised unit circle, and the isomorphism of
groups of loops, multiplied in the order they are run, along a homeomorphism.

## Main results

* `Export.concatMk_tie_assoc`: the two bracketings of a tied loop have one class.
* `Export.coe_circle_exp_two_pi`: the unit circle by the complex exponential.
* `Export.concatCongr`: the isomorphism along a homeomorphism.
-/

noncomputable section

open FundamentalGroup

namespace Export

/-- The two bracketings of a loop tied along a path have one class. -/
theorem concatMk_tie_assoc {X : Type*} [TopologicalSpace X] {x b : X} (w : Path x b)
    (l : Path b b) :
    Concat.mk (w.trans (l.trans w.symm)) = Concat.mk ((w.trans l).trans w.symm) := by
  simp [Concat.mk, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The point at time `t` of the unit circle run once is `exp (2π i t)`. -/
theorem coe_circle_exp_two_pi (t : ℝ) :
    (Circle.exp (2 * Real.pi * t) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
  rw [Circle.coe_exp]
  push_cast
  ring_nf

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem bijective_map_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) : Function.Bijective (FundamentalGroup.map (h : C(X, Y)) x) := by
  have key : ∀ {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (a : X),
      Function.Injective (FundamentalGroup.map (h : C(X, Y)) a) := by
    intro X Y _ _ h a p q hpq
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    refine Path.Homotopic.Quotient.eq.2 ?_
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 hpq
    exact ⟨{
      toFun := fun z => h.symm (F z)
      map_zero_left := fun t => by
        show h.symm (F (0, t)) = p t
        rw [F.apply_zero]; exact h.symm_apply_apply _
      map_one_left := fun t => by
        show h.symm (F (1, t)) = q t
        rw [F.apply_one]; exact h.symm_apply_apply _
      prop' := fun s t ht => by
        show h.symm (F (s, t)) = p t
        rw [F.eq_fst s ht]; exact h.symm_apply_apply _ }⟩
  refine ⟨key h x, fun q => ?_⟩
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q.map h.symm.continuous).cast (h.symm_apply_apply x).symm (h.symm_apply_apply x).symm)),
    ?_⟩
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk q
  congr 1
  ext t
  exact h.apply_symm_apply (q t)

/-- The isomorphism of groups of loops along a homeomorphism, both multiplied in the order the
loops are run. -/
def concatCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X) :
    Concat X x ≃* Concat Y (h x) :=
  MulEquiv.op (MulEquiv.ofBijective (FundamentalGroup.map (h : C(X, Y)) x)
    (bijective_map_homeomorph h x))

/-- The isomorphism carries the class of a loop to the class of its image. -/
theorem concatCongr_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {x : X} (p : Path x x) : concatCongr h x (Concat.mk p) = Concat.mk (p.map h.continuous) :=
  rfl

/-- A change of base point goes along a homeomorphism. -/
theorem concatCongr_basepointChange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {x y : X} (c : Path x y) (q : Concat X x) :
    concatCongr h y (Concat.basepointChange c q) =
      Concat.basepointChange (c.map h.continuous) (concatCongr h x q) := by
  obtain ⟨q⟩ := q
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  refine congrArg MulOpposite.op ?_
  show Path.Homotopic.Quotient.map ((Path.Homotopic.Quotient.mk c).symm.trans
    ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk c))) (h : C(X, Y)) = _
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm]
  rfl

/-- Induced maps commute with the isomorphisms along homeomorphisms. -/
theorem concatCongr_map {A X B Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y] (i : C(A, X)) (j : C(B, Y)) (k : A ≃ₜ B)
    (h : X ≃ₜ Y) (hc : ∀ a, j (k a) = h (i a)) (a : A) (q : Concat A a) :
    Concat.map j (hc a) (concatCongr k a q) = concatCongr h (i a) (Concat.map i rfl q) := by
  obtain ⟨q⟩ := q
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  refine congrArg MulOpposite.op ?_
  show FundamentalGroup.mapOfEq j (hc a)
      (FundamentalGroup.map (k : C(A, B)) a (Path.Homotopic.Quotient.mk γ)) =
    FundamentalGroup.map (h : C(X, Y)) (i a)
      (FundamentalGroup.mapOfEq i rfl (Path.Homotopic.Quotient.mk γ))
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  show Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.map
    (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) (k : C(A, B))) j) _ _ =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.cast
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) i) _ _) (h : C(X, Y))
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  exact hc (γ t)

end Export

end
