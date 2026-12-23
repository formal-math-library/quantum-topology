import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.AffineGrassmannian.GeneralLinearTwo
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Mathlib.Data.Complex.Basic

/-!
# Tests for the affine Grassmannian

* The loop group and the arc group: every algebra map `H → R((t))` is a point of the loop group,
  and the arc group is a subgroup of the loop group.
* The cosets: two loops give the same point of the affine Grassmannian exactly when they differ
  by right multiplication by an arc; the loop group acts transitively on the left and the
  stabiliser of the base point is the arc group.
* Values: the affine Grassmannian of the trivial group is a point; that of the multiplicative
  group over a field, in particular over `ℂ`, is the set of integers, through the order of a
  Laurent series.  The loops `1 + t` and `1` give the same point, the loops `t` and `1` do not.
* A group that is not commutative, `GL₂` over a field: a loop with matrix `diag(t, 1)` does not
  give the base point, and left multiplication by a unipotent arc moves its point.
-/

namespace AlgebraicGeometry.AffineGrassmannianTests

open HopfAlgebra WithConv

section Cosets

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The loop group consists of the points of `Spec H` with values in `R((t))`: every map of
`k`-algebras `H → R((t))` is a loop, and different maps are different loops. -/
theorem bijective_ofAlgHom :
    Function.Bijective
      (Points.ofAlgHom k H : (H →ₐ[k] LaurentSeries R) → LoopGroup k H R) := by
  refine ⟨fun f g h => ?_, fun u => ⟨(Units.val u).ofConv, ?_⟩⟩
  · have := congrArg (fun u : LoopGroup k H R => (Units.val u).ofConv) h
    exact AlgHom.ext fun x => congrArg (fun φ : H →ₐ[k] LaurentSeries R => φ x) this
  · exact Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))

/-- The arc given by a map of `k`-algebras `f : H → R[[t]]` is, as a loop, the map `f` followed
by the inclusion of power series in Laurent series. -/
theorem toLoopGroup_ofAlgHom (f : H →ₐ[k] PowerSeries R) (x : H) :
    (Units.val (ArcGroup.toLoopGroup k H R (Points.ofAlgHom k H f))).ofConv x =
      HahnSeries.ofPowerSeries ℤ R (f x) :=
  rfl

/-- The arc group is a subgroup of the loop group: the map from arcs to loops is injective. -/
theorem toLoopGroup_injective : Function.Injective (ArcGroup.toLoopGroup k H R) := by
  intro a b hab
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  have h := congrArg (fun u : LoopGroup k H R => (Units.val u).ofConv x) hab
  exact HahnSeries.ofPowerSeries_injective h

/-- Two loops give the same point of the affine Grassmannian exactly when the second is the
first multiplied on the right by an arc. -/
theorem ofLoop_eq_ofLoop_iff (g g' : LoopGroup k H R) :
    AffineGrassmannian.ofLoop k H R g = AffineGrassmannian.ofLoop k H R g' ↔
      ∃ a : ArcGroup k H R, g * ArcGroup.toLoopGroup k H R a = g' := by
  rw [AffineGrassmannian.ofLoop, AffineGrassmannian.ofLoop, QuotientGroup.eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [inv_mul_cancel_left]⟩

/-- Multiplying a loop on the right by an arc does not change its point of the affine
Grassmannian. -/
theorem ofLoop_mul_toLoopGroup (g : LoopGroup k H R) (a : ArcGroup k H R) :
    AffineGrassmannian.ofLoop k H R (g * ArcGroup.toLoopGroup k H R a) =
      AffineGrassmannian.ofLoop k H R g :=
  ((ofLoop_eq_ofLoop_iff k H R g _).2 ⟨a, rfl⟩).symm

/-- Every point of the affine Grassmannian is the coset of a loop. -/
theorem ofLoop_surjective : Function.Surjective (AffineGrassmannian.ofLoop k H R) :=
  QuotientGroup.mk_surjective

/-- The loop group acts on the affine Grassmannian by left multiplication of loops. -/
theorem smul_ofLoop (g g' : LoopGroup k H R) :
    g • AffineGrassmannian.ofLoop k H R g' = AffineGrassmannian.ofLoop k H R (g * g') :=
  rfl

/-- The loop group acts transitively on the affine Grassmannian by left multiplication. -/
theorem isPretransitive :
    MulAction.IsPretransitive (LoopGroup k H R) (AffineGrassmannian k H R) :=
  inferInstance

/-- The loops fixing the base point of the affine Grassmannian are the arcs. -/
theorem stabilizer_ofLoop_one :
    MulAction.stabilizer (LoopGroup k H R) (AffineGrassmannian.ofLoop k H R 1) =
      (ArcGroup.toLoopGroup k H R).range :=
  MulAction.stabilizer_quotient _

/-- The affine Grassmannian of the trivial group, whose coordinate ring is `k`, is a point. -/
theorem subsingleton_trivial : Subsingleton (AffineGrassmannian k k R) := by
  have : Subsingleton (LoopGroup k k R) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  exact Quotient.instSubsingletonQuotient _

end Cosets

section MultiplicativeGroup

variable (F : Type*) [Field F]

/-- In the affine Grassmannian of the multiplicative group over a field `F`, the loops `T ↦ u`
and `T ↦ v`, for units `u` and `v` of `F((t))`, give the same point exactly when `u` and `v`
have the same order. -/
theorem ofLoop_gmPointOfUnit_eq_iff (u v : (LaurentSeries F)ˣ) :
    AffineGrassmannian.ofLoop F (LaurentPolynomial F) F (gmPointOfUnit F (LaurentSeries F) u) =
        AffineGrassmannian.ofLoop F (LaurentPolynomial F) F
          (gmPointOfUnit F (LaurentSeries F) v) ↔
      (u : LaurentSeries F).order = (v : LaurentSeries F).order :=
  HopfAlgebra.mk_gmPointOfUnit_eq_iff F (LaurentSeries.ofPowerSeriesAlgHom F F) (fun _ => rfl) u v

/-- The affine Grassmannian of the multiplicative group over a field `F` is the set of
integers: the classes of the loops `T ↦ tⁿ` are distinct and exhaust it. -/
theorem bijective_ofLoop_singleUnit :
    Function.Bijective fun n : ℤ =>
      AffineGrassmannian.ofLoop F (LaurentPolynomial F) F
        (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F n)) :=
  bijective_mk_gmPointOfUnit_singleUnit F (LaurentSeries.ofPowerSeriesAlgHom F F) fun _ => rfl

/-- The affine Grassmannian `ℂ((t))ˣ / ℂ[[t]]ˣ` of the complex multiplicative group is the set of
integers. -/
theorem bijective_ofLoop_singleUnit_complex :
    Function.Bijective fun n : ℤ =>
      AffineGrassmannian.ofLoop ℂ (LaurentPolynomial ℂ) ℂ
        (gmPointOfUnit ℂ (LaurentSeries ℂ) (LaurentSeries.singleUnit ℂ n)) :=
  bijective_ofLoop_singleUnit ℂ

/-- The loop `T ↦ t` of the multiplicative group is not in the coset of the unit loop. -/
theorem ofLoop_singleUnit_one_ne :
    AffineGrassmannian.ofLoop F (LaurentPolynomial F) F
        (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F 1)) ≠
      AffineGrassmannian.ofLoop F (LaurentPolynomial F) F 1 := by
  rw [← gmPointOfUnit_one F (LaurentSeries F), Ne, ofLoop_gmPointOfUnit_eq_iff,
    LaurentSeries.order_singleUnit, Units.val_one, HahnSeries.order_one]
  exact one_ne_zero

/-- The loop `T ↦ 1 + t` of the multiplicative group is in the coset of the unit loop, since
`1 + t` is invertible in `F[[t]]`: a unit `u` of `F((t))` of order `0` which is `1` plus a
multiple of `t` gives the base point. -/
theorem ofLoop_one_add_single_eq (u : (LaurentSeries F)ˣ)
    (hu : (u : LaurentSeries F) = 1 + HahnSeries.single 1 1) :
    AffineGrassmannian.ofLoop F (LaurentPolynomial F) F (gmPointOfUnit F (LaurentSeries F) u) =
      AffineGrassmannian.ofLoop F (LaurentPolynomial F) F 1 := by
  have hX : IsUnit (1 + PowerSeries.X : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  rw [← gmPointOfUnit_one F (LaurentSeries F), ofLoop_gmPointOfUnit_eq_iff, Units.val_one,
    HahnSeries.order_one, LaurentSeries.order_eq_zero_iff_mem_range]
  refine ⟨hX.unit, Units.ext ?_⟩
  rw [hu, Units.coe_map, IsUnit.unit_spec]
  simp

end MultiplicativeGroup

section GeneralLinearTwo

open HopfPoint

variable (F : Type*) [Field F]

/-- The entries of an arc of `GL₂`, seen as a loop, are its entries as power series. -/
theorem toLoopGroup_val_x (b : ArcGroup F (GLTwo F) F) (i j : Fin 2) :
    (Units.val (ArcGroup.toLoopGroup F (GLTwo F) F b)).ofConv (GLTwo.x i j) =
      HahnSeries.ofPowerSeries ℤ F ((Units.val b).ofConv (GLTwo.x i j)) :=
  rfl

/-- In the affine Grassmannian of `GL₂` over a field, a loop with matrix `diag(t, 1)` is not
in the coset of the unit loop: its determinant `t` is not invertible in `F[[t]]`. -/
theorem ofLoop_ne_ofLoop_one_of_diagonal (g : LoopGroup F (GLTwo F) F)
    (hg : ∀ i j, (Units.val g).ofConv (GLTwo.x i j) =
      Matrix.diagonal ![(HahnSeries.single 1 1 : LaurentSeries F), 1] i j) :
    AffineGrassmannian.ofLoop F (GLTwo F) F g ≠ AffineGrassmannian.ofLoop F (GLTwo F) F 1 := by
  intro h
  obtain ⟨b, hb⟩ := (ofLoop_eq_ofLoop_iff F (GLTwo F) F _ _).1 h
  have h00 := congrArg (fun u : LoopGroup F (GLTwo F) F => (Units.val u).ofConv (GLTwo.x 0 0)) hb
  simp only [GLTwo.mul_val_x, GLTwo.one_val_x, Fin.sum_univ_two, hg, toLoopGroup_val_x] at h00
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.diagonal_apply_ne, zero_mul, add_zero, if_true] at h00
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ F)] at h00
  have h1 := congrArg (PowerSeries.constantCoeff (R := F)) (HahnSeries.ofPowerSeries_injective h00)
  simp at h1

/-- In the affine Grassmannian of `GL₂` over a field, the arc group moves the point of a loop
`g` with matrix `diag(t, 1)`: for an arc `a` with the unipotent matrix of rows `(1, 1)` and
`(0, 1)`, the loops `a g` and `g` give different points, since `g⁻¹ a g` has the entry `t⁻¹`.
So the points are the cosets for right multiplication only. -/
theorem ofLoop_toLoopGroup_mul_ne (g : LoopGroup F (GLTwo F) F) (a : ArcGroup F (GLTwo F) F)
    (hg : ∀ i j, (Units.val g).ofConv (GLTwo.x i j) =
      Matrix.diagonal ![(HahnSeries.single 1 1 : LaurentSeries F), 1] i j)
    (ha : ∀ i j, (Units.val a).ofConv (GLTwo.x i j) = (!![1, 1; 0, 1] : Matrix _ _ _) i j) :
    AffineGrassmannian.ofLoop F (GLTwo F) F (ArcGroup.toLoopGroup F (GLTwo F) F a * g) ≠
      AffineGrassmannian.ofLoop F (GLTwo F) F g := by
  intro h
  obtain ⟨b, hb⟩ := (ofLoop_eq_ofLoop_iff F (GLTwo F) F _ _).1 h
  have h01 := congrArg (fun u : LoopGroup F (GLTwo F) F => (Units.val u).ofConv (GLTwo.x 0 1)) hb
  have h11 := congrArg (fun u : LoopGroup F (GLTwo F) F => (Units.val u).ofConv (GLTwo.x 1 1)) hb
  simp only [GLTwo.mul_val_x, Fin.sum_univ_two, hg, ha, toLoopGroup_val_x] at h01 h11
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, map_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.diagonal_apply_eq, one_mul, Matrix.cons_val_one, ne_eq, one_ne_zero,
    not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero, add_zero, zero_ne_one, mul_one,
    zero_add, map_zero, zero_mul] at h01 h11
  rw [h11, ← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ F),
    ← map_add, ← map_zero (HahnSeries.ofPowerSeries ℤ F)] at h01
  have h1 := congrArg (PowerSeries.constantCoeff (R := F)) (HahnSeries.ofPowerSeries_injective h01)
  simp at h1

/-- There are a loop of `GL₂` with matrix `diag(t, 1)` and an arc with the unipotent matrix of
rows `(1, 1)` and `(0, 1)`. -/
theorem exists_loop_arc_generalLinearTwo :
    ∃ (g : LoopGroup F (GLTwo F) F) (a : ArcGroup F (GLTwo F) F),
      (∀ i j, (Units.val g).ofConv (GLTwo.x i j) =
        Matrix.diagonal ![(HahnSeries.single 1 1 : LaurentSeries F), 1] i j) ∧
      ∀ i j, (Units.val a).ofConv (GLTwo.x i j) = (!![1, 1; 0, 1] : Matrix _ _ _) i j :=
  ⟨GLTwo.pointOfMatrix _ (by simp), GLTwo.pointOfMatrix _ (by simp),
    GLTwo.pointOfMatrix_val_x _ _, GLTwo.pointOfMatrix_val_x _ _⟩

end GeneralLinearTwo

end AlgebraicGeometry.AffineGrassmannianTests
