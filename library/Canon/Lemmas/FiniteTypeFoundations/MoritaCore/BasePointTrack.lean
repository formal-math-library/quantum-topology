/-
The maps that homotopic maps and maps fixing a path induce on fundamental groups.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.TypeCircle

/-!
# Induced maps and tracks of base points

## Main results

* `FiniteTypeFoundations.MoritaCore.mapOfEq_eq_track`: homotopic maps differ by the track;
* `FiniteTypeFoundations.MoritaCore.mapOfEq_mulEquivOfPath`: maps fixing a path;
* `FiniteTypeFoundations.MoritaCore.mapOfEq_eq_conj_track`: maps homotopic to the identity;
* `FiniteTypeFoundations.MoritaCore.fromPath_eq_zpow`: loops running round a circle.
-/

open scoped Real unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

variable {Y : Type*} [TopologicalSpace Y]

/-- Equal maps induce one map. -/
theorem mapOfEq_congr {Z : Type*} [TopologicalSpace Z] {a b : C(Y, Z)} (h : a = b) {y : Y} {z : Z}
    (ha : a y = z) (hb : b y = z) (w : FundamentalGroup Y y) :
    mapOfEq a ha w = mapOfEq b hb w := by
  subst h
  rfl

/-- A map homotopic to another acts as that one moved along the track of the base point. -/
theorem mapOfEq_eq_track {x : Y} {k₀ k : C(Y, Y)} (H : k₀.Homotopy k) (hk : k x = x)
    (p : Path (k₀ x) x) (hp : ∀ t, p t = H (t, x)) (a : FundamentalGroup Y x) :
    mapOfEq k hk a = fundamentalGroupMulEquivOfPath p (map k₀ x a) := by
  have key : ∀ {y : Y} (hy : k x = y) (q : Path (k₀ x) y), (∀ t, q t = H (t, x)) →
      mapOfEq k hy a = fundamentalGroupMulEquivOfPath q (map k₀ x a) := by
    intro y hy q hq
    subst hy
    obtain rfl : q = H.evalAt x := Path.ext (funext hq)
    rw [mapOfEq_rfl_apply, map_eq_mulEquivOfPath_evalAt H x a]
  exact key hk p hp

/-- A map fixing a path pointwise commutes with the change of base point along it. -/
theorem mapOfEq_mulEquivOfPath {x y : Y} (k : C(Y, Y)) (hx : k x = x) (hy : k y = y)
    (p : Path x y) (hp : ∀ t, k (p t) = p t) (a : FundamentalGroup Y x) :
    fundamentalGroupMulEquivOfPath p (mapOfEq k hx a) =
      mapOfEq k hy (fundamentalGroupMulEquivOfPath p a) := by
  have key : ∀ {x' y' : Y} (hx' : k x = x') (hy' : k y = y') (q : Path x' y'),
      (∀ t, q t = k (p t)) → fundamentalGroupMulEquivOfPath q (mapOfEq k hx' a) =
        mapOfEq k hy' (fundamentalGroupMulEquivOfPath p a) := by
    intro x' y' hx' hy' q hq
    subst hx' hy'
    obtain rfl : q = p.map k.continuous := Path.ext (funext hq)
    rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, map_fundamentalGroupMulEquivOfPath]
  exact key hx hy p fun t => (hp t).symm

/-- A map homotopic to the identity with a fixed base point acts by the conjugation by the
track. -/
theorem mapOfEq_eq_conj_track {x : Y} {k : C(Y, Y)} (H : (ContinuousMap.id Y).Homotopy k)
    (hk : k x = x) (p : Path x x) (hp : ∀ t, p t = H (t, x)) (a : FundamentalGroup Y x) :
    mapOfEq k hk a = MulAut.conj (fromPath (Path.Homotopic.Quotient.mk p)) a := by
  refine Eq.trans ?_ (fundamentalGroupMulEquivOfPath_loop p a)
  have key : ∀ {y : Y} (hy : k x = y) (q : Path x y), (∀ t, q t = H (t, x)) →
      mapOfEq k hy a = fundamentalGroupMulEquivOfPath q a := by
    intro y hy q hq
    subst hy
    obtain rfl : q = H.evalAt x := Path.ext (funext hq)
    rw [mapOfEq_rfl_apply, map_eq_mulEquivOfPath_evalAt H x a]
    exact congrArg (fundamentalGroupMulEquivOfPath (H.evalAt x)) (map_id_apply x a)
  exact key hk p hp

/-- A loop running `n` times round a circle is the `n`-th power of the loop running once. -/
theorem fromPath_eq_zpow {x₀ : Y} (c : C(Circle, Y)) (hc : c 1 = x₀) (n : ℤ) (p : Path x₀ x₀)
    (hp : ∀ t : I, p t = c (Circle.exp (2 * π * n * t))) :
    fromPath (Path.Homotopic.Quotient.mk p) =
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)) ^ n := by
  have h : c (Circle.exp 0) = x₀ := by rw [Circle.exp_zero, hc]
  have hloop : fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 n)) =
      fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) ^ n :=
    (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective (by
      rw [map_zpow, Circle.fundamentalGroupEquiv_loop, Circle.fundamentalGroupEquiv_loop,
        ← ofAdd_zsmul, zsmul_one, Int.cast_id])
  have hmap : ∀ (k : ℤ) (q : Path x₀ x₀), (∀ t, q t = c (Circle.loop 0 k t)) →
      mapOfEq c h (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 k))) =
        fromPath (Path.Homotopic.Quotient.mk q) := fun k q hq => by
    rw [mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => (hq t).symm))
  rw [← hmap n p fun t => (hp t).trans (congrArg c (congrArg Circle.exp (by ring))),
    ← hmap 1 ((circleLoop c).cast hc.symm hc.symm) fun t =>
      congrArg c (congrArg Circle.exp (by push_cast; ring)), hloop, map_zpow]

/-- The points of the unit circle in the two coordinates. -/
theorem circlePlane_eq_repr (z : Circle) :
    Surface.circlePlane z = Complex.orthonormalBasisOneI.repr (z : ℂ) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [Surface.circlePlane]

end FiniteTypeFoundations.MoritaCore
