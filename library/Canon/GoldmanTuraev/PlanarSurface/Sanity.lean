/-
Tests for planar surfaces: the disc, the annulus and a pair of pants.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.GoldmanTuraev.Annulus
import Canon.Lemmas.GoldmanTuraev.Surface.Boundary
import Canon.Lemmas.GoldmanTuraev.TwoHoles
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for planar surfaces

* The disc, the annulus and a pair of pants are planar surfaces; two holes are never concentric.
* The surface is compact, contains its boundary circles and not the points inside the holes; its
  interior misses the boundary circles, which are disjoint.
* In the plane, the interior of the surface is its open part, and its frontier consists of the
  outer circle and the boundary circles of the holes.
* The surface is oriented as the plane, and its interior is included as it stands.
* In `π` the left factor of a product is run first.
* For the annulus the clockwise outer loop is a standard system: it has winding number `-1` and
  generates the group, and it is freely homotopic to the clockwise boundary of the hole.  Its
  inverse and the trivial loop are no standard systems.
* A disc with two holes has a standard system, and its two loops in the other order do not
  multiply to the outer loop; two generators with the right product that go around the holes in the
  other order are no standard system.
-/

noncomputable section

namespace GoldmanTuraev.PlanarSurfaceSanity

open Real Metric
open scoped unitInterval

open PlanarSurface Annulus

/-- The norm of a point of the horizontal axis. -/
theorem norm_axis (a : ℝ) : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- The closed unit disc, based at angle `0`. -/
def disc : PlanarSurface 0 where
  centre := 0
  radius := 1
  holeCentre := Fin.elim0
  holeRadius := Fin.elim0
  baseAngle := 0
  radius_pos := one_pos
  holeRadius_pos i := i.elim0
  subset_ball i := i.elim0
  disjoint i := i.elim0

/-- The unit disc with two small holes. -/
def pants : PlanarSurface 2 where
  centre := 0
  radius := 1
  holeCentre := ![!₂[-1 / 2, 0], !₂[1 / 2, 0]]
  holeRadius _ := 1 / 4
  baseAngle := -π / 2
  radius_pos := one_pos
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine closedBall_subset_ball' ?_
    fin_cases i <;> norm_num [dist_zero_right, norm_axis]
  disjoint i j h := by
    refine closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- The holes of a surface are not concentric. -/
theorem holeCentre_injective {n : ℕ} (P : PlanarSurface n) : Function.Injective P.holeCentre := by
  intro i j h
  by_contra hij
  exact Set.disjoint_left.1 (P.disjoint hij) (mem_closedBall_self (P.holeRadius_pos i).le)
    (h ▸ mem_closedBall_self (P.holeRadius_pos j).le)

/-- The surface is compact. -/
theorem isCompact_carrier {n : ℕ} (P : PlanarSurface n) : IsCompact P.carrier :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)

/-- The centre of a hole is not on the surface. -/
theorem holeCentre_notMem {n : ℕ} (P : PlanarSurface n) (i : Fin n) :
    P.holeCentre i ∉ P.carrier :=
  fun h => h.2 (Set.mem_iUnion.2 ⟨i, mem_ball_self (P.holeRadius_pos i)⟩)

/-- The centre of the annulus is not on it. -/
theorem zero_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ annulus.carrier :=
  holeCentre_notMem annulus 0

/-- The clockwise outer loop of the annulus has winding number `-1`. -/
theorem annulus_winding : winding annulus.outerLoop = Multiplicative.ofAdd (-1) :=
  winding_outerLoop

/-- The clockwise outer loop of the annulus is freely homotopic to the clockwise boundary of the
hole. -/
theorem annulus_classOf_outerLoop : annulus.classOf annulus.outerLoop = annulus.holeClass 0 :=
  classOf_outerLoop

/-- A point of the annulus and points outside it. -/
theorem annulus_points :
    !₂[(3 / 4 : ℝ), 0] ∈ annulus.carrier ∧ !₂[(1 / 4 : ℝ), 0] ∉ annulus.carrier ∧
      !₂[(2 : ℝ), 0] ∉ annulus.carrier := by
  norm_num [carrier, annulus, norm_axis]

/-- The boundary circle of a hole is on the surface and not in its interior. -/
theorem holePoint_mem_not_mem {n : ℕ} (P : PlanarSurface n) (i : Fin n) (a : ℝ) :
    circlePoint (P.holeCentre i) (P.holeRadius i) a ∈ P.carrier ∧
      circlePoint (P.holeCentre i) (P.holeRadius i) a ∉ P.openPart :=
  ⟨P.holePoint_mem_carrier i a, fun h => h.2 (Set.mem_iUnion.2 ⟨i, mem_closedBall.2
    (dist_circlePoint _ _ a (P.holeRadius_pos i).le).le⟩)⟩

/-- The boundary circles of two holes are disjoint. -/
theorem holePoint_ne {n : ℕ} (P : PlanarSurface n) {i j : Fin n} (h : i ≠ j) (a b : ℝ) :
    circlePoint (P.holeCentre i) (P.holeRadius i) a ≠
      circlePoint (P.holeCentre j) (P.holeRadius j) b := fun e =>
  Set.disjoint_left.1 (P.disjoint h)
    (mem_closedBall.2 (dist_circlePoint _ _ a (P.holeRadius_pos i).le).le)
    (e ▸ mem_closedBall.2 (dist_circlePoint _ _ b (P.holeRadius_pos j).le).le)

/-- The boundary circle of a hole and the outer circle are disjoint. -/
theorem holePoint_ne_outer {n : ℕ} (P : PlanarSurface n) (i : Fin n) (a b : ℝ) :
    circlePoint (P.holeCentre i) (P.holeRadius i) a ≠ circlePoint P.centre P.radius b := fun e =>
  (mem_ball.1 (e ▸ P.subset_ball i (mem_closedBall.2
    (dist_circlePoint _ _ a (P.holeRadius_pos i).le).le))).ne
    (dist_circlePoint _ _ b P.radius_pos.le)

/-- The open part is the whole interior of the surface in the plane. -/
theorem interior_carrier {n : ℕ} (P : PlanarSurface n) : interior P.carrier = P.openPart :=
  P.interior_carrier

/-- The surface has `n + 1` boundary circles: its frontier in the plane consists of the outer
circle and those of the holes. -/
theorem frontier_carrier {n : ℕ} (P : PlanarSurface n) : frontier P.carrier =
    sphere P.centre P.radius ∪ ⋃ i, sphere (P.holeCentre i) (P.holeRadius i) :=
  P.frontier_carrier

/-- The base point is on the outer circle, outside the interior. -/
theorem basePoint_outer {n : ℕ} (P : PlanarSurface n) :
    dist (P.basePoint : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius ∧
      (P.basePoint : EuclideanSpace ℝ (Fin 2)) ∉ P.openPart := by
  have h := dist_circlePoint P.centre P.radius P.baseAngle P.radius_pos.le
  exact ⟨h, fun hp => (mem_ball.1 hp.1).ne h⟩

/-- The outer circle is no point: the base point is not its centre. -/
theorem basePoint_ne_centre {n : ℕ} (P : PlanarSurface n) :
    (P.basePoint : EuclideanSpace ℝ (Fin 2)) ≠ P.centre := fun h =>
  P.radius_pos.ne (dist_eq_zero.2 h ▸ (basePoint_outer P).1)

/-- The base point of the annulus is `(1, 0)`. -/
theorem annulus_basePoint :
    (annulus.basePoint : EuclideanSpace ℝ (Fin 2)) = !₂[(1 : ℝ), 0] := by
  simp [PlanarSurface.basePoint, circlePoint, annulus]

/-- The base point of the pair of pants, at the angle `-π/2`, is its lowest point. -/
theorem pants_basePoint :
    (pants.basePoint : EuclideanSpace ℝ (Fin 2)) = !₂[(0 : ℝ), -1] := by
  have h : -π / 2 = -(π / 2) := by ring
  simp [PlanarSurface.basePoint, circlePoint, pants, h]

/-- The surface is oriented as the plane: the inclusion of its interior in the plane preserves
orientation. -/
theorem orientation_preserves {n : ℕ} (P : PlanarSurface n) :
    P.orientation.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : P.openPart → EuclideanSpace ℝ (Fin 2)) :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- The inclusion of the interior in the surface leaves every point in place. -/
theorem coe_inclusion {n : ℕ} (P : PlanarSurface n) (x : P.openPart) :
    (P.inclusion x : EuclideanSpace ℝ (Fin 2)) = x :=
  rfl

/-- In a product in `π` the left factor is run first. -/
theorem pi_mul {n : ℕ} (P : PlanarSurface n) (a b : P.Pi) :
    FundamentalGroup.toPath (a * b).unop =
      (FundamentalGroup.toPath a.unop).trans (FundamentalGroup.toPath b.unop) :=
  rfl

/-- For the disc the empty family is a standard system: its group is trivial. -/
theorem disc_isStandardSystem : disc.IsStandardSystem ![] := by
  have : SimplyConnectedSpace disc.carrier := by
    have hc : disc.carrier = closedBall 0 1 := by simp [carrier, disc]
    rw [hc]
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    infer_instance
  have hs : Subsingleton disc.Pi := MulOpposite.unop_injective.subsingleton
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨1, Subsingleton.elim _ _⟩⟩,
    fun i => i.elim0, Subsingleton.elim _ _⟩

/-- The clockwise outer loop is a standard system of the annulus. -/
theorem annulus_isStandardSystem : annulus.IsStandardSystem ![annulus.outerLoop] :=
  Annulus.isStandardSystem

/-- The counterclockwise outer loop is no standard system. -/
theorem annulus_inv_not_isStandardSystem :
    ¬annulus.IsStandardSystem ![annulus.outerLoop⁻¹] := by
  intro h
  have h' := congrArg winding h.2.2
  rw [show List.ofFn ![annulus.outerLoop⁻¹] = [annulus.outerLoop⁻¹] from rfl,
    List.prod_singleton, map_inv, winding_outerLoop] at h'
  exact absurd (congrArg Multiplicative.toAdd h') (by decide)

/-- The trivial loop is no standard system. -/
theorem annulus_one_not_isStandardSystem : ¬annulus.IsStandardSystem ![1] := by
  intro h
  have h' := congrArg (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))
    (h.1.1 (a₁ := FreeGroup.of (0 : Fin 1)) (a₂ := 1) (by simp))
  simp at h'

/-- A disc with two holes has a standard system: `γ₁ γ₂` is the clockwise outer loop and
`γ₂ γ₁` is not. -/
theorem exists_isStandardSystem_two :
    ∃ (P : PlanarSurface 2) (γ : Fin 2 → P.Pi),
      P.IsStandardSystem γ ∧ γ 1 * γ 0 ≠ P.outerLoop :=
  ⟨TwoHoles.twoHoles, TwoHoles.exists_isStandardSystem⟩

/-- The loops of a standard system go around the holes in their order: with two holes the loops
`γ₁ γ₂ γ₁⁻¹` and `γ₁` generate the group freely and have the same product, but the second goes
around the first hole. -/
theorem exists_isStandardSystem_two_order :
    ∃ (P : PlanarSurface 2) (γ : Fin 2 → P.Pi),
      P.IsStandardSystem γ ∧ ¬P.IsStandardSystem ![γ 0 * γ 1 * (γ 0)⁻¹, γ 0] := by
  obtain ⟨γ, h, -⟩ := TwoHoles.exists_isStandardSystem
  refine ⟨_, γ, h, fun h' => ?_⟩
  obtain ⟨e, he⟩ := Goldman.exists_conj_of_freeClassOf_eq ((h'.2.1 1).trans (h.2.1 1).symm)
  have hc : γ 1 = MulOpposite.op (FundamentalGroup.fromPath e) * γ 0 *
      (MulOpposite.op (FundamentalGroup.fromPath e))⁻¹ := MulOpposite.unop_injective he
  obtain ⟨w, hw⟩ := h.1.2 (MulOpposite.op (FundamentalGroup.fromPath e))
  have h1 := congrArg (FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1])
    (h.1.1 (a₁ := FreeGroup.of 1) (a₂ := w * FreeGroup.of 0 * w⁻¹) (by simp [hw, ← hc]))
  exact absurd (by simpa using h1) (show (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 by decide)

end GoldmanTuraev.PlanarSurfaceSanity

end
