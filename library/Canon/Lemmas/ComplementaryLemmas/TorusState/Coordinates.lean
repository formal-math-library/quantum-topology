/-
A coordinate and loops on the square torus.
-/
import Canon.Algebra.Vertex.FreeBoson.TwistedState
import Canon.Lemmas.ComplementaryLemmas.TorusState.Elliptic
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.StatementNotions.EynardOrantin.Torus

/-!
# A coordinate and loops on the square torus

A multiple of the coordinate of the plane is a coordinate at the point `0` of `ℂ / (ℤ + iℤ)` whose
image contains the closed unit disc. The straight loops of class `m + ni` can be chosen off `0`.

## Main definitions

* `ComplementaryLemmas.TorusState.intersection`: the intersection form.
* `ComplementaryLemmas.TorusState.torusLoop`: the loops.

## Main results

* `ComplementaryLemmas.TorusState.exists_coordinates`: the coordinate.
-/

open Complex EynardOrantin.Torus Filter Manifold Manifold.SquareTorus Set
open TopologicalRecursion TopologicalRecursion.SquareTorusCurve
open scoped ContDiff Real Topology

noncomputable section

namespace ComplementaryLemmas.TorusState

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The point `0` of the plane lies over the point `0`. -/
theorem proj_zero : proj 0 = 0 := mem_lattice_iff.1 (zero_mem _)

/-- It is the representative of this point. -/
theorem lift_zero : lift 0 = 0 := by
  have h : ((AddCircle.equivIco (1 : ℝ) 0 (0 : AddCircle (1 : ℝ)) : ℝ)) = 0 := by
    rw [← AddCircle.coe_zero, AddCircle.coe_equivIco_mk_apply]
    simp
  exact Complex.ext h h

/-- The chart at the point `0` takes it to `0`. -/
theorem chartAt_zero : chartAt ℂ (0 : SquareTorus) 0 = 0 := by
  have h := isLocalHomeomorph_proj.localInverseAt_apply_self (x := lift 0)
  rw [proj_lift, lift_zero] at h
  rw [chartAt_eq, lift_zero]
  exact h

/-- **A coordinate at the point `0`** whose image contains the closed unit disc: a multiple of the
coordinate of the plane. -/
theorem exists_coordinates : ∃ (c : BoundaryCoordinates SquareTorus 1) (s : ℂ), s ≠ 0 ∧
    c.point 0 = 0 ∧ ∀ w, (c.coord 0).symm w = proj (s * w) := by
  have h0 : (0 : ℂ) ∈ (chartAt ℂ (0 : SquareTorus)).target := by
    have h := (chartAt ℂ (0 : SquareTorus)).map_source (mem_chart_source ℂ _)
    rwa [chartAt_zero] at h
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (chartAt ℂ (0 : SquareTorus)).open_target 0 h0
  have hs : ((r / 2 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 (half_pos hr).ne')
  refine ⟨{
    point := fun _ => 0
    coord := fun _ => chartAt ℂ (0 : SquareTorus) ≫ₕ
      (Homeomorph.mulLeft₀ _ hs).toOpenPartialHomeomorph
    coord_mem := fun _ => StructureGroupoid.trans_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) ?_
    point_mem := fun _ => ?_
    coord_point := fun _ => ?_
    closedBall_subset := fun _ => ?_
    pairwise_disjoint := fun i j h => absurd (Subsingleton.elim i j) h }, (r / 2 : ℝ),
    ofReal_ne_zero.2 (half_pos hr).ne', rfl, fun w => ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · exact (contDiff_const.mul contDiff_id).contDiffOn
    · exact (contDiff_const.mul contDiff_id).contDiffOn
  · simp
  · simp [chartAt_zero]
  · intro w hw
    have h1 : ((r / 2 : ℝ) : ℂ) * w ∈ (chartAt ℂ (0 : SquareTorus)).target := by
      refine hb ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      rw [mem_closedBall_zero_iff] at hw
      nlinarith [norm_nonneg w]
    simpa using h1
  · simp [chartAt_symm]

/-- The intersection form of the torus. -/
def intersection : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun D => AddMonoidHom.mk' (fun C => D.1 * C.2 - D.2 * C.1) fun C C' => by
    simp only [Prod.fst_add, Prod.snd_add]
    ring) fun D D' => DFunLike.ext _ _ fun C => by
      simp only [Prod.fst_add, Prod.snd_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      ring

/-- The intersection number of two classes. -/
theorem intersection_apply (C D : ℤ × ℤ) : intersection D C = D.1 * C.2 - D.2 * C.1 := rfl

/-- The period of a class. -/
def period (D : ℤ × ℤ) : ℂ := D.1 + D.2 * I

/-- The starting point of the loop of a class. -/
def offset (D : ℤ × ℤ) : ℂ :=
  if D = 0 then 1 / 2 else
    ⟨D.2 / (2 * (D.1 * D.1 + D.2 * D.2)), -D.1 / (2 * (D.1 * D.1 + D.2 * D.2))⟩

/-- The straight loop of a class. -/
def torusLoop (D : ℤ × ℤ) : ℝ → SquareTorus := loop (offset D) (period D)

/-- The loops avoid the point `0`. -/
theorem notMem_lattice_loop (D : ℤ × ℤ) (t : ℝ) : offset D + t * period D ∉ periods.lattice := by
  intro h
  by_cases hD : D = 0
  · have h1 : offset D + t * period D = periods.ω₁ / 2 := by
      simp [offset, hD, period, periods]
    rw [h1] at h
    exact periods.ω₁_div_two_notMem_lattice h
  · obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
    have h1 : (D.1 * D.1 + D.2 * D.2 : ℝ) ≠ 0 := by
      intro h2
      have h3 := mul_self_add_mul_self_eq_zero.1 h2
      exact hD (Prod.ext (by exact_mod_cast h3.1) (by exact_mod_cast h3.2))
    have h2 : (D.1 * D.1 + D.2 * D.2 : ℝ) / (2 * (D.1 * D.1 + D.2 * D.2)) = 1 / 2 := by
      rw [mul_comm 2, ← div_div, div_self h1]
    rw [offset, if_neg hD] at h
    have h3 := congrArg Complex.re h
    have h4 := congrArg Complex.im h
    simp [periods, period] at h3 h4
    have h5 : ((2 * (D.1 * b - D.2 * a) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
      push_cast
      rw [h3, h4]
      linear_combination -2 * h2
    have h6 := Int.cast_injective h5
    omega

end ComplementaryLemmas.TorusState

end
