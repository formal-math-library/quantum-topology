/-
Two different decorated cobordisms which are diffeomorphic: the rotated round unknot.
-/
import Canon.Lemmas.CGP.SphereFilling
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.RibbonGraph.RoundKnot

/-!
# A rotated unknot

The rotation of the 3-sphere that puts the first coordinate in the last place moves the great
circle of the round unknot off itself.  The rotated unknot is therefore another decorated
cobordism, with another figure, diffeomorphic to the first by the rotation.

* `DGGPR.DecoratedCobordism.rotatedUnknot`: the 3-sphere with the rotated round unknot.
* `DGGPR.DecoratedCobordism.isDiffeomorphic_rotatedUnknot`: it is diffeomorphic to the round one.
* `DGGPR.DecoratedCobordism.figure_rotatedUnknot_ne`: the two figures differ.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Metric

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The rotation that puts the first coordinate in the last place, on the 3-sphere of
`BordismB.sphere 2`. -/
def halfSphereRotation :
    (BordismB.sphere 2).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm.trans
    (CGP.UnitBall.sphereRotation.trans
      (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))

/-- The rotation preserves the orientation. -/
theorem preserves_halfSphereRotation :
    (BordismB.sphere 2).orientation.Preserves (BordismB.sphere 2).orientation
      halfSphereRotation :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  CGP.preserves_diffeomorph_overHalfSpace_sphere.diffeomorph_symm.diffeomorph_trans
    (CGP.UnitBall.preserves_sphereRotation.diffeomorph_trans
      CGP.preserves_diffeomorph_overHalfSpace_sphere)

/-- The 3-sphere with the rotated round unknot of colour `Z` and weight `n`. -/
def rotatedUnknot (Z : C) (d : Bool) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus Z d
      nhd := univ
      chart := fun _ => halfSphereRotation ∘ CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ =>
        (halfSphereRotation.contMDiff.comp CGP.SphereUnknot.contMDiff_chart).contMDiffOn
      injOn_chart := fun _ =>
        (halfSphereRotation.injective.comp CGP.SphereUnknot.injective_chart).injOn
      preservesAt_chart := fun _ p _ =>
        Manifold.Orientation.PreservesAt.comp (preserves_halfSphereRotation _)
          (CGP.SphereUnknot.preserves_chart p) (halfSphereRotation.mdifferentiable (by simp) _)
          (CGP.SphereUnknot.contMDiff_chart.mdifferentiable (by simp) p)
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- The rotated unknot is diffeomorphic to the round one, by the rotation. -/
theorem isDiffeomorphic_rotatedUnknot (Z : C) (d : Bool) (n : ℤ) :
    (roundUnknot Z d n).IsDiffeomorphic (rotatedUnknot Z d n) := by
  refine ⟨halfSphereRotation, ⟨preserves_halfSphereRotation, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩, ?_, rfl⟩
  rw [show (roundUnknot Z d n).graph.figure = _ from iSup_pos univ_nonempty,
    show (rotatedUnknot Z d n).graph.figure = _ from iSup_pos univ_nonempty]
  refine Prod.ext ((image_image _ _ _).trans (image_congr fun z _ => ?_)) ?_
  · have hd := CGP.SphereUnknot.contMDiff_chart.mdifferentiable (by simp) z.1
    have hj := halfSphereRotation.mdifferentiable (by simp) (CGP.SphereUnknot.chart z.1)
    erw [mfderiv_comp z.1 hj hd]
    rfl
  · refine Eq.trans ?_ (Eq.symm (eq_empty_of_forall_notMem ?_))
    · refine image_eq_empty.2 (eq_empty_of_forall_notMem ?_)
      rintro w ⟨w₀, ⟨c, -⟩, -⟩
      exact c.elim0
    · rintro w ⟨w₀, ⟨c, -⟩, -⟩
      exact c.elim0

/-- The two figures differ: the point `(1, 0, 0, 0)` of the great circle is carried to a point
with a non-zero last coordinate. -/
theorem figure_rotatedUnknot_ne (Z : C) (d : Bool) (n : ℤ) :
    (rotatedUnknot Z d n).graph.figure ≠ (roundUnknot Z d n).graph.figure := by
  rw [show (roundUnknot Z d n).graph.figure = _ from iSup_pos univ_nonempty,
    show (rotatedUnknot Z d n).graph.figure = _ from iSup_pos univ_nonempty]
  intro h
  have hx : ((roundStrand (1 / 2), _, _, Z) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈
      {z ∈ (Diagram.roundAnnulus Z d).figure.1 | z.1 ∈ openCube} :=
    ⟨⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩,
      roundStrand_mem_openCube _⟩
  obtain ⟨z, hz, e⟩ := (congrArg Prod.fst h).le (mem_image_of_mem _ hx)
  have hmem : ∃ z ∈ {z ∈ (Diagram.roundAnnulus Z d).figure.1 | z.1 ∈ openCube},
      CGP.SphereUnknot.chart z.1 =
        halfSphereRotation (CGP.SphereUnknot.chart (roundStrand (1 / 2))) :=
    ⟨z, hz, congrArg Sigma.fst e⟩
  obtain ⟨_, ⟨⟨ρ, t, -, a, -, b, -, c, rfl⟩, -⟩, hz⟩ := hmem
  have hcirc : CGP.SphereUnknot.chart (roundStrand t) ∈ CGP.SphereUnknot.circle := by
    rw [← CGP.SphereUnknot.chart_image_support Z d, Diagram.roundAnnulus_support]
    exact mem_image_of_mem _ ⟨t, rfl⟩
  have hrot : halfSphereRotation (CGP.SphereUnknot.chart (roundStrand (1 / 2))) =
      CGP.SphereUnknot.toHalf (CGP.UnitBall.sphereRotation (roundChart (roundStrand (1 / 2)))) :=
    rfl
  have h3 : CGP.UnitBall.sphereRotation (roundChart (roundStrand (1 / 2))) ∈
      Sphere3.greatCircle :=
    CGP.SphereUnknot.toHalf_mem_circle_iff.1 (hrot ▸ (show CGP.SphereUnknot.chart (roundStrand t) =
      _ from hz) ▸ hcirc)
  have h4 : (CGP.UnitBall.sphereRotation (roundChart (roundStrand (1 / 2))) :
      EuclideanSpace ℝ (Fin 4)) 3 = -1 := by
    refine (CGP.UnitBall.axisRotation_apply_three _).trans ?_
    rw [roundChart_roundStrand_eq_greatCircle, Knot.SphereTube.coe_greatCircle]
    simp [show (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi by ring]
  rw [h3.2] at h4
  norm_num at h4

end DGGPR.DecoratedCobordism

end
