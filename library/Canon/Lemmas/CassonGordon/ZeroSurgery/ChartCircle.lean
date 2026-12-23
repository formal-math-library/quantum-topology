import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeFilling
import Canon.Topology.BranchedCover.BranchingIndex

/-!
# The punctured chart at a point of a branch line

The cylinder over the open disc less its axis deforms onto a circle about the axis, so every
closed curve in a chart that straightens a branch line, off that line, has the class of a multiple
of such a circle.

## Main results

* `CassonGordon.exists_eq_zsmul_map_chartCircle`: the class of a curve in a punctured chart.
-/

open Set Topology
open SingularHomology

noncomputable section

namespace CassonGordon

/-- The cylinder over the open disc less its axis. -/
abbrev PuncturedCylinder : Type := {q : ℂ × ℝ // q ∈ branchingCylinder ∧ q.1 ≠ 0}

/-- The circle of radius `r` about the axis, in the middle plane. -/
def cylinderCircle (r : Ioo (0 : ℝ) 1) : C(Circle, PuncturedCylinder) :=
  ⟨fun u => ⟨((r : ℝ) • (u : ℂ), 0),
    ⟨by simp [branchingCylinder, abs_of_pos r.2.1, Circle.norm_coe, r.2.2],
      smul_ne_zero r.2.1.ne' (Circle.coe_ne_zero u)⟩⟩, by fun_prop⟩

/-- The direction about the axis. -/
def cylinderDirection : C(PuncturedCylinder, Circle) :=
  ⟨fun q => direction ⟨q.1.1, q.2.2⟩, by fun_prop⟩

/-- The punctured cylinder deforms onto a circle about its axis. -/
theorem homotopic_cylinderCircle_comp_cylinderDirection (r : Ioo (0 : ℝ) 1) :
    ((cylinderCircle r).comp cylinderDirection).Homotopic
      (ContinuousMap.id PuncturedCylinder) := by
  have hmem : ∀ p : unitInterval × PuncturedCylinder,
      (((1 - (p.1 : ℝ)) * (r * ‖p.2.1.1‖⁻¹) + p.1) • p.2.1.1, (p.1 : ℝ) * p.2.1.2) ∈
          branchingCylinder ∧ ((1 - (p.1 : ℝ)) * (r * ‖p.2.1.1‖⁻¹) + p.1) • p.2.1.1 ≠ 0 := by
    rintro ⟨s, ⟨⟨z, t⟩, ⟨hz, ht⟩, hz0⟩⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hpos : 0 < (1 - (s : ℝ)) * (r * ‖z‖⁻¹) + s := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; simpa using mul_pos r.2.1 (inv_pos.2 hn)
      · have : 0 ≤ (1 - (s : ℝ)) * (r * ‖z‖⁻¹) :=
          mul_nonneg (by linarith) (mul_pos r.2.1 (inv_pos.2 hn)).le
        linarith
    refine ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, smul_ne_zero hpos.ne' hz0⟩
    · dsimp only
      rw [norm_smul, Real.norm_of_nonneg hpos.le, add_mul, mul_assoc, mul_assoc,
        inv_mul_cancel₀ hn.ne', mul_one]
      have hm : max (r : ℝ) ‖z‖ < 1 := max_lt r.2.2 hz1
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (r : ℝ) ‖z‖) (sub_nonneg.2 hs1),
        mul_le_mul_of_nonneg_left (le_max_right (r : ℝ) ‖z‖) hs0]
    · have h1 : |(s : ℝ) * t| < 1 := by
        rw [abs_mul, abs_of_nonneg hs0]
        exact (mul_le_of_le_one_left (abs_nonneg t) hs1).trans_lt (mem_ball_zero_iff.1 ht)
      exact mem_ball_zero_iff.2 h1
  have hn : Continuous fun p : unitInterval × PuncturedCylinder =>
      ((1 - (p.1 : ℝ)) * ((r : ℝ) * ‖p.2.1.1‖⁻¹) + p.1) := by
    refine Continuous.add (Continuous.mul (by fun_prop) (continuous_const.mul (Continuous.inv₀
      (by fun_prop) fun p => norm_ne_zero_iff.2 p.2.2.2))) (by fun_prop)
  refine ⟨⟨⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk
    ((hn.smul (by fun_prop)).prodMk (by fun_prop)) _⟩, fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (Prod.ext ?_ (by simp [cylinderCircle]))
    simp [cylinderCircle, cylinderDirection, direction, Complex.real_smul, div_eq_inv_mul,
      mul_assoc]
    exact Or.inl rfl
  · refine Subtype.ext ?_
    simp

/-- Every class of the punctured cylinder comes from a circle about the axis. -/
theorem surjective_map_cylinderCircle (r : Ioo (0 : ℝ) 1) :
    Function.Surjective (integralH1.map (cylinderCircle r)) :=
  integralH1.surjective_map_of_comp_homotopic_id (homotopic_cylinderCircle_comp_cylinderDirection r)

variable {X : Type} [TopologicalSpace X] {B : Set X} (e : OpenPartialHomeomorph X (ℂ × ℝ))
  (ht : e.target = branchingCylinder) (hB : ∀ y ∈ e.source, (y ∈ B ↔ (e y).1 = 0))

/-- The punctured cylinder, seen through a chart that straightens `B`. -/
def chartPuncture : C(PuncturedCylinder, ↥Bᶜ) where
  toFun q := ⟨e.symm q.1, fun h => q.2.2 (by
    have hq : q.1 ∈ e.target := ht.symm.subset q.2.1
    have h1 := (hB _ (e.map_target hq)).1 h
    rwa [e.right_inv hq] at h1)⟩
  continuous_toFun := ((e.continuousOn_symm.mono fun _ hq => hq).comp_continuous
    continuous_subtype_val fun q => ht.symm.subset q.2.1).subtype_mk _

/-- The circle of radius `r` about the branch line in a chart that straightens it. -/
def chartCircle (r : Ioo (0 : ℝ) 1) : C(Circle, ↥Bᶜ) :=
  (chartPuncture e ht hB).comp (cylinderCircle r)

/-- **A curve in a punctured chart has the class of a multiple of the circle about the branch
line.** -/
theorem exists_eq_zsmul_map_chartCircle (g : C(Circle, ↥Bᶜ)) (hg : ∀ u, (g u : X) ∈ e.source)
    (r : Ioo (0 : ℝ) 1) :
    ∃ k : ℤ, integralH1.map g integralH1.circleGenerator =
      k • integralH1.map (chartCircle e ht hB r) integralH1.circleGenerator := by
  let g' : C(Circle, PuncturedCylinder) :=
    ⟨fun u => ⟨e (g u), ht.subset (e.map_source (hg u)), fun h => (g u).2 ((hB _ (hg u)).2 h)⟩,
      (e.continuousOn.comp_continuous (continuous_subtype_val.comp g.continuous) hg).subtype_mk _⟩
  have hgg : g = (chartPuncture e ht hB).comp g' :=
    ContinuousMap.ext fun u => Subtype.ext (e.left_inv (hg u)).symm
  obtain ⟨c, hc⟩ := surjective_map_cylinderCircle r (integralH1.map g' integralH1.circleGenerator)
  obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator c
  refine ⟨k, ?_⟩
  rw [hgg, integralH1.map_comp_apply, ← hc]
  simp only [map_zsmul]
  rw [← integralH1.map_comp_apply]
  rfl

end CassonGordon
