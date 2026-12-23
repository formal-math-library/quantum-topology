/-
The core angle of a solid torus straightened on its boundary.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Angle
import Canon.Lemmas.Topology.SolidTorusRadial

/-!
# The straightened core angle

Given coordinates on the boundary of a solid torus in which the meridian is homotopic to a monomial circle, the
solid torus has an angle that is linear in them on the boundary, with coprime exponents that
vanish on the meridian.

## Main results

* `CyclicSurgery.exists_coreAngle`
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery

/-- A real function on the boundary torus of a solid torus extends to the solid torus. -/
theorem exists_radial_extension (f : C(Circle × Circle, ℝ)) :
    ∃ F : C(closedBall (0 : ℂ) 1 × Circle, ℝ), ∀ y,
      F (Complex.solidTorusCollar (0, y)) = f y := by
  classical
  have hmem : ∀ z : ℂ, z ≠ 0 → z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z hz => by
    simp [Submonoid.unitSphere, hz]
  let F : closedBall (0 : ℂ) 1 × Circle → ℝ := fun x =>
    if hx : (x.1 : ℂ) = 0 then 0 else ‖(x.1 : ℂ)‖ * f (⟨_, hmem _ hx⟩, x.2)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (f := fun q => |f q|)
    (by fun_prop : Continuous _).continuousOn
  have hB' : ∀ q, |f q| ≤ B := fun q => hB ⟨q, trivial, rfl⟩
  have hbound : ∀ y, |F y| ≤ ‖(y.1 : ℂ)‖ * B := fun y => by
    by_cases hy : (y.1 : ℂ) = 0
    · simp [F, hy]
    · simp only [F, dif_neg hy, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _)
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : (x.1 : ℂ) = 0
    · have h0 : F x = 0 := dif_pos hx
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm hbound ?_
      exact Continuous.tendsto' (by fun_prop) x 0 (by simp [hx])
    · let O : Set (closedBall (0 : ℂ) 1 × Circle) := {y | (y.1 : ℂ) ≠ 0}
      have hO : IsOpen O := isOpen_ne_fun (by fun_prop) continuous_const
      have hc : Continuous fun y : O => F y := by
        have e : (fun y : O => F y) = fun y : O =>
            ‖(y.1.1 : ℂ)‖ * f (⟨_, hmem _ y.2⟩, y.1.2) :=
          funext fun y => dif_neg y.2
        rw [e]
        refine Continuous.mul (by fun_prop) (f.continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)))
        exact Continuous.div (by fun_prop) (by fun_prop) fun y =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 y.2)
      exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hO.mem_nhds hx)
  refine ⟨⟨F, hF⟩, fun y => ?_⟩
  have hne : ((Complex.solidTorusCollar (0, y)).1 : ℂ) ≠ 0 := by
    simp [Complex.solidTorusCollar_zero]
  show F _ = _
  simp only [F, dif_neg hne]
  have e : ∀ h, (⟨(y.1 : ℂ) / (‖(y.1 : ℂ)‖ : ℂ), h⟩ : Circle) = y.1 := fun h =>
    Circle.ext (by
      show (y.1 : ℂ) / (‖(y.1 : ℂ)‖ : ℂ) = y.1
      rw [Circle.norm_coe, Complex.ofReal_one, div_one])
  simp [Complex.solidTorusCollar_zero, e]
  exact (congrArg (· * f y) (Circle.norm_coe y.1)).trans (one_mul _)

/-- In coordinates on the boundary in which the meridian is a monomial circle, a solid torus has
an angle that is linear there, with coprime exponents vanishing on the meridian. -/
theorem exists_coreAngle (Ψ : Circle × Circle ≃ₜ Circle × Circle) {a b : ℤ}
    (δ : C(Circle, Circle × Circle)) (h : ∀ u, Ψ (δ u) = (u, 1))
    (hδ : δ.Homotopic ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩) :
    ∃ (α β : ℤ) (θ : C(closedBall (0 : ℂ) 1 × Circle, Circle)),
      (∀ x y : ℝ, θ (Complex.solidTorusCollar (0, Ψ (Circle.exp x, Circle.exp y))) =
        Circle.exp (α * x + β * y)) ∧ IsCoprime α β ∧ α * a + β * b = 0 := by
  let w : C(Circle × Circle, Circle) := ⟨fun q => (Ψ q).2, by fun_prop⟩
  obtain ⟨α, β, f, hf⟩ := exists_angle_eq w
  obtain ⟨F, hF⟩ := exists_radial_extension (f.comp (Ψ.symm : C(_, _)))
  refine ⟨α, β, ⟨fun x => x.2 * (Circle.exp (F x))⁻¹, by fun_prop⟩, fun x y => ?_, ?_, ?_⟩
  · show (Ψ (Circle.exp x, Circle.exp y)).2 * (Circle.exp (F _))⁻¹ = _
    rw [hF, show (Ψ (Circle.exp x, Circle.exp y)).2 = w (Circle.exp x, Circle.exp y) from rfl, hf]
    simp [Circle.exp_add, mul_assoc]
  · exact angle_exponents_coprime hf ⟨fun v => Ψ.symm (1, v), by fun_prop⟩
      fun v => congrArg Prod.snd (Ψ.apply_symm_apply (1, v))
  · refine angle_exponents_eq_zero hf ⟨1, (((ContinuousMap.Homotopic.refl w).comp hδ.symm)).trans ?_⟩
    rw [show w.comp δ = ContinuousMap.const Circle (1 : Circle) from
      ContinuousMap.ext fun u => congrArg Prod.snd (h u)]

end CyclicSurgery
