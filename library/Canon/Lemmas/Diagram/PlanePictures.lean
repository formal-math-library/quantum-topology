/-
The curves of plane isotopic diagrams as subsets of the plane.
-/
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# The pictures of plane isotopic diagrams

An isotopy of the plane between two diagrams ends at a homeomorphism of the plane that carries
each curve of the first diagram onto a curve of the second.  This is used to show that two
concentric circles and two circles lying side by side, which have the same number of components
and no crossings, are not related by any isotopy of the plane.

## Main results

* `Diagram.PlaneDiagram.UnorientedPlaneIsotopic.exists_homeomorph_image_range`: if two diagrams
  are plane isotopic as diagrams without directions, a homeomorphism of the plane carries each
  curve of the first onto a curve of the second, every curve of the second being met once.
* `Diagram.PlaneDiagram.not_exists_homeomorph_image_nestedPlane_splitCircles`: no homeomorphism of
  the plane carries two concentric circles onto two circles lying side by side.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n}

/-! ### The curves of plane isotopic diagrams -/

/-- Reversing a curve of a diagram does not change it as a subset of the plane. -/
theorem range_reorient_apply (D : PlaneDiagram n) (ε : Fin n → Bool) (i : Fin n) :
    Set.range (D.reorient ε i) = Set.range (D i) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨flipParam (ε i) t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨flipParam (ε i) t, by
      show D i (flipParam (ε i) (flipParam (ε i) t)) = D i t
      rw [flipParam_involutive]⟩

/-- The end of an isotopy of the plane that carries a diagram onto another curve by curve maps
each curve of the first diagram onto the curve of the second with the same number. -/
theorem NumberedIsotopic.exists_homeomorph_image_range (h : D.NumberedIsotopic D') :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ i, g '' Set.range (D i) = Set.range (D' i) := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, -, -, hψ1⟩, -⟩ := h
  refine ⟨(ψ 1).toHomeomorph, fun i => ?_⟩
  have key : ∀ t, ψ 1 (D i (φ i t)) = D' i t := fun t => congrFun hψ1 (i, t)
  ext p
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (hφ i).surjective s
    exact ⟨t, (key t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨D i (φ i t), ⟨φ i t, rfl⟩, key t⟩

/-- If two diagrams are plane isotopic as diagrams without directions, a homeomorphism of the
plane carries each curve of the first onto a curve of the second, and every curve of the second
is met once. -/
theorem UnorientedPlaneIsotopic.exists_homeomorph_image_range
    (h : D.UnorientedPlaneIsotopic D') :
    ∃ (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin n)),
      ∀ i, g '' Set.range (D (σ i)) = Set.range (D' i) := by
  obtain ⟨ε, σ, h⟩ := h
  obtain ⟨g, hg⟩ := h.exists_homeomorph_image_range
  refine ⟨g, σ, fun i => ?_⟩
  rw [← hg i, ← range_reorient_apply D ε (σ i)]
  rfl

/-! ### Concentric circles and circles side by side -/

/-- Two concentric circles have no crossing. -/
theorem crossings_nestedPlane : Example.nestedPlane.crossings = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (sameParam_of_nestedCurve_eq (h1.trans h2.symm))

/-- The `j`-th of the two concentric circles is the circle of radius `j + 1` about the origin. -/
theorem mem_range_nestedPlane_iff (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Set.range (Example.nestedPlane j) ↔ ‖p‖ = (j : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_nestedCurve j t
  · intro hp
    have h1 : ‖((j : ℝ) + 1)⁻¹ • p‖ = 1 := by
      rw [norm_smul, hp, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    obtain ⟨t, ht⟩ := exists_roundCurve_eq h1
    refine ⟨t, ?_⟩
    show ((j : ℝ) + 1) • roundCurve t = p
    rw [ht, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The `i`-th of the circles lying side by side is the unit circle about the point `(3 i, 0)`. -/
theorem mem_range_splitCircles_iff (m : ℕ) (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Set.range (PlaneExample.splitCircles m i) ↔ ‖p - !₂[3 * (i : ℝ), 0]‖ = 1 := by
  have key : ∀ t, PlaneExample.splitCircles m i t = roundCurve t + !₂[3 * (i : ℝ), 0] := by
    intro t
    rw [PlaneExample.splitCircles_apply]
    ext k
    fin_cases k
    · simp [roundCurve_apply_zero]
      exact add_comm _ _
    · simp [roundCurve_apply_one]
  constructor
  · rintro ⟨t, rfl⟩
    rw [key, add_sub_cancel_right, norm_roundCurve]
  · intro hp
    obtain ⟨t, ht⟩ := exists_roundCurve_eq hp
    exact ⟨t, by rw [key, ht, sub_add_cancel]⟩

/-- **No homeomorphism of the plane carries two concentric circles onto two circles lying side by
side.**  The homeomorphism would map the disc inside the outer circle onto the disc inside one of
the two unit circles, and the inner circle, which lies in the first disc, onto the other unit
circle, which does not meet the second disc. -/
theorem not_exists_homeomorph_image_nestedPlane_splitCircles :
    ¬ ∃ (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 2)),
      ∀ i, g '' Set.range (Example.nestedPlane (σ i)) =
        Set.range (PlaneExample.splitCircles 2 i) := by
  rintro ⟨g, σ, hg⟩
  have key : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      ‖g y - !₂[3 * (i : ℝ), 0]‖ = 1 ↔ ‖y‖ = ((σ i : Fin 2) : ℝ) + 1 := by
    intro i y
    rw [← mem_range_splitCircles_iff, ← hg i, ← mem_range_nestedPlane_iff]
    exact g.injective.mem_set_image
  obtain ⟨a, ha⟩ := σ.surjective 0
  obtain ⟨b, hb⟩ := σ.surjective 1
  have hab : a ≠ b := by
    rintro rfl
    rw [ha] at hb
    exact absurd hb (by decide)
  have ka : ∀ y, ‖g y - !₂[3 * (a : ℝ), 0]‖ = 1 ↔ ‖y‖ = 1 := fun y => by
    rw [key a y, ha]
    simp
  have kb : ∀ y, ‖g y - !₂[3 * (b : ℝ), 0]‖ = 1 ↔ ‖y‖ = 2 := fun y => by
    rw [key b y, hb]
    norm_num
  let G : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).trans g).trans
      (Homeomorph.addRight (-!₂[3 * (b : ℝ), 0]))
  have hG : ∀ x, G x = g ((2 : ℝ) • x) - !₂[3 * (b : ℝ), 0] := fun x => (sub_eq_add_neg _ _).symm
  have hS : ∀ x, ‖G x‖ = 1 ↔ ‖x‖ = 1 := by
    intro x
    rw [hG, kb, norm_smul, Real.norm_ofNat]
    constructor <;> intro h <;> linarith
  have hx : ‖(2 : ℝ)⁻¹ • roundCurve 0‖ ≤ 1 := by
    rw [norm_smul, norm_roundCurve]
    norm_num
  have h1 := norm_apply_le_one_of_circle G hS hx
  rw [hG, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul] at h1
  have h2 : ‖g (roundCurve 0) - !₂[3 * (a : ℝ), 0]‖ = 1 := (ka _).2 (norm_roundCurve 0)
  have h3 : ‖(!₂[3 * (a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[3 * (b : ℝ), 0]‖ = 3 := by
    have h4 : (!₂[3 * (a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[3 * (b : ℝ), 0] =
        (3 * ((a : ℝ) - (b : ℝ))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext k
      fin_cases k
      · simp
        ring
      · simp
    have h5 : |(a : ℝ) - (b : ℝ)| = 1 := by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [h4, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul, h5]
    norm_num
  have h6 := norm_sub_le_norm_sub_add_norm_sub (!₂[3 * (a : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
    (g (roundCurve 0)) !₂[3 * (b : ℝ), 0]
  rw [h3, norm_sub_rev, h2] at h6
  linarith

end PlaneDiagram

end Diagram
