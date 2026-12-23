import Canon.Lemmas.CobordismProgram.StableGluing.Extension
import Canon.Models.WeakEquivalence.BallHelp
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Extending maps from the sides and an end of a prism over a cube

The prism over a cube retracts radially onto its sides with its top, so maps given there extend.

## Main results

* `CobordismProgram.BaseChange.exists_extension_sides_top`,
  `CobordismProgram.BaseChange.exists_extension_sides_bottom`: the extensions.
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

/-- The radial retraction of the cube times the interval onto the sides and the top. -/
def sidesRetract (k : ℕ) : C((Fin k → I) × I, (Fin k → I) × I) where
  toFun p := (fun i => projIcc 0 1 zero_le_one (1 / 2 + WeakEquivalence.cubeOff p.1 i /
      max (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2)),
    projIcc 0 1 zero_le_one (((p.2 : ℝ) + 1) /
      max (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2) - 1))
  continuous_toFun := by
    have hm : Continuous fun p : (Fin k → I) × I =>
        max (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2) :=
      (continuous_const.mul (WeakEquivalence.continuous_cubeOff.comp continuous_fst).norm).max
        (by fun_prop)
    have hne : ∀ p : (Fin k → I) × I,
        max (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2) ≠ 0 := fun p =>
      (lt_max_of_lt_right (by linarith [p.2.2.1])).ne'
    exact (continuous_pi fun i => continuous_projIcc.comp (continuous_const.add
      (((continuous_apply i).comp (WeakEquivalence.continuous_cubeOff.comp continuous_fst)).div
        hm hne))).prodMk (continuous_projIcc.comp
          (((by fun_prop : Continuous fun p : (Fin k → I) × I => (p.2 : ℝ) + 1).div hm hne).sub
            continuous_const))

/-- The retraction fixes the sides and the top. -/
theorem sidesRetract_eq {k : ℕ} {p : (Fin k → I) × I}
    (hp : p.1 ∈ Cube.boundary (Fin k) ∨ p.2 = 1) : sidesRetract k p = p := by
  have hm : max (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2) = 1 := by
    refine le_antisymm (max_le (by linarith [WeakEquivalence.norm_cubeOff_le p.1])
      (by linarith [p.2.2.2])) ?_
    rcases hp with hp | hp
    · have h := (WeakEquivalence.cubeMargin_eq_zero_iff p.1).2 hp
      rw [WeakEquivalence.cubeMargin] at h
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by rw [hp]; norm_num)
  refine Prod.ext (funext fun i => ?_) ?_
  · simp [sidesRetract, hm, WeakEquivalence.cubeOff, projIcc_val]
  · simp [sidesRetract, hm, projIcc_val]

/-- The retraction lands on the sides and the top. -/
theorem sidesRetract_mem {k : ℕ} (p : (Fin k → I) × I) :
    (sidesRetract k p).1 ∈ Cube.boundary (Fin k) ∨ (sidesRetract k p).2 = 1 := by
  rcases le_total (2 * ‖WeakEquivalence.cubeOff p.1‖) (((p.2 : ℝ) + 1) / 2) with h | h
  · right
    have : 0 < ((p.2 : ℝ) + 1) / 2 := by linarith [p.2.2.1]
    refine Subtype.ext ?_
    simp only [sidesRetract, ContinuousMap.coe_mk, max_eq_right h]
    rw [show ((p.2 : ℝ) + 1) / (((p.2 : ℝ) + 1) / 2) - 1 = 1 by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by linarith)]; norm_num,
      projIcc_of_right_le _ le_rfl]
    rfl
  · left
    have hp : 0 < ‖WeakEquivalence.cubeOff p.1‖ := by linarith [p.2.2.1]
    obtain ⟨i, hi⟩ :
        ∃ i, ‖WeakEquivalence.cubeOff p.1‖ ≤ |WeakEquivalence.cubeOff p.1 i| := by
      by_contra! hlt
      exact lt_irrefl _ ((pi_norm_lt_iff hp).2 hlt)
    refine ⟨i, ?_⟩
    have he : |WeakEquivalence.cubeOff p.1 i| = ‖WeakEquivalence.cubeOff p.1‖ :=
      le_antisymm (by simpa using norm_le_pi_norm (WeakEquivalence.cubeOff p.1) i) hi
    simp only [sidesRetract, ContinuousMap.coe_mk, max_eq_left h]
    rcases abs_cases (WeakEquivalence.cubeOff p.1 i) with ⟨ha, -⟩ | ⟨ha, -⟩
    · refine Or.inr (Subtype.ext ?_)
      rw [show WeakEquivalence.cubeOff p.1 i = ‖WeakEquivalence.cubeOff p.1‖ from ha ▸ he,
        show 1 / 2 + ‖WeakEquivalence.cubeOff p.1‖ /
          (2 * ‖WeakEquivalence.cubeOff p.1‖) = 1 by
          field_simp; norm_num, projIcc_of_right_le _ le_rfl]
      rfl
    · refine Or.inl (Subtype.ext ?_)
      rw [show WeakEquivalence.cubeOff p.1 i = -‖WeakEquivalence.cubeOff p.1‖ by linarith,
        show 1 / 2 + -‖WeakEquivalence.cubeOff p.1‖ /
          (2 * ‖WeakEquivalence.cubeOff p.1‖) = 0 by
          field_simp; norm_num, projIcc_of_le_left _ le_rfl]
      rfl

variable {Y : Type*} [TopologicalSpace Y] {k : ℕ}

/-- A map given on the sides and the top of the prism over a cube extends. -/
theorem exists_extension_sides_top (u : C(Cube.boundary (Fin k) × I, Y)) (b : C(Fin k → I, Y))
    (h : ∀ z : Cube.boundary (Fin k), u (z, 1) = b z) :
    ∃ G : C((Fin k → I) × I, Y), (∀ (z : Cube.boundary (Fin k)) t, G (z, t) = u (z, t)) ∧
      ∀ y, G (y, 1) = b y := by
  classical
  let J : Set ((Fin k → I) × I) := {p | p.1 ∈ Cube.boundary (Fin k) ∨ p.2 = 1}
  let v : (Fin k → I) × I → Y := fun p =>
    if hp : p.1 ∈ Cube.boundary (Fin k) then u (⟨p.1, hp⟩, p.2) else b p.1
  have hv : ∀ y, v (y, 1) = b y := fun y => by
    by_cases hy : y ∈ Cube.boundary (Fin k)
    · simp [v, hy, h ⟨y, hy⟩]
    · simp [v, hy]
  let S : Set ((Fin k → I) × I) := {p | p.1 ∈ Cube.boundary (Fin k)}
  let T : Set ((Fin k → I) × I) := {p | p.2 = 1}
  have hS : ContinuousOn v S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (u.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun p : S => p.2).prodMk (continuous_snd.comp continuous_subtype_val))).congr
        fun p => by
          simp [v, domRestrict, show p.1.1 ∈ Cube.boundary (Fin k) from p.2]
  have hT : ContinuousOn v T :=
    (b.continuous.comp continuous_fst).continuousOn.congr fun p hp => by
      obtain ⟨y, t⟩ := p
      obtain rfl : t = 1 := hp
      exact hv y
  have hvJ : ContinuousOn v J := ContinuousOn.union_of_isClosed hS hT
    ((StableGluing.isClosed_cubeBoundary k).preimage continuous_fst)
    (isClosed_eq continuous_snd continuous_const)
  refine ⟨⟨fun p => v (sidesRetract k p),
    hvJ.comp_continuous (sidesRetract k).continuous sidesRetract_mem⟩, fun z t => ?_,
    fun y => ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rw [sidesRetract_eq (Or.inl z.2)]
    exact dif_pos z.2
  · simp only [ContinuousMap.coe_mk]
    rw [sidesRetract_eq (Or.inr rfl), hv]

/-- A map given on the sides and the bottom of the prism over a cube extends. -/
theorem exists_extension_sides_bottom (u : C(Cube.boundary (Fin k) × I, Y)) (b : C(Fin k → I, Y))
    (h : ∀ z : Cube.boundary (Fin k), u (z, 0) = b z) :
    ∃ G : C((Fin k → I) × I, Y), (∀ (z : Cube.boundary (Fin k)) t, G (z, t) = u (z, t)) ∧
      ∀ y, G (y, 0) = b y := by
  obtain ⟨G, hG, hG₁⟩ := exists_extension_sides_top
    (u.comp ⟨fun q => (q.1, unitInterval.symm q.2), by fun_prop⟩) b fun z => by simpa using h z
  exact ⟨G.comp ⟨fun q => (q.1, unitInterval.symm q.2), by fun_prop⟩,
    fun z t => by simpa using hG z (unitInterval.symm t), fun y => by simpa using hG₁ y⟩

end CobordismProgram.BaseChange
