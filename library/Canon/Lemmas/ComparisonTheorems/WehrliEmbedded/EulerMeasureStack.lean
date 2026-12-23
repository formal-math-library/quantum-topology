/-
The Euler characteristic of a stack of two neat surfaces.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureCut
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureFinite

/-!
# The Euler characteristic of a stack

Two cobordisms in the solid cylinder that are vertical near the two discs are stacked.  The stack is
cut at the middle level into the two cobordisms, which meet in the middle smoothing.

## Main results

* `ComparisonTheorems.WehrliEmbedded.eulerCharacteristic_stack`
-/

open Set Topology AlgebraicTopology BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {B S S' S'' : Set ℂ} {C D : Set (ℂ × ℝ)}

/-- Up to the middle level a stack is its lower part. -/
theorem mem_stack_of_le (hC : IsCobordism B S' S C) (hD : IsCobordism B S'' S' D) {z : ℂ} {t : ℝ}
    (ht : t ≤ 1 / 2) : (z, t) ∈ stack C D ↔ (z, 2 * t) ∈ D := by
  rcases ht.lt_or_eq with h | rfl
  · exact mem_stack_of_lt hC.2.2.2.1 h
  · have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have e2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [mem_stack, e2, e1, hC.2.2.2.2.2.1, hD.2.2.2.2.2.2.1, or_self]

/-- From the middle level on a stack is its upper part. -/
theorem mem_stack_of_ge (hC : IsCobordism B S' S C) (hD : IsCobordism B S'' S' D) {z : ℂ} {t : ℝ}
    (ht : 1 / 2 ≤ t) : (z, t) ∈ stack C D ↔ (z, 2 * t - 1) ∈ C := by
  rcases ht.lt_or_eq with h | rfl
  · exact mem_stack_of_gt hD.2.2.2.1 h
  · have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have e2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [mem_stack, e2, e1, hC.2.2.2.2.2.1, hD.2.2.2.2.2.2.1, or_self]

/-- The vertical rescaling `(z, t) ↦ (z, 2 * t - c)`. -/
def rescale (c : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (p.1, 2 * p.2 - c)
  invFun p := (p.1, (p.2 + c) / 2)
  left_inv p := Prod.ext rfl (by ring)
  right_inv p := Prod.ext rfl (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Euler characteristic of a stack** of two cobordisms that are vertical near the two discs
is the sum of those of the cobordisms minus that of the middle smoothing. -/
theorem eulerCharacteristic_stack (hC : IsCobordism B S' S C) (hCv : IsVertical C)
    (hD : IsCobordism B S'' S' D) (hDv : IsVertical D) :
    eulerCharacteristic ↥(stack C D) =
      eulerCharacteristic C + eulerCharacteristic D - eulerCharacteristic S' := by
  obtain ⟨η, hη, hCout, hCbot, -⟩ := exists_levels hC hCv
  obtain ⟨η', hη', hDout, -, hDtop⟩ := exists_levels hD hDv
  obtain ⟨N₁, h₁⟩ := exists_isHomologyFinite_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1 hC.2.2.2.1
  obtain ⟨N₂, h₂⟩ := exists_isHomologyFinite_of_isNeatSurface hD.2.2.2.2.1 hD.2.2.1 hD.2.2.2.1
  obtain ⟨N₃, h₃⟩ := exists_isHomologyFinite_of_isSmoothing hC.1
  have e1 : ↥(stack C D ∩ {p | p.2 ≤ 1 / 2}) ≃ₜ D := (rescale 0).sets (by
    ext ⟨z, t⟩
    show (z, t) ∈ stack C D ∧ t ≤ 1 / 2 ↔ (z, 2 * t - 0) ∈ D
    rw [sub_zero]
    refine ⟨fun h => (mem_stack_of_le hC hD h.2).1 h.1, fun h => ?_⟩
    have ht : t ≤ 1 / 2 := by linarith [(mem_solidCylinder.1 (hD.2.2.2.1 h)).2.2]
    exact ⟨(mem_stack_of_le hC hD ht).2 h, ht⟩)
  have e2 : ↥(stack C D ∩ {p | 1 / 2 ≤ p.2}) ≃ₜ C := (rescale 1).sets (by
    ext ⟨z, t⟩
    show (z, t) ∈ stack C D ∧ 1 / 2 ≤ t ↔ (z, 2 * t - 1) ∈ C
    refine ⟨fun h => (mem_stack_of_ge hC hD h.2).1 h.1, fun h => ?_⟩
    have ht : 1 / 2 ≤ t := by linarith [(mem_solidCylinder.1 (hC.2.2.2.1 h)).2.1]
    exact ⟨(mem_stack_of_ge hC hD ht).2 h, ht⟩)
  have key := (eulerCharacteristic_cut (X := stack C D) (Γ := S') (c := 1 / 2)
    (δ := min η η' / 2) (by positivity) (fun z t h h' => ?_) (h₂.of_homeomorph e1.symm)
    (h₁.of_homeomorph e2.symm) h₃).2
  · rw [key, eulerCharacteristic_eq_of_homeomorph e1, eulerCharacteristic_eq_of_homeomorph e2]
    ring
  · have m1 := min_le_left η η'
    have m2 := min_le_right η η'
    rcases le_total t (1 / 2) with ht | ht
    · rw [mem_stack_of_le hC hD ht]
      exact hDtop z _ (by linarith) (by linarith)
    · rw [mem_stack_of_ge hC hD ht]
      exact hCbot z _ (by linarith) (by linarith)

end ComparisonTheorems.WehrliEmbedded
