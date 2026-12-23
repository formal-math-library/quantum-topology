/-
The parameters of the strands of a winding curve within one turn.
-/
import Canon.Lemmas.Braid.ConfLoop.AngularPath

/-!
# The parameters of the strands within one turn

A closed curve that winds `d` times around the vertical axis passes through its `d` strands one
after the other.  For angles in one turn `[φ, φ + 2π)` from a base angle `φ`, the parameters of
the strands lie in the period that starts at the parameter of the base angle
(`Braid.IsAngle.strandParam_mem_Ico`), they come in the lexicographic order of the number of the
strand and the angle (`Braid.IsAngle.strandParam_le_iff`), and every parameter of a point of a
strand reduces to the parameter of the strand in that period
(`Braid.IsAngle.toIcoMod_eq_strandParam`).
-/

open Real Set

namespace Braid.IsAngle

variable {C : Type*} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} {d : C → ℕ}
  {Θ : C → ℝ → ℝ}

/-- For angles in the turn from a base angle `φ`, the parameters of the strands of the curve `c`
lie in the period that starts at the parameter of the base angle. -/
theorem strandParam_mem_Ico (h : IsAngle γ d Θ) (c : C) (j : Fin (d c)) {φ θ : ℝ}
    (ht : θ ∈ Ico φ (φ + 2 * π)) :
    strandParam d Θ ⟨c, j⟩ θ ∈
      Ico (Function.invFun (Θ c) φ) (Function.invFun (Θ c) φ + 2 * π) := by
  have hπ := pi_pos
  have h1 : Θ c (strandParam d Θ ⟨c, j⟩ θ) = θ + 2 * π * j.val :=
    h.apply_strandParam ⟨c, j⟩ θ
  have h2 : Θ c (Function.invFun (Θ c) φ) = φ := h.apply_invFun c φ
  have h3 : (0 : ℝ) ≤ 2 * π * j.val := by positivity
  have h4 : ((j.val : ℝ)) + 1 ≤ d c := by exact_mod_cast j.isLt
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * π by positivity)
  constructor
  · rw [← (h.strictMono c).le_iff_le, h1, h2]
    linarith [ht.1]
  · rw [← (h.strictMono c).lt_iff_lt, h1, h.add_two_pi, h2]
    linarith [ht.2]

/-- For angles in one turn from a base angle, the parameters of the strands of the curve `c`
come in the lexicographic order of the number of the strand and the angle. -/
theorem strandParam_le_iff (h : IsAngle γ d Θ) (c : C) (j j' : Fin (d c)) {φ θ θ' : ℝ}
    (ht : θ ∈ Ico φ (φ + 2 * π)) (ht' : θ' ∈ Ico φ (φ + 2 * π)) :
    strandParam d Θ ⟨c, j⟩ θ ≤ strandParam d Θ ⟨c, j'⟩ θ' ↔
      j < j' ∨ (j = j' ∧ θ ≤ θ') := by
  have hπ := pi_pos
  have h1 : Θ c (strandParam d Θ ⟨c, j⟩ θ) = θ + 2 * π * j.val :=
    h.apply_strandParam ⟨c, j⟩ θ
  have h2 : Θ c (strandParam d Θ ⟨c, j'⟩ θ') = θ' + 2 * π * j'.val :=
    h.apply_strandParam ⟨c, j'⟩ θ'
  rw [← (h.strictMono c).le_iff_le, h1, h2]
  rcases lt_trichotomy j.val j'.val with h3 | h3 | h3
  · have h4 : (j.val : ℝ) + 1 ≤ j'.val := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * π by positivity)
    constructor
    · intro _
      exact Or.inl h3
    · intro _
      linarith [ht.2, ht'.1]
  · have h4 : j = j' := Fin.ext h3
    rw [h4]
    constructor
    · intro h5
      exact Or.inr ⟨rfl, by linarith⟩
    · rintro (h5 | ⟨-, h5⟩)
      · exact absurd h5 (lt_irrefl _)
      · linarith
  · have h4 : (j'.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * π by positivity)
    constructor
    · intro h6
      exfalso
      linarith [ht.1, ht'.2]
    · rintro (h6 | ⟨h6, -⟩)
      · exact absurd h6 (by rw [Fin.lt_def]; omega)
      · rw [h6] at h3
        exact absurd h3 (lt_irrefl _)

/-- For an angle in the turn from a base angle `φ`, every parameter of the point of a strand of
the curve `c` at that angle reduces, in the period that starts at the parameter of the base
angle, to the parameter of the strand. -/
theorem toIcoMod_eq_strandParam (h : IsAngle γ d Θ) (hw : IsWinding γ) (c : C)
    (j : Fin (d c)) {φ θ u : ℝ} (ht : θ ∈ Ico φ (φ + 2 * π))
    (hu : γ c u = γ c (strandParam d Θ ⟨c, j⟩ θ)) :
    toIcoMod two_pi_pos (Function.invFun (Θ c) φ) u = strandParam d Θ ⟨c, j⟩ θ := by
  obtain ⟨-, k, hk⟩ := hw.injective c c u _ hu
  rw [toIcoMod_eq_iff]
  refine ⟨h.strandParam_mem_Ico c j ht, k, ?_⟩
  rw [zsmul_eq_mul]
  linarith

end Braid.IsAngle
