import Canon.Lemmas.Analysis.InnerProductSpace.ProjectionTransport
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Transport of a vector along a line that makes half a turn

If unit vectors `d t` turn at constant speed through half a turn in a plane, transport along the
lines that they span carries `d 0` to a positive multiple of `d 1 = -d 0`.

## Main results

* `ProjectionPath.exists_transport_turn`.
-/

namespace ProjectionPath

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The projection onto the line of a unit vector depends continuously on the vector. -/
theorem continuous_starProjection_unit {X : Type*} [TopologicalSpace X] {d : X → V}
    (hd : Continuous d) (hn : ∀ x, ‖d x‖ = 1) :
    Continuous fun x => (ℝ ∙ d x).starProjection := by
  have h : (fun x => (ℝ ∙ d x).starProjection) = fun x =>
      InnerProductSpace.rankOne ℝ (d x) (d x) := by
    funext x
    ext v
    rw [Submodule.starProjection_unit_singleton ℝ (hn x), InnerProductSpace.rankOne_apply]
  rw [h]
  exact (InnerProductSpace.rankOne ℝ (E := V) (F := V)).continuous₂.comp (hd.prodMk hd)

/-- Transport along the lines of unit vectors whose angles grow linearly to `π` carries the first
vector to a positive multiple of the last one. -/
theorem exists_transport_turn {d : ℝ → V} (hd : Continuous d) (hn : ∀ t, ‖d t‖ = 1)
    (hi : ∀ s t, ⟪d s, d t⟫_ℝ = Real.cos (Real.pi * (s - t))) :
    ∃ a : ℝ, 0 < a ∧
      transport (fun t : unitInterval => (ℝ ∙ d t).starProjection) (d 0) = a • d 1 := by
  set γ : unitInterval → V →L[ℝ] V := fun t => (ℝ ∙ d t).starProjection with hγdef
  have heq : ∀ (t : unitInterval) (v : V), γ t v = ⟪d (t : ℝ), v⟫_ℝ • d (t : ℝ) := fun t v =>
    Submodule.starProjection_unit_singleton ℝ (hn _) v
  have hγ : Continuous γ :=
    continuous_starProjection_unit (hd.comp continuous_subtype_val) fun _ => hn _
  set g := gap γ with hg
  have hpos : 0 < g := gap_pos hγ
  have hgap : g ≤ 1 / 2 := by
    by_contra hlt
    let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 := norm_sub_lt_one hγ (s := 0) (t := h) (by simp [h]; linarith)
    have h3 : (γ 0 - γ h) (d (0 : ℝ)) = d 0 := by
      rw [sub_apply, heq, heq, hi, hi]
      simp [h, show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 from by ring]
    have h4 := (γ 0 - γ h).le_opNorm (d (0 : ℝ))
    rw [h3, hn, mul_one] at h4
    linarith
  have key : ∀ i, ∃ a : ℝ, 0 < a ∧ step γ i (d 0) = a • d (time (g / 2) i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      rw [time_zero]
      simp [step, heq, hn]
    | succ i ih =>
      obtain ⟨a, ha, he⟩ := ih
      refine ⟨a * Real.cos (Real.pi * ((time (g / 2) (i + 1) : ℝ) - time (g / 2) i)),
        mul_pos ha (Real.cos_pos_of_mem_Ioo ?_), ?_⟩
      · have h : |(time (g / 2) (i + 1) : ℝ) - time (g / 2) i| ≤ 1 / 4 := by
          refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans ?_
          push_cast
          rw [abs_le]
          constructor <;> linarith
        rw [abs_le] at h
        constructor <;> nlinarith [Real.pi_pos]
      · change γ _ (step γ i (d 0)) = _
        rw [he, map_smul, heq, hi, smul_smul]
  obtain ⟨a, ha, he⟩ := key ⌈2 / g⌉₊
  refine ⟨a, ha, ?_⟩
  have htime : time (g / 2) ⌈2 / g⌉₊ = 1 := time_eq_one (by
    have := (div_le_iff₀ hpos).1 (Nat.le_ceil (2 / g))
    linarith)
  rw [transport, ← hg, he, htime]
  rfl

end ProjectionPath
