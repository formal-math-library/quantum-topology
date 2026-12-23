import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded

/-!
# Neighbourhoods with margins in the bands

The points of a neighbourhood of a banded family whose reflections, and within a width their
projections to the deeper strata and their moves along the radial lines up to that width, stay
in given neighbourhoods of the strata form a neighbourhood of the family.

## Main definitions

* `CobordismSingularities.StrataSmoothing.StrataCoords.bandNhd`

## Main results

* `StrataCoords.isOpen_bandNhd`, `StrataCoords.IsBandedStrata.subset_bandNhd`
-/

open Set Filter Canon.Bordism
open scoped Topology

namespace CobordismSingularities.StrataSmoothing.StrataCoords

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] {k : ℕ}
  (B : StrataCoords E k) {c : E × P → ℝ} {D : Set (E × P)} {W : Fin (k + 1) → Set (E × P)}

/-- The points of `W j` in `D` whose reflections, and within the width `c` their projections
and their moves up to `c` along the radial lines, are in `W`. -/
def bandNhd (c : E × P → ℝ) (D : Set (E × P)) (W : Fin (k + 1) → Set (E × P))
    (j : Fin (k + 1)) : Set (E × P) :=
  {q | q ∈ W j ∧ q ∈ D ∧ ∀ i : Fin k, j ≤ i.castSucc → (B.flip i q.1, q.2) ∈ W j ∧
    (c q < |B.radial i q.1| ∨ ((B.proj i.succ q.1, q.2) ∈ W i.succ ∧
      ∀ b ∈ Icc (-1 : ℝ) 1, (B.slide i (b * c q) q.1, q.2) ∈ W j))}

omit [TopologicalSpace P] in
/-- Within the width the projection and the moves stay in the neighbourhoods. -/
theorem mem_of_mem_bandNhd {j : Fin (k + 1)} {q : E × P} (hq : q ∈ B.bandNhd c D W j)
    {i : Fin k} (hi : j ≤ i.castSucc) (hc : 0 < c q) (hr : |B.radial i q.1| ≤ c q) :
    (B.proj i.succ q.1, q.2) ∈ W i.succ ∧
      ∀ a : ℝ, |a| ≤ c q → (B.slide i a q.1, q.2) ∈ W j := by
  obtain ⟨hp, hs⟩ := ((hq.2.2 i hi).2).resolve_left (not_lt.2 hr)
  refine ⟨hp, fun a ha ↦ ?_⟩
  rw [abs_le] at ha
  have := hs (a / c q) ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_one hc]; exact ha.2⟩
  rwa [div_mul_cancel₀ a hc.ne'] at this

/-- These points form an open set. -/
theorem isOpen_bandNhd (hW : ∀ j, IsOpen (W j)) (hD : IsOpen D) (hc : ContinuousOn c D)
    (j : Fin (k + 1)) : IsOpen (B.bandNhd c D W j) := by
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  obtain ⟨hqW, hqD, hqi⟩ := hq
  have hcq : ContinuousAt c q := hc.continuousAt (hD.mem_nhds hqD)
  have hr : ∀ i, ContinuousAt (fun x : E × P ↦ |B.radial i x.1|) q := fun i ↦
    (((B.radial i).continuous.comp continuous_fst).abs).continuousAt
  have hkey : ∀ i : Fin k, ∀ᶠ x : E × P in 𝓝 q, j ≤ i.castSucc → (B.flip i x.1, x.2) ∈ W j ∧
      (c x < |B.radial i x.1| ∨ ((B.proj i.succ x.1, x.2) ∈ W i.succ ∧
        ∀ b ∈ Icc (-1 : ℝ) 1, (B.slide i (b * c x) x.1, x.2) ∈ W j)) := fun i ↦ by
    by_cases hi : j ≤ i.castSucc
    · obtain ⟨hf, hrest⟩ := hqi i hi
      have hflip : ∀ᶠ x : E × P in 𝓝 q, (B.flip i x.1, x.2) ∈ W j :=
        (((B.flip i).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
          |>.eventually_mem (x := q) ((hW j).mem_nhds hf)
      rcases hrest with hlt | ⟨hp, hs⟩
      · filter_upwards [hflip, hcq.eventually_lt (hr i) hlt] with x h₁ h₂ _
        exact ⟨h₁, Or.inl h₂⟩
      · have hp' : ∀ᶠ x : E × P in 𝓝 q, (B.proj i.succ x.1, x.2) ∈ W i.succ :=
          (((B.proj i.succ).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
            |>.eventually_mem (x := q) ((hW i.succ).mem_nhds hp)
        have hs' : ∀ᶠ x : E × P in 𝓝 q,
            ∀ b ∈ Icc (-1 : ℝ) 1, (B.slide i (b * c x) x.1, x.2) ∈ W j := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun b hb ↦ ?_
          have hc2 : ContinuousAt (fun z : (E × P) × ℝ ↦
              ((B.slide i (z.2 * c z.1) z.1.1, z.1.2) : E × P)) (q, b) := by
            have h1 : ContinuousAt (fun z : (E × P) × ℝ ↦ c z.1) (q, b) :=
              hcq.comp_of_eq continuousAt_fst rfl
            refine ContinuousAt.prodMk ?_ continuous_fst.snd.continuousAt
            exact (continuous_fst.fst.continuousAt).add
              (((continuousAt_snd.mul h1).sub
                ((B.radial i).continuous.comp continuous_fst.fst).continuousAt).smul
                  continuousAt_const)
          exact hc2.eventually_mem ((hW j).mem_nhds (hs b hb))
        filter_upwards [hflip, hp', hs'] with x h₁ h₂ h₃ _
        exact ⟨h₁, Or.inr ⟨h₂, h₃⟩⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h hi
  filter_upwards [(hW j).mem_nhds hqW, hD.mem_nhds hqD,
    eventually_all.2 hkey] with x h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

variable [FiniteDimensional ℝ E] {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × P)}
  {w : E × P → ℝ}

/-- Strata with bands lie in them, for a width less than their own. -/
theorem IsBandedStrata.subset_bandNhd (hS : B.IsBandedStrata d S D w)
    (hSW : ∀ j, S j ⊆ W j) (hc : ∀ q ∈ D, c q < w q) (j : Fin (k + 1)) :
    S j ⊆ B.bandNhd c D W j := by
  refine fun q hq ↦ ⟨hSW j hq, hS.dom j q hq, fun i hi ↦ ⟨hSW j (hS.flip_mem i j hi q hq), ?_⟩⟩
  by_cases hlt : c q < |B.radial i q.1|
  · exact Or.inl hlt
  · have hr : |B.radial i q.1| < w q := (not_lt.1 hlt).trans_lt (hc _ (hS.dom j q hq))
    refine Or.inr ⟨hSW _ (hS.proj_mem i j hi q hq hr), fun b hb ↦
      hSW j (hS.slide_mem i j hi q hq hr _ ?_)⟩
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hb)) ?_
    exact (abs_of_nonneg ((abs_nonneg _).trans (not_lt.1 hlt))).trans_lt (hc _ (hS.dom j q hq))

end CobordismSingularities.StrataSmoothing.StrataCoords
