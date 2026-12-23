/-
Surgery along a tube that is standard in the coordinates of discs.
-/
import Canon.Clasper.FramedSurgery
import Canon.Knot.Tube
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.FoldedSide
import Canon.Lemmas.Knot.TubeTopology

/-!
# Surgery along a tube about the rims of discs

Surgery along a tube that is standard in coordinates about discs, read outside the solid tori of
half the radius, is a surgery on the rims in the sense of
`ComparisonTheorems.SkeinHermitianForm.IsRimSurgery`.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.halfExterior`: the points outside the smaller solid tori.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.isRimSurgery_of_isFramedSurgery`
-/

open Set Metric Function Topology Complex Clasper
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The points outside the open solid tori of half the radius of a tube. -/
def halfExterior {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) : Set M :=
  (⋃ i, T i '' (univ ×ˢ ball 0 (1 / 2)))ᶜ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ} {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A point of a solid torus lies outside the smaller tori exactly when its radius is large. -/
theorem apply_mem_halfExterior_iff {i : Fin n} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ halfExterior T ↔ 1 / 2 ≤ ‖w‖ := by
  rw [halfExterior, mem_compl_iff, ← not_lt, not_iff_not, mem_iUnion]
  constructor
  · rintro ⟨j, ⟨t', w'⟩, ⟨-, hw'⟩, h⟩
    obtain ⟨-, rfl, -⟩ := T.injective h
    exact mem_ball_zero_iff.1 hw'
  · exact fun h => ⟨i, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points outside the smaller tori are not on the link. -/
theorem halfExterior_subset : halfExterior T ⊆ (GraphClasper.tubeCores fun i => T i)ᶜ := by
  intro p hp hc
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
  have := (apply_mem_halfExterior_iff T).1 hp
  norm_num at this

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) Y} {oN : Manifold.Orientation (𝓡 3) N}
  {f : Y → N} {ν : Fin n → ℝ × ℂ → N}

/-- A surgery along a tube that is standard in the coordinates of discs. -/
theorem isRimSurgery_of_isFramedSurgery (hS : IsFramedSurgery o (fun i => T i) oN f ν)
    {c : Fin n → ℂ × ℝ → Y} {ε : ℝ} {u : Fin n → ℝ → ℂ} (hu : ∀ i, Continuous (u i))
    (hu1 : ∀ i t, ‖u i t‖ = 1) (hue : ∀ i t t', u i t = u i t' ↔ exp (t * I) = exp (t' * I))
    (hT : ∀ i (t φ : ℝ), T i (t, exp (φ * I) / 2) =
      c i ((1 + ε * Real.sin φ) • u i t, ε * Real.cos φ))
    (hin : ∀ i, ∀ q ∈ discBox ε, (‖q.1‖ - 1) ^ 2 + q.2 ^ 2 < ε ^ 2 →
      c i q ∈ T i '' (univ ×ˢ ball 0 (1 / 2))) :
    IsRimSurgery c ε u (halfExterior T) f ν := by
  obtain ⟨-, hfs, hfi, -, hνs, -, hνi, hνc, hcov, hglue⟩ := hS
  have hbb : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hnorm : ∀ (r φ : ℝ), 0 ≤ r → ‖(r : ℂ) * exp (φ * I)‖ = r := fun r φ hr => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]
  have hglue' : ∀ i (t s r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      f (T i (t, (r : ℂ) * exp ((-s : ℝ) * I))) = ν i (s, (r : ℂ) * exp (t * I)) :=
    fun i t s r hr => by rw [hglue i t (-s) r hr, neg_neg]
  have hcore : ∀ i t w, w ≠ 0 → T i (t, w) ∈ (GraphClasper.tubeCores fun i => T i)ᶜ := by
    intro i t w hw hc
    obtain ⟨j, t', h⟩ := mem_iUnion.1 hc
    exact hw (T.injective h).2.1.symm
  refine ⟨hu, hu1, hue, ?_, hfs.continuousOn.mono (halfExterior_subset T),
    hfi.mono (halfExterior_subset T), fun i q hq hE => ?_,
    fun i => (hνs i).continuousOn.mono (prod_mono_right hbb), fun i j q hq q' hq' =>
      hνi i j q ⟨hq.1, hbb hq.2⟩ q' ⟨hq'.1, hbb hq'.2⟩, fun i p hp s t r hr => ?_, fun m => ?_⟩
  · exact (isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  · by_contra h
    exact hE (mem_iUnion.2 ⟨i, hin i q hq (not_le.1 h)⟩)
  · have hc : c i ((1 - ε * Real.sin s) • u i t, ε * Real.cos s) =
        T i (t, ((1 / 2 : ℝ) : ℂ) * exp ((-s : ℝ) * I)) := by
      rw [show ((1 / 2 : ℝ) : ℂ) * exp ((-s : ℝ) * I) = exp ((-s : ℝ) * I) / 2 by push_cast; ring,
        hT, Real.sin_neg, Real.cos_neg, mul_neg, sub_eq_add_neg]
    have hr2 : (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, hr2]
    constructor
    · intro h
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_div, ofReal_zero, zero_mul] at h
        exact absurd ⟨p, halfExterior_subset T hp, h⟩ (hνc i s)
      · rw [← hglue' i t s (r / 2) ⟨by linarith, by linarith [hr.2]⟩] at h
        have h1 := hfi (halfExterior_subset T hp) (hcore i t _ fun h2 => by
          have := hnorm (r / 2) (-s) (by linarith)
          rw [h2, norm_zero] at this
          linarith) h
        rw [h1] at hp
        have h2 := (apply_mem_halfExterior_iff T).1 hp
        rw [hnorm _ _ (by linarith)] at h2
        obtain rfl : r = 1 := by linarith [hr.2]
        exact ⟨rfl, h1⟩
    · rintro ⟨rfl, rfl⟩
      exact hglue' i t s (1 / 2) (by norm_num)
  · have hpolar : ∀ w : ℂ, w = (‖w‖ : ℂ) * exp (arg w * I) := fun w =>
      (norm_mul_exp_arg_mul_I w).symm
    rcases hcov.ge (mem_univ m) with ⟨q, hq, rfl⟩ | hm
    · by_cases hqE : q ∈ halfExterior T
      · exact Or.inl ⟨q, hqE, rfl⟩
      · rw [halfExterior, mem_compl_iff, not_not] at hqE
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hqE
        have hw' := mem_ball_zero_iff.1 hw
        have hw0 : 0 < ‖w‖ := by
          rw [norm_pos_iff]
          rintro rfl
          exact hq (mem_iUnion.2 ⟨i, t, rfl⟩)
        refine Or.inr ⟨i, -arg w, t, 2 * ‖w‖, ⟨by linarith, by linarith⟩, ?_⟩
        have h1 := hglue i t (arg w) ‖w‖ ⟨hw0, by linarith⟩
        rw [← hpolar w] at h1
        rw [h1]
        push_cast
        rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
    · obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
      have hw' := mem_ball_zero_iff.1 hw
      rcases le_or_gt ‖w‖ (1 / 2) with h1 | h1
      · refine Or.inr ⟨i, s, arg w, 2 * ‖w‖, ⟨by positivity, by linarith⟩, ?_⟩
        push_cast
        rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), ← hpolar w]
      · refine Or.inl ⟨T i (arg w, (‖w‖ : ℂ) * exp ((-s : ℝ) * I)),
          (apply_mem_halfExterior_iff T).2 ?_, ?_⟩
        · rw [hnorm _ _ (norm_nonneg w)]
          exact h1.le
        · rw [hglue' i _ s ‖w‖ ⟨by linarith, hw'⟩, ← hpolar w]

end ComparisonTheorems.SkeinHermitianForm
