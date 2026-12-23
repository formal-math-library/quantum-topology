/-
Normal charts carried along by diffeomorphisms which keep the side and move the collar.
-/
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.SurfaceDisc

/-!
# Normal charts moved by diffeomorphisms

A diffeomorphism which keeps a side, and which moves a collar near the surface by a diffeomorphism
of the surface, carries a normal chart to one.  The parametrisation of the surface may be
reflected in the first axis, as the profile lies in the plane over this axis.

## Main results

* `FloerAnalysis.MOV.IsNormalChart.exists_move`: the moved chart.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsNormalChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {S S' : Type*}
  {u : S × ℝ → M} {A : Set M} {σ : E2 → S} {η : ℝ} {a : Set M} {ψ : E3 → M}

/-- The arc lies in the side. -/
theorem subset_side (h : IsNormalChart u A σ η a ψ) : a ⊆ A := by
  rw [← h.image_eq]
  rintro _ ⟨q, hq, rfl⟩
  exact (h.mem_iff q).2 (bounds_of_mem_arcProfile hq).2.2.2

/-- **A normal chart moved by a diffeomorphism** which keeps the side and moves the collar near
the surface by a map of the surface, over a parametrisation which differs by a reflection. -/
theorem exists_move (h : IsNormalChart u A σ η a ψ) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hA : ∀ x, D x ∈ A ↔ x ∈ A) {u' : S' × ℝ → M} {φ : S → S'}
    (hD : ∀ q t, |t| ≤ 1 / 2 → D (u (q, t)) = u' (φ q, t)) {σ' : E2 → S'} {L : E2 ≃L[ℝ] E2}
    (hL : L = ContinuousLinearEquiv.refl ℝ E2 ∨ L = flipAxis)
    (hσ : ∀ v ∈ closedBall (0 : E2) 2, φ (σ v) = σ' (L v)) :
    ∃ (η' : ℝ) (ψ' : E3 → M), IsNormalChart u' A σ' η' (D '' a) ψ' := by
  obtain ⟨F, hF, hFF, h0, h1, h2, hh, hfix⟩ : ∃ F : E3 → E3, ContDiff ℝ ∞ F ∧ (∀ q, F (F q) = q) ∧
      (∀ q, |F q 0| = |q 0|) ∧ (∀ q, |F q 1| = |q 1|) ∧ (∀ q, F q 2 = q 2) ∧
      (∀ q, L (horizontal (F q)) = horizontal q) ∧ ∀ q, q 1 = 0 → F q = q := by
    rcases hL with rfl | rfl
    · exact ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ _ => rfl⟩
    · refine ⟨fun q => !₂[q 0, -q 1, q 2], (contDiff_piLp 2).2 fun l => ?_, fun q => ?_,
        fun q => rfl, fun q => abs_neg _, fun q => rfl, fun q => ?_, fun q hq => ?_⟩
      · fin_cases l
        exacts [contDiff_piLp_apply 2, (contDiff_piLp_apply 2).neg, contDiff_piLp_apply 2]
      · ext l; fin_cases l <;> simp
      · ext l; fin_cases l <;> simp [horizontal]
      · ext l; fin_cases l <;> simp [hq]
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  have hrange : range (fun q => D (ψ (F q))) = D '' range ψ := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_image_of_mem _ (mem_range_self _)
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨F q, by simp [hFF]⟩
  refine ⟨min η (1 / 2), fun q => D (ψ (F q)),
    { eta_pos := lt_min h.eta_pos (by norm_num)
      contMDiff := D.contMDiff.comp (h.contMDiff.comp hF.contMDiff)
      isOpen_range := hrange ▸ D.toHomeomorph.isOpenMap _ h.isOpen_range
      exists_leftInverse := ⟨fun x => F (g (D.symm x)), fun q => by simp [hg, hFF], fun x hx => ?_⟩
      mem_iff := fun q => by rw [hA, h.mem_iff, h2]
      eq_box := fun q hq0 hq1 hq2 => ?_
      image_eq := ?_ }⟩
  · rw [hrange] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine hF.contMDiff.contMDiffAt.comp _ (ContMDiffAt.comp (D y) ?_ D.symm.contMDiff.contMDiffAt)
    rw [D.symm_apply_apply]
    exact hgs y hy
  · rw [min_def] at hq0 hq1 hq2
    have hb : |q 0| < 1 + η ∧ |q 1| < η ∧ |q 2| < η ∧ |q 0| < 3 / 2 ∧ |q 1| < 1 / 2 ∧
        |q 2| < 1 / 2 := by
      split_ifs at hq0 hq1 hq2 <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have hball : horizontal (F q) ∈ closedBall (0 : E2) 2 := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
        Fin.sum_univ_two]
      simp only [horizontal, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
      nlinarith [abs_nonneg (q 0), abs_nonneg (q 1)]
    show D (ψ (F q)) = _
    rw [h.eq_box _ (by rw [h0]; exact hb.1) (by rw [h1]; exact hb.2.1)
      (by rw [h2]; exact hb.2.2.1), h2, hD _ _ hb.2.2.2.2.2.le, hσ _ hball, hh]
  · rw [← h.image_eq, image_image]
    exact image_congr fun q hq => by rw [hfix q (bounds_of_mem_arcProfile hq).2.1]

end IsNormalChart

end FloerAnalysis.MOV

end
