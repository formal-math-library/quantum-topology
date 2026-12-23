/-
The positions where a fold waits, and the crossings in a small disc there.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Ways

/-!
# Waiting at a fold

Before and after a fold makes its pair, the zero beyond the other fold is at twice its distance,
and the moving run is upright above that fold.  So all crossings near a fold are zeros there.

## Main definitions

* `FloerLinks.Sweep.beyondFold`: the interval of the zero beyond a fold.

## Main results

* `FloerLinks.Sweep.IsBendFrame.zeroIn_wait`: the zero beyond the other fold.
* `FloerLinks.Sweep.IsBentFamily.boxPoint_of_isDouble`: **crossings in the disc.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks.MoveStep (InArcs)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- The interval of the zero outside the folds on the side of `f`. -/
def beyondFold (f : ℝ) : ℝ × ℝ := if f < 0 then (-6, -1) else (1, 6)

/-- It is one of the three intervals, beyond the fold. -/
theorem beyondFold_spec {f : ℝ} (hf : f = -1 ∨ f = 1) :
    beyondFold f ∈ threeIntervals ∧ 2 * f ∈ Icc (beyondFold f).1 (beyondFold f).2 ∧
      ∀ x ∈ Icc (beyondFold f).1 (beyondFold f).2, 1 ≤ f * x ∧ |x| ≤ 6 ∧ 1 ≤ |x| := by
  rcases hf with rfl | rfl <;>
    (norm_num [beyondFold, threeIntervals]; intro x h₁ h₂)
  · exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, le_abs.2 (.inr (by linarith))⟩
  · exact ⟨h₁, abs_le.2 ⟨by linarith, by linarith⟩, le_abs.2 (.inl h₁)⟩

namespace IsBendFrame

variable {n : ℕ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s w δ f b : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
  (hφ : IsFoldBump φ w δ) (hf : f = -1 ∨ f = 1) (hb : |b| ≤ δ)

include h hφ hf hb

/-- The values at the fold and beyond the other. -/
theorem gap_wait :
    bentGap d φ (foldPos f 2 b) f = -f * b ∧ bentGap d φ (foldPos f 2 b) (-(2 * f)) = 0 := by
  obtain ⟨hturn, -⟩ := h.foldPos_turn hφ hf (c := 2) (by norm_num) (by norm_num) hb
  obtain ⟨hin, -⟩ := h.gap_fold hφ (c := -2) (by norm_num) hb
  have e₁ : -f * f = -1 := by rcases hf with rfl | rfl <;> norm_num
  have e₂ : -f * -(2 * f) = 2 := by rcases hf with rfl | rfl <;> norm_num
  rw [hturn f (by rcases hf with rfl | rfl <;> norm_num),
    hturn (-(2 * f)) (by rcases hf with rfl | rfl <;> norm_num), e₁, e₂, foldPos_left,
    hin (-1) (by norm_num), hin 2 (by norm_num), hφ.apply_left,
    hφ.apply_of_nonneg zero_le_two]
  norm_num [foldCubic]

/-- **The zero beyond the other fold.** -/
theorem zeroIn_wait :
    (b < 0 → zeroIn (bentGap d φ (foldPos f 2 b)) (-6) 6 = -(2 * f)) ∧
      (0 < b → zeroIn (bentGap d φ (foldPos f 2 b)) (beyondFold (-f)).1 (beyondFold (-f)).2 =
        -(2 * f)) := by
  have h0 := (h.gap_wait hφ hf hb).2
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hone := h.foldPos_one hφ hf (c := 2) (by norm_num) (by norm_num) hb (by linarith)
    exact ((hone.spec.2.2 _ (by rcases hf with rfl | rfl <;> norm_num)).1 h0).symm
  · have hmem := (beyondFold_spec (f := -f) (by rcases hf with rfl | rfl <;> norm_num)).2.1
    rw [mul_neg] at hmem
    have hone := h.foldPos_three hφ hf (c := 2) (by norm_num) (by norm_num) hb (by linarith)
      (u := (beyondFold (-f)).1) (v := (beyondFold (-f)).2)
      (by rcases hf with rfl | rfl <;> norm_num [beyondFold])
    exact ((hone.spec.2.2 _ hmem).1 h0).symm

/-- **A waiting fold is regular**, the moving run upright above the other fold. -/
theorem isBoxRegular_wait (hne : b ≠ 0) :
    IsBoxRegular β (bentGap d φ (foldWait f b).1) (movingGraph ψ₀ χ (foldWait f b).2) (-f) := by
  obtain ⟨h1, h2⟩ := h.foldPos_simple hφ hf (c := 2) (by norm_num) (by norm_num) hb (by simpa)
  have := h.isBoxRegular_upright (χ := χ) hφ.mem_Icc (g := foldPos f 2 b) (e := -5 / 2 - f)
    (by rcases hf with rfl | rfl <;> norm_num) (by rcases hf with rfl | rfl <;> norm_num) h1
    (by rwa [show 5 / 2 + (-5 / 2 - f) = -f by ring])
  rwa [show 5 / 2 + (-5 / 2 - f) = -f by ring] at this

end IsBendFrame

namespace IsBentFamily

variable {n : ℕ} {Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {ctr : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ}
  {o : EuclideanSpace ℝ (Fin 2)} {β d ψ₀ φ χ : ℝ → ℝ} {s : ℝ}
  (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s)

include hB

/-- **A crossing in the disc** is a zero over the base or lies at the abscissa of the moving
run. -/
theorem boxPoint_of_isDouble {v : (Fin 5 → ℝ) × ℝ × ℝ} {e : ℝ}
    (hreg : IsBoxRegular β (bentGap d φ v.1) (movingGraph ψ₀ χ v.2) e) {j : Fin n} {θ : ℝ}
    (hj : InArcs I lo hi j θ) (hd : IsDouble (Q v) (Q v j θ)) :
    (∃ x, bentGap d φ v.1 x = 0 ∧ crossCoord T o (Q v j θ) = (x, β x)) ∨
      (crossCoord T o (Q v j θ)).1 = e := by
  obtain ⟨-, z, hz, hne, hp⟩ := hd
  obtain ⟨l, η, rfl⟩ := mem_iUnion.1 hz
  have hv : vertProj (Q v l η) = vertProj (Q v j θ) := by
    simp only [planeProj, Prod.mk.injEq] at hp
    ext i
    fin_cases i <;> simp [vertProj, hp.1, hp.2]
  have hl : InArcs I lo hi l η := (hB.box.inside_iff_of_eq hv).2 hj
  obtain ⟨q, u, hu, -, -, eu, -⟩ := IsCrossBox.exists_inside Q v hj
  obtain ⟨q', u', hu', -, -, eu', -⟩ := IsCrossBox.exists_inside Q v hl
  rw [eu, eu'] at hne
  rw [eu, eu', ← boxPoint_eq_iff (T := T) (o := o)] at hv
  rw [eu]
  have hq : q ≠ q' := fun e' => by
    subst e'
    exact hne (by rw [hB.box.injOn_box v q (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hu) hv])
  rcases lt_or_gt_of_ne hq with hlt | hlt
  · rcases hB.box.inside_cases hreg (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hu') hlt hv.symm
      with ⟨rfl, rfl, h0⟩ | ⟨-, he, -⟩
    · refine .inl ⟨_, h0, Prod.ext rfl ?_⟩
      rw [hB.box.upper v u (Ioo_subset_Icc_self hu), h0, add_zero]
    · exact .inr he
  · rcases hB.box.inside_cases hreg (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hu) hlt hv
      with ⟨rfl, rfl, h0⟩ | ⟨-, he, -⟩
    · refine .inl ⟨_, h0, ?_⟩
      refine hv.symm.trans (Prod.ext rfl ?_)
      rw [hB.box.upper v u' (Ioo_subset_Icc_self hu'), h0, add_zero]
    · exact .inr (hv ▸ he)

end IsBentFamily

end FloerLinks.Sweep

end
