/-
The shown paths and threads of a moved picture.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Moved
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.ViewedTwist

/-!
# Shown paths under a motion

The image of a shown path under a motion of space is shown where the image of its framing is seen.
Where the motion changes the heights of a thread, the image is a thread again once it is read by
the inverse of the change of heights.

## Main results

* `FurtherProofs.Orbifold.showsPath_map`: the image of a path with seen framings.
* `FurtherProofs.Orbifold.ShowsThread.map_height`: the image of a thread, read by its heights.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The image of a path is shown where the image framing is seen.** -/
theorem showsPath_map {F : Figure C} {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hM : ContDiff ℝ ∞ M)
    {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ∀ t ∈ I, ContDiffAt ℝ ∞ γ t ∧ ∃ ν, (γ t, outward d • deriv γ t, ν, X) ∈ F.1 ∧
      IsSeen (fderiv ℝ M (γ t) (deriv γ t)) (fderiv ℝ M (γ t) ν)) :
    ShowsPath (F.map M) X d (M ∘ γ) I := by
  intro t ht
  obtain ⟨hγ, ν, hmem, hne, hν⟩ := h t ht
  have hd : deriv (M ∘ γ) t = fderiv ℝ M (γ t) (deriv γ t) :=
    fderiv_comp_deriv t (hM.differentiable (by simp) _) (hγ.differentiableAt (by simp))
  exact ⟨hM.contDiffAt.comp t hγ, hd ▸ hne, fderiv ℝ M (γ t) ν, hd ▸ hν, _, hmem, by simp [hd]⟩

/-- **The image of a thread whose height changes by `k`**, read by an inverse `ψ` of `k`. -/
theorem ShowsThread.map_height {A B : Boundary C} {D : Diagram A B}
    {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hM : ContDiff ℝ ∞ M) {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ}
    {k ψ : ℝ → ℝ} {I : Set ℝ} (h : ShowsThread D.figure c γ I)
    (hview : ∀ z ∈ I, KeepsViewer (fderiv ℝ M (γ z)))
    (hk : ∀ z ∈ I, (M (γ z)).2.2 = k z ∧ ψ (k z) = z ∧ ContDiffAt ℝ ∞ ψ (k z) ∧
      0 < deriv ψ (k z)) :
    ShowsThread (D.figure.map M) c (fun z => M (γ (ψ z))) (k '' I) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, hψz, hψ, hpos⟩ := hk z hz
    obtain ⟨hγ, hne, ν, hν, r, s, hs, a, ha, b, hb, l, e⟩ := h.1 z hz
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    set κ := deriv ψ (k z)
    have hγψ : HasDerivAt (γ ∘ ψ) (κ • deriv γ z) (k z) :=
      (hψz.symm ▸ (hγ.differentiableAt (by simp)).hasDerivAt :
        HasDerivAt γ (deriv γ z) (ψ (k z))).scomp (k z) (hψ.differentiableAt (by simp)).hasDerivAt
    have hd : deriv (fun w => M (γ (ψ w))) (k z) = fderiv ℝ M (γ z) (κ • deriv γ z) := by
      have := ((hM.differentiable (by simp) (γ z)).hasFDerivAt.comp_hasDerivAt_of_eq (k z) hγψ
        (by simp [hψz])).deriv
      exact this
    have hγ' : ContDiffAt ℝ ∞ γ (ψ (k z)) := hψz.symm ▸ hγ
    refine ⟨hM.contDiffAt.comp (k z) (hγ'.comp (k z) hψ), ?_, fderiv ℝ M (γ z) ν, ?_,
      (γ z, outward c.2 • κ • deriv γ z, ν, c.1),
      ⟨r, s, hs, κ * a, mul_pos hpos ha, b, hb, l, ?_⟩, ?_⟩
    · rw [hd]
      refine snd_ne_zero_map (hview z hz) ?_
      simpa [hpos.ne'] using hne
    · rw [hd]
      refine viewerPart_pos_map (hview z hz) ?_
      have := (IsSeen.smul_add ⟨hne, hν⟩ hpos.ne' one_pos 0).2
      rwa [one_smul, zero_smul, add_zero] at this
    · simp only [Prod.mk.injEq]
      refine ⟨e₁, ?_, e₃, e₄⟩
      rw [smul_comm (outward c.2) κ, e₂, smul_smul, mul_assoc]
    · simp only [hd, hψz, map_smul]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, hψz, -⟩ := hk z hz
    simpa [hψz] using e

end FurtherProofs.Orbifold

end
