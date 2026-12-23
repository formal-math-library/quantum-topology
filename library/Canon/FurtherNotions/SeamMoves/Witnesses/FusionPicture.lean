/-
Up to isotopy, a fusion of markings by straight triangles is given by six arcs.
-/
import Canon.FurtherNotions.SeamMoves.Witnesses.FusionBack
import Canon.FurtherNotions.SeamMoves.Witnesses.Links

/-!
# The picture of a fusion

The fusion of pants decompositions with seams, `Surface.Marking.IsFusionMove`, is given by six arcs
in the sphere with four holes and their mirror images.  Up to isotopy every fusion is of this form.

## Main results

* `FurtherNotions.SeamMoves.exists_straight_fusion`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory BordismPresentation
open FurtherTheory.Marking (IsOfSeams)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M M' : FurtherTheory.Marking X IsStraightTriangle} {g n : ℕ}

/-- **Every fusion is given by the six arcs**, up to isotopy. -/
theorem exists_straight_fusion (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (h : IsAssociativityMove M M') : ∃ (A A' : Surface.Marking X)
      (N N' : FurtherTheory.Marking X IsStraightTriangle),
      IsOfSeams A N ∧ IsOfSeams A' N' ∧ M ≈ N ∧ M' ≈ N' ∧ A.IsFusionMove A' := by
  obtain ⟨φ, hφ, hφ', ho⟩ := h
  obtain ⟨χ, χ', h₁, h₂, hup, hs⟩ := exists_pieces_fusion
  obtain ⟨η, η', h₃, h₄, hup', hs'⟩ := exists_pieces_mirror
  have hmc : mirror '' fusionCurve = sphere 1 2 := Marking.mirror_spec.2.2
  have hmp : mirror fusionPoint = 1 - 2 * Complex.I := by
    apply Complex.ext <;> simp [mirror, fusionPoint]
  obtain ⟨N, hN, hc₁, hp₁, he₁⟩ := exists_straight_pieces FusionWitness.isCut_fusion h₁ h₂ hup
    hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1
  obtain ⟨N', hN', hc₂, hp₂, he₂⟩ := exists_straight_pieces (M := M') (φ := φ)
    FusionWitness.isCut_mirror h₃ h₄ hup' (hmc.symm ▸ hφ'.1) (hmc.symm ▸ hφ'.2.1)
      (hmp.symm ▸ hφ'.2.2.1) hφ'.2.2.2.1
  rw [hs] at he₁
  rw [hs'] at he₂
  obtain ⟨A, -, hA⟩ := exists_isOfSeams hS hgn N
  obtain ⟨A', -, hA'⟩ := exists_isOfSeams hS hgn N'
  obtain ⟨ec, eu, -⟩ := hφ.curves_points (.inl rfl)
  obtain ⟨ec', eu', ep'⟩ := hφ'.curves_points (.inr rfl)
  obtain ⟨-, -, hC, hP, hE, -⟩ := ho
  rw [ec, ec'] at hC
  rw [eu, eu'] at hP
  obtain ⟨h1, h2⟩ := Marking.seamsIn_exchange (he₁.trans (union_comm _ _)) (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hzO⟩ := (Marking.fusionSeam_spec hs).2
    exact ⟨φ z, mem_image_of_mem _ hz, mem_image_of_mem _ hzO⟩)
  have e₁ : A.curves = M.curves := hA.1.symm.trans hc₁
  have e₂ : A.points = M.points := hA.2.1.symm.trans hp₁
  refine ⟨A, A', N, N', hA, hA', hN, hN', φ '' fusionCurve, e₁ ▸ hφ.2.1, φ, ?_, rfl,
    e₂ ▸ hφ.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [e₁, e₂]
    exact hφ.1
  · rw [← hA.2.2.1]
    exact h1
  · rw [← hA'.1, hc₂, e₁, hmc]
    refine Eq.trans ?_ (congrArg _ hC.symm)
    rw [insert_sdiff_singleton, insert_eq_of_mem hφ'.2.1]
  · rw [← hA'.2.1, hp₂, e₂, hmp]
    exact ep'.trans (congrArg _ hP.symm)
  · rw [← hA'.2.2.1, he₂, ← hA.2.2.1, union_comm]
    refine congrArg₂ _ (hE.symm.trans h2.symm) ?_
    rw [image_image]

end FurtherNotions.SeamMoves
