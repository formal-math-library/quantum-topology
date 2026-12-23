/-
Lemmas only: the ranks modulo two of the discs that avoid both basepoints of a diagram.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedRanks
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.SignedSquare

/-!
# Ranks modulo two

Modulo two the discs of a diagram that avoid both basepoints are those that avoid the first one and
keep the Alexander grading.  So they give the ranks of the associated graded complex, and some rank
is not zero when the hat group over the integers is free and the homology modulo two is not zero.

## Main results

* `ComparisonTheorems.HatHomology.levelPart_hatAt_single_apply`: the discs.
* `ComparisonTheorems.HatHomology.exists_levelRank_ne_zero`: some rank is not zero.
-/

open scoped Manifold ContDiff ENNReal
open Set Finsupp HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}

/-- **Modulo two** the discs off both basepoints are those off the first one that keep the Alexander
grading. -/
theorem levelPart_hatAt_single_apply (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (or : D.Orientations) {J : D.StructurePath}
    (hJ : (hatData D hd).IsPath J) (hr : (hatDiagram D hd).IsHatRegular p J)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {M A : D.Generator → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) (x y : D.Generator) :
    levelPart A A (hatAt D J D.basepoint) (single x 1) y =
      (bothDifferential ℤ or J z (single x 1) y : ZMod 2) := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have h₀ : hatAt D J D.basepoint (single x 1) y = (hatCount hd or J x y : ZMod 2) := by
    rw [hatAt, hatDifferential_eq_countMap hd hD hp hp' or hJ hr]
    exact linearCombination_finsum_single_apply _ x y
  rw [bothDifferential_single_apply, Int.cast_id, count_eq_hatCount hd hD hp hp' or hJ hr hz h]
  split_ifs with hxy
  · rw [levelPart_single_apply_of_eq hxy.symm, h₀]
  · rw [levelPart_single_apply_of_ne (Ne.symm hxy), Int.cast_zero]

/-- **Some rank is not zero** when the hat group over the integers is free and the homology of the
discs that avoid the first basepoint is not zero. -/
theorem exists_levelRank_ne_zero (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (or : D.Orientations) {J : D.StructurePath}
    (hJ : (hatData D hd).IsPath J) (hr : (hatDiagram D hd).IsHatRegular p J)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {M A : D.Generator → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A)
    (hf : Module.Free ℤ (D.integralHomology or J .hat univ))
    (hv : ∃ v, hatAt D J D.basepoint v = 0 ∧ v ∉ LinearMap.range (hatAt D J D.basepoint)) :
    ∃ b, levelRank (hatAt D J D.basepoint) M A b ≠ 0 := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hboth : levelPart A A (hatAt D J D.basepoint) = bothDifferential (ZMod 2) or J z :=
    lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (levelPart_hatAt_single_apply hd hD hp hp' or hJ hr hz h x y).trans (by
        rw [bothDifferential_single_apply, Int.cast_id]
        exact (bothDifferential_single_apply or J x y).symm))
  obtain ⟨m, s, hms⟩ := exists_nontrivial_piece_of_isPath hd hD hp hp' or hJ hr hf hz h hv (ZMod 2)
  have hset : ∀ b : ℤ × ℤ, {x | (M x, A x) = b} = {x | M x = b.1 ∧ A x = b.2} := fun b =>
    Set.ext fun _ => Prod.ext_iff
  have e : ((m, s) : ℤ × ℤ) + (1, 0) = (m + 1, s) := by simp
  have : Nontrivial (supportedHomology (bothDifferential (ZMod 2) or J z)
    {x | M x = m ∧ A x = s} {x | M x = m + 1 ∧ A x = s}) := hms
  refine ⟨(m, s), ?_⟩
  rw [levelRank, hboth, e, hset, hset]
  exact Module.finrank_pos.ne'

end ComparisonTheorems.HatHomology

end
