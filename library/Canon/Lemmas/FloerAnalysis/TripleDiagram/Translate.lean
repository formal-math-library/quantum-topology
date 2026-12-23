/-
Translates of the upper circles of a diagram in general position with the diagram.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Mathlib.Tactic

/-!
# Translates of the upper circles

The upper circles of a diagram with analytic data are moved by an isotopy off the basepoint to
circles that cross both families of the diagram and pass through none of its crossings.

## Main results

* `FloerAnalysis.exists_upper_translate`: the translates.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- The upper circles of a diagram are isotopic off the basepoint to attaching circles that cross
its circles and avoid its crossings. -/
theorem exists_upper_translate : ∃ b : Fin (D.genus + 1 - 1) → Circle → D.Surface,
    IsSmoothCircleIsotopy {D.basepoint} D.upper b ∧
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) ∧
    (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
    (∀ i j s t, D.lower i s = b j t →
      ((starRingEnd ℂ) (velocity (D.lower i) s) * velocity (b j) t).im ≠ 0) ∧
    (∀ i j s t, D.upper i s = b j t →
      ((starRingEnd ℂ) (velocity (D.upper i) s) * velocity (b j) t).im ≠ 0) ∧
    (∀ i j l, range (D.lower i) ∩ range (D.upper j) ∩ range (b l) = ∅) ∧
    ∀ p ∉ ⋃ i, range (b i), D.basepoint ∈ connectedComponentIn (⋃ i, range (b i))ᶜ p := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := by rw [h0]; infer_instance
    refine ⟨D.upper, BP.isSmoothCircleIsotopy_still isEmptyElim (fun i => isEmptyElim i)
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, fun p _ => ?_⟩
    have := (FloerTheory.AbsoluteGrading.isOfType_surface D).connectedSpace
    rw [iUnion_of_empty, compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _
  let P := AnalyticBridge.pointed D hd
  have hfin : ((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j)).Finite :=
    finite_curves_inter P.isCurveFamily_lower P.isCurveFamily_upper P.transverse
  have := hfin.to_subtype
  have : CompactSpace D.Surface := (FloerTheory.AbsoluteGrading.isOfType_surface D).compactSpace
  obtain ⟨b, e, hb, hbd, -, hiso, hx, -, -, hfix, hr⟩ := MOV.exists_transverse_translate
    P.upper_isSmoothEmbedding P.upper_disjoint (isClosed_singleton (x := D.basepoint))
    (fun i => disjoint_singleton_right.2 fun h => P.w_notMem 0 (Or.inr (mem_iUnion.2 ⟨i, h⟩)))
    (b := Sum.elim (Sum.elim D.lower D.upper)
      fun (p : ↥((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j))) (_ : Circle) => p.1)
    (Sum.rec (Sum.rec (fun i => (P.lower_isSmoothEmbedding i).contMDiff)
      fun i => (P.upper_isSmoothEmbedding i).contMDiff) fun _ => contMDiff_const)
  have hfam := BP.isPointedFamily_image (INV.isPointedFamily_upper P) (e 1)
    (fun m => hfix 1 _ rfl) hb fun i => (hr i).symm
  have hswap : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
    fun {x y} h h0 => h (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)
  have h3 : ∀ i j l, range (D.lower i) ∩ range (D.upper j) ∩ range (b l) = ∅ := fun i j l => by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨⟨h1, h2⟩, t, ht⟩
    -- a constant curve at a crossing is met by no transverse circle
    refine hx l (Sum.inr ⟨p, mem_iUnion.2 ⟨i, h1⟩, mem_iUnion.2 ⟨j, h2⟩⟩) t 1 ht ?_
    simp [velocity]
  exact ⟨b, hiso, hb, hbd, fun i j s t h => hswap (hx j (Sum.inl (Sum.inl i)) t s h.symm),
    fun i j s t h => hswap (hx j (Sum.inl (Sum.inr i)) t s h.symm), h3,
    fun p hp => (hfam.component p hp).choose_spec.1⟩

end FloerAnalysis

end
