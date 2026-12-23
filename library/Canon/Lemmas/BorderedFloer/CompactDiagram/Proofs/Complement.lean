/-
Every diagram on a compact surface is the complement of a disc in a diagram with a complex
structure.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.ClosedDiagram
import Canon.Lemmas.BorderedFloer.CompactDiagram.Proofs.AnalyticCollapse

/-!
# Compact diagrams with a complex structure

Every bordered Heegaard diagram on a compact surface is what is left of a diagram with a complex
structure when a round disc about the puncture is taken out.

## Main results

* `BorderedFloer.CompactBorderedDiagram.exists_isComplementOfDisc`.
-/

open Set Filter Function Manifold Metric Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace BorderedFloer.CompactBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (D : CompactBorderedDiagram Z)

/-- A map that preserves orientation takes positive frames to positive pairs of complex numbers. -/
theorem im_pos_of_preservesAt {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {F : D.Surface → X} {x : D.Surface}
    (h : D.orientation.PreservesAt (StackVerlinde.Bridge.complexOrientation X) F x)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x))
    (hb : b.orientation = D.orientation.toFun x) (v : Fin 2 → ℂ)
    (hv : ∀ i, v i = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F x (b (i.cast finrank_euclideanSpace_fin.symm))) :
    0 < (conj (v 0) * v 1).im := by
  obtain ⟨A, hA, hAo⟩ := h
  let b₂ := b.reindex (finCongr finrank_euclideanSpace_fin)
  have hb₂ : D.orientation.toFun x =
      (b₂.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    rw [← hb]
    congr 1
    ext j : 1
    simp [b₂]
  rw [hb₂] at hAo
  let A' : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] ℂ := A
  have hdet : 0 < Complex.basisOneI.det fun j => A' (b₂ j) :=
    (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin Complex.finrank_real_complex
      A.finrank_eq b₂ Complex.basisOneI A').1
      (hAo.trans ((FloerAnalysis.Diag.exists_complexPositive_orientation X).choose_spec (F x)))
  have hv' : (fun j => A' (b₂ j)) = v := funext fun j => by
    rw [hv]
    refine (hA _).trans ?_
    simp [b₂]
  rw [hv', Module.Basis.det_apply, Matrix.det_fin_two] at hdet
  simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linarith

/-- **Every compact diagram is the complement of a disc** in a diagram with a complex structure. -/
theorem exists_isComplementOfDisc : ∃ (H : AnalyticBorderedDiagram Z) (r : ℝ)
    (Φ : D.Surface → H.Surface), r ∈ Ioo 0 1 ∧ D.IsComplementOfDisc H r Φ := by
  obtain ⟨foot, c, hc⟩ := D.exists_isRadialCollar
  obtain ⟨X, _, _, _, _, _, i, θ, f, hX, h, hft, hfi, hf, hf'⟩ := exists_isCollapse D.orientation
    D.isOfType hc.isLocalDiffeomorph hc.injective hc.reverses hc.isBoundaryPoint_iff
  obtain ⟨Ξ, hmono, h0, hR⟩ := exists_diffeomorph_shift_eq_id (a := 1 / 2) (by norm_num)
  have hr : Ξ 0 = 1 / 2 := by rw [h0 0 (by norm_num)]; norm_num
  have hr0 : 0 < Ξ 0 := by rw [hr]; norm_num
  obtain ⟨hF, hFi, hFo, hFr⟩ := h.squeeze hc.isLocalDiffeomorph hc.injective hc.isBoundaryPoint_iff
    Ξ hmono hr0 hR
  refine ⟨closedDiagram hc h hft hfi hf hf' hX, Ξ 0, θ ∘ collarTwist c Ξ, ⟨hr0, by
    rw [hr]; norm_num⟩, ?_⟩
  have hint : ∀ x, (𝓡∂ 2).IsInteriorPoint (collarTwist c Ξ x) := fun x =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hx => by
      have hx' := mem_range_self (f := θ ∘ collarTwist c Ξ) x
      rw [hFr, comp_apply, apply_of_isBoundaryPoint hc h hx] at hx'
      exact hx' ⟨0, mem_ball_self hr0, rfl⟩
  have harc : ∀ j x, collarTwist c Ξ x ∈ D.arcSet j ↔ x ∈ D.arcSet j := fun j x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [collarTwist_apply hc.injective, hc.mem_arcSet, hc.mem_arcSet]
    · rw [collarTwist_of_notMem_range hx]
  have hball : f.symm '' ball 0 (Ξ 0) = i '' ball 0 (Ξ 0) :=
    (hfi.mono (ball_subset_ball (by rw [hr]; norm_num))).image_eq
  exact {
    smooth := ⟨hF, hFi, fun x b hb => im_pos_of_preservesAt D (hFo x) b hb _ fun _ => rfl⟩
    range_eq := hFr.trans (congrArg compl hball.symm)
    alphaCount_eq := rfl
    beta_eq := fun j t => congrArg θ (collarTwist_of_notMem_range
      (fun ⟨p, hp⟩ => hc.beta_ne j t p hp.symm) Ξ)
    alpha_eq := fun j t => congrArg θ (collarTwist_of_notMem_range
      (fun ⟨p, hp⟩ => hc.alpha_ne j t p hp.symm) Ξ)
    arc_eq := fun j => by
      show (θ ∘ collarTwist c Ξ) '' D.arcSet j = range (θ ∘ D.loop j) \ f.symm '' ball 0 (Ξ 0)
      rw [hball, sdiff_eq, ← hFr]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu⟩ := (D.mem_range_loop (hint x)).2 ((harc j x).2 hx)
        exact ⟨⟨u, congrArg θ hu⟩, x, rfl⟩
      · rintro ⟨⟨u, hu⟩, x, rfl⟩
        refine ⟨x, (harc j x).1 ?_, rfl⟩
        rw [h.eq_of_isInteriorPoint (hint x) hu.symm]
        exact D.loop_mem_arcSet j u
    basepoint_eq := by
      have h1 : halfLineMap Ξ (halfLineMk 0) = halfLineMk (Ξ 0) := halfLineMap_mk Ξ le_rfl
      have h2 : f.symm (Ξ 0 : ℂ) = i (Ξ 0 : ℂ) := hfi (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr]
        norm_num)
      show θ (collarTwist c Ξ D.basepoint) = f.symm (Ξ 0 : ℂ)
      rw [h2, ← hc.basepoint_eq, collarTwist_apply hc.injective, h.apply_collar, clockPoint, h1,
        halfLineCoord_mk_of_nonneg hr0.le, inv_one, Circle.coe_one, mul_one] }

end BorderedFloer.CompactBorderedDiagram
