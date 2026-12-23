import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings

/-!
# Smooth families of embeddings

The space `Emb(M, E)` carries the weak `C^∞` topology.  A family of embeddings that is smooth in the
parameter and the point together is a continuous family.

## Main results

* `ComparisonTheorems.CobordismCategory.continuous_emb_of_contMDiff`
-/

open CobordismProgram.Topological Manifold Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {E F H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivatives in one variable of a smooth function of two variables are smooth. -/
theorem contDiffOn_iteratedFDerivWithin_right {T : Set F} (hT : UniqueDiffOn ℝ T) {U : P × F → E}
    (hU : ContDiffOn ℝ ∞ U (univ ×ˢ T)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : P × F ↦ iteratedFDerivWithin ℝ k (fun y ↦ U (q.1, y)) T q.2)
      (univ ×ˢ T) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ F E).symm.contDiff.comp_contDiffOn hU
  | succ k ih =>
    have hL : ContDiff ℝ ∞
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ F) E).symm :=
      LinearIsometryEquiv.contDiff _
    refine hL.comp_contDiffOn (f := fun q : P × F ↦
      fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun y ↦ U (q.1, y)) T) T q.2) ?_
    intro q hq
    refine ContDiffWithinAt.fderivWithin
      (f := fun q : P × F ↦ iteratedFDerivWithin ℝ k (fun y ↦ U (q.1, y)) T) (g := Prod.snd)
      (n := ∞) ?_ contDiffWithinAt_snd hT (by simp) hq fun q hq ↦ hq.2
    exact (ih.comp (t := univ ×ˢ T) (s := (univ ×ˢ T) ×ˢ T)
      (f := fun r : (P × F) × F ↦ (r.1.1, r.2)) (by fun_prop) fun r hr ↦ ⟨trivial, hr.2⟩)
      _ ⟨hq, hq.2⟩

variable [FiniteDimensional ℝ F] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth family of embeddings is continuous. -/
theorem continuous_emb_of_contMDiff {U : P × M → E}
    (hU : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, E) ∞ U) {S : Type*} [TopologicalSpace S] {σ : S → P}
    (hσ : Continuous σ) {f : S → Emb E I M} (hf : ∀ s m, (f s).1 m = U (σ s, m)) :
    Continuous f := by
  refine continuous_emb_iff.2 fun x k ↦ ?_
  have hc : ContMDiffOn 𝓘(ℝ, P × F) (𝓘(ℝ, P).prod I) ∞
      (fun q : P × F ↦ (q.1, (extChartAt I x).symm q.2)) (univ ×ˢ (extChartAt I x).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x).comp
      contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq.2)
  have h := contDiffOn_iteratedFDerivWithin_right (uniqueDiffOn_extChartAt_target (I := I) x)
    (contMDiffOn_iff_contDiffOn.1 (hU.comp_contMDiffOn hc)) k
  refine (h.continuousOn.comp_continuous (f := fun p : S × (extChartAt I x).target ↦
    (σ p.1, (p.2 : F))) (by fun_prop) fun p ↦ ⟨trivial, p.2.2⟩).congr fun p ↦ ?_
  exact congrArg (fun g : F → E ↦ iteratedFDerivWithin ℝ k g (extChartAt I x).target p.2)
    (funext fun y ↦ (hf p.1 _).symm)

end ComparisonTheorems.CobordismCategory
