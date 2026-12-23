/-
Compactness of the solutions of quadratic equations given fibre by fibre.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Fibrewise
import Canon.Lemmas.Analysis.DiracSystem.Scale.Split

/-!
# Compactness for fibrewise quadratic equations of split shape

Let a bilinear map `B` of smooth sections be given fibre by fibre, and let `P` be a constant
projection of the model that commutes with the symbol of an operator `T` of Dirac type, such that
the part of `B(v, v)` in `P` is linear in `v` for given `P v` and the other part depends on `P v`
alone.  Solutions of `T p + B(p, p) + s = 0` that are bounded in square mean, with `P p` bounded
pointwise and `s` bounded in every order, have a subsequence converging in every order.

## Main results

* `DiracSystem.SectionCharts.exists_subseq_tendsto_embed_of_fibrewise`: the subsequence.
-/

open MeasureTheory Module Set Filter UniformSpace
open scoped RealInnerProductSpace ContDiff Manifold Topology

noncomputable section

namespace DiracSystem

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bilinear map with the diagonal of `β` that sees the first argument through `P` alone, when
`β` is split by `P`. -/
def splitBilinear (P : F →L[ℝ] F) (β : F →L[ℝ] F →L[ℝ] F) : F →L[ℝ] F →L[ℝ] F :=
  ((ContinuousLinearMap.compL ℝ F F F P).comp β).flip.comp P +
    ((ContinuousLinearMap.compL ℝ F F F (ContinuousLinearMap.id ℝ F - P)).comp β).bilinearComp P P

/-- The value of the split bilinear map. -/
theorem splitBilinear_apply (P : F →L[ℝ] F) (β : F →L[ℝ] F →L[ℝ] F) (v w : F) :
    splitBilinear P β v w = P (β w (P v)) + (β (P v) (P w) - P (β (P v) (P w))) :=
  rfl

end DiracSystem

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (X : SectionCharts I M W F)
  [CompactSpace M] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E}

/-- **Compactness.**  Bounded solutions of a split fibrewise quadratic equation have a subsequence
converging in every order. -/
theorem exists_subseq_tendsto_embed_of_fibrewise (hE : finrank ℝ E = 4) :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (h : (X.readings μ).IsDirac bas T a a₀)
      (B : X.SmoothSection →ₗ[ℝ] X.SmoothSection →ₗ[ℝ] X.SmoothSection)
      (b : ∀ x, W x →ₗ[ℝ] W x →ₗ[ℝ] W x), (∀ p q x, (B p q).1 x = b x (p.1 x) (q.1 x)) →
      ∀ (P : F →L[ℝ] F), (∀ v, P (P v) = P v) →
      (∀ (c : chartIndex I M) i, ∀ y ∈ (extChartAt I (c : M)).target, ∀ v, P (a c i y v) = a c i y (P v)) →
      (∀ (c : chartIndex I M), ∀ y ∈ (extChartAt I (c : M)).target, ∀ v,
        P (X.fibreCoeff₂ b c y v v) = P (X.fibreCoeff₂ b c y v (P v)) ∧
        X.fibreCoeff₂ b c y v v - P (X.fibreCoeff₂ b c y v v) =
          X.fibreCoeff₂ b c y (P v) (P v) - P (X.fibreCoeff₂ b c y (P v) (P v))) →
      ∀ {p s : ℕ → X.SmoothSection}, (∃ C, ∀ n, ‖p n‖ ≤ C) →
      (∀ (c : chartIndex I M) K, IsCompact K → K ⊆ (extChartAt I (c : M)).target →
        ∃ C, ∀ n, ∀ y ∈ K, ‖P (X.reading c (p n).1 y)‖ ≤ C) →
      (∀ m, ∃ C, ∀ n, ‖(h.solvableOperator.shiftEquiv ^ m) (s n)‖ ≤ C) →
      (∀ n, T (p n) + B (p n) (p n) + s n = 0) →
      ∃ (φ : ℕ → ℕ) (q : X.SmoothSection), StrictMono φ ∧ ∀ m, Tendsto
        (fun n => h.solvableOperator.embed m (p (φ n))) atTop
        (𝓝 (h.solvableOperator.embed m q)) := by
  intro T a a₀ h B b hB P hP hPa hsplit p s hp hPp hs heq
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  refine h.exists_subseq_tendsto_embed_of_split hE hp (fun _ => P) hPa hPp
    (R := fun c n => (X.readings μ).read c (-s n))
    (fun c k => h.isBddSobolev_read (m := k) (by simpa using hs k) c)
    (c₁ := fun _ _ => 0) (fun _ => contDiffOn_const)
    (c₂ := fun (c : chartIndex I M) y => -splitBilinear P (X.fibreCoeff₂ b c y))
    (fun c => ?_) (fun c y _ v w => by simp [splitBilinear_apply, hP]) (fun c y _ v => ?_)
    (fun c n y hy => ?_)
  · have hβ := X.contDiffOn_fibreCoeff₂ b hB (c : M)
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    have hv : ∀ v w, ContDiffOn ℝ ∞ (fun y => X.fibreCoeff₂ b c y v w)
        (extChartAt I (c : M)).target :=
      fun v w => (hβ.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    refine (((P.contDiff.comp_contDiffOn (hv w (P v))).add
      ((hv (P v) (P w)).sub (P.contDiff.comp_contDiffOn (hv (P v) (P w))))).neg).congr
        fun y _ => ?_
    simp only [neg_apply, splitBilinear_apply]
    rfl
  · simp only [neg_apply, splitBilinear_apply, hP, map_neg, map_sub, map_add]
    abel
  · have hsum : T (p n) = -s n + -B (p n) (p n) := by
      rw [← sub_eq_zero, ← heq n]
      abel
    rw [hsum, map_add, map_neg ((X.readings μ).read c) (B (p n) (p n))]
    have hx := (extChartAt I (c : M)).map_target hy
    have hq : (X.readings μ).read c (B (p n) (p n)) y = X.fibreCoeff₂ b c y
        ((X.readings μ).read c (p n) y) ((X.readings μ).read c (p n) y) := by
      show X.coord _ _ ((B (p n) (p n)).1 _) = _
      rw [hB, ← X.vector_coord _ _ hx _ ((p n).2.1 _)]
      rfl
    obtain ⟨h1, h2⟩ := hsplit c y hy ((X.readings μ).read c (p n) y)
    simp only [Pi.add_apply, Pi.neg_apply, zero_apply, add_zero, neg_apply, hq,
      splitBilinear_apply, ← h1, ← h2, add_sub_cancel]

/-- The values of a fibrewise bilinear map at sections with bounded readings are bounded in square
mean. -/
theorem exists_norm_apply₂_le_of_reading_bound :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ {T : End ℝ X.SmoothSection} {a : chartIndex I M → ι → E → F →L[ℝ] F}
      {a₀ : chartIndex I M → E → F →L[ℝ] F} (_h : (X.readings μ).IsDirac bas T a a₀)
      (B : X.SmoothSection →ₗ[ℝ] X.SmoothSection →ₗ[ℝ] X.SmoothSection)
      (b : ∀ x, W x →ₗ[ℝ] W x →ₗ[ℝ] W x), (∀ p q x, (B p q).1 x = b x (p.1 x) (q.1 x)) →
      ∀ {p : ℕ → X.SmoothSection} {R : ℝ}, (∀ (c : chartIndex I M), ∀ n,
        ∀ y ∈ (extChartAt I (c : M)).target, ‖X.reading c (p n).1 y‖ ≤ R) →
      ∃ C, ∀ n, ‖B (p n) (p n)‖ ≤ C := by
  intro T a a₀ h B b hB p R hp
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := 0) (p := fun n => B (p n) (p n)) fun c =>
    ⟨fun n => (X.readings μ).contDiffOn_read c _,
      isLocBdd_of_bound (fun n => ((X.readings μ).contDiffOn_read c _).continuousOn)
        fun K hK hKU => by
          obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F →L[ℝ] F)
            ((X.contDiffOn_fibreCoeff₂ b hB (c : M)).continuousOn.mono hKU)
          refine ⟨D * R * R, fun n y hy => ?_⟩
          have hx := (extChartAt I (c : M)).map_target (hKU hy)
          have hr : (X.readings μ).read c (B (p n) (p n)) y =
              X.fibreCoeff₂ b (c : M) y (X.reading (c : M) (p n).1 y)
                (X.reading (c : M) (p n).1 y) := by
            show X.coord _ _ ((B (p n) (p n)).1 _) = _
            rw [hB, ← X.vector_coord _ _ hx _ ((p n).2.1 _)]
            rfl
          rw [hr]
          refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
          have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD y hy)
          have hR0 : 0 ≤ R := (norm_nonneg _).trans (hp c n y (hKU hy))
          exact mul_le_mul (mul_le_mul (hD y hy) (hp c n y (hKU hy)) (norm_nonneg _) hD0)
            (hp c n y (hKU hy)) (norm_nonneg _) (mul_nonneg hD0 hR0)⟩
  exact ⟨C, fun n => by simpa using hC n⟩

end DiracSystem.SectionCharts
