/-
Weights of the branches of a perturbation without parameters, at all times.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.FiniteSolutions
import Canon.Lemmas.BareCurves.Freezing.Blend
import Canon.Lemmas.BareCurves.Labels.Family

/-!
# Weights at all times

A perturbation without parameters that is given by labels is blended with other structures, step by
step.

## Main result

* `BareCurves.Family.IsGivenBy.isWeight`: functions of the branches are weights.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L O : Set X}

/-- The time as a function of another time. -/
theorem IsMapField.comp {ε : ℝ} {F : ℝ → BareMap L → EndoField E X}
    (h : IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) L O ε F) {θ : ℝ → ℝ}
    (hθ : Continuous θ) :
    IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) L O ε fun t => F (θ t) where
  isAlmostComplexStructure _ := h.isAlmostComplexStructure _
  exists_support := h.exists_support.imp fun _ hK => ⟨hK.1, hK.2.1, fun _ => hK.2.2 _⟩
  eq_of_notMem _ := h.eq_of_notMem _
  isWithin _ := h.isWithin _
  continuity t v P K hK ε hε := (((hθ.tendsto t).comp tendsto_fst).prodMk tendsto_snd).eventually
    (h.continuity (θ t) v P K hK ε hε)

/-- The structure `J` does not depend on the map. -/
theorem isMapField_const (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (ε : ℝ) :
    IsMapField (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) L O ε fun _ _ => J where
  isAlmostComplexStructure _ _ := hJ
  exists_support := ⟨∅, isClosed_empty, empty_disjoint _, fun _ _ _ _ => rfl⟩
  eq_of_notMem _ _ _ _ := rfl
  isWithin _ _ _ := isWithin_self hσ _ _ _
  continuity _ _ _ _ _ _ _ := .of_forall fun _ _ _ => isWithin_self hσ _ _ _

variable [FiniteDimensional ℝ E] {Λ : StaticFamily σ J L} {ρ : Unit → BareMap L → ℝ} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}
  {D : Labels (fun _ : Unit => σ) (fun _ => J) L Λ.number (Fin N → ℝ)}

/-- **Weights**: continuous functions `f` of the branches, zero where the perturbation is not given
by the labels. -/
theorem Family.IsGivenBy.isWeight (h : Λ.IsGivenBy O ρ R W D)
    (hρ : IsMapContinuous (fun _ => σ) (fun _ => J) L ρ) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {ι : Type*} [Fintype ι] {f : BareMap L → Fin Λ.number → ι → ℝ}
    (hf : D.IsContinuous fun _ => f) (h0 : ∀ v, ρ () v ≤ 1 → f v = 0)
    (h1 : ∀ v k b, |f v k b| ≤ 1) {c : ℝ → ℝ} (hc : Continuous c) (hc' : ∀ t, |c t| ≤ 1) :
    (constantFamily Λ).IsWeight fun b t v k => c t * f v k b := by
  intro t v P U hU hPU K hK ε hε
  have hT : Tendsto (fun q : ℝ × Σ w : BareMap L, v.carrier → w.carrier => ((), q.2))
      (𝓝 t ×ˢ nearly σ J v P) (𝓝 () ×ˢ nearly σ J v P) := tendsto_const_nhds.prodMk tendsto_snd
  by_cases hv : 0 < ρ () v
  · obtain ⟨r, hr, hr'⟩ := h.exists_isUnit
    obtain ⟨η, hη, h2⟩ := D.exists_forall_isWithin_movedField h.isWindowed.isTemplate (t := ()) hσ
      hJ (J₀ := fun _ => J) hJ hK (fun ε hε => .of_forall fun _ x _ => isWithin_self hσ _ _ _)
      (fun t u k p x => (hr' t u k p _ (by simpa using hr.le)).2 x) v hU hε
    filter_upwards [hT.eventually (hf.eventually_exists_perm () v P hU hPU
      (lt_min hη (half_pos hε))), hT.eventually ((hρ () v P).eventually (lt_mem_nhds hv)),
      tendsto_fst.eventually (hc.continuousAt.eventually (closedBall_mem_nhds _ (half_pos hε)))]
      with q ⟨π, hπ⟩ hq hcq
    refine ⟨π, fun (k : Fin Λ.number) => ⟨fun b => ?_, fun p hp x hx => ?_⟩⟩
    · have h3 : |f q.2.1 (π k) b - f v k b| ≤ ε / 2 :=
        (norm_le_pi_norm (f q.2.1 (π k) - f v k) b).trans
          ((dist_eq_norm _ _).ge.trans ((hπ k).1.le.trans (min_le_right _ _)))
      have h4 := mul_le_mul (show |c q.1 - c t| ≤ ε / 2 from hcq) (h1 q.2.1 (π k) b) (abs_nonneg _)
        (half_pos hε).le
      have h5 := mul_le_mul (hc' t) h3 (abs_nonneg _) zero_le_one
      rw [← abs_mul] at h4 h5
      calc |c q.1 * f q.2.1 (π k) b - c t * f v k b|
        _ = |(c q.1 - c t) * f q.2.1 (π k) b + c t * (f q.2.1 (π k) b - f v k b)| := by ring_nf
        _ ≤ ε := (abs_add_le _ _).trans (by linarith)
    · have h3 := h2.self_of_nhds q.2.1 (π k) (q.2.2 p) k p hp (((hπ k).2 p hp).trans
        (min_le_left _ _)) x hx
      rwa [← h.branch_eq () _ hq, ← h.branch_eq () _ hv] at h3
  · filter_upwards [hT.eventually (Λ.continuity () v P U hU hPU K hK ε hε), hT.eventually
      ((hρ () v P).eventually (gt_mem_nhds ((not_lt.1 hv).trans_lt one_pos)))] with q ⟨π, hπ⟩ hq
    refine ⟨π, fun (k : Fin Λ.number) => ⟨fun b => ?_, hπ k⟩⟩
    have h2 : c q.1 * f q.2.1 (π k) b - c t * f v k b = 0 := by
      simp [h0 _ hq.le, h0 v ((not_lt.1 hv).trans zero_le_one)]
    exact (congrArg _ h2).trans_le (abs_zero.trans_le hε.le)

end BareCurves
