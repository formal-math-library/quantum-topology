/-
The move at the top of a layer with its differential along the line.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.KinkBend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.TopMove

/-!
# The differential of the move at the top

The change of depth keeps the feet and the bend of the shear adds multiples of the shear.  So along
the line out of the boundary the move changes the foot of a vector parallel to the face by a
multiple of the shear only.

## Main results

* `FurtherProofs.Orbifold.exists_shearTopMove`: the move with this differential.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open Port (IsRegularAt)
open DefectTQFT (collarChart)
open FieldTheoryResults.Orbifold (exists_collarMove exists_depthMove isLocalDiffeomorphAt_of_isRegularAt)

noncomputable section

namespace FurtherProofs.Orbifold

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {c : EuclideanHalfSpace 1 × F → X} {g : ℝ × ℝ → F}

/-- **The move at the top with its differential.**  The move of `exists_topMove`; moreover at
each depth on the line it is read in the collar by a map whose differential changes the foot of a
vector parallel to the face by a multiple of `(a, b)`. -/
theorem exists_shearTopMove (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {B : Set X}
    (hB : ∀ q, c q ∈ B ↔ q.1.1 0 = 0) (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0)
    (a b : ℝ) {f : ℝ × ℝ × ℝ → X}
    (hf : ∀ᶠ w in 𝓝 0, 0 ≤ w.2.2 → f w =
      collarChart c g (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2 / (8 - 2 * w.2.2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ U ∈ 𝓝 (f 0), ∃ (Θ : X ≃ₜ X) (C : Set X)
      (G : (ContinuousMap.id X).Homotopy (Θ : C(X, X))) (γ : ℝ → ℝ × ℝ × ℝ),
      IsCompact C ∧ C ⊆ U ∧ (∀ t y, (y ∉ C ∨ y ∈ B) → G (t, y) = y) ∧
      (∀ y, (y ∉ C ∨ y ∉ B) → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
      (∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0, Θ (f w) = collarChart c g w) ∧
      ContinuousOn γ (Ico 0 r) ∧ γ 0 = 0 ∧
      (∀ t ∈ Ico 0 r, Θ (f (0, 0, t)) = collarChart c g (γ t)) ∧
      (∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ (q * a, q * b, d) t) ∧
      ∀ t ∈ Ioo 0 r, ∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
        Θ ∘ f =ᶠ[𝓝 (0, 0, t)] collarChart c g ∘ Γ ∧ Γ (0, 0, t) = γ t ∧
          HasFDerivAt Γ L (0, 0, t) ∧ ∀ x : ℝ × ℝ × ℝ, x.2.2 = 0 →
            ∃ k, (L x).1 = x.1 + k * a ∧ (L x).2.1 = x.2.1 + k * b := by
  obtain ⟨W, hW, hmove⟩ := exists_collarMove hc hd hB hg
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2 / (8 - 2 * w.2.2)) with hP
  have hP0 : Tendsto P (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt P 0 := ContinuousAt.prodMk (by fun_prop)
      (ContinuousAt.prodMk (by fun_prop)
        ((Continuous.continuousAt (by fun_prop)).div₀ (by fun_prop) (by simp)))
    have h' := h.tendsto
    rwa [show P 0 = 0 by simp [hP]] at h'
  have hline : Tendsto (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)).tendsto' 0 0 rfl
  have hgood : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), (0 ≤ w.2.2 → f w = collarChart c g (P w)) ∧ P w ∈ W :=
    hf.and (hP0.eventually hW)
  obtain ⟨δ, hδ, hδgood⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hgood.eventually_nhds)
  refine ⟨min δ 1, lt_min hδ one_pos, fun U hU => ?_⟩
  have hf0 : f 0 = collarChart c g 0 :=
    (hgood.self_of_nhds.1 le_rfl).trans (congrArg _ (by simp [hP]))
  rw [hf0] at hU
  obtain ⟨R, hR, hC, hCU, hmove⟩ := hmove U hU
  obtain ⟨e₁, he₁, he₁low, he₁foot, he₁reg, he₁ev, he₁vel⟩ := exists_depthMove hR (a, b)
  -- up to the depth `τ` the first move makes the piece linear
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1 + a * w.2.2, w.2.1 + b * w.2.2, w.2.2) with hQ
  have hQ1 : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ w.2.2 → e₁ (P w) = Q w := by
    filter_upwards [hP0.eventually he₁ev, ((by fun_prop : Continuous fun w : ℝ × ℝ × ℝ =>
      w.2.2).tendsto' 0 0 rfl).eventually (eventually_lt_nhds (show (0 : ℝ) < 4 by norm_num))]
      with w hw hw4 h0
    refine Prod.ext (he₁foot _).1 (Prod.ext (he₁foot _).2 ?_)
    have hq : 0 ≤ w.2.2 / (8 - 2 * w.2.2) := div_nonneg h0 (by linarith)
    rw [hw hq]
    simp only [hP, hQ]
    have : (8 - 2 * w.2.2 : ℝ) ≠ 0 := by linarith
    rw [div_eq_iff (by linarith)]
    linear_combination div_mul_cancel₀ w.2.2 this
  obtain ⟨τ', hτ', hτgood⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hQ1)
  set τ := min τ' 1 with hτdef
  have hτ : 0 < τ := lt_min hτ' one_pos
  set ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hl
  have hℓ : ∀ z, ℓ z = -z.2.2 := fun z => rfl
  set S := closedBall (0 : ℝ × ℝ × ℝ) (min R (τ / 2)) with hS
  obtain ⟨e₂, K, -, hKsub, he₂, he₂ev, he₂vel, he₂diff⟩ := exists_shearBend ℓ
    (n := -((a, b, 1) : ℝ × ℝ × ℝ)) (V := ((a, b, 0) : ℝ × ℝ × ℝ)) (by simp [hℓ])
    (by simp [hℓ]) (closedBall_mem_nhds 0 (lt_min hR (half_pos hτ))) hε
  have he₂S : ∀ z, z ∉ S → e₂ z = z := fun z hz => he₂.eq_self z fun h => hz (hKsub h)
  have he₂low : ∀ z, z.2.2 ≤ 0 → e₂ z = z := fun z hz =>
    he₂.eq_self_of_nonneg z (by rw [hℓ]; linarith)
  set e := e₁.trans e₂ with he
  have hout : ∀ z, z ∉ closedBall 0 R → e z = z := fun z hz => by
    rw [he, Homeomorph.trans_apply, he₁ z hz,
      he₂S z fun h => hz (closedBall_subset_closedBall (min_le_left _ _) h)]
  have hlow : ∀ z, z.2.2 ≤ 0 → e z = z := fun z hz => by
    rw [he, Homeomorph.trans_apply, he₁low z hz, he₂low z hz]
  obtain ⟨Θ, G, hfix, hΘ, hΘout, hΘin⟩ := hmove e hout hlow
  -- the line out of the boundary
  set h : ℝ → ℝ := fun t => (e₁ (t * a, t * b, t / (8 - 2 * t))).2.2 with hh
  have hsmall : ∀ t, 0 ≤ t → t < τ → e₁ (P (0, 0, t)) = (t * a, t * b, t) := fun t h0 ht => by
    rw [hτgood (show dist t 0 < τ' by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact ht.trans_le (min_le_left _ _)) h0]
    simp [hQ, mul_comm]
  have hhigh : ∀ t ∈ Ioo (3 / 4 * τ) 1, τ / 2 < h t := fun t ht => by
    have hmid : h (3 / 4 * τ) = 3 / 4 * τ := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        (hsmall (3 / 4 * τ) (by positivity) (by linarith))
      simpa [hP, hh, mul_comm] using this
    have hmono : StrictMonoOn h (Icc (3 / 4 * τ) t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
      · obtain ⟨d, -, hd⟩ := he₁vel s ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
        exact hd.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨d, hd0, hd⟩ := he₁vel s ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        exact (show deriv h s = d from hd.deriv).symm ▸ hd0
    have := hmono (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1
    linarith
  have hP_line : ∀ t : ℝ, P (0, 0, t) = (t * a, t * b, t / (8 - 2 * t)) := fun t => by
    simp [hP, mul_comm]
  refine ⟨Θ, _, G, fun t => e (t * a, t * b, t / (8 - 2 * t)), hC, hCU, hfix, fun y hy => ?_,
    ?_, ?_, by simp [hlow], fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hyC : y ∈ collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2})
    · obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hyC
      have hwall := hy.resolve_left fun h => h ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hpos : 0 < z.2.2 := (show (0 : ℝ) ≤ z.2.2 from hz0).lt_of_ne fun h =>
        hwall ((hB _).2 ((Manifold.halfLineCoord_mk_of_nonneg hz0).trans h.symm))
      refine hΘin z hz hpos (isLocalDiffeomorphAt_of_isRegularAt ?_)
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => w.2.2)).mem_nhds hpos] with v hv
      obtain ⟨hv1, hvreg⟩ := he₁reg v hv
      exact (he₂.regular _ (show ℓ (e₁ v) < 0 by rw [hℓ]; linarith)).comp hvreg
    · exact hΘout y hyC
  · rw [eventually_nhdsWithin_iff]
    have hQ0 : Tendsto Q (𝓝 0) (𝓝 0) := by
      exact (by fun_prop : Continuous Q).tendsto' 0 0 (by simp [hQ])
    filter_upwards [hgood, hQ1, hQ0.eventually he₂ev,
      ((by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => w.2.2).tendsto' 0 0 rfl).eventually
        (eventually_lt_nhds (show (0 : ℝ) < 4 by norm_num))] with w ⟨hw, hwW⟩ hw1 hw2 hw4 h0
    have h0' : 0 ≤ w.2.2 := h0
    rw [hw h0', hΘ _ hwW (div_nonneg h0' (by linarith)), he, Homeomorph.trans_apply, hw1 h0',
      hw2 (by simp [hℓ, hQ, h0'])]
    refine congrArg (collarChart c g) ?_
    simp [hQ, hℓ]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
  · intro t ht
    refine ContinuousAt.continuousWithinAt (e.continuous.continuousAt.comp ?_)
    exact ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk (by fun_prop)
      (continuousAt_id.div₀ (by fun_prop) (by linarith [ht.2.trans_le (min_le_right δ 1)])))
  · obtain ⟨hw, hwW⟩ := (hδgood (show dist t 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_le (min_le_left _ _))).self_of_nhds
    rw [hw ht.1, hΘ _ hwW (div_nonneg ht.1 (by linarith [ht.2.trans_le (min_le_right δ 1)])),
      hP_line]
  · have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    obtain ⟨D, hD0, hD⟩ := he₁vel t ⟨ht.1, ht1⟩
    rcases lt_or_ge t τ with htτ | htτ
    · obtain ⟨d, hd', hder⟩ := he₂vel (-t) (neg_neg_of_pos ht.1)
      refine ⟨1 - d, ⟨by linarith [hd'.2], by linarith [hd'.1]⟩, 1, one_pos, ?_⟩
      refine ((hder.scomp t (hasDerivAt_id t).neg).congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp
        constructor <;> ring
      · filter_upwards [eventually_lt_nhds htτ, eventually_gt_nhds ht.1] with s hs hs0
        have := hsmall s hs0.le hs
        rw [hP_line] at this
        rw [he, Homeomorph.trans_apply, this]
        simp
    · refine ⟨1, ⟨zero_le_one, by linarith⟩, D, hD0, ?_⟩
      refine ((((hasDerivAt_id t).mul_const a).prodMk (((hasDerivAt_id t).mul_const b).prodMk
        hD))).congr_deriv (by simp) |>.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht1,
        eventually_gt_nhds (show 3 / 4 * τ < t by linarith)] with s hs1 hs
      rw [he, Homeomorph.trans_apply, he₂S]
      · exact Prod.ext (he₁foot _).1 (Prod.ext (he₁foot _).2 rfl)
      · intro hmem
        rw [hS, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff,
          max_le_iff] at hmem
        have h3 := hmem.2.2
        rw [Real.norm_eq_abs] at h3
        linarith [(abs_le.1 h3).2, hhigh s ⟨hs, hs1⟩, min_le_right R (τ / 2)]
  · have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    have hgood' := hδgood (show dist t 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))
    have hdep : Continuous fun w : ℝ × ℝ × ℝ => w.2.2 := by fun_prop
    have hz : 0 < (P (0, 0, t)).2.2 := div_pos ht.1 (by linarith)
    obtain ⟨h₁pos, h₁reg⟩ := he₁reg _ hz
    set L₁ := fderiv ℝ e₁ (P (0, 0, t))
    have hL₁ : HasFDerivAt e₁ L₁ (P (0, 0, t)) :=
      (h₁reg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hfeet : ∀ v, (L₁ v).1 = v.1 ∧ (L₁ v).2.1 = v.2.1 := fun v => by
      constructor
      · exact congrArg (· v) <| ((hasFDerivAt_fst (p := e₁ (P (0, 0, t)))).comp _ hL₁).unique
          (hasFDerivAt_fst.congr_of_eventuallyEq (.of_forall fun z => (he₁foot z).1))
      · exact congrArg (· v) <| ((hasFDerivAt_fst.comp (e₁ (P (0, 0, t))) hasFDerivAt_snd).comp _
          hL₁).unique ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).congr_of_eventuallyEq
            (.of_forall fun z => (he₁foot z).2))
    obtain ⟨D, hD, -⟩ := he₂diff (e₁ (P (0, 0, t)))
      (show ℓ (e₁ (P (0, 0, t))) < 0 by rw [hℓ]; linarith)
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ℝ × ℝ →L[ℝ] ℝ,
        HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2 / (8 - 2 * w.2.2)) φ (0, 0, t) := by
      refine ⟨_, DifferentiableAt.hasFDerivAt ?_⟩
      have h : DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.2) (0, 0, t) := by fun_prop
      have h' := (h.const_mul 2).const_sub 8
      simp only [div_eq_mul_inv]
      exact h.mul (h'.inv (show (8 : ℝ) - 2 * t ≠ 0 by linarith))
    let π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hPd : HasFDerivAt P ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + a • π₃).prod
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
          b • π₃).prod φ)) (0, 0, t) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + a • π₃).hasFDerivAt).prodMk
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
          b • π₃).hasFDerivAt.prodMk hφ)
    refine ⟨fun w => e (P w), _, ?_, by simp [hP_line], (hD.comp _ hL₁).comp _ hPd,
      fun v hv => ?_⟩
    · filter_upwards [hgood', hdep.continuousAt.eventually (Ioo_mem_nhds ht.1 ht1)]
        with w ⟨hw, hwW⟩ h
      rw [comp_apply, hw h.1.le, hΘ _ hwW (div_nonneg h.1.le (by linarith [h.2]))]
      rfl
    · refine ⟨D (L₁ (v.1, v.2.1, φ v)), ?_, ?_⟩ <;> simp [hfeet, hv, π₃]


end FurtherProofs.Orbifold

end
