/-
Uniqueness with the same readings along a segment of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentUnique
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing

/-!
# Uniqueness with the same readings along a segment of coefficients

Along fixed frames let the gradients be those of elements of a family of perturbations.  The
linearised fields at nearby connections and elements differ in square mean by the two distances.
So two solutions near a third with the same start and the same readings, whose elements are near
those of the third and differ by `s η` up to the second order, are equal and `s = 0`, as soon as
the adjoint equation along the third is solved up to the test paths.

* `FarTopology.InstantonClosed.exists_norm_movingHessian_sub_le`: the linearised fields.
* `FarTopology.InstantonClosed.exists_radius_eq_of_segment_readings`: uniqueness.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {F : ℝ → OrientedFrame o} {R : ℝ}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hFe : ∀ t, R ≤ |t| → F t = e)

include hF hFe

/-- **The linearised fields at nearby connections and elements** differ in square mean by the
distance of the connections, times one and the norm of the element, and that of the elements. -/
theorem exists_norm_movingHessian_sub_le : ∃ K, 0 ≤ K ∧
    ∀ {K₀ K₁ : ℝ} {σ σ' : ℝ → P.Element} (hD : IsSliceData e F (fun t => P.gradient (σ t)) K₀)
      (hD' : IsSliceData e F (fun t => P.gradient (σ' t)) K₁) (t : ℝ) {A A' : Form M}
      (hA : IsConnection A) (hA' : IsConnection A') (r : ℝ), 0 < r →
      (∀ a x, ‖A' a x - A a x‖ ≤ r) → ∀ u : formFields e,
      ‖movingHessian hD'.smooth hD'.slope t hA' u - movingHessian hD.smooth hD.slope t hA u‖ ≤
        K * (r * (1 + P.norm (σ t)) + P.norm (σ' t - σ t)) * ‖u‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨K₂, hK₂, hK₂b⟩ := exists_sqMean_gradientDeriv_le P
  obtain ⟨K₃, hK₃, hK₃b⟩ := exists_sqMean_gradientDeriv_sub_le P
  set k := 3 * C * ((K₂ + K₃ * (3 * C + 1)) * (3 * C))
  refine ⟨12 + k, by positivity, fun {K₀ K₁ σ σ'} hD hD' t {A A'} hA hA' r hr hd u => ?_⟩
  have hn : ∀ q : P.Element, 0 ≤ P.norm q := fun q =>
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hsub : ∀ {y z : Form M}, IsConnection y → IsConnection z → IsConnection (y - z) :=
    fun hy hz => by simpa [sub_eq_add_neg] using hy.add (hz.smul (-1))
  set b : Form M := (toPair (u : PairFields e)).2 with hb_def
  have hb : IsConnection b := (isSmoothPair_toPair u.1).2.2
  have hA₁ := isConnection_matForm (F t) e hA
  have hA₁' := isConnection_matForm (F t) e hA'
  have hb₁ := isConnection_matForm (F t) e hb
  have hd₁ := isConnection_matForm (F t) e (hsub hA' hA)
  -- the two parts of the gradient in the first frame
  have h₁ := isConnection_gradientDeriv P (σ' t - σ t) hA₁' hb₁
  have h₂ := hsub (isConnection_gradientDeriv P (σ t) hA₁' hb₁)
    (isConnection_gradientDeriv P (σ t) hA₁ hb₁)
  have h₁₂ := isConnection_matForm_cofactor e (F t) (h₁.add h₂)
  set q : Form M := fun a x =>
    ⁅(A' - A) (a + 1) x, b (a + 2) x⁆ - ⁅(A' - A) (a + 2) x, b (a + 1) x⁆
  have hsplit : (toPair (movingHessian hD'.smooth hD'.slope t hA' u -
      movingHessian hD.smooth hD.slope t hA u : PairFields e)).2 =
      q + matForm (cofactorField e (F t))
        (P.gradientDeriv (σ' t - σ t) (matForm ((F t).transition e) A')
            (matForm ((F t).transition e) b) +
          (P.gradientDeriv (σ t) (matForm ((F t).transition e) A')
              (matForm ((F t).transition e) b) -
            P.gradientDeriv (σ t) (matForm ((F t).transition e) A)
              (matForm ((F t).transition e) b))) := by
    have hg : P.gradientDeriv (σ' t) (matForm ((F t).transition e) A')
        (matForm ((F t).transition e) b) =
        P.gradientDeriv (σ' t - σ t) (matForm ((F t).transition e) A')
            (matForm ((F t).transition e) b) +
          P.gradientDeriv (σ t) (matForm ((F t).transition e) A')
            (matForm ((F t).transition e) b) := by
      rw [← gradientDeriv_add_element P _ _ hA₁' hb₁, sub_add_cancel]
    simp only [map_sub, Prod.snd_sub, toPair_movingHessian, ← hb_def,
      pathSlope_gradient _ t hA' hb, pathSlope_gradient _ t hA hb, hg]
    funext a x
    simp only [q, matForm, starCovCurl, Pi.add_apply, Pi.sub_apply, Ring.lie_def, sub_mul, mul_sub,
      smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hq : IsConnection q := by
    have h := hsub (isSmoothPair_toPair (movingHessian hD'.smooth hD'.slope t hA' u -
      movingHessian hD.smooth hD.slope t hA u : PairFields e)).2.2 h₁₂
    rwa [hsplit, add_sub_cancel_right] at h
  have hfield : movingHessian hD'.smooth hD'.slope t hA' u -
      movingHessian hD.smooth hD.slope t hA u =
        toFormFields e q hq + toFormFields e _ h₁₂ := formFields_ext <| by
    rw [Submodule.coe_sub, hsplit]
    simp
  have hbu : toFormFields e b hb = u := formFields_ext <| by simp [hb_def]
  have e₁ : ‖toFormFields e q hq‖ ≤ 3 * (4 * r) * ‖toFormFields e b hb‖ :=
    norm_toFormFields_le hq hb (by positivity) fun a x => by
      have hk : ∀ k, ‖b k x‖ ≤ ∑ k, ‖b k x‖ := fun k =>
        Finset.single_le_sum (f := fun k => ‖b k x‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
      have hl : ∀ i k, ‖⁅(A' - A) i x, b k x⁆‖ ≤ 2 * r * ∑ k, ‖b k x‖ := fun i k => by
        rw [Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, mul_comm ‖b k x‖, Pi.sub_apply, Pi.sub_apply]
        linarith [mul_le_mul (hd i x) (hk k) (norm_nonneg _) hr.le]
      exact (norm_sub_le _ _).trans ((add_le_add (hl _ _) (hl _ _)).trans_eq (by ring))
  have hR : ∀ a x, ‖matForm ((F t).transition e) (A' - A) a x‖ ≤ (3 * C + 1) * r := fun a x =>
    (norm_matForm_apply_le hC (fun x i j => (hCb t x i j).2.1) hd a x).trans (by nlinarith)
  have f₁ : ‖toFormFields e _ h₁‖ ≤ K₂ * P.norm (σ' t - σ t) * ‖toFormFields e _ hb₁‖ := by
    have := hn (σ' t - σ t)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_sq_toFormFields, mul_pow _ ‖_‖, norm_sq_toFormFields]
    exact hK₂b _ _ _ hA₁' hb₁
  have f₂ : ‖toFormFields e _ h₂‖ ≤
      K₃ * P.norm (σ t) * ((3 * C + 1) * r) * ‖toFormFields e _ hb₁‖ := by
    have := hn (σ t)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_sq_toFormFields, mul_pow _ ‖_‖, norm_sq_toFormFields]
    have h := hK₃b (σ t) _ _ _ _ hA₁ hd₁ hb₁ (by positivity) hR
    rwa [← matForm_add, add_sub_cancel] at h
  have e₂ : ‖toFormFields e _ h₁₂‖ ≤
      k * (r * P.norm (σ t) + P.norm (σ' t - σ t)) * ‖toFormFields e b hb‖ := by
    have hbC : ‖toFormFields e _ hb₁‖ ≤ 3 * C * ‖toFormFields e b hb‖ :=
      norm_toFormFields_matForm_le hb₁ hb hC fun x i j => (hCb t x i j).2.1
    have := hn (σ t)
    have := hn (σ' t - σ t)
    calc _ ≤ 3 * C * ‖toFormFields e _ (h₁.add h₂)‖ :=
          norm_toFormFields_matForm_le h₁₂ _ hC fun x i j => (hCb t x i j).2.2
      _ ≤ 3 * C * (‖toFormFields e _ h₁‖ + ‖toFormFields e _ h₂‖) := by
          gcongr
          refine le_of_eq_of_le (congrArg _ (formFields_ext ?_)) (norm_add_le _ _)
          simp
      _ ≤ 3 * C * ((K₂ * P.norm (σ' t - σ t) + K₃ * P.norm (σ t) * ((3 * C + 1) * r)) *
            (3 * C * ‖toFormFields e b hb‖)) := by
          gcongr
          exact ((add_le_add f₁ f₂).trans_eq (add_mul _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hbC (by positivity))
      _ ≤ _ := by
          have h1 : 0 ≤ 3 * C * (3 * C) * ‖toFormFields e b hb‖ *
              (K₂ * (r * P.norm (σ t)) + K₃ * (3 * C + 1) * P.norm (σ' t - σ t)) := by positivity
          simp only [k]
          linarith
  rw [hfield]
  refine (norm_add_le _ _).trans ((add_le_add e₁ e₂).trans ?_)
  rw [hbu]
  have := hn (σ t)
  have := hn (σ' t - σ t)
  have h1 : 0 ≤ (k * r + 12 * (r * P.norm (σ t) + P.norm (σ' t - σ t))) * ‖u‖ := by positivity
  linarith

/-- **Uniqueness with the same readings along a segment of coefficients.**  There is a radius,
depending only on the bounds, such that two solutions within it of a third with the same start and
the same readings are equal and `s = 0`, when the elements of the first are within `K₅` times it
of those of the third and those of the second differ from those of the first by `s η` up to `K₅`
times it times `s`. -/
theorem exists_radius_eq_of_segment_readings {a κ c c₀ C K N K₅ : ℝ} (hN : 0 ≤ N) (hK₅ : 0 ≤ K₅)
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 ≤ c) (hc₀0 : 0 ≤ c₀) (hC : 0 ≤ C) :
    ∃ r₁ > 0, ∀ {σ σ₁ σ₂ η : ℝ → P.Element} {K₀ : ℝ}
      (hD : IsSliceData e F (fun t => P.gradient (σ t)) K₀),
    Continuous σ₁ → Continuous σ₂ → Continuous η →
    (∀ t, P.norm (σ t) ≤ N ∧ P.norm (σ₁ t) ≤ N ∧ P.norm (σ₂ t) ≤ N ∧ P.norm (η t) ≤ N) →
    ∀ {lo hi : ℝ}, lo ≤ hi →
    (∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0 ∧ η t = 0) →
    (∀ t x, density hD t x ∈ Icc a C) →
    ∀ {α γ γ₁ γ₂ : Form M} {Z B₁ B₂ : ℝ → Form M}
      (hZ : IsPathSolution e F (fun t => P.gradient (σ t)) α γ Z)
      (hB₁ : IsPathSolution e F (fun t => P.gradient (σ₁ t)) α γ₁ B₁)
      (hB₂ : IsPathSolution e F (fun t => P.gradient (σ₂ t)) α γ₂ B₂),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e) (β : ι → ℝ), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, q i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) =
          ∑ i, q i * β i ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    (∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) - ∑ i, q i • h i t,
          x⟫ + ⟪formProj (hu.fieldPath t),
            movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) -
        ∑ i, q i * β i = 1 ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ c₀) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t i x, ‖moverForm e F (fun t => P.gradient (σ t)) t (Z t) i x‖ ≤ ν t) →
    (∀ t i x, ‖moverForm e F (fun t => P.gradient (σ₁ t)) t (B₁ t) i x‖ ≤ ν t ∧
      ‖moverForm e F (fun t => P.gradient (σ₂ t)) t (B₂ t) i x‖ ≤ ν t) →
    ∀ {r s : ℝ}, 0 < r → r ≤ r₁ →
    (∀ t i x, ‖B₁ t i x - Z t i x‖ ≤ r ∧ ‖B₂ t i x - Z t i x‖ ≤ r) →
    (∀ t, P.norm (σ₁ t - σ t) ≤ K₅ * r ∧ P.norm (σ₂ t - σ₁ t - s • η t) ≤ K₅ * r * |s|) →
    (∀ i, ∀ᶠ R in atTop,
      (∫ t in -R..R, ⟪diffField e (hB₁.1 t) (hB₂.1 t), h i t⟫) + β i * s = 0) →
    s = 0 ∧ B₂ = B₁ := by
  obtain ⟨K₁, hK₁, hslice⟩ := exists_isSliceData_gradientPath (P := P) hF hFe hN
  obtain ⟨Kc, hKc, hcolb⟩ := exists_norm_moverField_sub_le (P := P) hF hFe
  obtain ⟨Kh, hKh, hhess⟩ := exists_norm_movingHessian_sub_le (P := P) hF hFe
  set S := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ))
  obtain ⟨r₁, hr₁, huniq⟩ := exists_radius_eq_of_readings (e := e) (K₃ := Kc * (K₅ + N * |S|))
    (K₄ := Kh * (1 + N + K₅)) (K := K) hK₁ (by positivity) (by positivity) ha hκ hc hc₀0 hC
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun {σ σ₁ σ₂ η K₀} hD hσ₁c hσ₂c hη hσN {lo hi} hlh hwin hw
    {α γ γ₁ γ₂ Z B₁ B₂} hZ hB₁ hB₂ hκd {ι} _ h β hh horth hadj hker ν n hν hν0 hn hnK hV hSZ hS
    {r s} hr0 hr hsup hσd hphase => ?_⟩
  have hD₁ := hslice σ₁ hσ₁c fun t => (hσN t).2.1
  have hD₂ := hslice σ₂ hσ₂c fun t => (hσN t).2.2.1
  have hvc : Continuous (segmentColumn (F := F) hZ.1 η) := continuous_segmentColumn hF hZ hη
  refine huniq hD hD₁ hD₂ hlh (fun t ht => (hwin t ht).1) hw hZ hB₁ hB₂ hκd h β hh horth _ hvc
    (fun t ht => segmentColumn_eq_zero hZ.1 (hwin t ht).2) hadj hker ν n hν hν0 hn hnK hV hSZ hS
    hr0 (hr.trans (min_le_left _ _)) hsup (fun t => ?_) (fun t => ?_) hphase
  · have hc : IsConnection (pathGradient e F (fun _ => P.gradient (η t)) t (Z t)) := by
      rw [pathGradient_eq]
      exact isConnection_matForm_cofactor e _
        (P.isConnection_gradient (η t) (isConnection_matForm (F t) e (hZ.1 t)))
    have h := hcolb hD₁ hD₂ t s (η t) (hZ.1 t) (hB₂.1 t) hc fun i x =>
      ((hsup t i x).2.trans hr).trans (min_le_right _ _)
    have he : toFormFields e _ hc = segmentColumn (F := F) hZ.1 η t :=
      formFields_ext <| by simp [segmentColumn, pathGradient_eq]
    rw [he] at h
    have hSr : ‖diffField e (hZ.1 t) (hB₂.1 t)‖ ≤ |S| * r := by
      rw [Submodule.coe_norm]
      refine (norm_fields_le _ hr0.le fun x => ?_).trans
        (mul_le_mul_of_nonneg_right (le_abs_self S) hr0.le)
      rw [toPair_diffField]
      exact ⟨by simpa using hr0.le, fun i => (hsup t i x).2⟩
    have hn : 0 ≤ P.norm (η t) := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hσd t).2
      (mul_le_mul (mul_le_mul_of_nonneg_left (hσN t).2.2.2 (abs_nonneg s)) hSr (norm_nonneg _)
        (mul_nonneg (abs_nonneg s) hN))) hKc).trans ?_)
    have : 0 ≤ Kc * (K₅ + N * |S|) * r * ‖diffField e (hB₁.1 t) (hB₂.1 t)‖ := by positivity
    linarith
  · refine (hhess hD hD₁ t (hZ.1 t) (hB₁.1 t) r hr0 (fun i x => (hsup t i x).1) _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_assoc Kh]
    refine mul_le_mul_of_nonneg_left ?_ hKh
    linarith [mul_le_mul_of_nonneg_left (hσN t).1 hr0.le, (hσd t).1]

end FarTopology.InstantonClosed

end
