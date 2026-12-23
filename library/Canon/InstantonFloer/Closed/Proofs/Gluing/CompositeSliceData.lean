/-
Composite data of two interpolations as time dependent data on fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySliceData

/-!
# Composite data on fields

Data on fields stay so when translated in time or read in another first frame, and data which
agree near each time with one of two such families are data on fields.  So the composite of two
interpolations is, with one constant of the remainder for all lengths.

* `FarTopology.InstantonClosed.IsSliceData.translate`,
  `FarTopology.InstantonClosed.IsSliceData.exists_changeFrame`,
  `FarTopology.InstantonClosed.IsSliceData.of_cover`: new data from given ones.
* `FarTopology.InstantonClosed.exists_isSliceData_composite`: the composite.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F F₁ F₂ : ℝ → OrientedFrame o} {G G₁ G₂ : ℝ → Form M → Form M} {K K₁ K₂ : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The cofactors of a composite change of frames. -/
theorem cofactorField_mul_cofactorField (e e' f : OrientedFrame o) (x : M) :
    cofactorField e' f x * cofactorField e e' x = cofactorField e f x := by
  simp only [cofactorField]
  rw [← transition_mul_transition e e' f x, Matrix.det_mul, Matrix.transpose_mul,
    Matrix.mul_inv_rev, smul_mul_smul_comm]

/-- Data on fields translated in time are data on fields. -/
theorem IsSliceData.translate (h : IsSliceData e F G K) (c : ℝ) :
    IsSliceData e (fun t => F (t + c)) (fun t => G (t + c)) K where
  smooth a b := isSmoothFamily_comp_add (h.smooth a b) c
  slope := ⟨fun t => h.slope.isConnection (t + c), fun t => h.slope.add (t + c),
    fun t => h.slope.smul (t + c)⟩
  chainRule t := h.chainRule (t + c)
  covariant g hg t := h.covariant g hg (t + c)
  isConnection t := h.isConnection (t + c)
  orth t := h.orth (t + c)
  continuous_slope Z b hZ hZ' hb hb' i := by
    have hs : ∀ {W : ℝ → Form M}, IsSmoothPath W → IsSmoothPath fun s => W (s - c) :=
      fun {W} hW j => (hW j).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
    have hc : Continuous fun p : ℝ × M => (p.1 + c, p.2) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    refine ((h.continuous_slope _ _ (hs hZ) (fun t => hZ' _) (hs hb) (fun t => hb' _) i).comp
      hc).congr fun p => ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rfl
  remainder t := h.remainder (t + c)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Data on fields of one first frame, read in another, have one gradient in the moving frame. -/
theorem pathGradient_changeFrame (hG : ∀ t B, G t B =
    matForm (cofactorField e' e) (G₁ t (matForm (e.transition e') B))) (t : ℝ) (A : Form M) :
    pathGradient e F G t A = pathGradient e' F G₁ t A := by
  simp only [pathGradient_eq, hG, matForm_matForm, cofactorField_mul_cofactorField,
    transition_mul_transition]

/-- **Data on fields read in another first frame** are data on fields. -/
theorem IsSliceData.exists_changeFrame (hK : 0 ≤ K) :
    ∃ K', 0 ≤ K' ∧ ∀ {F : ℝ → OrientedFrame o} {G G₁ : ℝ → Form M → Form M},
      IsSliceData e' F G₁ K →
      (∀ t B, G t B = matForm (cofactorField e' e) (G₁ t (matForm (e.transition e') B))) →
        IsSliceData e F G K' := by
  obtain ⟨V, hV, hVb⟩ := exists_norm_toFormFields_le_frame e e'
  obtain ⟨W, hW, hWb⟩ := exists_norm_toFormFields_le_frame e' e
  refine ⟨V * K * W, by positivity, fun {F G G₁} h hG => ?_⟩
  have hpg : pathGradient e F G = pathGradient e' F G₁ :=
    funext fun t => funext fun A => pathGradient_changeFrame hG t A
  have hslope : pathSlope e F G = pathSlope e' F G₁ := by
    unfold pathSlope
    rw [hpg]
  refine ⟨fun a b => ?_, ⟨?_, ?_, ?_⟩, fun t => ?_, fun g hg t B hB => ?_, fun t B hB => ?_,
    fun t B hB => ?_, fun Z b hZ hZ' hb hb' i => ?_, fun t A b hA hb R hR hbR hN => ?_⟩
  · refine ContMDiff.congr (contMDiff_finsetSum (t := Finset.univ) fun c _ =>
      (h.smooth a c).mul ((contMDiff_transition e e' c b).comp contMDiff_snd)) fun p => ?_
    exact transition_apply_eq_sum e' e (F p.1) p.2 a b
  · simpa only [hslope] using h.slope.isConnection
  · simpa only [hslope] using h.slope.add
  · simpa only [hslope] using h.slope.smul
  · intro B hB hB' s₀ a x
    simpa only [hpg] using h.chainRule t B hB hB' s₀ a x
  · simp only [hG, ← gaugeTransform_matForm, h.covariant g hg t _ (isConnection_matForm e e' hB),
      matForm_conj]
  · rw [hG]
    exact isConnection_matForm_cofactor e' e (h.isConnection t _ (isConnection_matForm e e' hB))
  · have hs := starCurvature_matForm_transition e' e (isConnection_matForm e e' hB)
    rw [matForm_transition_symm] at hs
    have := (h.orth t _ (isConnection_matForm e e' hB)).matForm_cofactor e' e
    rw [matForm_transition_symm, matForm_add, ← hG] at this
    rwa [hs]
  · simpa only [hslope] using h.continuous_slope Z b hZ hZ' hb hb' i
  · have hrem : pathRemainder e F G t A (0, b) = pathRemainder e' F G₁ t A (0, b) := by
      simp only [pathRemainder, hpg]
    have hN' : IsConnection (pathRemainder e' F G₁ t A (0, b)).2 := hrem ▸ hN
    have heq : toFormFields e _ hN = toFormFields e _ hN' := formFields_ext <| by simp [hrem]
    rw [heq]
    refine (hVb _ hN').trans ?_
    calc _ ≤ V * (K * R * ‖toFormFields e' b hb‖) :=
          mul_le_mul_of_nonneg_left (h.remainder t A b hA hb R hR hbR hN') hV
      _ ≤ V * (K * R * (W * ‖toFormFields e b hb‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWb _ hb) (by positivity)) hV
      _ = _ := by ring

/-- **Data which agree near each time with one of two families of data on fields** are data on
fields. -/
theorem IsSliceData.of_cover (h₁ : IsSliceData e F₁ G₁ K₁) (h₂ : IsSliceData e F₂ G₂ K₂)
    {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : ∀ t, t ∈ U₁ ∨ t ∈ U₂)
    (heq₁ : ∀ t ∈ U₁, F t = F₁ t ∧ G t = G₁ t) (heq₂ : ∀ t ∈ U₂, F t = F₂ t ∧ G t = G₂ t) :
    IsSliceData e F G (max K₁ K₂) := by
  have key : ∀ t, ∃ (F' : ℝ → OrientedFrame o) (G' : ℝ → Form M → Form M) (K' : ℝ),
      IsSliceData e F' G' K' ∧ K' ≤ max K₁ K₂ ∧ F t = F' t ∧ G t = G' t ∧
        ∀ᶠ s in 𝓝 t, F s = F' s ∧ G s = G' s := fun t => (hU t).elim
    (fun ht => ⟨F₁, G₁, K₁, h₁, le_max_left _ _, (heq₁ t ht).1, (heq₁ t ht).2,
      (hU₁.eventually_mem ht).mono heq₁⟩)
    fun ht => ⟨F₂, G₂, K₂, h₂, le_max_right _ _, (heq₂ t ht).1, (heq₂ t ht).2,
      (hU₂.eventually_mem ht).mono heq₂⟩
  have hpg : ∀ {F' : ℝ → OrientedFrame o} {G' : ℝ → Form M → Form M} {t : ℝ}, F t = F' t →
      G t = G' t → pathGradient e F G t = pathGradient e F' G' t := fun hF hG => by
    funext A
    simp only [pathGradient, hF, hG]
  have hslope : ∀ {F' : ℝ → OrientedFrame o} {G' : ℝ → Form M → Form M} {t : ℝ}, F t = F' t →
      G t = G' t → pathSlope e F G t = pathSlope e F' G' t := fun hF hG => by
    unfold pathSlope
    rw [hpg hF hG]
  refine ⟨fun a b p => ?_, ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_,
    fun g hg t => ?_, fun t => ?_, fun t => ?_, fun Z b hZ hZ' hb hb' i => ?_,
    fun t A b hA hb R hR hbR hN => ?_⟩
  · obtain ⟨F', G', _, h, -, -, -, hev⟩ := key p.1
    exact (h.smooth a b p).congr_of_eventuallyEq
      ((continuous_fst.tendsto p).eventually hev |>.mono fun q hq => by simp only [hq.1])
  · obtain ⟨F', G', _, h, -, hF, hG, -⟩ := key t
    simpa only [hslope hF hG] using h.slope.isConnection t
  · obtain ⟨F', G', _, h, -, hF, hG, -⟩ := key t
    simpa only [hslope hF hG] using h.slope.add t
  · obtain ⟨F', G', _, h, -, hF, hG, -⟩ := key t
    simpa only [hslope hF hG] using h.slope.smul t
  · obtain ⟨F', G', _, h, -, hF, hG, -⟩ := key t
    simpa only [hpg hF hG] using h.chainRule t
  · obtain ⟨F', G', _, h, -, -, hG, -⟩ := key t
    simpa only [hG] using h.covariant g hg t
  · obtain ⟨F', G', _, h, -, -, hG, -⟩ := key t
    simpa only [hG] using h.isConnection t
  · obtain ⟨F', G', _, h, -, -, hG, -⟩ := key t
    simpa only [hG] using h.orth t
  · refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨F', G', _, h, -, -, -, hev⟩ := key p.1
    refine ((h.continuous_slope Z b hZ hZ' hb hb' i).continuousAt (x := p)).congr
      ((continuous_fst.tendsto p).eventually hev |>.mono fun q hq => ?_)
    show _ = pathSlope e F G q.1 _ _ i q.2
    rw [hslope hq.1 hq.2]
  · obtain ⟨F', G', K', h, hK', hF, hG, -⟩ := key t
    have hrem : pathRemainder e F G t A (0, b) = pathRemainder e F' G' t A (0, b) := by
      simp only [pathRemainder, hpg hF hG]
    have hN' : IsConnection (pathRemainder e F' G' t A (0, b)).2 := hrem ▸ hN
    have heq : toFormFields e _ hN = toFormFields e _ hN' := formFields_ext <| by simp [hrem]
    rw [heq]
    refine (h.remainder t A b hA hb R hR hbR hN').trans ?_
    gcongr

/-- **The composite of two interpolations is data on fields**, with one constant of the remainder
for all lengths. -/
theorem exists_isSliceData_composite [T2Space M] {P : PerturbationFamily e} {π : P.Element}
    {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) : ∃ K₂, 0 ≤ K₂ ∧ ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        IsSliceData e F (concatGradient H K T) K₂ := by
  obtain ⟨C₁, hC₁, hD₁⟩ := exists_isSliceData_homotopy H
  obtain ⟨C, hC, hD⟩ := exists_isSliceData_homotopy K
  obtain ⟨C₂, -, hchange⟩ := IsSliceData.exists_changeFrame (e := e) (e' := e') hC
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun T hT F hl hr => ?_⟩
  have hcof : cofactorField e' e =
      fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ := funext fun x => by
    have hu : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
    rw [cofactorField, ← congrFun (inv_transition e e') x, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose])]
  refine (hD₁.translate T).of_cover
    (hchange (G := fun t B => matForm (cofactorField e' e)
      (K.baseGradient (t + -T) (matForm (e.transition e') B))) (hD.translate (-T)) fun t B => rfl)
    (U₁ := Iio (1 / 2)) (U₂ := Ioi 0) isOpen_Iio isOpen_Ioi
    (fun t => (lt_or_ge t (1 / 2)).imp id fun h => show (0 : ℝ) < t by linarith)
    (fun t ht => ?_) fun t (ht : 0 < t) => ⟨by rw [hr t ht.le, sub_eq_add_neg], funext fun B => by
      rw [concatGradient, if_neg ht.not_ge, sub_eq_add_neg, hcof]⟩
  rcases le_or_gt t 0 with h0 | h0
  · exact ⟨hl t h0, funext fun B => by rw [concatGradient, if_pos h0]⟩
  · have h1 : t < 1 / 2 := ht
    refine ⟨by rw [hr t h0.le, K.frame_left _ (by linarith), H.frame_right _ (by linarith)],
      funext fun B => funext fun a => funext fun x => ?_⟩
    simp [concatGradient, if_neg h0.not_ge, Homotopy.baseGradient,
      Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith),
      H.coeff_support (t + T) fun h => by linarith [h.2],
      K.coeff_support (t - T) fun h => by linarith [h.1], matForm]

end FarTopology.InstantonClosed
