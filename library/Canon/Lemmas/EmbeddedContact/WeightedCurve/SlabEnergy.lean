/-
The energy of thick forms in slabs.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormComponents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SlabMass
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SlabEnergy.Basic
import Canon.Lemmas.Manifold3.ReebField.Basic

/-!
# The energy of thick forms in slabs

The integral of `α ∧ τ` over the slice at the height `t` has the derivative `∫ dα ∧ τ`, by Stokes'
theorem. For thick forms this is nearly positive, so the energy nearly increases with the height.

## Main results

* `EmbeddedContact.IsCountingForm.hasDerivAt_integral`: the derivative.
* `EmbeddedContact.exists_sum_extDeriv_smul_eq`: `dα ∧ τ` is the value of `τ` on the directions of
  the line and of the Reeb field, times a positive function.
* `EmbeddedContact.exists_slabEnergy_le`: the energy nearly increases and does not jump.
-/

open Filter Manifold Manifold3 MeasureTheory Metric Module Set Topology FarFloer.Taubes
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The components of the exterior derivative of a one-form. -/
theorem frameCurl_apply (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hα : IsSmoothForm (𝓡 3) α)
    (k : Fin 3) (x : M) : frameCurl he (fun l y => α y fun _ => e l y) k x =
      Manifold.extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x] := by
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h1 (y : M) (v : TangentSpace (𝓡 3) y) : α y ![v] = α y fun _ => v :=
    congrArg (α y) (Matrix.vec_single_eq_const v)
  let L : Space →L[ℝ] ℝ := Reeb.linearForm (α x)
  have h2 (v : TangentSpace (𝓡 3) x) : α x ![v] = ∑ l, he.coeff l x v * α x fun _ => e l x := by
    have h3 := (congrArg L ((he.toBasisAt (mem_univ x)).sum_repr v).symm).trans (map_sum L _ _)
    refine (h1 x v).trans (h3.trans (Finset.sum_congr rfl fun l _ => ?_))
    rw [he.toBasisAt_coe]
    exact (L.map_smul _ _).trans (congrArg (· * L (e l x))
      (he.coeff_apply_of_mem (mem_univ x) (fun _ => v) l).symm)
  refine Eq.trans ?_ (extDeriv_apply_vectorFields hα hE (k + 1) (k + 2) x).symm
  rw [h2]
  simp only [h1]
  rfl

private theorem apply_sum_smul (η : Space [⋀^Fin 2]→L[ℝ] ℝ) (f : Fin 3 → Space) (c : Fin 3 → ℝ) :
    η ![∑ k, η ![f (k + 1), f (k + 2)] • f k, ∑ k, c k • f k] = 0 := by
  have h1 (i : Fin 3) : Reeb.bilinearForm η (f i) (f i) = 0 := by
    linarith [Reeb.bilinearForm_swap η (f i) (f i)]
  have h2 := Reeb.bilinearForm_swap η (f 0) (f 2)
  have h3 := Reeb.bilinearForm_swap η (f 0) (f 1)
  have h4 := Reeb.bilinearForm_swap η (f 1) (f 2)
  have h5 : (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧
      (2 : Fin 3) + 2 = 1 := by decide
  simp only [← Reeb.bilinearForm_apply, Fin.sum_univ_three, map_add, map_smul, add_apply,
    smul_apply, h1, smul_eq_mul, zero_add, h5, h2, h3, h4]
  ring

variable {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- The values of a two-form on the direction of the line and on the vectors of a frame, if these
add up to a multiple of the Reeb vector. -/
theorem sum_mul_apply_line (hX : IsTamedStructure α X) (σ : (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) {y : M}
    {f : Fin 3 → Space} {c : Fin 3 → ℝ} {l : ℝ} (h : l • (X y (1, 0)).2 = ∑ k, c k • f k) :
    ∑ k, c k * σ ![(1, 0), (0, f k)] = l * σ ![(1, 0), X y (1, 0)] := by
  let L : Space →ₗ[ℝ] ℝ := (σ.toMultilinearMap.toLinearMap ![(1, 0), 0] 1).comp
    (LinearMap.inr ℝ ℝ Space)
  have hL (w : Space) : L w = σ ![(1, 0), (0, w)] :=
    congrArg σ (by ext i : 1; fin_cases i <;> rfl)
  have hL' (r : ℝ) (w : Space) : L (r • w) = r * σ ![(1, 0), (0, w)] := by
    rw [L.map_smul, hL, smul_eq_mul]
  have h1 : X y (1, 0) = (0, (X y (1, 0)).2) := Prod.ext (hX.apply_height y).1 rfl
  rw [h1, ← hL', h, map_sum]
  exact Finset.sum_congr rfl fun k _ => (hL' _ _).symm

/-- **The product** of a contact form and its exterior derivative is positive. -/
theorem sum_mul_extDeriv_pos (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hα : IsContactForm o α) (y : M) : 0 < ∑ k, (α y fun _ => e k y) *
      Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y] := by
  let b := (he.toBasisAt (mem_univ y)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have h4 : 0 < wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y
      fun i => b (finCongr finrank_euclideanSpace_fin.symm i) := hα.2 y b (ho y)
  have h5 : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![e 0 y, e 1 y, e 2 y] := by
    funext i
    simp [b]
    fin_cases i <;> rfl
  rw [h5, wedgeOne_apply_two] at h4
  exact h4.trans_eq (sum_mul_apply (α y) (Manifold.extDeriv (𝓡 3) α y) fun k => e k y).symm

/-- **The kernel** of the exterior derivative of a contact form, in a frame. -/
theorem exists_sum_extDeriv_smul_eq (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) :
    ∃ l : M → ℝ, Continuous l ∧ (∀ y, 0 < l y) ∧ ∀ y, l y • (X y (1, 0)).2 =
      ∑ k, Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y] • (e k y : Space) := by
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h1 (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α y fun _ => e l y := by
    simpa only [Matrix.vec_single_eq_const] using hα.1.contMDiff_apply_vectorField (hE l)
  have h2 := contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he (contMDiff_pi_space.2 h1))
  simp only [frameCurl_apply he hα.1] at h2
  have h3 := sum_mul_extDeriv_pos he ho hα
  refine ⟨fun y => ∑ k, (α y fun _ => e k y) *
    Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y],
    continuous_finsetSum _ fun k _ => (h1 k).continuous.mul (h2 k).continuous, h3, fun y => ?_⟩
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let L := Reeb.linearForm (α y)
  let f (k : Fin 3) : Space := e k y
  have h4 : IsReebVector α y ((∑ k, L (f k) * η ![f (k + 1), f (k + 2)])⁻¹ •
      ∑ k, η ![f (k + 1), f (k + 2)] • f k) := by
    refine ⟨?_, fun (w : Space) => ?_⟩
    · have h5 : ∑ k, L (f k) * η ![f (k + 1), f (k + 2)] ≠ 0 := (h3 y).ne'
      change L _ = 1
      rw [map_smul, map_sum, smul_eq_mul, inv_mul_eq_one₀ h5]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
    · have h5 : w = ∑ k, (he.toBasisAt (mem_univ y)).repr w k • f k := by
        refine ((he.toBasisAt (mem_univ y)).sum_repr w).symm.trans ?_
        simp only [IsLocalFrameOn.toBasisAt_coe]
        rfl
      refine (Reeb.bilinearForm_apply η _ _).symm.trans ?_
      rw [map_smul, smul_apply, Reeb.bilinearForm_apply, h5, apply_sum_smul, smul_zero]
  refine (congrArg (_ • ·) ((Reeb.eq_field hα (hX.apply_height y).2).trans
    (Reeb.eq_field hα h4).symm)).trans ?_
  exact smul_inv_smul₀ (h3 y).ne' _

variable [MeasurableSpace M] [BorelSpace M]

variable [T2Space M] [CompactSpace M]
  {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The derivative in time** of the integral of `α ∧ τ` over the slices is the integral of
`dα ∧ τ`. -/
theorem IsCountingForm.hasDerivAt_integral (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (h : IsCountingForm Z c τ) (hα : IsSmoothForm (𝓡 3) α) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, ∑ k, α y (fun _ => e k y) *
        τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] ∂frameVolume e)
      (∫ y, ∑ k, τ (t, y) ![(1, 0), (0, e k y)] *
        Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y] ∂frameVolume e) t := by
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
  have h1 (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α y fun _ => e l y := by
    simpa only [Matrix.vec_single_eq_const] using hα.contMDiff_apply_vectorField (hE l)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
      ∑ k, α p.2 (fun _ => e k p.2) * τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)] :=
    ContMDiff.sum fun k _ => ((h1 k).comp contMDiff_snd).mul
      (h.contMDiff_apply 0 0 (hE (k + 1)) (hE (k + 2)))
  have h3 (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => τ (t, y) ![(1, 0), (0, e l y)] :=
    (h.contMDiff_apply 1 0 h0 (hE l)).comp (contMDiff_const.prodMk contMDiff_id)
  refine (FurtherProofs.MonopoleKnot.hasDerivAt_integral he h2 t).congr_deriv ?_
  have h4 := FrameHodge.integral_sum_mul_frameCurl_comm he
    (contMDiff_pi_space.2 h1) (contMDiff_pi_space.2 h3)
  simp only [frameCurl_apply he hα] at h4
  rw [← h4]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (h.hasDerivAt_apply he t y k).const_mul (α y fun _ => e k y)).deriv

/-- The derivative in time of the mean value over an interval of length one. -/
private theorem mean_le {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    {C δ R : ℝ} (h : ∀ s ∈ Icc (-R) R, -δ ≤ ∫ t in s..(s + 1), g t ∧ ∫ t in s..(s + 1), g t ≤ C)
    {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) (hst : s ≤ t) :
    (∫ u in s..(s + 1), f u) ≤ (∫ u in t..(t + 1), f u) + δ * (t - s) ∧
      (∫ u in t..(t + 1), f u) ≤ (∫ u in s..(s + 1), f u) + C * (t - s) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have h1 (s : ℝ) : HasDerivAt (fun s => ∫ u in s..(s + 1), f u) (∫ t in s..(s + 1), g t) s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hg.intervalIntegrable _ _)]
    refine ((HasDerivAt.comp_add_const s 1 (hfc.integral_hasStrictDerivAt 0 (s + 1)).hasDerivAt).sub
      (hfc.integral_hasStrictDerivAt 0 s).hasDerivAt).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact (intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  have h2 : Differentiable ℝ fun s => ∫ u in s..(s + 1), f u := fun s => (h1 s).differentiableAt
  have h3 := (convex_Icc (-R) R).image_sub_le_mul_sub_of_deriv_le h2.continuous.continuousOn
    h2.differentiableOn (fun s hs => (h1 s).deriv.trans_le (h s (interior_subset hs)).2)
    s hs t ht hst
  have h4 := (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv h2.continuous.continuousOn
    h2.differentiableOn (fun s hs => (h s (interior_subset hs)).1.trans_eq (h1 s).deriv.symm)
    s hs t ht hst
  constructor <;> linarith

/-- Integrals over slabs are bounded by the positive and the negative part. -/
private theorem slab_le (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {G : ℝ × M → ℝ}
    (hG : Continuous G) {R s : ℝ} (hs : s ∈ Icc (-R) R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ, ENNReal.ofReal (-G q)
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ, ENNReal.ofReal (G q)
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ ENNReal.ofReal b) :
    -a ≤ ∫ t in s..(s + 1), ∫ y, G (t, y) ∂frameVolume e ∧
      ∫ t in s..(s + 1), ∫ y, G (t, y) ∂frameVolume e ≤ b := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have h3 : Ioc s (s + 1) ×ˢ (univ : Set M) ⊆ Icc (-(R + 1)) (R + 1) ×ˢ univ :=
    prod_mono_left fun t ht => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have h4 : IntegrableOn G (Ioc s (s + 1) ×ˢ univ) (MeasureTheory.volume.prod (frameVolume e)) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set h3
  have h5 := setIntegral_prod _ h4
  simp only [Measure.restrict_univ] at h5
  rw [intervalIntegral.integral_of_le (by simp), ← h5,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h4]
  have h6 := ENNReal.toReal_le_of_le_ofReal ha ((lintegral_mono_set h3).trans h1)
  have h7 := ENNReal.toReal_le_of_le_ofReal hb ((lintegral_mono_set h3).trans h2)
  constructor
  · linarith [ENNReal.toReal_nonneg (a := ∫⁻ q in Ioc s (s + 1) ×ˢ univ, ENNReal.ofReal (G q)
      ∂(MeasureTheory.volume.prod (frameVolume e)))]
  · linarith [ENNReal.toReal_nonneg (a := ∫⁻ q in Ioc s (s + 1) ×ˢ univ, ENNReal.ofReal (-G q)
      ∂(MeasureTheory.volume.prod (frameVolume e)))]

omit [T2Space M] in
/-- Combinations of the components have bounded integrals. -/
theorem lintegral_sum_mul_le {b : Fin 3 → M → ℝ}
    (i j : Fin 3 → Fin 4) {A C : ℝ≥0} (hA : ∀ k y, ‖b k y‖ₑ ≤ A) {Q : Set (ℝ × M)}
    {σ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ k, Continuous fun q => σ q ![cylinderFrame e (i k) q, cylinderFrame e (j k) q])
    (h : ∀ i j, ∫⁻ q in Q, ‖σ q ![cylinderFrame e i q, cylinderFrame e j q]‖ₑ
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ C) :
    ∫⁻ q in Q, ‖∑ k, b k q.2 * σ q ![cylinderFrame e (i k) q, cylinderFrame e (j k) q]‖ₑ
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ (3 * A * C : ℝ≥0) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  calc _ ≤ ∫⁻ q in Q, ∑ k, A * ‖σ q ![cylinderFrame e (i k) q, cylinderFrame e (j k) q]‖ₑ
        ∂(MeasureTheory.volume.prod (frameVolume e)) := by
        refine lintegral_mono fun q => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [enorm_mul]
        gcongr
        exact hA k _
    _ = ∑ k, A * ∫⁻ q in Q, ‖σ q ![cylinderFrame e (i k) q, cylinderFrame e (j k) q]‖ₑ
        ∂(MeasureTheory.volume.prod (frameVolume e)) := by
        rw [lintegral_finsetSum _ fun k _ => ((hσ k).measurable.enorm).const_mul _]
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hσ k).measurable.enorm
    _ ≤ ∑ _ : Fin 3, (A * C : ℝ≥0∞) := Finset.sum_le_sum fun k _ => mul_le_mul_right (h _ _) _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_assoc]

variable {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
  (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
  (hα : IsContactForm o α) (hX : IsTamedStructure α X)
  (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n)) {a : ℕ → ℝ} (h : ∀ x, IsThickFormAt X Z τ a x)
include ho hα hX hτ h

/-- **The energy** of thick forms nearly increases with the height, and does not jump. -/
theorem exists_slabEnergy_le (R : ℝ) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, s ≤ t → |slabEnergy e α (τ n) (a n + s)| ≤ C ∧
      slabEnergy e α (τ n) (a n + s) ≤ slabEnergy e α (τ n) (a n + t) + ε ∧
      slabEnergy e α (τ n) (a n + t) ≤ slabEnergy e α (τ n) (a n + s) + C * (t - s) := by
  obtain ⟨l, hl, hl0, hlX⟩ := exists_sum_extDeriv_smul_eq he ho hα hX
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
  have h1 (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α y fun _ => e l y := by
    simpa only [Matrix.vec_single_eq_const] using hα.1.contMDiff_apply_vectorField (hE l)
  have h2 := contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he (contMDiff_pi_space.2 h1))
  simp only [frameCurl_apply he hα.1] at h2
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ y, l y ≤ A ∧ ∀ k, ‖α y fun _ => e k y‖ₑ ≤ A ∧
      ‖Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y]‖ₑ ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
      (f := fun y => |l y| + ∑ k, (|α y fun _ => e k y| +
        |Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y]|))
      (hl.abs.add (continuous_finsetSum _ fun k _ =>
        (h1 k).continuous.abs.add (h2 k).continuous.abs)).continuousOn
    refine ⟨A.toNNReal, fun y => ?_⟩
    have h3 := (le_abs_self _).trans (hA y (mem_univ y))
    have h4 (k : Fin 3) := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => |α y fun _ => e k y| +
        |Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y]|)
      (fun k _ => by positivity) (Finset.mem_univ k)
    have h5 {x : ℝ} (hx : |x| ≤ A) : ‖x‖ₑ ≤ A.toNNReal := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    have h6 : 0 ≤ ∑ k, (|α y fun _ => e k y| +
        |Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y]|) := by positivity
    refine ⟨?_, fun k => ⟨h5 ?_, h5 ?_⟩⟩
    · linarith [le_abs_self (l y), Real.le_coe_toNNReal A]
    · linarith [h4 k, abs_nonneg (l y),
        abs_nonneg (Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y])]
    · linarith [h4 k, abs_nonneg (l y), abs_nonneg (α y fun _ => e k y)]
  obtain ⟨C, hC⟩ := exists_lintegral_apply_le he h (R + 1)
  have h3 := tendsto_lintegral_neg he h (R + 1)
  refine ⟨3 * A * C, fun ε hε => ?_⟩
  have h4 : ∀ᶠ n in atTop, A * ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ,
      ENNReal.ofReal (-τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)])
        ∂(MeasureTheory.volume.prod (frameVolume e)) < ENNReal.ofReal (ε / (2 * |R| + 1)) := by
    have h4 := ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞)) h3 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h4
    exact h4.eventually_lt_const (by positivity)
  filter_upwards [hC, h4] with n hn hn4 s hs t ht hst
  let P (q : ℝ × M) : ℝ := ∑ k, (α q.2 fun _ => e k q.2) *
    τ n (raise (a n) q) ![(0, e (k + 1) q.2), (0, e (k + 2) q.2)]
  let G (q : ℝ × M) : ℝ := ∑ k, Manifold.extDeriv (𝓡 3) α q.2 ![e (k + 1) q.2, e (k + 2) q.2] *
    τ n (raise (a n) q) ![(1, 0), (0, e k q.2)]
  have hr : Continuous (raise (M := M) (a n)) := by
    unfold raise
    fun_prop
  have hP0 (k : Fin 3) : Continuous fun q : ℝ × M =>
      τ n (raise (a n) q) ![(0, e (k + 1) q.2), (0, e (k + 2) q.2)] :=
    ((hτ n).contMDiff_apply 0 0 (hE (k + 1)) (hE (k + 2))).continuous.comp hr
  have hG0 (k : Fin 3) : Continuous fun q : ℝ × M => τ n (raise (a n) q) ![(1, 0), (0, e k q.2)] :=
    ((hτ n).contMDiff_apply 1 0 h0 (hE k)).continuous.comp hr
  have hP : Continuous P := continuous_finsetSum _ fun k _ =>
    ((h1 k).continuous.comp continuous_snd).mul (hP0 k)
  have hG : Continuous G := continuous_finsetSum _ fun k _ =>
    ((h2 k).continuous.comp continuous_snd).mul (hG0 k)
  have hf (t : ℝ) : HasDerivAt (fun t => ∫ y, P (t, y) ∂frameVolume e)
      (∫ y, G (t, y) ∂frameVolume e) t := by
    refine (((hτ n).hasDerivAt_integral he hα.1 (t + a n)).comp_add_const t (a n)).congr_deriv ?_
    exact integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have := isLocallyFiniteMeasure_frameVolume he
  have hg : Continuous fun t => ∫ y, G (t, y) ∂frameVolume e :=
    (continuous_parametric_integral_of_continuous hG isCompact_univ).congr fun t => by
      rw [Measure.restrict_univ]
  have hslab (s : ℝ) : slabEnergy e α (τ n) (a n + s) =
      ∫ t in s..(s + 1), ∫ y, P (t, y) ∂frameVolume e := by
    symm
    refine (intervalIntegral.integral_comp_add_right (a := s) (b := s + 1) (fun t =>
      ∫ y, ∑ k, α y (fun _ => e k y) * τ n (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]
        ∂frameVolume e) (a n)).trans ?_
    rw [slabEnergy, add_comm (a n) s, add_right_comm]
  have hPb : ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ, ‖P q‖ₑ
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ _ :=
    lintegral_sum_mul_le (b := fun k y => α y fun _ => e k y) (fun k => (k + 1).succ)
      (fun k => (k + 2).succ) (fun k y => ((hA y).2 k).1) hP0 hn
  have hGb := lintegral_sum_mul_le
    (b := fun k y => Manifold.extDeriv (𝓡 3) α y ![e (k + 1) y, e (k + 2) y]) (fun _ => 0)
    (fun k => k.succ) (fun k y => ((hA y).2 k).2) hG0 hn
  have hGn (q : ℝ × M) : G q = l q.2 * τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)] :=
    sum_mul_apply_line hX _ (hlX q.2)
  have hR : 0 < 2 * |R| + 1 := by positivity
  have hb {u : ℝ × M → ℝ} (hu : ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ, ‖u q‖ₑ
      ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ (3 * A * C : ℝ≥0)) :
      ∫⁻ q in Icc (-(R + 1)) (R + 1) ×ˢ univ, ENNReal.ofReal (u q)
        ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ ENNReal.ofReal (3 * A * C : ℝ≥0) :=
    (lintegral_mono fun q => Real.ofReal_le_enorm (u q)).trans
      (hu.trans_eq ENNReal.ofReal_coe_nnreal.symm)
  have hP1 (s) (hs : s ∈ Icc (-R) R) := slab_le he hP hs (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (hb (u := fun q => -P q) (by simpa only [enorm_neg] using hPb)) (hb hPb)
  have hG1 (s) (hs : s ∈ Icc (-R) R) := slab_le he hG hs (a := ε / (2 * |R| + 1)) (by positivity)
    (NNReal.coe_nonneg _) (le_trans (by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun q => ?_
      rw [hGn, ← mul_neg, ENNReal.ofReal_mul (hl0 q.2).le, ← ENNReal.ofReal_coe_nnreal]
      gcongr
      exact (hA q.2).1) hn4.le) (hb hGb)
  have h5 := mean_le hf hg hG1 hs ht hst
  rw [hslab, hslab]
  refine ⟨abs_le.2 (hP1 s hs), h5.1.trans ?_, h5.2⟩
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  gcongr
  linarith [hs.1, ht.2, le_abs_self R]

end EmbeddedContact
