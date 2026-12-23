/-
Integrals over the pieces of holomorphic currents.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes

/-!
# Integrals over currents

The two-forms `g ds ∧ α + h dα` are integrable over a holomorphic current if `g` has compact support
and `h` is bounded. The integral of `h dα` increases with `h`. For a smooth cut-off `h` below a
height it is the energy below this height, which can be seen near the height.

## Main results

* `EmbeddedContact.IsTiledCurrent.integrableOn`: the form is integrable.
* `EmbeddedContact.IsTiledCurrent.pieceIntegral_add_le`: the integral of `h dα` increases with `h`.
* `EmbeddedContact.IsTiledCurrent.action_add_pieceIntegral`: the energy below a height.
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- The derivative of the smooth step function. -/
theorem hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) ∧ ∫ s, deriv Real.smoothTransition s = 1 := by
  have h1 : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun s hs => ?_
    rcases lt_or_ge s 0 with h | h
    · exact (Filter.EventuallyEq.deriv_eq (f := fun _ => 0) ((eventually_lt_nhds h).mono fun t ht =>
        Real.smoothTransition.zero_of_nonpos ht.le)).trans (deriv_const s 0)
    · exact (Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ((eventually_gt_nhds (lt_of_not_ge
        fun h' => hs ⟨h, h'⟩)).mono fun t ht =>
          Real.smoothTransition.one_of_one_le ht.le)).trans (deriv_const s 1)
  refine ⟨h1, ?_⟩
  have h2 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [integral_of_hasDerivAt_of_tendsto (f := Real.smoothTransition) (m := 0) (n := 1)
    (fun s => (h2.differentiable (by simp) s).hasDerivAt)
    ((h2.continuous_deriv (by simp)).integrable_of_hasCompactSupport h1), sub_zero]
  · exact tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun s hs =>
      (Real.smoothTransition.zero_of_nonpos hs).symm)
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun s hs =>
      (Real.smoothTransition.one_of_one_le hs).symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {S : Set (ℝ × M)}
  {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}

/-- The two parts of the density. -/
theorem tamingDensity_eq (g h : ℝ × M → ℝ) (ψ : ℂ → ℝ × M) (ζ : ℂ) : tamingDensity α g h ψ ζ =
    g (ψ ζ) * tamingDensity α 1 0 ψ ζ + h (ψ ζ) * tamingDensity α 0 1 ψ ζ := by
  simp [tamingDensity, tamingForm]

/-- **Two-forms on a current** are integrable if the part with `ds ∧ α` has compact support. -/
theorem IsTiledCurrent.integrableOn (ht : IsTiledCurrent d A φ α X p m S c) {g h : ℝ × M → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (j : Fin N) : IntegrableOn (tamingDensity α g h (φ j)) (A j) := by
  have hm {f : ℝ × M → ℝ} (hf : Continuous f) :
      AEStronglyMeasurable (f ∘ φ j) (MeasureTheory.volume.restrict (A j)) := by
    obtain ⟨U, -, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
    exact (hf.comp_continuousOn (hφ.1.continuousOn.mono hAU)).aestronglyMeasurable
      (ht.measurableSet j)
  have h0 : IntegrableOn (tamingDensity α 0 1 (φ j)) (A j) := by
    refine ((ht.pieceIntegral_eq 1 1 1 contDiff_const (.of_forall fun _ => rfl)
      (.of_forall fun _ => rfl)).1 j).congr_fun (fun ζ _ => ?_) (ht.measurableSet j)
    simp [tamingDensity]
  have hb {f : ℝ × M → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {F : ℂ → ℝ}
      (hF : IntegrableOn F (A j)) : IntegrableOn (fun ζ => f (φ j ζ) * F ζ) (A j) :=
    Integrable.bdd_mul (MeasureTheory.IntegrableOn.integrable hF) (hm hf) (.of_forall fun ζ => hC _)
  obtain ⟨R, hR⟩ := hgc.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  obtain ⟨f, a, b, κ, hf, ha, hb', hκ, hf', hfR⟩ := exists_weight one_pos R
  have h1 (s : ℝ) : |f s| ≤ b := by
    have h2 : Monotone f :=
      monotone_of_deriv_nonneg (hf.differentiable (by simp)) fun s => (hf' s).1
    rw [abs_of_nonneg ((hf' s).1.trans ((one_mul _).symm.trans_le (hf' s).2))]
    obtain ⟨t, ht, hst⟩ := (hb'.and (eventually_ge_atTop s)).exists
    exact ht ▸ h2 hst
  have h2 : IntegrableOn (fun ζ => deriv f (φ j ζ).1 * tamingDensity α 1 0 (φ j) ζ) (A j) := by
    refine (((ht.pieceIntegral_eq f a b hf ha hb').1 j).sub
      (hb (f := fun x => f x.1) (hf.continuous.comp continuous_fst) (fun x => h1 _) h0)).congr ?_
    refine .of_forall fun ζ => ?_
    simp only [Pi.sub_apply]
    rw [tamingDensity_eq, add_sub_cancel_right]
  have hd : Continuous fun x : ℝ × M => max κ (deriv f x.1) :=
    continuous_const.max ((hf.continuous_deriv (by simp)).comp continuous_fst)
  have hd0 (x : ℝ × M) : 0 < max κ (deriv f x.1) := hκ.trans_le (le_max_left _ _)
  have h3 := hb (f := fun x => g x * (max κ (deriv f x.1))⁻¹)
    (hg.mul (hd.inv₀ fun x => (hd0 x).ne')) (C := B * κ⁻¹) (fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 (hd0 x))]
      exact mul_le_mul (hB x) (inv_anti₀ hκ (le_max_left _ _)) (inv_pos.2 (hd0 x)).le
        ((abs_nonneg _).trans (hB x))) h2
  refine (h3.add (hb hh hC h0)).congr (.of_forall fun ζ => ?_)
  simp only [Pi.add_apply]
  rw [tamingDensity_eq g h]
  by_cases h4 : g (φ j ζ) = 0
  · simp [h4]
  · have h5 := hfR _ (hR _ (subset_tsupport g h4))
    rw [max_eq_right h5, mul_assoc, inv_mul_cancel_left₀ (hκ.trans_le h5).ne']

section Sums

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Integrals over the pieces are additive. -/
theorem pieceIntegral_add {F G : (ℂ → ℝ × M) → ℂ → ℝ} (hF : ∀ j, IntegrableOn (F (φ j)) (A j))
    (hG : ∀ j, IntegrableOn (G (φ j)) (A j)) :
    pieceIntegral d A φ (fun ψ ζ => F ψ ζ + G ψ ζ) =
      pieceIntegral d A φ F + pieceIntegral d A φ G := by
  simp only [pieceIntegral, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (integral_add (hF j) (hG j))

/-- Integrals over the pieces of finite sums. -/
theorem pieceIntegral_sum {ι : Type*} (s : Finset ι) {F : ι → (ℂ → ℝ × M) → ℂ → ℝ}
    (hF : ∀ i ∈ s, ∀ j, IntegrableOn (F i (φ j)) (A j)) :
    pieceIntegral d A φ (fun ψ ζ => ∑ i ∈ s, F i ψ ζ) = ∑ i ∈ s, pieceIntegral d A φ (F i) := by
  simp only [pieceIntegral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum s fun i hi => hF i hi j, Finset.mul_sum]

end Sums

/-- **The integral of `h dα`** over a current increases with `h`. -/
theorem IsTiledCurrent.pieceIntegral_add_le (hX : IsTamedStructure α X)
    (ht : IsTiledCurrent d A φ α X p m S c) {f g h : ℝ × M → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) {C : ℝ} (hC : ∀ x, |f x| ≤ C ∧ |g x| ≤ C ∧ |h x| ≤ C)
    (hle : ∀ x, f x + g x ≤ h x) : pieceIntegral d A φ (tamingDensity α 0 f) +
      pieceIntegral d A φ (tamingDensity α 0 g) ≤ pieceIntegral d A φ (tamingDensity α 0 h) := by
  have hi {f : ℝ × M → ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :=
    ht.integrableOn continuous_zero HasCompactSupport.zero hf hC
  have h1 := hi hf fun x => (hC x).1
  have h2 := hi hg fun x => (hC x).2.1
  rw [← pieceIntegral_add h1 h2]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((h1 j).add (h2 j)) (hi hh (fun x => (hC x).2.2) j) (ht.measurableSet j) fun ζ hζ => ?_)
      (Nat.cast_nonneg _)
  obtain ⟨U, -, hA, -, hφ⟩ := ht.exists_isHolomorphicMap j
  have h3 := mul_le_mul_of_nonneg_right (hle (φ j ζ)) (hφ.tamingDensity_nonneg hX (hA hζ))
  beta_reduce
  rw [tamingDensity_eq 0 f, tamingDensity_eq 0 g, tamingDensity_eq 0 h]
  simpa [add_mul] using h3

/-- **The energy below a height**, with a smooth cut-off, as an integral near the height. -/
theorem IsTiledCurrent.action_add_pieceIntegral [T2Space M] [CompactSpace M]
    (ht : IsTiledCurrent d A φ α X p m S c) (s : ℝ) : action α m +
      pieceIntegral d A φ (tamingDensity α 0 fun x => Real.smoothTransition (s - x.1)) =
        pieceIntegral d A φ
          (tamingDensity α (fun x => deriv Real.smoothTransition (s - x.1)) 0) := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨h1, h2⟩ := ht.pieceIntegral_eq (fun t => Real.smoothTransition (s - t)) 1 0
    (hT.comp (contDiff_const.sub contDiff_id))
    ((eventually_le_atBot (s - 1)).mono fun t ht =>
      Real.smoothTransition.one_of_one_le (by linarith))
    ((eventually_ge_atTop s).mono fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
  have h3 : HasCompactSupport fun x : ℝ × M => deriv Real.smoothTransition (s - x.1) :=
    .intro (((Homeomorph.subLeft s).isCompact_preimage.2
      hasCompactSupport_deriv_smoothTransition.1.isCompact).prod isCompact_univ) fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨h, mem_univ _⟩
  have h4 := pieceIntegral_add (d := d) h1 (ht.integrableOn (((hT.continuous_deriv (by simp)).comp
    (by fun_prop : Continuous fun x : ℝ × M => s - x.1))) h3 continuous_zero (C := 0) (by simp))
  rw [h2] at h4
  have h5 : pieceIntegral d A φ (tamingDensity α 0 fun x => Real.smoothTransition (s - x.1)) =
      pieceIntegral d A φ fun ψ ζ => tamingDensity α (fun x => deriv (fun t =>
        Real.smoothTransition (s - t)) x.1) (fun x => Real.smoothTransition (s - x.1)) ψ ζ +
          tamingDensity α ((deriv Real.smoothTransition) ∘ fun x => s - x.1) 0 ψ ζ := by
    refine congrArg _ (funext₂ fun ψ ζ => ?_)
    simp only [deriv_comp_const_sub]
    simp [tamingDensity, tamingForm]
  rw [h5, h4]
  simp [Function.comp_def]

end EmbeddedContact
