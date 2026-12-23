/-
The energy of sequences of holomorphic currents below a height.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderIntegral
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularEnergy

/-!
# The energy below a height

The energy of a sequence of holomorphic currents below a height is bounded and increases with the
height. If near a sequence of heights it does not grow, then the limit there has no energy: it
consists of cylinders over closed orbits. In this case the energy below these heights tends to the
action of the orbits.

## Main results

* `EmbeddedContact.tamingDensity_eq_zero_of_tendsto`: limits without energy.
* `EmbeddedContact.exists_energy`: the energy below a height.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Set MeasureTheory FarFloer.Taubes Manifold3

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {w : ℝ × M → ℕ}
  {ψ : ℂ → ℝ × M}

variable [CompactSpace M] {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {N : ℕ → ℕ}
  {d : ∀ n, Fin (N n) → ℕ} {A : ∀ n, Fin (N n) → Set ℂ} {φ : ∀ n, Fin (N n) → ℂ → ℝ × M}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℝ} {a : ℕ → ℝ}

/-- **Regular points of the limit** of a sequence of currents have no energy, if the energy of the
currents near each point tends to zero. -/
theorem tamingDensity_eq_zero_of_tendsto (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hX' : ∀ n, IsTamedStructure (α' n) (X' n)) (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) (hw : TendstoCurve α X univ Z c a w)
    (he : ∀ h : ℝ × M → ℝ, Continuous h → HasCompactSupport h → (∀ x, h x ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => pieceIntegral (d n) (A n) (φ n)
        (tamingDensity (α' n) 0 (h ∘ raise (-a n)))) atTop (𝓝 0))
    (hψ : IsHolomorphicMap X (ball 0 1) ψ) (hψ0 : w (ψ 0) ≠ 0)
    (hr : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (ψ 0), w q ≠ 0 → w q = w (ψ 0) ∧ ∃ z ∈ U, ψ z = q) :
    tamingDensity α 0 1 ψ 0 = 0 := by
  by_contra h0
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  obtain ⟨r, hr0, hr1, W, hW, h4⟩ := exists_tendsto_pieceIntegral hα.1 hX hX' hlim ht hL hw hψ
    (curveDeriv_ne_zero_of_tamingDensity h0) hr
  obtain ⟨h, hh1, hhc, hhW, hh⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := ψ 0)) isOpen_interior
      (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hW))
  have h5 := tendsto_nhds_unique (h4 0 h continuous_zero h.continuous (by simp)
    (hhW.trans interior_subset)) (he h h.continuous hhc hh)
  have h6 := continuousOn_tamingDensity hα.1 continuous_zero h.continuous isOpen_ball hψ.1
  have h7 (ζ : ℂ) : tamingDensity α 0 h ψ ζ = h (ψ ζ) * tamingDensity α 0 1 ψ ζ :=
    (tamingDensity_eq 0 h ψ ζ).trans (by simp)
  refine (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hψ0))
    ((setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).2 ?_)).ne' h5
  · exact (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun ζ hζ => (mul_nonneg (hh _).1
      (hψ.tamingDensity_nonneg hX (ball_subset_ball hr1.le hζ))).trans_eq (h7 ζ).symm)
  · exact ((h6.mono (closedBall_subset_ball hr1)).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  · refine Measure.measure_pos_of_mem_nhds _ (inter_mem ((h6.continuousAt hb).eventually_ne ?_)
      (ball_mem_nhds 0 hr0))
    rwa [h7, hh1 (mem_singleton _), Pi.one_apply, one_mul]

/-- **The energy below a height** of a sequence of currents, as it is used for broken limits. -/
theorem exists_energy (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hX' : ∀ n, IsTamedStructure (α' n) (X' n)) (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) :
    ∃ e : ℕ → ℝ → ℝ, (∀ n s, |e n s| ≤ L) ∧ (∀ n, Monotone (e n)) ∧
      ∀ (χ : ℕ → ℕ) (a : ℕ → ℝ) (w : ℝ × M → ℕ), StrictMono χ → IsWeightedCurve X univ w →
        TendstoCurve α X univ (Z ∘ χ) (c ∘ χ) a w →
        ((∀ b, Tendsto (fun n => e (χ n) (a n + b) - e (χ n) (a n)) atTop (𝓝 0)) →
          ∃ q, IsOrbitSet α q ∧ w = cylinderWeight q) ∧
        ∀ q, IsOrbitSet α q → w = cylinderWeight q →
          Tendsto (fun n => e (χ n) (a n)) atTop (𝓝 (action α q)) := by
  let f (s : ℝ) (x : ℝ × M) : ℝ := Real.smoothTransition (s - x.1)
  have hf (s : ℝ) : Continuous (f s) := Real.smoothTransition.continuous.comp (by fun_prop)
  have hf0 (s : ℝ) (x : ℝ × M) : 0 ≤ f s x := Real.smoothTransition.nonneg _
  have hf1 (s : ℝ) (x : ℝ × M) : f s x ≤ 1 := Real.smoothTransition.le_one _
  have hfm {s t : ℝ} (h : s ≤ t) (x : ℝ × M) : f s x ≤ f t x :=
    Real.smoothTransition.monotone (by linarith)
  let E (n : ℕ) (h : ℝ × M → ℝ) : ℝ := pieceIntegral (d n) (A n) (φ n) (tamingDensity (α' n) 0 h)
  have hE0 (n : ℕ) : E n 0 = 0 := by simp [E, pieceIntegral, tamingDensity, tamingForm]
  have hE (n : ℕ) {g h k : ℝ × M → ℝ} (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
      (hg1 : ∀ x, |g x| ≤ 1) (hh1 : ∀ x, |h x| ≤ 1) (hk1 : ∀ x, |k x| ≤ 1)
      (hle : ∀ x, g x + h x ≤ k x) : E n g + E n h ≤ E n k :=
    (ht n).pieceIntegral_add_le (hX' n) hg hh hk (fun x => ⟨hg1 x, hh1 x, hk1 x⟩) hle
  have hE' (n : ℕ) {h k : ℝ × M → ℝ} (hh : Continuous h) (hk : Continuous k)
      (hh1 : ∀ x, |h x| ≤ 1) (hk1 : ∀ x, |k x| ≤ 1) (hle : ∀ x, h x ≤ k x) : E n h ≤ E n k := by
    simpa [hE0] using hE n continuous_zero hh hk (by simp) hh1 hk1 (by simpa using hle)
  have hf2 (s : ℝ) (x : ℝ × M) : |f s x| ≤ 1 := by
    rw [abs_of_nonneg (hf0 s x)]
    exact hf1 s x
  refine ⟨fun n s => action (α' n) m + E n (f s), fun n s => ?_, fun n s t hst => ?_,
    fun χ a w hχ hwX hw => ⟨fun he => ?_, fun q hq hwq => ?_⟩⟩
  · have h1 := ((ht n).pieceIntegral_eq 1 1 1 contDiff_const (.of_forall fun _ => rfl)
      (.of_forall fun _ => rfl)).2
    have h2 : (fun x : ℝ × M => deriv (1 : ℝ → ℝ) x.1) = 0 := by
      ext x
      simp
    rw [h2, one_mul, one_mul] at h1
    change E n 1 = _ at h1
    have h3 := hE' n continuous_zero (hf s) (by simp) (hf2 s) (hf0 s)
    have h4 := hE' n (hf s) continuous_one (hf2 s) (by simp) (hf1 s)
    have h5 := hL n
    have h6 : 0 ≤ action (α' n) m := action_nonneg
    rw [hE0] at h3
    beta_reduce
    rw [abs_le]
    constructor <;> linarith
  · exact add_le_add_right (hE' n (hf s) (hf t) (hf2 s) (hf2 t) (hfm hst)) _
  · have h1 (h : ℝ × M → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
        (hh1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
        Tendsto (fun n => E (χ n) (h ∘ raise (-a n))) atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ := hhc.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
      have hr (n : ℕ) : Continuous (h ∘ raise (-a n)) := by
        have h2 : Continuous (raise (-a n) : ℝ × M → ℝ × M) :=
          (continuous_fst.add continuous_const).prodMk continuous_snd
        exact hh.comp h2
      have hr1 (n : ℕ) (x : ℝ × M) : |(h ∘ raise (-a n)) x| ≤ 1 := by
        rw [Function.comp_apply, abs_of_nonneg (hh1 _).1]
        exact (hh1 _).2
      have h1 := (he (|R| + 1)).sub (he (-|R|))
      rw [sub_zero] at h1
      refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
      · exact (hE0 _).symm.trans_le (hE' _ continuous_zero (hr n) (by simp) (hr1 n)
          fun x => (hh1 _).1)
      · have h2 := hE (χ n) (hr n) (hf (a n + -|R|)) (hf (a n + (|R| + 1))) (hr1 n) (hf2 _) (hf2 _)
          fun x => ?_
        · linarith
        · rw [Function.comp_apply]
          by_cases h0 : h (raise (-a n) x) = 0
          · rw [h0, zero_add]
            exact hfm (by linarith [abs_nonneg R]) x
          · have h3 := abs_le.1 ((hR _ (subset_tsupport h h0)).trans (le_abs_self R))
            simp only [raise] at h3
            have h4 : f (a n + -|R|) x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
            have h5 : f (a n + (|R| + 1)) x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
            rw [h4, h5, add_zero]
            exact (hh1 _).2
    refine (hwX.exists_eq_cylinderWeight_or hα hX).resolve_right ?_
    rintro ⟨ψ, hψ, h0, hψ0, hr⟩
    exact h0 (tamingDensity_eq_zero_of_tendsto hα hX (fun n => hX' (χ n)) (hlim.comp hχ)
      (fun n => ht (χ n)) (fun n => hL (χ n)) hw h1 hψ hψ0 hr)
  · have h1 := tendsto_pieceIntegral_of_cylinderWeight hα hX (fun n => hX' (χ n)) (hlim.comp hχ)
      (fun n => ht (χ n)) (fun n => hL (χ n)) hq (hwq ▸ hw)
      (u := fun s => deriv Real.smoothTransition (-s)) ((ContDiff.continuous_deriv (n := ∞)
        Real.smoothTransition.contDiff (by simp)).comp continuous_neg)
      (hasCompactSupport_deriv_smoothTransition.1.comp_homeomorph (Homeomorph.neg ℝ))
    rw [integral_neg_eq_self, hasCompactSupport_deriv_smoothTransition.2, mul_one] at h1
    simpa only [neg_sub, ← (ht _).action_add_pieceIntegral] using h1

end EmbeddedContact
