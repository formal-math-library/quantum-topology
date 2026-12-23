/-
Finitely many exceptional solutions along a regular segment at fixed frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionSliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLeast
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleValue

/-!
# Finitely many exceptional solutions along a segment

Along a regular contraction at fixed frames a solution without kernel with the parameter has
value minus one, and where the contraction rests no value is negative.  So limits of exceptional
solutions lie strictly between `1/4` and `3/4`, are transversely cut out without kernel with the
parameter and so are isolated.  Hence there are finitely many exceptional solutions.

## Main results

* `FarTopology.InstantonClosed.eventually_eq_of_segment_limit`: a limit without kernel is isolated.
* `FarTopology.InstantonClosed.finite_exceptionalSolutions_segment`: finitely many.
* `FarTopology.InstantonClosed.exists_flowPotential_companion`: a potential of the other data.
* `FarTopology.InstantonClosed.finite_exceptionalSolutions_constantData`,
  `FarTopology.InstantonClosed.eventually_finite_exceptionalSolutions_composite`: those between
  good coefficients, and from long composite data to good coefficients.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- A segment in the middle of the interval, held fixed outside it, moves by its velocity up to
the square of the change, when it does so inside. -/
theorem norm_slice_clamp_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {v : X} {r₀ B s : ℝ} (hr₀ : r₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, ‖f r‖ ≤ B) (hv : ‖v‖ ≤ B)
    (hin : r₀ + s ∈ Icc (0 : ℝ) 1 → ‖f (r₀ + s) - f r₀ - s • v‖ ≤ B * |s| ^ 2) :
    ‖f (max 0 (min 1 (r₀ + s))) - f (max 0 (min 1 r₀)) - s • v‖ ≤ (48 * B) * |s| ^ 2 := by
  have h0 : r₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hc : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [min_eq_right h0.2, max_eq_right h0.1]
  by_cases hrs : r₀ + s ∈ Icc (0 : ℝ) 1
  · rw [min_eq_right hrs.2, max_eq_right hrs.1]
    nlinarith [hin hrs, sq_nonneg |s|]
  have h4 : 1 / 4 ≤ |s| := by
    rcases not_and_or.1 hrs with h | h <;> rw [not_le] at h
    · linarith [hr₀.1, neg_le_abs s]
    · linarith [hr₀.2, le_abs_self s]
  have h3 : ‖f (max 0 (min 1 (r₀ + s))) - f r₀ - s • v‖ ≤ B + B + |s| * B :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hf _ (hc _)) (hf _ h0)))
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hv (abs_nonneg s))))
  nlinarith [mul_nonneg hB (mul_nonneg (sub_nonneg.2 h4) (abs_nonneg s)),
    mul_nonneg hB (sub_nonneg.2 h4)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Segments of two families near a parameter in the middle, as one bounded segment of their sum
that moves by the velocity up to the square of the change. -/
theorem exists_clampedSegment {Φ : ℝ × ℝ → P.Element} {Φ' : ℝ × ℝ → P'.Element}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ContDiff ℝ ∞ Φ') {R : ℝ}
    (hfar : ∀ r t, R < |t| → Φ (r, t) = π) (hfar' : ∀ r t, R < |t| → Φ' (r, t) = 0) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ N, 0 ≤ N ∧ ∃ σ : ℝ → ℝ → (sumFamily P (movedFamily e P')).Element,
      (∀ r, Continuous (σ r)) ∧ (∀ r t, (sumFamily P (movedFamily e P')).norm (σ r t) ≤ N) ∧
      (∀ r t, σ r t = sumElement (Φ (max 0 (min 1 r), t))
        (movedElement e (Φ' (max 0 (min 1 r), t)))) ∧
      Continuous (fun t => sumElement (fderiv ℝ Φ (r₀, t) (1, 0))
        (movedElement e (fderiv ℝ Φ' (r₀, t) (1, 0)))) ∧
      (∀ t, (sumFamily P (movedFamily e P')).norm (sumElement (fderiv ℝ Φ (r₀, t) (1, 0))
        (movedElement e (fderiv ℝ Φ' (r₀, t) (1, 0)))) ≤ N) ∧
      (∀ t, R < |t| → sumElement (fderiv ℝ Φ (r₀, t) (1, 0))
        (movedElement e (fderiv ℝ Φ' (r₀, t) (1, 0))) = 0) ∧
      ∀ s, |s| ≤ 1 → ∀ t, (sumFamily P (movedFamily e P')).norm (σ (r₀ + s) t - σ r₀ t -
        s • sumElement (fderiv ℝ Φ (r₀, t) (1, 0))
          (movedElement e (fderiv ℝ Φ' (r₀, t) (1, 0)))) ≤ (48 * N) * |s| ^ 2 := by
  obtain ⟨N, hN0, hN⟩ := exists_norm_slice_sub_le hΦ hfar
  obtain ⟨N', hN0', hN'⟩ := exists_norm_slice_sub_le hΦ' hfar'
  have hr₀' : r₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hc : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨N + N', add_nonneg hN0 hN0', fun r t => sumElement (Φ (max 0 (min 1 r), t))
    (movedElement e (Φ' (max 0 (min 1 r), t))), fun r => continuous_sumElement_moved
      (hΦ.continuous.comp (Continuous.prodMk_right _))
      (hΦ'.continuous.comp (Continuous.prodMk_right _)),
    fun r t => (norm_sumElement_moved _ _).trans_le
      (add_le_add (hN _ (hc r) t).1 (hN' _ (hc r) t).1),
    fun _ _ => rfl,
    continuous_sumElement_moved
      (((hΦ.continuous_fderiv (by simp)).comp (Continuous.prodMk_right r₀)).clm_apply
        continuous_const)
      (((hΦ'.continuous_fderiv (by simp)).comp (Continuous.prodMk_right r₀)).clm_apply
        continuous_const),
    fun t => (norm_sumElement_moved _ _).trans_le
      (add_le_add (hN _ hr₀' t).2.1 (hN' _ hr₀' t).2.1), fun t ht => ?_, fun s _ t => ?_⟩
  · rw [(hN r₀ hr₀' t).2.2.1 ht, (hN' r₀ hr₀' t).2.2.1 ht]
    refine Subtype.ext (funext fun i => ?_)
    show Sum.elim (0 : P.Element).1 (0 : P'.Element).1 (sumIndex i) = (0 : ℝ)
    cases sumIndex i <;> rfl
  · rw [← sumElement_moved_smul, sumElement_sub, sumElement_sub]
    refine (norm_sumElement_moved (e := e)
      (Φ (max 0 (min 1 (r₀ + s)), t) - Φ (max 0 (min 1 r₀), t) - s • fderiv ℝ Φ (r₀, t) (1, 0))
      (Φ' (max 0 (min 1 (r₀ + s)), t) - Φ' (max 0 (min 1 r₀), t) -
        s • fderiv ℝ Φ' (r₀, t) (1, 0))).trans_le ?_
    refine (add_le_add
      (norm_slice_clamp_sub_le (f := fun r => Φ (r, t)) hr₀ hN0 (fun r hr => (hN r hr t).1)
        (hN _ hr₀' t).2.1 ((hN _ hr₀' t).2.2.2 s))
      (norm_slice_clamp_sub_le (f := fun r => Φ' (r, t)) hr₀ hN0' (fun r hr => (hN' r hr t).1)
        (hN' _ hr₀' t).2.1 ((hN' _ hr₀' t).2.2.2 s))).trans_eq (by ring)

include hF hT hρ hc hρout hFe hδ hM

/-- **A solution that is cut out without kernel with the parameter is isolated** along the
contraction at fixed frames, among solutions from the same start with uniformly decaying jets. -/
theorem eventually_eq_of_segment_limit {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    {α β : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) {L : ℝ → Form M}
    (hL : IsPathSolution e F (contractionGradient H K T c r₀) α β L)
    (hreg : IsRegularPair H K T c (fun _ => F) (r₀, L))
    (hinj : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r₀ L τ u = 0 →
        τ = 0 ∧ u = 0)
    {r : ℕ → ℝ} {A : ℕ → ℝ → Form M} {γ : ℕ → Form M} (hr : Tendsto r atTop (𝓝 r₀))
    (hA : ∀ n, IsPathSolution e F (contractionGradient H K T c (r n)) α (γ n) (A n))
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, r n = r₀ ∧ A n = L := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hρ hc hρout
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 r₀ :=
    Icc_mem_nhds (by linarith [hr₀.1]) (by linarith [hr₀.2])
  have hr₀' := mem_of_mem_nhds hI
  obtain ⟨N, hN0, σ, hσ, hσN, hσin, hηc, hηN, hηw, hηd⟩ :=
    exists_clampedSegment (e := e) hΦ hΦ' (fun r t ht => (hfar r t ht).1)
      (fun r t ht => (hfar r t ht).2) hr₀
  have hc01 : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hid : ∀ r ∈ Icc (0 : ℝ) 1, max 0 (min 1 r) = r := fun r hr => by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  let G : ℝ → ℝ → Form M → Form M := fun r => contractionGradient H K T c (max 0 (min 1 r))
  have hGr₀ : G r₀ = contractionGradient H K T c r₀ := by simp only [G, hid r₀ hr₀']
  have hGσ : ∀ r t B, IsConnection B →
      G r t B = (sumFamily P (movedFamily e P')).gradient (σ r t) B := fun r t B hB => by
    rw [hσin r t]
    exact (hG _ t B hB).trans (gradient_sumElement_moved _ _ hB).symm
  -- the data along the limit
  obtain ⟨K₁, hK₁, hD⟩ :=
    exists_isSliceData_contraction (H := H) (K := K) hF hT hρ hc hρout hFe
  obtain ⟨C, hC, hCb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := T + 1))
    fun t ht => hρout r₀ t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h)))
      : HasCompactSupport fun t => ρ (r₀, t)).exists_bound_of_continuous
        (hρ.continuous.comp (by fun_prop))
  have hirr : ∀ t, IsIrreducible (F t) (L t) :=
    isIrreducible_of_contraction_start (F := fun _ => F) hF hFe
      (fun t => funext (hc r₀ t)) hB hα.1.1 hβ.1.1 hα.2 hL
  obtain ⟨κ, hκ, ε, hε, hκd⟩ := exists_mul_norm_le_frameGauge_path (f := e) (f' := e) hF hC
    (fun t x a k => (hCb t x a k).2.1)
    ((eventually_le_atBot (-(T + 1))).mono fun t ht => hFe t ((by linarith : T + 1 ≤ -t).trans
      (neg_le_abs t)))
    ((eventually_ge_atTop (T + 1)).mono fun t ht => hFe t (ht.trans (le_abs_self t)))
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ hα.1.1 hβ.1.1 hirr hα.2 hβ.2
  have hfar' : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π ∧ Φ' (r, t) = 0 := fun r t ht =>
    hfar r t (by linarith)
  have key : ∀ G₀, G₀ = contractionGradient H K T c r₀ → ∀ (hD₀ : IsSliceData e F G₀ K₁)
      (hL₀ : IsPathSolution e F G₀ α β L),
      (∃ c, 0 ≤ c ∧ HasTestAdjoint hD₀ hL₀.1 0 c) ∧
      ∃ (u₀ u₀' : ℝ → formFields e) (c₀ : ℝ), (∀ t, HasDerivAt u₀ (u₀' t) t) ∧
        (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD₀.smooth hD₀.slope t (hL₀.1 t) x⟫ = 0) ∧
        (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hL₀.1 t) ψ⟫ = 0) ∧
        Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) ∧
        ∫ t in -(T + 2)..(T + 2), ⟪u₀ t, segmentColumn (F := F) hL₀.1 (fun t =>
          sumElement (fderiv ℝ Φ (r₀, t) (1, 0))
            (movedElement e (fderiv ℝ Φ' (r₀, t) (1, 0)))) t⟫ = 1 := by
    rintro _ rfl hD₀ hL₀
    exact exists_segmentAdjoint hF hΦ (fun r t ht => (hfar' r t ht).1) hΦ'
      (fun r t ht => (hfar' r t ht).2) hG (by linarith) (fun t ht => hFe t (by linarith)) hδ hα hβ
      hM hL₀ hreg hinj hD₀
  have hL₀ : IsPathSolution e F (G r₀) α β L := hGr₀.symm ▸ hL
  have hDG : IsSliceData e F (G r₀) K₁ := hGr₀.symm ▸ hD r₀ hr₀'
  obtain ⟨hadj, u₀, u₀', c₀, h1, h2, h3, h4, h5, h6⟩ := key (G r₀) hGr₀ hDG hL₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hr.eventually hI)
  have hshift : Tendsto (fun n : ℕ => n₀ + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id
  obtain ⟨δ', hδ', C', hC'⟩ := hdec
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_eq_of_segment_jets
    (G := G) (σ := σ) (lo := -(T + 2)) (hi := T + 2) (R := T + 2) (r₀ := r₀) (L := L)
    (r := fun n => r (n₀ + n)) (A := fun n => A (n₀ + n)) hF (fun t ht => hFe t (by linarith))
    hGσ hσ hN0 hσN hηc hηN (fun t ht => hηw t (by
      by_contra h
      exact ht ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩))
    (by linarith) (by positivity : (0 : ℝ) ≤ 48 * N) hηd hL₀ (hr.comp hshift)
    (fun n => by
      simpa only [G, hid _ (hn₀ _ (Nat.le_add_right n₀ n))] using hA (n₀ + n))
    hK₁ hDG hκ (fun t ψ => hκd t (L t) (hL.1 t) (fun a x => by simpa using hε.le) ψ) hadj
    ⟨u₀, u₀', c₀, h1, h2, h3, h4, h5, by simpa only [min_self, max_self] using h6⟩
    ⟨δ', hδ', C', fun n => hC' _⟩
    fun j w i u hu => hshift.eventually (huni j w i u hu))
  refine eventually_atTop.2 ⟨n₀ + n₁, fun n hn => ?_⟩
  have h := hn₁ (n - n₀) (by omega)
  simp only [Nat.add_sub_cancel' (show n₀ ≤ n by omega), Prod.ext_iff] at h
  exact h

variable (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))

include hπ hadd hinv hone hreg hrest hleast

/-- **Finitely many exceptional solutions along a regular contraction at fixed frames**, when
solutions of value at most zero where it rests have value zero. -/
theorem finite_exceptionalSolutions_segment {d : OrientationData P π}
    {a z : IrreducibleCriticalClass P π}
    (hzero : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
          B →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0) :
    (exceptionalSolutions H K T c (fun _ => F) d a z).Finite := by
  have hFs : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.2) p.2 i j := fun i j => by
    have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
      ContMDiff.prodMk (f := fun p : (ℝ × ℝ) × M => p.1.2) (g := Prod.snd)
        (contDiff_snd.comp_contMDiff contMDiff_fst) contMDiff_snd
    have h' := (hF i j).comp h
    simp only [Function.comp_def] at h'
    exact h'
  have ha : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hz : ∀ {g}, g ∈ gaugeGroup M → gaugeTransform e g (d.rep z) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e g (d.rep z)) := fun hg =>
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩
  refine not_infinite.1 fun hinf => ?_
  set p : ℕ → ℝ × (ℝ → Form M) := fun n => (hinf.natEmbedding _ n).1
  have hp : ∀ n, p n ∈ exceptionalSolutions H K T c (fun _ => F) d a z := fun n =>
    (hinf.natEmbedding _ n).2
  have hinj : Function.Injective p := Subtype.val_injective.comp (hinf.natEmbedding _).injective
  choose g hg hsol hker using fun n => (hp n).2
  have hval := fun n => mem_Ioo_and_pathValue_eq_neg_one hF hT hρ hc hρout hFe (hsol n) hδ hM
    hπ.1 hadd ha (hz (hg n)) hreg hrest (hp n).1 (hker n)
  obtain ⟨φ, hφ, δ', hδ', C, hC⟩ := exists_subseq_decay_exceptional_segment hF hT hρ hc hρout
    hFe hδ hM hπ hadd hinv hone hreg hrest hleast hp
  obtain ⟨r₀, hr₀, θ, hθ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (hval (φ n)).1
  obtain ⟨ψ, L, γ, hψ, hγ, hL, hend, huni⟩ := exists_subseq_isPathSolution_of_decay H K
    (F := fun _ => F) hFs hρ.continuous hc hlim (isConnection_rep d a)
    (fun n => hsol (φ (θ n))) hδ' fun n => hC (θ n)
  obtain ⟨g₀, hg₀, rfl⟩ :=
    exists_gauge_eq_of_tendstoUniformly (isConnection_rep d z) (fun n => hg _) hγ hend
  obtain ⟨ε, hε, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨n₀, hn₀⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hend i) ε hε).exists
  have hv : pathValue P π f (d.rep a) (gaugeTransform e g₀ (d.rep z)) = -1 := by
    have hz' := rep_mem_criticalSet d z
    rw [← (hval (φ (θ (ψ n₀)))).2, pathValue, pathValue, hinv g₀ hg₀ _ hz'.1,
      hinv _ (hg _) _ hz'.1, heq _ hz' _ hg₀ _ (hg _) fun i x => by
        rw [← dist_eq_norm]
        exact (hn₀ i x).le]
  have hmid : r₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    by_contra hmid
    have h := hzero r₀ ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩ hmid g₀ hg₀ L hL (by linarith)
    linarith
  have hpair := isRegularPair_contraction hF hρ hc hρout hFe hL ha (hz hg₀) hreg hmid
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_eq_of_segment_limit hF hT hρ hc hρout hFe hδ
    hM hmid ha (hz hg₀) hL hpair
    ((parameterKernel_contraction_value hF hT hρ hc hρout hFe hL hδ hM hπ.1 hadd ha (hz hg₀)
      hpair).2.1.2 hv)
    (r := fun n => (p (φ (θ (ψ n)))).1) (A := fun n => (p (φ (θ (ψ n)))).2)
    (hlim.comp hψ.tendsto_atTop) (fun n => hsol _) ⟨δ', hδ', C, fun n => hC _⟩ huni)
  have h₀ : ∀ n, N ≤ n → p (φ (θ (ψ n))) = (r₀, L) := fun n hn => Prod.ext (hN n hn).1 (hN n hn).2
  exact (hψ N.lt_succ_self).ne
    (hθ.injective (hφ.injective (hinj ((h₀ N le_rfl).trans (h₀ _ N.le_succ).symm))))

omit hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg hrest hleast

/-- Coefficients that rest near both ends of the interval do not move there. -/
theorem deriv_eq_zero_of_rest {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : ℝ × ℝ → X} {η η' : ℝ → X} (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = η t)
    (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = η' t) {r : ℝ} (hr : r ∉ Ioo (1 / 4 : ℝ) (3 / 4))
    (t : ℝ) : deriv (fun s => σ (s, t)) r = 0 := by
  rcases le_or_gt r (1 / 4) with h | h
  · exact deriv_eq_zero_of_eventuallyEq_const (uniqueDiffOn_Iic (1 / 4 : ℝ) r h) h
      (eventually_nhdsWithin_of_forall fun s hs => (h₀ s hs t).trans (h₀ r h t).symm)
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr ⟨h, h'⟩
    exact deriv_eq_zero_of_eventuallyEq_const (uniqueDiffOn_Ici (3 / 4 : ℝ) r h') h'
      (eventually_nhdsWithin_of_forall fun s hs => (h₁ s hs t).trans (h₁ r h' t).symm)

/-- **A potential of the other data** that makes, with a given potential of the flow, one pair for
regular data there and back. -/
theorem exists_flowPotential_companion (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') {H : Homotopy P π P' π'} (hH : H.IsRegular)
    {K : Homotopy P' π' P π} (hK : K.IsRegular) {δ : ℝ} (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) :
    ∃ f' : Form M → ℝ, IsFlowPotentialPair H f f' ∧ IsFlowPotentialPair K f' f := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨g, g', -, hinv', -, hadd', -⟩ :=
    exists_normalised_potentials (P := P) (π := π) (P' := P') (π' := π') δ δ'
  set k := f 0 + 8 * perturbedChernSimons P π 0 - (g' 0 + 8 * perturbedChernSimons P' π' 0)
  have hnorm : f 0 + 8 * perturbedChernSimons P π 0 =
      (g' 0 + k) + 8 * perturbedChernSimons P' π' 0 := by simp only [k]; ring
  have hinv'' : ∀ u ∈ gaugeGroup M, ∀ X, IsConnection X →
      g' (gaugeTransform e' u X) + k = g' X + k := fun u hu X hX => by rw [hinv' u hu X hX]
  have hadd'' : ∀ A A' D (n : ℤ), IsPath A A' D →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (D t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') =
          (g' A' + k) - (g' A + k) := fun A A' D n hD hn => by
    rw [hadd' A A' D n hD hn]; ring
  exact ⟨fun X => g' X + k, isFlowPotentialPair_of_normalised hM hπ hπ' hH hδ hδ' hinv hinv''
      hadd hadd'' hnorm
      (values_with_reducible_end H hM hH hπ hπ' δ δ' hδ hδ' f _ hadd hadd'' hnorm),
    isFlowPotentialPair_of_normalised hM hπ' hπ hK hδ' hδ hinv'' hinv hadd'' hadd hnorm.symm
      (values_with_reducible_end K hM hK hπ' hπ δ' δ hδ' hδ _ f hadd'' hadd hnorm.symm)⟩

include hM hδ hadd hinv

/-- **Between good coefficients at constant data** there are finitely many exceptional
solutions. -/
theorem finite_exceptionalSolutions_constantData (hπ : IsAdmissible P π) {C : Homotopy P π P π}
    (hC : ∀ t, C.coeff t = 0) {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element}
    (hσ : ContDiff ℝ ∞ σ) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) {η η' : ℝ → P.Element}
    (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = η t) (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = η' t)
    (hg : IsGoodPath P π f F fun t => P.gradient (π + η t))
    (hg' : IsGoodPath P π f F fun t => P.gradient (π + η' t))
    (hreg : IsRegularContraction C C T (fun r t => (σ (r, t)).1) fun _ => F)
    (d : OrientationData P π) (a z : IrreducibleCriticalClass P π) :
    (exceptionalSolutions C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a z).Finite := by
  refine finite_exceptionalSolutions_segment (f := f) hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe
    hδ hM hπ hadd hinv (one_le_value_of_isAdmissible hπ hδ hadd) hreg
    (fun r _ hr => deriv_eq_zero_of_rest h₀ h₁ hr)
    (neg_one_le_value_segment_constantData hM hπ hδ hinv hadd hC hT hF hFe hσ hσout h₀ h₁ hg hg'
      hreg)
    fun r _ hr g hgg B hB hle => ?_
  have hgood : IsGoodPath P π f F fun t => P.gradient (π + σ (r, t)) := by
    rcases le_or_gt r (1 / 4) with h | h
    · simpa only [h₀ r h] using hg
    · simpa only [h₁ r (not_lt.1 fun h' => hr ⟨h, h'⟩)] using hg'
  exact (good_of_isGoodPath_constantData (c := fun r t => (σ (r, t)).1) (ρ := σ)
    (fun _ _ _ => rfl) hC hgood _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P π hgg (rep_mem_criticalSet d z))
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hgg) B hB hle).1

/-- **From long composite data to good coefficients** there are finitely many exceptional
solutions. -/
theorem eventually_finite_exceptionalSolutions_composite (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') {H : Homotopy P π P' π'} (hH : H.IsRegular)
    {K : Homotopy P' π' P π} (hK : K.IsRegular) (d : OrientationData P π)
    (d' : OrientationData P' π') :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ η : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = η t) →
      IsGoodPath P π f F (fun t => P.gradient (π + η t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      ∀ a z, (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z).Finite := by
  obtain ⟨f', hf, hf'⟩ := exists_flowPotential_companion hM hπ hπ' hH hK hδ hinv hadd
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have hrig := eventually_all.2 fun a : IrreducibleCriticalClass P π => eventually_all.2 fun z =>
    eventually_rigid_of_value_nonpos_composite hM hπ hπ' hH hK d d' hf hf' hδ a z
  filter_upwards [hrig, eventually_neg_one_le_value_segment_composite hM hπ hδ hinv hadd H K
      hπ' hf.invariant' hf.one_le hf.one_le' hf.nonneg hf'.nonneg,
    eventually_ge_atTop (1 : ℝ)] with T hrig hleast hT
  intro F hF hl hr σ hσ hσ0 h₀ η h₁ hgood hreg a z
  refine finite_exceptionalSolutions_segment (f := f) hF.smooth hT hσ (fun _ _ _ => rfl) hσ0
    (fun t ht => compositeFrame_eq H K hl hr ht) hδ hM hπ hadd hinv
    hf.one_le hreg (fun r _ hr' => deriv_eq_zero_of_rest (η := fun _ => 0) h₀ h₁ hr')
    (hleast F hF hl hr σ hσ hσ0 h₀ η h₁ hgood hreg) fun r _ hr' g hg B hB hle => ?_
  rcases le_or_gt r (1 / 4) with h | h
  · have hG : contractionGradient H K T (fun r t => (σ (r, t)).1) r = concatGradient H K T := by
      rw [contractionGradient_congr H K (r := r) (r₀ := 0)
        (by rw [contractionStep_of_le h, contractionStep_of_le (by norm_num)])
        (funext fun t => by simp only [h₀ r h t, h₀ 0 (by norm_num) t])]
      exact funext fun t => contractionGradient_zero H K
        (funext fun t => by simp only [h₀ 0 (by norm_num) t]; rfl) t
    rw [hG] at hB
    exact (hrig a z F hl hr g hg B hB hle).1
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr' ⟨h, h'⟩
    have hG : IsGoodPath P π f F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) :=
      hgood.congr_gradient fun t X hX =>
        (contractionGradient_of_ge H K h' (fun i => by rw [h₁ r h' t]) hX).symm
    exact le_antisymm hle (hG.nonneg _ (rep_mem_criticalSet d a) _
      (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)) B hB)

end FarTopology.InstantonClosed

end
