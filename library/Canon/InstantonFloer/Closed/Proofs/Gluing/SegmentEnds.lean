/-
The compactness of one moduli space along a regular segment of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSign

/-!
# The compactness along regular segments

Between good coefficients at constant data, and from long composite data to good coefficients,
solutions of value at most zero where the segment rests have value zero and no kernel.  So
sequences of points of a moduli space decay about at most two centres, and their limits have one
line of kernel.

## Main results

* `FarTopology.InstantonClosed.good_segment_constantData`,
  `FarTopology.InstantonClosed.eventually_good_segment_composite`: where the segments rest.
* `FarTopology.InstantonClosed.decay_and_line_segment`: the decay and the lines of kernel.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] in
/-- **Where a segment between good coefficients rests**, solutions of value at most zero have value
zero and no kernel. -/
theorem good_segment_constantData {f : Form M → ℝ} {C : Homotopy P π P π}
    (hC : ∀ t, C.coeff t = 0) {T : ℝ} {σ : ℝ × ℝ → P.Element} {ρ ρ' : ℝ → P.Element}
    (h₀ : ∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) (h₁ : ∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t)
    (hg : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hg' : IsGoodPath P π f F fun t => P.gradient (π + ρ' t)) (d : OrientationData P π) :
    ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ a z, ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient C C T (fun r t => (σ (r, t)).1) r) (d.rep a)
          (gaugeTransform e g (d.rep z)) B →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
            pathLinearization e F (contractionGradient C C T (fun r t => (σ (r, t)).1) r) B u = 0 →
              u = 0 := by
  intro r _ hr a z g hgg B hB hle
  have hgood : IsGoodPath P π f F fun t => P.gradient (π + σ (r, t)) := by
    rcases le_or_gt r (1 / 4) with h | h
    · simpa only [h₀ r h] using hg
    · simpa only [h₁ r (not_lt.1 fun h' => hr ⟨h, h'⟩)] using hg'
  exact good_of_isGoodPath_constantData (c := fun r t => (σ (r, t)).1) (ρ := σ)
    (fun _ _ _ => rfl) hC hgood _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P π hgg (rep_mem_criticalSet d z))
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hgg) B hB hle

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) {δ : ℝ}
  (hδ : IsShift P π δ) {f : Form M → ℝ}

include hM hπ hδ in
/-- **Where a segment from long composite data to good coefficients rests**, solutions of value at
most zero have value zero and no kernel. -/
theorem eventually_good_segment_composite (hπ' : IsAdmissible P' π') {H : Homotopy P π P' π'}
    (hH : H.IsRegular) {K : Homotopy P' π' P π} (hK : K.IsRegular) (d : OrientationData P π)
    (d' : OrientationData P' π') {f' : Form M → ℝ} (hf : IsFlowPotentialPair H f f')
    (hf' : IsFlowPotentialPair K f' f) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ a z, ∀ g ∈ gaugeGroup M, ∀ B,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
            (gaugeTransform e g (d.rep z)) B →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
              pathLinearization e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) B u
                  = 0 → u = 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have hrig := eventually_all.2 fun a : IrreducibleCriticalClass P π => eventually_all.2 fun z =>
    eventually_rigid_of_value_nonpos_composite hM hπ hπ' hH hK d d' hf hf' hδ a z
  filter_upwards [hrig] with T hrig
  intro F hl hr σ h₀ ρ h₁ hgood r _ hr' a z g hg B hB hle
  rcases le_or_gt r (1 / 4) with h | h
  · have hG : contractionGradient H K T (fun r t => (σ (r, t)).1) r = concatGradient H K T := by
      rw [contractionGradient_congr H K (r := r) (r₀ := 0)
        (by rw [contractionStep_of_le h, contractionStep_of_le (by norm_num)])
        (funext fun t => by simp only [h₀ r h t, h₀ 0 (by norm_num) t])]
      exact funext fun t => contractionGradient_zero H K
        (funext fun t => by simp only [h₀ 0 (by norm_num) t]; rfl) t
    rw [hG] at hB ⊢
    exact hrig a z F hl hr g hg B hB hle
  · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr' ⟨h, h'⟩
    have hG : IsGoodPath P π f F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) :=
      hgood.congr_gradient fun t X hX =>
        (contractionGradient_of_ge H K h' (fun i => by rw [h₁ r h' t]) hX).symm
    have hz := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)
    have h0 := le_antisymm hle (hG.nonneg _ (rep_mem_criticalSet d a) _ hz B hB)
    exact ⟨h0, hG.rigid _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _ hz
      (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg) B hB h0⟩

variable {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} (hT : 1 ≤ T)
  (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {σ : ℝ × ℝ → P.Element}
  (hσ : ContDiff ℝ ∞ σ) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))

include hM hπ hδ hT hF hFe hσ hσout hreg hinv hadd hrest hleast in
/-- **The compactness of one moduli space along a regular segment**: subsequences decay about at
most two centres and limits have one line of kernel. -/
theorem decay_and_line_segment (d : OrientationData P π) (a z : IrreducibleCriticalClass P π)
    (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ a z, ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
          (gaugeTransform e g (d.rep z)) B →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
            pathLinearization e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) B u = 0 →
              u = 0) :
    (∀ u : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z,
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ((∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
          ∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)))) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
        (gaugeTransform e g (d.rep z)) L →
      ∀ v : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z,
        Tendsto (fun n => (v n).1.1) atTop (𝓝 r) →
        (∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w
            (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
          (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
        ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e (fun _ => F)
            (contractionGradient H K T fun r t => (σ (r, t)).1) r L τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e, parametrisedLinearization e (fun _ => F)
              (contractionGradient H K T fun r t => (σ (r, t)).1) r L τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀ :=
  ⟨fun u _ _ _ => exists_subseq_decay_segment hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hδ hM
      hπ hadd hinv (one_le_value_of_isAdmissible hπ hδ hadd) hreg hrest
      hleast u,
    fun r hr g hg L hL v _ => exists_line_of_tendstoUniformly_segment hF.smooth hT hσ
      (fun _ _ _ => rfl) hσout hFe hδ hM hπ.1 hadd hreg hrest hinv
      (fun r hr hmid => hgood r hr hmid a z) r hr g hg L hL v⟩

end FarTopology.InstantonClosed

end
