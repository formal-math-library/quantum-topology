/-
Kernels along segments of coefficients that start at long composite data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeNonneg
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositePieceUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials

/-!
# Kernels along segments from composite data

Solutions of long composites with value at most zero decay away from the two interpolations, so
along subsequences they converge to a solution of the first data followed by one of the reversed
data, both without kernel.  Near such a pair the equations of long necks are solvable, so the
solutions have value zero and no kernel.  Along a regular segment from such composite data to good
coefficients limits of the parametrised moduli spaces thus have one line of kernel, and solutions
without kernel have their parameter between `1/4` and `3/4` and value minus one.

## Main results

* `FarTopology.InstantonClosed.eventually_rigid_of_value_nonpos_composite`: value zero, no kernel.
* `FarTopology.InstantonClosed.eventually_line_composite`: one line along segments.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') {H : Homotopy P π P' π'} (hH : H.IsRegular)
  {K : Homotopy P' π' P π} (hKr : K.IsRegular) (d : OrientationData P π)
  (d' : OrientationData P' π') {f f' : Form M → ℝ} (hf : IsFlowPotentialPair H f f')
  (hf' : IsFlowPotentialPair K f' f) {δ : ℝ} (hδ : IsShift P π δ)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (a z : IrreducibleCriticalClass P π)

include hM hπ hπ' hH hKr d' hf hf' hδ

/-- Solutions of long composites with value at most zero have no kernel. -/
theorem eventually_kernel_eq_zero_of_value_nonpos_composite :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
            ∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨δ₁, hδ₁, C, hC⟩ := exists_decay_composite_of_value_nonpos H K d hπ hπ' hf.invariant
    hf.invariant' hf.one_le hf.one_le' hf.nonneg hf'.nonneg (a := a) (z := z)
    (U := fun T F => {u | ∃ g ∈ gaugeGroup M,
      IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u ∧
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0})
    (.of_forall fun _ _ _ _ _ h => h)
  by_contra hbad
  obtain ⟨T, hT, hb⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hbad).and_eventually (hC.and (eventually_ge_atTop (1 : ℝ))))
  simp only [not_forall, exists_prop] at hb
  choose hb hd hT1 using hb
  choose F hl hr g hg u hu hval v hv hv0 hne using hb
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hlim, hnear⟩ :=
    exists_subseq_composite_of_decay H K (T := T) (F := fun n _ => F n) (c := fun _ => 0)
      (α := d.rep a) (β := fun n => gaugeTransform e (g n) (d.rep z)) (A := u) hT1 hT hl hr
      (fun _ => rfl) (isConnection_rep d a)
      (fun n => by rw [funext (contractionGradient_zero H K (c := 0) rfl)]; exact hu n) hδ₁
      fun n => hd n _ (hl n) (hr n) _ ⟨g n, hg n, hu n, hval n⟩
  obtain ⟨b, h, k, A', hA, hA', rfl, rfl⟩ := exists_compositePair_of_limit H K d d' hf.invariant
    hf.nonneg hf'.nonneg hf.kernel_eq_zero hf'.kernel_eq_zero hf.one_le_of_reducible
    (fun n => hg (φ n)) (fun n => hval (φ n)) hη hγ hL hL' hlim
  obtain ⟨c, -, ρ, hρ, hsolv⟩ :=
    exists_radius_solvable_composite_of_isRegular H K d d' hM hδ hδ' hH hKr hA hA'
  obtain ⟨n, hn, hs⟩ :=
    ((hnear 0 [] ρ hρ).and ((hT.comp hφ.tendsto_atTop).eventually hsolv)).exists
  have hn' : ∀ t i x, ‖u (φ n) t i x - compositePath K d' b h L A' (T (φ n)) t i x‖ ≤ ρ :=
    fun t i x => hn t i x
  -- the kernel section solves the equation of the long neck
  obtain ⟨hη₁, hη₂, -, -⟩ := composite_coefficients H K (hT1 (φ n))
  have hFc := eq_compositeFrame H K (hl (φ n)) (hr (φ n))
  have hF := isSmoothFamily_compositeFrame H K (hl (φ n)) (hr (φ n)) (hT1 (φ n))
  set R := T (φ n) + 1
  have hR : 0 ≤ R := by simp only [R]; linarith [hT1 (φ n)]
  have hFe : ∀ t, R ≤ |t| → F (φ n) t = e := fun t ht =>
    compositeFrame_eq H K (hl (φ n)) (hr (φ n)) ht
  have hFl : ∀ t, t ≤ -R → F (φ n) t = F (φ n) (-R) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-R) (by rw [abs_neg, abs_of_nonneg hR])]
  have hFr : ∀ t, R ≤ t → F (φ n) t = F (φ n) R := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe R (le_abs_self R)]
  have hp : IsBddPairPath e fun t => (0, u (φ n) t) := by
    simpa using isBddPairPath_sub_of_ends (hu (φ n)).1 (hu (φ n)).2.1 (hu (φ n)).2.2.2.1
      (hu (φ n)).2.2.2.2 (isConnection_rep d a)
      (isConnection_gaugeTransform e (hg (φ n)) (isConnection_rep d z)) isConnection_trivial
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_movingPathTerm P P' (F (φ n)) hF _ _ hFl hFr hη₁ hη₂
    (hu (φ n)).1 hp
  have hD := isMovingOperator_pathLinearization P P' (F (φ n)) hF _ _
    (fun t D hD => concatGradient_eq_twoGradient H K (hT1 (φ n)) t hD) (hu (φ n)).1
  have hv' := hv (φ n)
  obtain ⟨w, x, y, -, hDw, hx, hy, hweak⟩ := exists_boundedPath_value hF hR hFl hFr hB hD
    (u := ⟨v (φ n), ⟨⟨hv'.1, hv'.2.1⟩, hv'.2.2.1⟩⟩) hv'
  have hw0 : w = 0 := Subtype.ext (hDw.symm.trans (hv0 (φ n)))
  have hy0 : y = 0 := BoundedContinuousFunction.ext fun t => by
    rw [hy, hw0, map_zero, Pi.zero_apply, Completion.coe_zero]
    rfl
  subst hy0
  simp only [hFc] at hB hweak
  have hx0 := (hs (hT1 (φ n)) _ (hu (φ n)).1 hn' B hB).1 x hweak
  refine hne (φ n) (congrArg Subtype.val (injective_pathPairFields (e := e) (F := F (φ n))
    (a₁ := ⟨v (φ n), ⟨⟨hv'.1, hv'.2.1⟩, hv'.2.2.1⟩⟩) (a₂ := (0 : smoothPaths M))
    (funext fun t => Completion.coe_injective _ ?_)))
  rw [← hx t, hx0, map_zero, Pi.zero_apply, Completion.coe_zero]
  rfl

/-- **Solutions of long composites with value at most zero have value zero and no kernel.** -/
theorem eventually_rigid_of_value_nonpos_composite :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧
              ∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0 := by
  filter_upwards [eventually_kernel_eq_zero_of_value_nonpos_composite hM hπ hπ' hH hKr d d' hf hf'
      hδ a z,
    eventually_pathValue_nonneg_composite_critical H K hπ
      hπ' hf.invariant hf.invariant' hf.one_le hf.one_le' hf.nonneg
      hf'.nonneg] with T hker hnn F hl hr g hg u hu hle
  exact ⟨le_antisymm hle (hnn F hl hr _ (rep_mem_criticalSet d a) _
      (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)) u hu),
    hker F hl hr g hg u hu hle⟩

include hadd

/-- **Along a regular segment from long composite data to good coefficients** limits of the
parametrised moduli space have one line of kernel, and solutions without kernel have their
parameter between `1/4` and `3/4` and value minus one. -/
theorem eventually_line_composite :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
      (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
      (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
      IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
      IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ L,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
          (gaugeTransform e g (d.rep z)) L →
        ∀ v : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z,
          (∀ j w i, TendstoUniformly
            (fun n (q : ℝ × M) => e.iteratedDeriv w
              (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
            (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) →
          ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
            parametrisedLinearization e (fun _ => F)
              (contractionGradient H K T fun r t => (σ (r, t)).1) r L τ₀ v₀ = 0 ∧
            ∀ τ, ∀ u ∈ sections e, parametrisedLinearization e (fun _ => F)
                (contractionGradient H K T fun r t => (σ (r, t)).1) r L τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ∧
      ∀ p ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z,
        p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ∃ g ∈ gaugeGroup M,
          IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) p.1) (d.rep a)
              (gaugeTransform e g (d.rep z)) p.2 ∧
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = -1 := by
  filter_upwards [eventually_rigid_of_value_nonpos_composite hM hπ hπ' hH hKr d d' hf hf' hδ a z,
      eventually_ge_atTop (1 : ℝ)] with T hrig hT
  intro F hF hl hr σ hσ hσ0 h₀ ρ h₁ hgood hreg
  have hFe : ∀ t, T + 1 ≤ |t| → F t = e := fun t ht => compositeFrame_eq H K hl hr ht
  have hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ t, deriv (fun s => σ (s, t)) r = 0 := fun r _ hr' t => by
    rcases le_or_gt r (1 / 4) with h | h
    · exact deriv_eq_zero_of_eventuallyEq_const (uniqueDiffOn_Iic (1 / 4 : ℝ) r h) h
        (eventually_nhdsWithin_of_forall fun s hs => (h₀ s hs t).trans (h₀ r h t).symm)
    · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr' ⟨h, h'⟩
      exact deriv_eq_zero_of_eventuallyEq_const (uniqueDiffOn_Ici (3 / 4 : ℝ) r h') h'
        (eventually_nhdsWithin_of_forall fun s hs => (h₁ s hs t).trans (h₁ r h' t).symm)
  refine ⟨exists_line_of_tendstoUniformly_segment hF.smooth hT hσ (fun _ _ _ => rfl) hσ0 hFe hδ
    hM hπ.1 hadd hreg hrest hf.invariant fun r _ hr' g hg B hB hle => ?_, fun p hp => ?_⟩
  · rcases le_or_gt r (1 / 4) with h | h
    · have hG : contractionGradient H K T (fun r t => (σ (r, t)).1) r = concatGradient H K T := by
        rw [contractionGradient_congr H K (r := r) (r₀ := 0)
          (by rw [contractionStep_of_le h, contractionStep_of_le (by norm_num)])
          (funext fun t => by simp only [h₀ r h t, h₀ 0 (by norm_num) t])]
        exact funext fun t => contractionGradient_zero H K
          (funext fun t => by simp only [h₀ 0 (by norm_num) t]; rfl) t
      rw [hG] at hB ⊢
      exact hrig F hl hr g hg B hB hle
    · have h' : (3 / 4 : ℝ) ≤ r := not_lt.1 fun h' => hr' ⟨h, h'⟩
      have hG : IsGoodPath P π f F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) :=
        hgood.congr_gradient fun t X hX =>
          (contractionGradient_of_ge H K h' (fun i => by rw [h₁ r h' t]) hX).symm
      have hz := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)
      have h0 := le_antisymm hle (hG.nonneg _ (rep_mem_criticalSet d a) _ hz B hB)
      exact ⟨h0, hG.rigid _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _ hz
        (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg) B hB h0⟩
  · obtain ⟨hp1, g, hg, hsol, hinj⟩ := hp
    obtain ⟨hmid, hval⟩ := mem_Ioo_and_pathValue_eq_neg_one hF.smooth hT hσ (fun _ _ _ => rfl) hσ0
      hFe hsol hδ hM hπ.1 hadd ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hreg hrest hp1 hinj
    exact ⟨hmid, g, hg, hsol, hval⟩

end FarTopology.InstantonClosed

end
