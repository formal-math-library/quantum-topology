/-
The flows of one interaction between small parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.ClassicalLimit
import Canon.Lemmas.FurtherTheory.BV.FlowLaws

/-!
# The flows between small parametrices

The flows that take one interaction from a member of a sequence of parametrices that tends to zero
to another have convergent parts of order zero in `ħ` when the first member tends to zero and the
second does so or is constant.  When both tend to zero the limit is the interaction.

## Main results

* `BVTheory.TendsToZero.exists_tendsto_isRGFlow`: the convergence.
* `BVTheory.TendsToZero.tendsto_isRGFlow`: the limit when both members tend to zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The flow with the zero kernel is constant. -/
theorem IsInteraction.isRGFlow_zero {E : FieldBundle n M} {A : Series E} (hA : IsInteraction A) :
    IsRGFlow 0 A A := by
  refine ⟨fun _ => A, rfl, rfl, fun _ => hA, fun i m _ w _ t => ?_⟩
  have h₁ : hbarShift (fun _ => contract (0 : Kernel E 2)) A i m w = 0 := by
    rcases i with _ | i
    · rfl
    · show contract (0 : Kernel E 2) (A i (2 + m)) w = 0
      simpa using contract_smul_kernel 0 (0 : Kernel E 2) (hA.isDistribution i (2 + m)) w
  have h₂ : seriesCross (0 : Kernel E 2) A A i m w = 0 := by
    simpa using seriesCross_smul_kernel 0 (0 : Kernel E 2) hA.isDistribution hA.isDistribution i m w
  simpa [h₁, h₂] using hasDerivAt_const t (A i m w)

/-- A smoothly convergent sequence converges along indices that tend to infinity. -/
theorem TendstoSmoothly.comp_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℕ → M → V} {v : M → V} (h : TendstoSmoothly (𝓡 n) u v) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) : TendstoSmoothly (𝓡 n) (fun r => u (a r)) v :=
  ⟨fun _ => h.1 _, h.2.1, fun r L hL C hC _ hs => ha.eventually (h.2.2 r L hL C hC _ hs)⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : ℕ → Parametrix G}

/-- **The operators of propagator differences** along a sequence are differences of fields that tend
to zero. -/
theorem PropagatorsTendToZero.exists_kernelOperator_eq_sub (h : PropagatorsTendToZero Φ)
    {g : M → Fin T.bundle.size → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g)
    (hgc : HasCompactSupport g) :
    ∃ v : ℕ → M → Fin T.bundle.size → ℝ, TendstoSmoothly (𝓡 n) v 0 ∧
      ∀ i j P, IsPropagatorDifference (Φ i) (Φ j) P →
        kernelOperator T.density P g = v j - v i := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨v, hv, hpair⟩ := h.exists_field hg hgc
  refine ⟨v, hv, fun i j P hP => eq_of_forall_test_integral_eq hμ
    (contMDiff_kernelOperator hμ hP.1 hg hgc) ((hv.1 j).sub (hv.1 i)) fun u hu huc => ?_⟩
  rw [← kernelIntegral_pairKernel_kernelOperator hμ hP.1 u hg hgc,
    ← hP.2 _ (isTestKernel_pairKernel hu huc hg hgc), hpair j u hu huc, hpair i u hu huc,
    ← integral_sub (integrable_sum_mul hu.continuous huc (hv.1 j).continuous)
      (integrable_sum_mul hu.continuous huc (hv.1 i).continuous)]
  simp [mul_sub]

variable [SecondCountableTopology M] {A : Series T.bundle} {B : ℕ → ℕ → Series T.bundle}

/-- **The flows of one interaction between members of a sequence** that tends to zero, of which the
first tends to zero and the second does so or is constant, form a convergent family. -/
theorem TendsToZero.exists_convergentFlowFamily_pairs (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ)
    (hB : ∀ i j P, IsPropagatorDifference (Φ i) (Φ j) P → IsRGFlow P A (B i j)) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop ∨ ∃ j, b = fun _ => j) :
    ∃ (S : Set (Fin 2 → M)) (P : ℕ → Kernel T.bundle 2) (γ : ℕ → ℝ → Series T.bundle),
      IsConvergentFlowFamily T.density A S P γ ∧ ∀ r, γ r 1 = B (a r) (b r) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨S, -, hSp, -, -, hSj⟩ := h.exists_proper_support (Φ 0)
  choose P hP using fun r => exists_isPropagatorDifference (Φ (a r)) (Φ (b r))
  choose γ hγ0 hγ1 hγ hdγ using fun r => hB _ _ (P r) (hP r)
  refine ⟨S, P, γ, ⟨hSp, fun r => (hP r).tsupport_subset.trans (union_subset (hSj _) (hSj _)),
    fun r => (hP r).isContractionKernel, fun g hg hgc => ?_, hγ0, hγ, hdγ⟩, hγ1⟩
  obtain ⟨v, hv, hvP⟩ := hp.exists_kernelOperator_eq_sub hg hgc
  obtain ⟨v', hv'⟩ : ∃ v', TendstoSmoothly (𝓡 n) (fun r => v (b r)) v' := by
    rcases hb with hb | ⟨j, rfl⟩
    exacts [⟨_, hv.comp_tendsto hb⟩, ⟨_, tendstoSmoothly_const (hv.1 j)⟩]
  have e : (fun r => kernelOperator T.density (P r) g) =
      fun r x => v (b r) x + (-1 : ℝ) • v (a r) x := funext fun r => by
    rw [hvP _ _ _ (hP r)]
    funext x
    simp [sub_eq_add_neg]
  exact ⟨_, e ▸ hv'.add ((hv.comp_tendsto ha).const_smul (-1))⟩

/-- **The order zero parts of the flows between parametrices converge.** -/
theorem TendsToZero.exists_tendsto_isRGFlow (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hB : ∀ i j P, IsPropagatorDifference (Φ i) (Φ j) P → IsRGFlow P A (B i j))
    (hδ : ∀ k, ∃ δ, IsFirstDerivative T.density (A 0 (1 + k)) δ) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop ∨ ∃ j, b = fun _ => j) {m : ℕ}
    {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    ∃ c, Tendsto (fun r => B (a r) (b r) 0 m w) atTop (𝓝 c) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨S, P, γ, hfam, hγ⟩ := h.exists_convergentFlowFamily_pairs hp hB ha hb
  simpa only [hγ] using hfam.exists_tendsto_apply hδ 1 hw

/-- **The flows between small parametrices tend to the interaction in order zero.** -/
theorem TendsToZero.tendsto_isRGFlow (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hB : ∀ i j P, IsPropagatorDifference (Φ i) (Φ j) P → IsRGFlow P A (B i j))
    (hδ : ∀ k, ∃ δ, IsFirstDerivative T.density (A 0 (1 + k)) δ) {m : ℕ}
    {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    Tendsto (fun p : ℕ × ℕ => B p.1 p.2 0 m w) (atTop ×ˢ atTop) (𝓝 (A 0 m w)) := by
  have hdiag : ∀ i, B i i = A := fun i => by
    have h0 : IsPropagatorDifference (Φ i) (Φ i) 0 :=
      ⟨contMDiff_const, fun t _ => by simp [kernelIntegral]⟩
    obtain ⟨γ, hγ0, -, hγ, -⟩ := hB i i 0 h0
    exact (hB i i 0 h0).unique (hγ0 ▸ hγ 0).isRGFlow_zero
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hu1 : Tendsto (fun r => (u r).1) atTop atTop := tendsto_fst.comp hu
  have hu2 : Tendsto (fun r => (u r).2) atTop atTop := tendsto_snd.comp hu
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  have hb : Tendsto (fun r => if r % 2 = 0 then (u (r / 2)).2 else (u (r / 2)).1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(hu1.comp hhalf).eventually_ge_atTop N, (hu2.comp hhalf).eventually_ge_atTop N]
      with r h1 h2
    split_ifs
    exacts [h2, h1]
  obtain ⟨c, hc⟩ := h.exists_tendsto_isRGFlow hp hB hδ (hu1.comp hhalf) (.inl hb) hw
  have h₀ : Tendsto (fun r : ℕ => B (u r).1 (u r).2 0 m w) atTop (𝓝 c) :=
    (hc.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).congr fun r => by simp
  have h₁ : Tendsto (fun r : ℕ => A 0 m w) atTop (𝓝 c) :=
    (hc.comp (tendsto_atTop_mono (fun i => show i ≤ 2 * i + 1 by omega) tendsto_id)).congr
      fun r => by simp [Nat.mul_add_div, hdiag]
  exact tendsto_nhds_unique h₁ tendsto_const_nhds ▸ h₀

end BVTheory
