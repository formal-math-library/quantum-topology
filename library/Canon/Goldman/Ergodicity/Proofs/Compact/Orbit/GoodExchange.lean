/-
Good handles under conjugation and under the rotation of a handle.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.GoodHandle
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Mathlib.MeasureTheory.Group.Prod

/-!
# Good handles and exchanged handles

The condition that makes a handle good for fields along centralisers only sees the vectors fixed
by the letters, so conjugation keeps it.  Its interior is therefore a conjugation invariant open
set of good handles of full measure, and so is the part of it that the rotation
`(a, b) ↦ (a b a⁻¹, a⁻¹)` maps into it, as the rotation keeps null sets.  A handle in this part
gives good handles on both sides when it is exchanged with a neighbour.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_isOpen_goodHandle_exchange`
-/

open Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open NormedSpace (exp)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}

/-- **Good handles to exchange.** An open set of good handles invariant under conjugation, and an
open part of it of full measure that the rotation of a handle maps into it. -/
theorem exists_isOpen_goodHandle_exchange (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    {F : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E} (hFan : AnalyticOnNhd ℝ F univ)
    (hFfix : ∀ k w, chartAd 𝓘(ℝ, E) k (F (ι k) w) = F (ι k) w)
    (hFspan : ∀ k, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ y, chartAd 𝓘(ℝ, E) k y = y → ∃ w, F (ι k) w = y)
    (hFzero : ∀ k, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → F (ι k) = 0)
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    ∃ O O₁ : Set (G × G), IsOpen O ∧ IsOpen O₁ ∧ O₁ ⊆ O ∧ μ.prod μ O₁ᶜ = 0 ∧
      (∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O) ∧
      (∀ a b, (a, b) ∈ O₁ → (a * b * a⁻¹, a⁻¹) ∈ O) ∧
      ∀ a b, (a, b) ∈ O →
        (∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
          structureForm 𝓘(ℝ, E) G x y = 0) ∧
        ∀ c, (∀ x, chartAd 𝓘(ℝ, E) a x = x → ∀ k, ι k = exp (repDeriv ι x) →
            ∀ w, Bc c (F (ι (b * k)) w) = 0) →
          ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨O₀, hO₀, hnull, hgood⟩ :=
    exists_isOpen_goodHandle hι hinj hunit Bc hB hsym hpos hFan hFfix hFspan hFzero μ
  obtain ⟨ex, hex, -, -, hexeq, -⟩ := exists_smooth_exponential (E := E) hι hinj
  let Reg : G → Prop := fun a => ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
    structureForm 𝓘(ℝ, E) G x y = 0
  let Q : Set (G × G) := {p | Reg p.1 ∧ ∀ c,
    (∀ x, chartAd 𝓘(ℝ, E) p.1 x = x → ∀ k, ι k = exp (repDeriv ι x) →
      ∀ w, Bc c (F (ι (p.2 * k)) w) = 0) →
    ∃ h, chartAd 𝓘(ℝ, E) p.1 h = h ∧ c = h - chartAd 𝓘(ℝ, E) p.2 h}
  have hmul : ∀ (s t : G) v, chartAd 𝓘(ℝ, E) (s * t) v =
      chartAd 𝓘(ℝ, E) s (chartAd 𝓘(ℝ, E) t v) := fun s t v => by rw [chartAd_mul]; rfl
  -- conjugation moves fixed vectors and keeps regularity
  have hfix : ∀ {K a : G} {v : E}, chartAd 𝓘(ℝ, E) a v = v →
      chartAd 𝓘(ℝ, E) (K * a * K⁻¹) (chartAd 𝓘(ℝ, E) K v) = chartAd 𝓘(ℝ, E) K v :=
    fun {K a v} hv => by rw [← hmul, inv_mul_cancel_right, hmul, hv]
  have hfix' : ∀ {K a : G} {v : E}, chartAd 𝓘(ℝ, E) (K * a * K⁻¹) v = v →
      chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) K⁻¹ v) = chartAd 𝓘(ℝ, E) K⁻¹ v := fun {K a v} hv => by
    conv_rhs => rw [← hv, ← hmul, show K⁻¹ * (K * a * K⁻¹) = a * K⁻¹ by group, hmul]
  have hreg : ∀ {K a : G}, Reg a → Reg (K * a * K⁻¹) := fun {K a} ha x y hx hy => by
    have h := congrArg (chartAd 𝓘(ℝ, E) K) (ha _ _ (hfix' hx) (hfix' hy))
    rwa [chartAd_structureForm 𝓘(ℝ, E), chartAd_apply_inv, chartAd_apply_inv, map_zero] at h
  have hQ : ∀ K p, p ∈ Q → (K * p.1 * K⁻¹, K * p.2 * K⁻¹) ∈ Q := by
    rintro K ⟨a, b⟩ ⟨ha, hab⟩
    refine ⟨hreg ha, fun c hc => ?_⟩
    obtain ⟨h, hh, hch⟩ := hab (chartAd 𝓘(ℝ, E) K⁻¹ c) fun x hx k hk w => by
      by_cases hr : Reg (b * k)
      · obtain ⟨w', hw'⟩ := hFspan _ (hreg (K := K) hr) _
          (hfix (hFfix (b * k) w))
        have hk' : ι (K * k * K⁻¹) = exp (repDeriv ι (chartAd 𝓘(ℝ, E) K x)) := by
          rw [← hex, hexeq, show k = ex x from hinj (hk.trans (hex x).symm)]
        have h0 := hc _ (hfix hx) _ hk' w'
        rw [show K * b * K⁻¹ * (K * k * K⁻¹) = K * (b * k) * K⁻¹ by group, hw'] at h0
        rwa [← hB K (chartAd 𝓘(ℝ, E) K⁻¹ c), chartAd_apply_inv]
      · rw [hFzero _ hr]; simp
    refine ⟨chartAd 𝓘(ℝ, E) K h, hfix hh, ?_⟩
    conv_lhs => rw [← chartAd_apply_inv 𝓘(ℝ, E) K c, hch, map_sub, ← hmul]
    rw [← hmul, inv_mul_cancel_right]
  -- the interior is invariant
  have hO : ∀ a b K, (a, b) ∈ interior Q → (K * a * K⁻¹, K * b * K⁻¹) ∈ interior Q := by
    intro a b K hab
    have hc : Continuous fun p : G × G => (K⁻¹ * p.1 * K, K⁻¹ * p.2 * K) := by fun_prop
    refine interior_mono (s := (fun p : G × G => (K⁻¹ * p.1 * K, K⁻¹ * p.2 * K)) ⁻¹' Q)
      (fun p hp => ?_) (preimage_interior_subset_interior_preimage hc ?_)
    · simpa [mul_assoc] using hQ K _ (mem_preimage.1 hp)
    · simpa [mul_assoc] using hab
  have hsub : O₀ ⊆ interior Q := hO₀.subset_interior_iff.2 fun p hp => hgood _ _ hp
  -- the rotation keeps null sets
  have hrot : MeasurePreserving (fun p : G × G => (p.1, p.1 * p.2 * p.1⁻¹))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun a b => a * b * a⁻¹)
      ((measurable_fst.mul measurable_snd).mul measurable_fst.inv)
      (Filter.Eventually.of_forall fun a => by
        rw [show (fun b => a * b * a⁻¹) = (fun x => x * a⁻¹) ∘ (fun b => a * b) from rfl,
          ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
          map_mul_left_eq_self, map_mul_right_eq_self])
  have hswap : Measure.QuasiMeasurePreserving (fun p : G × G => (p.2, p.1⁻¹))
      (μ.prod μ) (μ.prod μ) :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).comp
      ⟨measurable_inv.prodMap measurable_id, by
        rw [← Measure.map_prod_map μ μ measurable_inv measurable_id, Measure.map_id]
        exact (quasiMeasurePreserving_inv μ).absolutelyContinuous.prod
          Measure.AbsolutelyContinuous.rfl⟩
  have hR := hswap.comp hrot.quasiMeasurePreserving
  refine ⟨interior Q, O₀ ∩ (fun p => (p.1 * p.2 * p.1⁻¹, p.1⁻¹)) ⁻¹' O₀, isOpen_interior,
    hO₀.inter (hO₀.preimage (by fun_prop)), fun p hp => hsub hp.1, ?_, hO,
    fun a b hab => hsub hab.2, fun a b hab => (interior_subset hab : (a, b) ∈ Q)⟩
  rw [compl_inter]
  exact measure_union_null hnull (hR.preimage_null hnull)

end Goldman.CompactErgodicity.Orbit
