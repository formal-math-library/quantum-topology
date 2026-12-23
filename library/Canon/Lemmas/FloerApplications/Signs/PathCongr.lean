/-
The signs of discs depend on the path for `0 ≤ s ≤ 1` only.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# The signs of discs under a change of the path outside the unit interval

The topology of paths of structures and the operators on the strip see a path for `0 ≤ s ≤ 1`
only, so a coherent system gives two paths that agree there the same signs.

## Main results

* `FarFloer.Signs.sign_congr_path`: the signs of framings.
* `FarFloer.Signs.diskSign_congr_path`: the signs of discs.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The operators agree. -/
theorem operator_congr_path (h : EqOn J J' (Icc 0 1)) (r : StripRep d X) :
    r.operator J = r.operator J' := by
  funext ξ p
  by_cases hp : p ∈ strip
  · simp [StripRep.operator, hp, h hp.1]
  · simp [StripRep.operator, hp]

/-- A switch between the paths is continuous. -/
theorem continuous_switch (h : EqOn J J' (Icc 0 1)) :
    Continuous fun τ : ℝ => if τ = 0 then J else J' := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun k => continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun τ₀ =>
    UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun K hK u hu => Eventually.of_forall
      fun τ q hq => ?_
  have he : EqOn (pathInChart 𝓘(ℝ, Fin d → ℂ) J x₀) (pathInChart 𝓘(ℝ, Fin d → ℂ) J' x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := fun p hp => by
    simp only [pathInChart, h hp.1]
    rfl
  have hd := iteratedFDerivWithin_congr (𝕜 := ℝ) he (hK.2 hq) k
  simp only [Function.comp_apply, UniformOnFun.toFun_ofFun]
  split_ifs <;>
    first
    | exact refl_mem_uniformity hu
    | (rw [hd]; exact refl_mem_uniformity hu)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}

/-- **The signs of framings agree.** -/
theorem sign_congr_path (h : EqOn J J' (Icc 0 1)) (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥)
    {r : StripRep d X} {b : StripBorder d} (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J' r b = o.sign φ J r b := by
  have key : ∀ K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, K = J ∨ K = J' →
      r.operator K = r.operator J := fun K hK => by
    rcases hK with rfl | rfl
    exacts [rfl, (operator_congr_path h r).symm]
  have hL : ∀ τ : ℝ, r.operator (if τ = 0 then J else J') = r.operator J := fun τ =>
    key _ (ite_eq_or_eq (τ = 0) J J')
  have hrel : relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b = 1 := by
    have hm := o.sign_mul_relSign φ J r b b hJ hr hb hb
    rcases o.sign_eq_one_or φ J r b hJ hr hb with e | e <;> rw [e] at hm <;> linarith
  have ht : TransportSign (fun τ : ℝ => r.operator (if τ = 0 then J else J')) (stripSections d)
      (stripTargets d) (stripForms d) b b 1 := by
    simp only [hL]
    refine ⟨fun _ _ => isLinearOn_operator r J, 0, ![0, 1], fun _ => b, rfl, rfl,
      Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ _ _ => hb,
      fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩, ?_⟩
    simp [hrel]
  have := o.sign_transport φ (fun τ : ℝ => if τ = 0 then J else J') (fun _ => r) b b 1
    (fun τ _ => ⟨by split_ifs; exacts [hJ, hJ'], hr⟩)
    (continuous_switch h).continuousOn (isContinuousFamily_const hr) ((hL 0).symm ▸ hb)
    ((hL 1).symm ▸ hb) ht
  simpa using this

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The linearised equations agree. -/
theorem isLinearization_congr_path (h : EqOn J J' (Icc 0 1)) {r : StripRep d X}
    (hr : r.IsLinearization J) : r.IsLinearization J' := fun ξ hξ p hp => by
  have hs : J p.1 = J' p.1 := h (Ioo_subset_Icc_self hp.1)
  have hz : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J' (r.map p) (p.1, z)) =
      fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p) (p.1, z) := funext fun z => by
    simp only [pathInChart, hs]
    rfl
  rw [← operator_congr_path h r, hz, ← hs]
  exact hr ξ hξ p hp

/-- **The signs of discs agree.** -/
theorem diskSign_congr_path (h : EqOn J J' (Icc 0 1)) (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) : o.diskSign J' φ O = o.diskSign J φ O := by
  have key : ∀ {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}, EqOn K K' (Icc 0 1) → K ∈ 𝒥 →
      K' ∈ 𝒥 → ∀ ε, o.HasDiskSign K φ O ε → o.HasDiskSign K' φ O ε := by
    rintro K K' hKK hK hK' ε
      ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, ⟨v, hv, ⟨hv₁, hv₂⟩, hpos⟩, he⟩
    refine ⟨hK', FurtherTheory.unparametrizedModuli_congr hKK _ _ _ _ φ ▸ hO, u, hu, r, b, hr, hmap,
      isLinearization_congr_path hKK hlin, hm, hn, operator_congr_path hKK r ▸ hb,
      ⟨v, hv, ⟨hv₁, operator_congr_path hKK r ▸ hv₂⟩, hpos⟩, ?_⟩
    rw [sign_congr_path o hKK hK hK' hr.1 hb, he]
  classical
  exact if_congr ⟨key h.symm hJ' hJ 1, key h hJ hJ' 1⟩ rfl
    (if_congr ⟨key h.symm hJ' hJ (-1), key h hJ hJ' (-1)⟩ rfl rfl)

end FarFloer.Signs
