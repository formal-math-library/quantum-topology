/-
A smooth map that vanishes on the zero section has smooth polar coordinates.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The lift of a map to polar coordinates

In polar coordinates around `F × 0` a point of `F × N` is `(y, r • u)`, with `u` a vector of norm
one and `r ≥ 0` its distance from `F × 0`.  Let a smooth map `f` from `F × N` to an inner product
space vanish on `F × 0`, and let its derivative at `(y₀, 0)` along `(0, u₀)` be nonzero.  Then the
distance from zero and the direction of `f (y, r • u)` are smooth functions of `(y, r, u)` near
`(y₀, 0, u₀)`, also at `r = 0`.  So the blow-up of `F × N` along `F × 0` depends on the pair alone.

## Main result

* `ComplementaryLemmas.RealBlowUp.exists_polarLift`: the distance and the direction.
-/

open Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.RealBlowUp

variable {F N N' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup N']
  [InnerProductSpace ℝ N'] [CompleteSpace N']

/-- **The lift to polar coordinates.**  Let `f` be smooth near `(y₀, 0)`, let it vanish on `F × 0`
near `y₀`, and let its derivative along `(0, u₀)` be nonzero.  Near `(y₀, 0, u₀)` the value
`f (y, r • u)` is `r * c` times `w` with smooth `c > 0` and `w` of norm one, and for `r = 0` the
vector `c • w` is the derivative along `(0, u)`. -/
theorem exists_polarLift {f : F × N → N'} {y₀ : F} {u₀ : N}
    (hf : ∀ᶠ x in 𝓝 (y₀, (0 : N)), ContDiffAt ℝ ∞ f x)
    (h0 : ∀ᶠ y in 𝓝 y₀, f (y, 0) = 0) (hd : fderiv ℝ f (y₀, 0) (0, u₀) ≠ 0) :
    ∃ (c : F × ℝ × N → ℝ) (w : F × ℝ × N → N') (V : Set (F × ℝ × N)), IsOpen V ∧
      (y₀, 0, u₀) ∈ V ∧ ContDiffOn ℝ ∞ c V ∧ ContDiffOn ℝ ∞ w V ∧
      ∀ q ∈ V, 0 < c q ∧ ‖w q‖ = 1 ∧ f (q.1, q.2.1 • q.2.2) = (q.2.1 * c q) • w q ∧
        (q.2.1 = 0 → c q • w q = fderiv ℝ f (q.1, 0) (0, q.2.2)) := by
  have hf2 : ∀ᶠ x in 𝓝 ((y₀, (0 : N)), (y₀, (0 : N))),
      ContDiffAt ℝ ∞ (fun z : (F × N) × (F × N) => f z.2) x :=
    (continuous_snd.tendsto ((y₀, (0 : N)), (y₀, (0 : N)))).eventually hf |>.mono fun x hx =>
      hx.comp x contDiffAt_snd
  obtain ⟨H, W, hH, hW, haW, hquot, hzero⟩ := Hadamard.exists_twoPointQuotient hf2
  let h : F × ℝ × N → N' := fun q => H ((q.1, 0), q.2.1, (0, q.2.2))
  have hh : ContDiff ℝ ∞ h := hH.comp ((contDiff_fst.prodMk contDiff_const).prodMk
    (contDiff_snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)))
  obtain ⟨A, hAsub, hA, hyA⟩ := eventually_nhds_iff.1 h0
  have hpolar : Continuous fun q : F × ℝ × N => ((q.1, q.2.1 • q.2.2) : F × N) := by fun_prop
  have hsec : Continuous fun q : F × ℝ × N => ((q.1, 0) : F × N) := by fun_prop
  let V : Set (F × ℝ × N) := {q | h q ≠ 0} ∩ (fun q : F × ℝ × N => q.1) ⁻¹' A ∩
    (fun q : F × ℝ × N => (((q.1, 0), (q.1, 0)) : (F × N) × (F × N))) ⁻¹' W ∩
    (fun q : F × ℝ × N => (((q.1, 0), (q.1, q.2.1 • q.2.2)) : (F × N) × (F × N))) ⁻¹' W
  have hh0 : ∀ q : F × ℝ × N, q.2.1 = 0 → ((q.1, (0 : N)), (q.1, (0 : N))) ∈ W →
      h q = fderiv ℝ f (q.1, 0) (0, q.2.2) := fun q hq hqW => by
    show H ((q.1, 0), q.2.1, (0, q.2.2)) = _
    rw [hq, hzero _ _ hqW]
  refine ⟨fun q => ‖h q‖, fun q => ‖h q‖⁻¹ • h q, V, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((isOpen_ne_fun hh.continuous continuous_const).inter
      (hA.preimage continuous_fst)).inter (hW.preimage (hsec.prodMk hsec))).inter
      (hW.preimage (hsec.prodMk hpolar))
  · refine ⟨⟨⟨?_, hyA⟩, haW⟩, ?_⟩
    · show h (y₀, 0, u₀) ≠ 0
      rw [hh0 (y₀, 0, u₀) rfl haW]
      exact hd
    · show ((y₀, (0 : N)), (y₀, (0 : ℝ) • u₀)) ∈ W
      rwa [zero_smul]
  · exact fun q hq => (hh.contDiffAt.norm ℝ hq.1.1.1).contDiffWithinAt
  · exact fun q hq => (((hh.contDiffAt.norm ℝ hq.1.1.1).inv
      (norm_ne_zero_iff.2 hq.1.1.1)).smul hh.contDiffAt).contDiffWithinAt
  · intro q hq
    have hne : h q ≠ 0 := hq.1.1.1
    have hn : ‖h q‖ ≠ 0 := norm_ne_zero_iff.2 hne
    have hcw : ‖h q‖ • ‖h q‖⁻¹ • h q = h q := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    refine ⟨norm_pos_iff.2 hne, ?_, ?_, fun hr => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · have hadd : ((q.1, (0 : N)) : F × N) + q.2.1 • ((0 : F), q.2.2) = (q.1, q.2.1 • q.2.2) := by
        simp
      have h1 := hquot (q.1, 0) q.2.1 (0, q.2.2) hq.1.2 (by rw [hadd]; exact hq.2)
      rw [hadd] at h1
      rw [mul_smul, hcw]
      show _ = q.2.1 • H ((q.1, 0), q.2.1, (0, q.2.2))
      rw [h1, hAsub _ hq.1.1.2, sub_zero]
    · show ‖h q‖ • ‖h q‖⁻¹ • h q = _
      rw [hcw, hh0 q hr hq.1.2]

end ComplementaryLemmas.RealBlowUp
