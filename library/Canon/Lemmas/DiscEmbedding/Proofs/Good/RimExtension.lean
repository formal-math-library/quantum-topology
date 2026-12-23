import Canon.Lemmas.DiscEmbedding.Dual.Thickening
import Canon.Lemmas.DiscEmbedding.Dual.TubeImplant
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.NormalWinding
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze

/-!
# The winding along the rim

Along the unit circle a map without zeros has, after a whole number of turns, a continuous
logarithm. So orientation preserving automorphisms of the fibre near the circle extend over the
plane after those turns.

## Main results

* `DiscEmbedding.exists_rimLog`: the logarithm.
* `DiscEmbedding.exists_rimExtension`: the extension.
-/

open Set Filter Function Metric Module FundamentalGroup
open scoped Manifold ContDiff Topology ComplexConjugate unitInterval

noncomputable section

namespace DiscEmbedding

theorem rimPhase_ne_zero (j : ℤ) {x : ℂ} (hx : x ≠ 0) : rimPhase j x ≠ 0 :=
  zpow_ne_zero _ (div_ne_zero hx (by simpa using hx))

theorem contDiffAt_rimPhase (j : ℤ) {x : ℂ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (rimPhase j) x := by
  have h : ContDiffAt ℝ ∞ (fun y : ℂ => y / (‖y‖ : ℂ)) x :=
    contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)).inv
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)))
  cases' hn : -j with k k
  · refine (h.pow k).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [rimPhase, hn]
  · refine ((h.pow (k + 1)).inv (pow_ne_zero _ (div_ne_zero hx (by simpa using hx)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [rimPhase, hn, zpow_negSucc]

/-- A map without zeros near the circle has a continuous logarithm on it after some turns. -/
theorem exists_rimLog {c : ℂ → ℂ} {V : Set ℂ} (hV : sphere 0 1 ⊆ V) (hc : ContinuousOn c V)
    (h0 : ∀ x ∈ V, c x ≠ 0) :
    ∃ (j : ℤ) (L : ℂ → ℂ), Continuous L ∧
      ∀ x ∈ sphere (0 : ℂ) 1, Complex.exp (L x) = c x * rimPhase j x := by
  have hγ : ∀ t : I, (Circle.exp (2 * Real.pi * t) : ℂ) ∈ V := fun t =>
    hV (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))
  obtain ⟨U, hU, hexp, -⟩ := Complex.exists_continuous_log_path
    (g := fun t : I => c (Circle.exp (2 * Real.pi * t)))
    (hc.comp_continuous (by fun_prop) hγ) (fun t => h0 _ (hγ t))
    (u := Complex.log (c (Circle.exp (2 * Real.pi * ((0 : I) : ℝ)))))
    (Complex.exp_log (h0 _ (hγ 0)))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (U 1) = Complex.exp (U 0) by rw [hexp, hexp]; simp)
  set p : Path (U 0) (U 0) :=
    { toFun := fun t => U t - ((t : ℝ) : ℂ) * (m * (2 * Real.pi * Complex.I))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [hm] }
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension (X := ℂ) (X₁ := Circle)
    (Continuous.isClosedEmbedding (X := Circle) (f := fun z : Circle => (z : ℂ))
      continuous_subtype_val Circle.coe_injective) ℓ
  refine ⟨m, G, G.continuous, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := exists_unitInterval_exp_eq ⟨x, hx⟩
  have hxe : x = Circle.exp (2 * Real.pi * t) := congrArg Subtype.val ht.symm
  have hGx : G x = p t := by
    rw [hxe, ← hℓ t]
    exact congrFun (congrArg DFunLike.coe hG) (Circle.exp (2 * Real.pi * t))
  rw [hGx, rimPhase, mem_sphere_zero_iff_norm.1 hx, Complex.ofReal_one, div_one]
  show Complex.exp (U t - ((t : ℝ) : ℂ) * (m * (2 * Real.pi * Complex.I))) = _
  rw [Complex.exp_sub, hexp, ← hxe, zpow_neg, div_eq_mul_inv]
  refine congrArg (fun a => c x * a⁻¹) ?_
  rw [hxe, Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast
  ring_nf

/-- Orientation preserving automorphisms of the fibre near the circle extend over the plane after
some turns. -/
theorem exists_rimExtension {A : ℂ → ℂ →L[ℝ] ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hVe : sphere 0 1 ⊆ V) (hA : ContDiffOn ℝ ∞ A V)
    (hpos : ∀ x ∈ V, 0 < (conj (A x 1) * A x Complex.I).im) :
    ∃ (j : ℤ) (B : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ ∞ B ∧ (∀ x, Injective (B x)) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) 1), ∀ v, B x v = A x (rimPhase j x * v) := by
  obtain ⟨j, L₀, hL₀, hexp⟩ := exists_rimLog (c := fun x => A x 1) hVe
    (hA.clm_apply contDiffOn_const).continuousOn fun x hx h => by
      have := hpos x hx
      simp [h] at this
  exact ⟨j, exists_normalExtension_of_log (isCompact_sphere 0 1)
    (Vw := {0}ᶜ) isOpen_compl_singleton
    (fun x hx h => by simp [mem_singleton_iff.1 h] at hx) (fun x hx => contDiffAt_rimPhase j hx)
    (fun x hx => rimPhase_ne_zero j hx) hV hVe hA hpos hL₀ hexp⟩

end DiscEmbedding
