/-
The jets of a smooth family of maps depend continuously on the parameter.
-/
import Canon.Geometry.Manifold.StringLink.Borromean
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families of maps

* `ComplementaryLemmas.StringLink.continuous_smoothJetsOn_family`: the jets of a smooth family of maps of a
  compact set depend continuously on the parameter.
-/

open Set ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Set ℝ} {s : Set V} {g : ℝ → V → F}

/-- The derivatives in `x` of a map `g(t, x)` that is smooth in `t` and `x` together are smooth in
`t` and `x` together. -/
theorem contDiffOn_iteratedFDerivWithin (hs : UniqueDiffOn ℝ s)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (I ×ˢ s)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × V => iteratedFDerivWithin ℝ k (g z.1) s z.2) (I ×ˢ s) := by
  induction k with
  | zero =>
    refine (((continuousMultilinearCurryFin0 ℝ V F).symm.toContinuousLinearEquiv.contDiff
      ).comp_contDiffOn hg).congr fun z _ => ?_
    rw [iteratedFDerivWithin_zero_eq_comp]
    rfl
  | succ k ih =>
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × V =>
        fderivWithin ℝ (iteratedFDerivWithin ℝ k (g z.1) s) s z.2) (I ×ˢ s) := fun z hz => by
      refine ContDiffWithinAt.fderivWithin
        (f := fun z : ℝ × V => iteratedFDerivWithin ℝ k (g z.1) s) (g := Prod.snd) (n := ∞) ?_
        contDiffWithinAt_snd hs (by simp) hz fun z hz => hz.2
      have h1 : MapsTo (fun q : (ℝ × V) × V => (q.1.1, q.2)) ((I ×ˢ s) ×ˢ s) (I ×ˢ s) :=
        fun q hq => ⟨hq.1.1, hq.2⟩
      exact ContDiffWithinAt.comp (z, z.2) (ih z hz)
        (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt h1
    refine ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) F
      ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h).congr fun z _ => ?_
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    rfl

/-- **The jets of a smooth family** of maps of a compact set depend continuously on the parameter,
for the topology of uniform convergence of the jets of every order. -/
theorem continuous_smoothJetsOn_family (hc : IsCompact s) (hs : UniqueDiffOn ℝ s)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc 0 1 ×ˢ s)) :
    Continuous fun t : unitInterval => smoothJetsOn s (g t) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.2 fun t₀ => ?_
  refine UniformFun.tendsto_iff_tendstoUniformly.2 ?_
  have : CompactSpace s := isCompact_iff_compactSpace.1 hc
  have h : Continuous fun z : unitInterval × s => iteratedFDerivWithin ℝ k (g z.1) s z.2 :=
    ((contDiffOn_iteratedFDerivWithin hs hg k).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun z => ⟨z.1.2, z.2.2⟩ :)
  exact Continuous.tendstoUniformly
    (fun (t : unitInterval) (x : s) => iteratedFDerivWithin ℝ k (g t) s x) h t₀

end ComplementaryLemmas.StringLink
