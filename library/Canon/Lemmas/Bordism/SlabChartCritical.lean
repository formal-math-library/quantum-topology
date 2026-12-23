/-
Critical points in a slab chart.
-/
import Canon.Lemmas.Bordism.SlabChart
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing

/-!
# Critical points in a slab chart

Between the levels of a slab chart of a function `f` on a two-dimensional bordism, the height
`g` of the strip is `f` read in the chart.  So the critical points of `g` are the points over the
critical points of `f`, and over a nondegenerate critical point the height has a minimum, a
saddle or a maximum according to the index.

## Main results

* `BordismB.IsSlabChart.exists_localInverse`: a local inverse of a slab chart.
* `BordismB.IsSlabChart.critical`: the critical points of the height of a slab chart.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- **A local inverse of a slab chart.**  Near the image of a point `p` between the levels of a
slab chart `(g, ψ)` of `f` there is a map `ι` of the bordism to the plane, smooth at `ψ p` with
bijective differential there, which sends `ψ p` to `p` and satisfies `f = g ∘ ι` near `ψ p`; the
point `ψ p` is an interior point of the bordism. -/
theorem IsSlabChart.exists_localInverse {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier} (hc : IsSlabChart W f a b g ψ) {p : ℝ × ℝ}
    (hp : g p ∈ Ioo a b) :
    ∃ ι : W.carrier → ℝ × ℝ, ι (ψ p) = p ∧ (𝓡∂ 2).IsInteriorPoint (ψ p) ∧
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ ι (ψ p) ∧
      Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι (ψ p)) ∧ f =ᶠ[𝓝 (ψ p)] g ∘ ι := by
  obtain ⟨hφ, -⟩ := hc.isStripDiffeoAt p hp
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = (p.2 : ℂ) + p.1 * Complex.I := ⟨_, rfl⟩
  rw [← hz₀] at hφ
  have hz₀p : (z₀.im, z₀.re) = p := by
    rw [hz₀]
    exact Prod.ext (by simp) (by simp)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → W.carrier, φ = fun z : ℂ => ψ (z.im, z.re) := ⟨_, rfl⟩
  rw [← hφdef] at hφ
  have hφz₀ : φ z₀ = ψ p := by rw [hφdef]; exact congrArg ψ hz₀p
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃L[ℝ] ℝ × ℝ, ∀ z, L z = (z.im, z.re) :=
    ⟨Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ), fun z => rfl⟩
  have hinv : hφ.localInverse (φ z₀) = z₀ := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hLsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ L (hφ.localInverse (φ z₀)) :=
    L.contDiff.contMDiff.contMDiffAt
  have hιsm : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => L (hφ.localInverse y)) (φ z₀) :=
    hLsm.comp (φ z₀) hφ.localInverse_contMDiffAt
  have hι0 : L (hφ.localInverse (φ z₀)) = p := by rw [hinv, hL, hz₀p]
  refine ⟨fun y => L (hφ.localInverse y), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hφz₀]
    exact hι0
  · rw [← hφz₀]
    exact (hφ.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · rw [← hφz₀]
    exact hιsm
  · rw [← hφz₀]
    have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => L (hφ.localInverse y)) (φ z₀) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) L (hφ.localInverse (φ z₀))).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) hφ.localInverse (φ z₀)) :=
      mfderiv_comp (φ z₀) (hLsm.mdifferentiableAt (by simp))
        (hφ.localInverse_mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_eq_fderiv, L.fderiv]
    exact L.bijective.comp
      (hφ.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).bijective
  · rw [← hφz₀]
    have h1 : ∀ᶠ y in 𝓝 (φ z₀), φ (hφ.localInverse y) = y := hφ.localInverse_eventuallyEq_right
    have h2 : ∀ᶠ y in 𝓝 (φ z₀), g (L (hφ.localInverse y)) ∈ Ioo a b := by
      have hgc : ContinuousAt g (L (hφ.localInverse (φ z₀))) :=
        hc.isAnnulusHeight.contDiff.continuous.continuousAt
      have hcomp : ContinuousAt (fun y => g (L (hφ.localInverse y))) (φ z₀) :=
        ContinuousAt.comp (g := g) (f := fun y => L (hφ.localInverse y)) hgc hιsm.continuousAt
      refine hcomp.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      rw [hι0]
      exact hp
    filter_upwards [h1, h2] with y hy1 hy2
    have h3 : f (ψ (L (hφ.localInverse y))) = g (L (hφ.localInverse y)) := hc.apply_eq _ hy2
    have h4 : φ (hφ.localInverse y) = ψ (L (hφ.localInverse y)) := by
      rw [hL]
      exact congrFun hφdef _
    rw [Function.comp_apply, ← h3, ← h4, hy1]

/-- **Critical points in a slab chart.**  Between the levels of a slab chart, the
critical points of the height of the strip are the points over the critical points of the
function; over a nondegenerate critical point the second derivative of the height is
nondegenerate, and the point is a minimum, a saddle or a maximum of the height according to the
index `0`, `1` or `2`. -/
theorem IsSlabChart.critical {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier} (hc : IsSlabChart W f a b g ψ)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {p : ℝ × ℝ} (hp : g p ∈ Ioo a b) :
    (fderiv ℝ g p = 0 ↔ Manifold.IsCriticalPoint (𝓡∂ 2) f (ψ p)) ∧
      (Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f (ψ p) →
        Function.Injective (fderiv ℝ (fderiv ℝ g) p) ∧
        (Knot.IsMinAt g p ↔ Manifold.morseIndexB (𝓡∂ 2) f (ψ p) = 0) ∧
        (Knot.IsSaddleAt g p ↔ Manifold.morseIndexB (𝓡∂ 2) f (ψ p) = 1) ∧
        (Knot.IsMaxAt g p ↔ Manifold.morseIndexB (𝓡∂ 2) f (ψ p) = 2)) := by
  obtain ⟨ι, hιp, hint, hιsm, hbij, hfg⟩ := hc.exists_localInverse hp
  have hgsm : ContDiff ℝ ∞ g := hc.isAnnulusHeight.contDiff
  have hg2 : ContDiffAt ℝ 2 g (ι (ψ p)) := (hgsm.of_le (by norm_cast)).contDiffAt
  have hι2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) 2 ι (ψ p) := hιsm.of_le (by norm_cast)
  have hcrit : fderiv ℝ g p = 0 ↔ Manifold.IsCriticalPoint (𝓡∂ 2) f (ψ p) := by
    have h1 : Manifold.IsCriticalPoint (𝓡∂ 2) (g ∘ ι) (ψ p) ↔ fderiv ℝ g (ι (ψ p)) = 0 :=
      Manifold.isCriticalPoint_comp_iff (hιsm.mdifferentiableAt (by simp)) hbij.2
        (hgsm.differentiable (by simp)).differentiableAt
    rw [hιp] at h1
    rw [← h1, Manifold.IsCriticalPoint, Manifold.IsCriticalPoint, hfg.mfderiv_eq]
    exact and_congr_left fun _ =>
      ⟨fun _ => (hf (ψ p)).mdifferentiableAt (by simp), fun h => h.congr_of_eventuallyEq hfg.symm⟩
  refine ⟨hcrit, fun hnd => ?_⟩
  have h0 : fderiv ℝ g p = 0 := hcrit.2 (hnd.isCriticalPoint hint)
  have h0' : fderiv ℝ g (ι (ψ p)) = 0 := by rw [hιp]; exact h0
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ g) p) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    by_contra hw0
    obtain ⟨u, hu'⟩ : ∃ u : EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι (ψ p) u = w := hbij.2 w
    have hu : u ≠ 0 := by
      rintro rfl
      exact hw0 (hu'.symm.trans (map_zero _))
    obtain ⟨v, hv⟩ := hnd.exists_chartHessian_ne_zero hint hu
    have key := Manifold.chartHessian_of_eventuallyEq_comp hint hι2 hg2 h0' hfg u v
    have hw' : fderiv ℝ (fderiv ℝ g) (ι (ψ p)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι (ψ p) u) = 0 := by
      rw [hu', hιp]
      exact hw
    have h5 : fderiv ℝ (fderiv ℝ g) (ι (ψ p)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι (ψ p) u)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ι (ψ p) v) = 0 := by
      rw [hw']
      rfl
    exact hv (key.trans h5)
  have hidx : Manifold.morseIndexB (𝓡∂ 2) f (ψ p) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂) := by
    rw [Manifold.morseIndex_of_eventuallyEq_comp hint hι2 hbij hg2 h0' hfg, hιp]
  have htri := Knot.isMinAt_or_isMaxAt_or_isSaddleAt hgsm h0 hinj
  refine ⟨hinj, ?_, ?_, ?_⟩
  · rw [hidx]
    refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
    rcases htri with h1 | h1 | h1
    · exact h1
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)
  · rw [hidx]
    refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
    rcases htri with h1 | h1 | h1
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)
    · exact h1
  · rw [hidx]
    refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
    rcases htri with h1 | h1 | h1
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)
    · exact h1
    · rw [h1.sigNeg_eq] at h
      exact absurd h (by norm_num)

end BordismB
