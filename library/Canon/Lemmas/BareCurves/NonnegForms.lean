/-
Exact two-forms on a surface that are not negative.
-/
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SliceStokes
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair

/-!
# Exact forms that are not negative

Let the one-form `κ · df` on a compact surface vanish along the boundary.  By Stokes' theorem its
derivative `dκ ∧ df` is zero when it is nowhere negative.  For functions of a holomorphic curve this
is a maximum principle.

## Main results

* `BareCurves.integral_extDeriv_eq_zero_of_boundary`: Stokes' theorem for a one-form that vanishes
  along the boundary.
* `BareCurves.wedge_eq_zero_of_nonneg`: exact forms that are not negative.
-/

open Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function that is constant on the boundary near a boundary point has the derivative zero along
the boundary. -/
theorem partialDeriv_one_eq_zero {f : S → V} {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f p)
    (h : ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, f q = f p) : partialDeriv f 1 p = 0 := by
  obtain ⟨γ, rfl, hγ, hd⟩ := exists_boundary_curve hp (v := EuclideanSpace.single 1 (1 : ℝ))
    (by simp)
  have h1 : Tendsto γ (𝓝 0) (𝓝[(𝓡∂ 2).boundary S] γ 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt, hγ⟩
  have h2 : f ∘ γ =ᶠ[𝓝 0] fun _ => f (γ 0) := h1.eventually h
  have h3 := (hf.hasMFDerivAt.comp 0 hd).mfderiv
  rw [h2.mfderiv_eq, mfderiv_const] at h3
  have h4 := DFunLike.congr_fun h3.symm (1 : ℝ)
  refine Eq.trans (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f (γ 0)) ?_) h4
  exact (one_smul ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).symm

/-- **Stokes' theorem** for a one-form that vanishes along the boundary. -/
theorem integral_extDeriv_eq_zero_of_boundary [CompactSpace S]
    {a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡∂ 2) a)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, a p ![EuclideanSpace.single 1 (1 : ℝ)] = 0) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (Manifold.extDeriv (𝓡∂ 2) a) = 0 := by
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  refine integral_extDeriv_eq_zero_of_tangential _ ha fun q hq v hv => ?_
  have h1 : v = fun _ => v 0 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    · simpa using hv 0
    · simp
  have h2 := (a q).map_smul_univ (fun _ : Fin 1 => v 0 1)
    ![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)]
  rw [hb q hq, smul_zero] at h2
  rw [h1, ← h2]
  congr 1
  ext i
  fin_cases i
  rfl

/-- **Exact forms that are not negative are zero**, when their primitive `κ · df` vanishes along the
boundary. -/
theorem wedge_eq_zero_of_nonneg [CompactSpace S] {f : S → V} {κ : S → V →L[ℝ] ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, κ p (partialDeriv f 1 p) = 0)
    (h0 : ∀ p, 0 ≤ partialDeriv κ 1 p (partialDeriv f 0 p) -
      partialDeriv κ 0 p (partialDeriv f 1 p)) (p : S) :
    partialDeriv κ 1 p (partialDeriv f 0 p) = partialDeriv κ 0 p (partialDeriv f 1 p) := by
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hf hκ
  refine sub_eq_zero.1 (((h0 p).eq_or_lt).resolve_right fun h => ?_).symm
  exact (integral_pos_of_nonneg ha.extDeriv.continuousInCharts (fun q => (had q).symm ▸ h0 q)
    (p := p) (h.trans_eq (had p).symm)).ne'
      (integral_extDeriv_eq_zero_of_boundary ha fun q hq => (hav q 1).trans (hb q hq))

end BareCurves
