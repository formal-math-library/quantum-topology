/-
The diagrams of a deformation of the complex structure of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedSurface
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The diagrams of a deformation

For a deformation of the complex structure of the surface of a pointed diagram the same circles
and basepoints are a pointed diagram on the surface at every parameter, admissible when the first
one is, with the same marked points and open sets and the metrics with the same area form as
data.  An orientation preserving diffeomorphism of diagrams gives a deformation that ends at
diagrams biholomorphic to the two given ones.

## Main results

* `FloerAnalysis.Beltrami.Deformation.diagramAt`: the diagram at a parameter.
* `FloerAnalysis.Beltrami.Deformation.exists_dataAt`: its data.
* `FloerAnalysis.Beltrami.Deformation.ofDiffeomorph`: the deformation of a diffeomorphism.
* `FloerAnalysis.Beltrami.Deformation.exists_biholomorph_diagramAt_zero`,
  `FloerAnalysis.Beltrami.Deformation.exists_biholomorph_diagramAt_one`: its two ends.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace FloerAnalysis.Beltrami

variable {A B : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A]
  [TopologicalSpace B] [ChartedSpace ℂ B] [RiemannSurface B]

/-- A diffeomorphism of Riemann surfaces that is holomorphic is a biholomorphism. -/
theorem exists_biholomorph_of_mdifferentiable (h : A ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    ∃ σ : A ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B, σ.toEquiv = h.toEquiv := by
  have hsymm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm := by
    refine mdifferentiable_of_dbarMap (h.symm.mdifferentiable (by simp)) fun q => ?_
    obtain ⟨p, rfl⟩ := h.surjective q
    set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p
    set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h p)
    have hMN : ∀ v, M (N v) = v := fun v =>
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p => L v)
        ((h.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := p)
          (mem_univ _))
    have key : ∀ (a : A) (_ : a = p) (u : ℂ),
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h a u) = N u := by
      rintro a rfl u
      rfl
    have hNM : ∀ w, N (M w) = w := fun w => (key _ (h.symm_apply_apply p) _).symm.trans
      (HeegaardFloer.ModuliTransport.mfderiv_mfderiv_symm h (h p) w)
    have hI : ∀ v, N (Complex.I * v) = Complex.I * N v := fun v =>
      HeegaardFloer.ModuliTransport.mfderiv_real_smul_I (hh p) v
    have hMI : M Complex.I = Complex.I * M 1 := by
      rw [← hMN (Complex.I * M 1), hI, hNM, mul_one]
    show (M 1 + Complex.I * M Complex.I) / 2 = 0
    rw [hMI, ← mul_assoc, Complex.I_mul_I]
    ring
  exact ⟨⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
    (Transport.contMDiff_omega hsymm).of_le le_top⟩, rfl⟩

namespace Deformation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (D : Deformation S S')

/-- The identity to the first surface preserves orientation. -/
theorem det_mfderiv_toBase_pos (t : ℝ) (p : D.At t) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) p : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨L, hd, hb, c, hc0, hc⟩ := D.exists_sliceDeriv_comp_toBase p
  set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) p
  have hLdet : 0 < L.det := by
    rw [det_eq, hb, norm_mul, mul_pow, sub_pos]
    exact mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.2 hd) 2)
      (pow_lt_one₀ (norm_nonneg _) (D.norm_coefficient_lt t _) two_ne_zero)
  have hcomp := dz_dbar_of_eq (L := L.comp N) (a := c) (b := 0)
    (fun ζ => (hc ζ).trans (by rw [zero_mul, add_zero]))
  have h1 : (L.comp N).det = L.det * N.det := LinearMap.det_comp L.toLinearMap N.toLinearMap
  have h2 : 0 < (L.comp N).det := by
    rw [det_eq, hcomp.1, hcomp.2, norm_zero, zero_pow two_ne_zero, sub_zero]
    exact pow_pos (norm_pos_iff.2 hc0) 2
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 hLdet.le

/-- The identity from the first surface preserves orientation. -/
theorem isOrientationPreservingOn_fromBase (t : ℝ) :
    IsOrientationPreservingOn (D.toBase t).symm univ := by
  intro x _
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t).symm x
  set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) ((D.toBase t).symm x)
  have h1 : N.toLinearMap.comp M.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => HeegaardFloer.ModuliTransport.mfderiv_mfderiv_symm (D.toBase t) x v
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_id] at h2
  exact pos_of_mul_pos_right (a := N.det) (b := M.det) (h2 ▸ one_pos)
    (D.det_mfderiv_toBase_pos t _).le

/-- The deformation of an orientation preserving diffeomorphism, from the first structure at
parameters `t ≤ 0` to the second one at `1 ≤ t`. -/
def ofDiffeomorph (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (he : IsOrientationPreservingOn e univ) :
    Deformation S S' where
  map := e
  contMDiff := e.contMDiff
  det_pos p := he p (mem_univ p)
  weight := Real.smoothTransition
  contDiff_weight := Real.smoothTransition.contDiff
  abs_weight_le t := abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg t),
    Real.smoothTransition.le_one t⟩

variable {D₀ : PointedDiagram} (D : Deformation D₀.Surface S')

/-- The diagram on the surface at the parameter `t`, with the same circles and basepoints. -/
abbrev diagramAt (t : ℝ) : PointedDiagram :=
  D₀.pushforward (D.toBase t).symm (D.isOrientationPreservingOn_fromBase t)

/-- The diagrams of a deformation of an admissible diagram are admissible. -/
theorem isAdmissible_diagramAt (hD : D₀.IsAdmissible) (t : ℝ) : (D.diagramAt t).IsAdmissible :=
  D₀.isAdmissible_pushforward _ _ hD

/-- The same marked points, the same open set and the metric with the same area form are data at
every parameter. -/
theorem exists_dataAt (A : AnalyticData D₀) (t : ℝ) :
    ∃ A' : AnalyticData (D.diagramAt t), A'.marked = (D.toBase t).symm '' A.marked ∧
      A'.nearDiagonal = SymmetricProductSpace.map (D.toBase t).symm '' A.nearDiagonal ∧
      ∀ (x : D₀.Surface) (v w : ℂ),
        A'.metric.inner ((D.toBase t).symm x)
            (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t).symm x v))
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t).symm x w) =
          A.metric.inner x (Complex.I * v) w :=
  D₀.exists_pushforward_data _ _ A

/-- Where the weight vanishes the diagram is biholomorphic to the first one. -/
theorem exists_biholomorph_diagramAt_zero {t : ℝ} (ht : D.weight t = 0) :
    ∃ σ : (D.diagramAt t).Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D₀.Surface,
      (∀ p, σ p = D.toBase t p) ∧
        range (fun i => range (σ ∘ (D.diagramAt t).lower i)) = range (range ∘ D₀.lower) ∧
        range (fun i => range (σ ∘ (D.diagramAt t).upper i)) = range (range ∘ D₀.upper) ∧
        σ '' range (D.diagramAt t).w = range D₀.w := by
  obtain ⟨σ, hσ⟩ := exists_biholomorph_of_mdifferentiable (D.toBase t) (D.mdifferentiable_toBase ht)
  have hfun : ∀ p, σ p = D.toBase t p := fun p => congrFun (congrArg DFunLike.coe hσ) p
  have hco : (σ : (D.diagramAt t).Surface → D₀.Surface) = D.toBase t := funext hfun
  refine ⟨σ, hfun, ?_, ?_, ?_⟩ <;> rw [hco]
  · rfl
  · rfl
  · exact (range_comp _ _).symm

/-- Where the weight is one the diagram of the deformation of a diffeomorphism of pointed
diagrams is biholomorphic to the second one. -/
theorem exists_biholomorph_diagramAt_one {D₁ : PointedDiagram}
    (e : D₀.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₁.Surface) (he : D₀.IsPointedDiffeomorphism D₁ e)
    {t : ℝ} (ht : (ofDiffeomorph e he.1).weight t = 1) :
    ∃ σ : ((ofDiffeomorph e he.1).diagramAt t).Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D₁.Surface,
      (∀ p, σ p = e ((ofDiffeomorph e he.1).toBase t p)) ∧
        range (fun i => range (σ ∘ ((ofDiffeomorph e he.1).diagramAt t).lower i)) =
          range (range ∘ D₁.lower) ∧
        range (fun i => range (σ ∘ ((ofDiffeomorph e he.1).diagramAt t).upper i)) =
          range (range ∘ D₁.upper) ∧
        σ '' range ((ofDiffeomorph e he.1).diagramAt t).w = range D₁.w := by
  set F := ofDiffeomorph e he.1
  obtain ⟨σ, hσ⟩ := exists_biholomorph_of_mdifferentiable ((F.toBase t).trans e)
    (F.mdifferentiable_map ht)
  have hfun : ∀ p, σ p = e (F.toBase t p) := fun p => congrFun (congrArg DFunLike.coe hσ) p
  have hco : (σ : (F.diagramAt t).Surface → D₁.Surface) = e ∘ F.toBase t := funext hfun
  refine ⟨σ, hfun, ?_, ?_, ?_⟩ <;> rw [hco]
  · exact he.2.1
  · exact he.2.2.1
  · rw [← range_comp]
    exact (range_comp e D₀.w).trans he.2.2.2

end Deformation

end FloerAnalysis.Beltrami
