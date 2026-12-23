/-
The cubic periods of maps of affine three-space on subdivisions of the standard simplex.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.Ptolemy.RelativeClass
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Cubic periods and small chains of one simplex

The chain map to small chains sends a singular three-simplex to its restrictions to finitely many
affine subsimplices. For a smooth map of affine three-space to the matrices of determinant one the
periods of these subsimplices add up to that of the standard simplex, since the difference is a
boundary and chains in the planes of the faces. The latter period is the integral of the density
over the affine simplex.

## Main definitions and results

* `Gauge.periodDensity`: the density of the cubic form of a map of affine three-space.
* `Gauge.cubicPeriod_standard`: the period of the standard simplex as an integral.
* `Gauge.exists_toSmall_period`: the periods of the pieces of a small chain.
-/

open Finsupp SingularSubdivision MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- The value of the cubic form of `g⁻¹ dg` on three matrices of a map of affine three-space. -/
def cubicTrace (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (A 0 * (A 1 * A 2 - A 2 * A 1)).trace

/-- The density of the cubic form of a map of affine three-space to matrices. -/
def periodDensity (g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin 3 → ℝ) : ℂ :=
  3 * cubicTrace fun a => (g x).adjugate * fderiv ℝ g x (Pi.single a 1)

variable (g : GaugeTransformation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (specialLinearMker n))

/-- The density of a smooth map is continuous. -/
theorem continuous_periodDensity : Continuous (periodDensity g.toFun) := by
  have hg : ContDiff ℝ ∞ g.toFun := contMDiff_iff_contDiff.1 g.smooth'
  have hA : ∀ a, Continuous fun x =>
      (g.toFun x).adjugate * fderiv ℝ g.toFun x (Pi.single a 1) := fun a =>
    (hg.continuous.matrix_adjugate).mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact continuous_const.mul
    (((hA 0).mul (((hA 1).mul (hA 2)).sub ((hA 2).mul (hA 1)))).matrix_trace)

/-- **The period of the standard simplex.** -/
theorem cubicPeriod_standard :
    cubicPeriod g (single (Manifold.SmoothSimplex.standard 3) 1) =
      ∫ x in Manifold.affineSimplex 3, periodDensity g.toFun x := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral 𝓘(ℝ, Fin 3 → ℝ) (realCubicForm L g)
      (single (Manifold.SmoothSimplex.standard 3) 1) =
        L (∫ x in Manifold.affineSimplex 3, periodDensity g.toFun x) := by
    intro L
    have hint : IntegrableOn (periodDensity g.toFun) (Manifold.affineSimplex 3) :=
      (continuous_periodDensity g).continuousOn.integrableOn_compact (AffineSimplex.isCompact 3)
    rw [Manifold.chainIntegral_single, Int.cast_one, one_mul, ← L.integral_comp_comm hint,
      Manifold.SmoothSimplex.integral]
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
    have hid : ∀ y ∈ Manifold.affineSimplex 3,
        (Manifold.SmoothSimplex.standard 3).affine 𝓘(ℝ, Fin 3 → ℝ) y = y := fun y hy => by
      rw [Manifold.SmoothSimplex.affine_of_mem _ hy]
      exact Fin.tail_cons (α := fun _ : Fin 4 => ℝ) (1 - ∑ j, y j) y
    have hd : mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        ((Manifold.SmoothSimplex.standard 3).affine 𝓘(ℝ, Fin 3 → ℝ))
        (Manifold.affineSimplex 3) x = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      rw [mfderivWithin_congr hid (hid x hx)]
      exact mfderivWithin_id (AffineSimplex.uniqueMDiffWithinAt hx)
    have hθ : ∀ v : Fin 3 → ℝ, g.maurerCartan x ![v] =
        (g.toFun x).adjugate * fderiv ℝ g.toFun x v := fun v => by
      refine (GaugeTransformation.maurerCartan_apply g x v).trans
        (congrArg ((g.toFun x).adjugate * ·) ?_)
      refine (GaugeTransformation.differentialForm_apply g x v).trans ?_
      exact congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v) mfderiv_eq_fderiv
    refine (Manifold.form_apply_congr_point (realCubicForm L g) (hid x hx) _).trans ?_
    simp only [hd]
    refine (realCubicForm_apply L g x (fun j => Pi.single j (1 : ℝ))).trans ?_
    simp only [hθ, periodDensity, cubicTrace]
    congr 1
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- The periods of boundaries in affine three-space vanish. -/
theorem cubicPeriod_chainBoundary
    (u : Manifold.SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 4 →₀ ℤ) :
    cubicPeriod g (Manifold.chainBoundary 3 u) = 0 := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral 𝓘(ℝ, Fin 3 → ℝ) (realCubicForm L g)
      (Manifold.chainBoundary 3 u) = 0 := fun L =>
    Manifold.chainIntegral_chainBoundary_eq_zero (isSmoothForm_realCubicForm L g)
      (Manifold.form_eq_zero_of_finrank_lt (by simp) _) u
  exact Complex.ext (key _) (key _)

/-- The periods of chains of the plane vanish. -/
theorem cubicPeriod_pushChain_plane {L : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hL : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ L)
    (v : Manifold.SmoothSimplex 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) 3 →₀ ℤ) :
    cubicPeriod g (Manifold.pushChain hL 3 v) = 0 :=
  Complex.ext (Manifold.chainIntegral_pushChain_eq_zero hL (by simp) _ v)
    (Manifold.chainIntegral_pushChain_eq_zero hL (by simp) _ v)

/-- The standard simplex of affine three-space as a continuous map. -/
def standardMap (k : ℕ) : C(Splx k, Fin k → ℝ) :=
  ⟨(Manifold.SmoothSimplex.standard k).1, (Manifold.SmoothSimplex.standard k).continuous⟩

/-- The standard simplex is a smooth map. -/
theorem standardMap_mem (k : ℕ) :
    standardMap k ∈ Manifold.smoothMaps 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) k :=
  (Manifold.SmoothSimplex.standard k).2

open Classical in
/-- **The periods of the pieces of a small chain.** The small chain of a simplex consists of
affine pieces whose periods add up to that of the standard simplex. -/
theorem exists_toSmall_period {Y : Type*} [TopologicalSpace Y] (𝒰 : Set (Set Y))
    (σ : C(Splx 3, Y)) :
    ∃ c : TupleComplex.Chain (Splx 3) 4, toSmall 𝒰 3 (single σ 1) = real σ 3 c ∧
      ∀ (g : GaugeTransformation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (specialLinearMker n))
        (d : Manifold.SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 →₀ ℤ),
        Manifold.toSChain 3 d = real (standardMap 3) 3 c →
          cubicPeriod g d = cubicPeriod g (single (Manifold.SmoothSimplex.standard 3) 1) := by
  -- the homotopy of a simplex as tuples
  have hhop : ∀ (k : ℕ) (τ : C(Splx k, Y)), ∃ h : TupleComplex.Chain (Splx k) (k + 2),
      hop 𝒰 k (single τ 1) = real τ (k + 1) h := fun k τ => by
    refine ⟨∑ j ∈ Finset.range (depth 𝒰 τ),
      TupleComplex.hty bary (k + 1) ((TupleComplex.sd bary (k + 1))^[j] (single (vertices k) 1)),
      ?_⟩
    rw [hop_single, Dsum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Sd_iterate_single, Th_real]
  obtain ⟨h₄, hh₄⟩ := hhop 3 σ
  choose h₃ hh₃ using fun i : Fin 4 => hhop 2 (σ.comp (face 2 i))
  refine ⟨single (vertices 3) 1 - TupleComplex.bdry (Splx 3) 4 h₄ -
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      TupleComplex.map (affine (vertices 3 ∘ i.succAbove)) 4 (h₃ i), ?_, fun g d hd => ?_⟩
  · show single σ 1 - sbdry Y 3 (hop 𝒰 3 (single σ 1)) - hop 𝒰 2 (sbdry Y 2 (single σ 1)) = _
    rw [hh₄, sbdry_single, map_sum]
    simp only [map_smul, hh₃]
    simp only [map_sub, map_sum, map_smul, real_vertices, sbdry_real, face_eq_affine,
      real_comp_affine]
  · obtain ⟨u, hu⟩ := Manifold.exists_toSChain_eq
      (Manifold.real_mem_supported (k := 4) (standardMap_mem 3) h₄)
    choose v hv using fun i : Fin 4 => Manifold.exists_toSChain_eq
      (Manifold.real_mem_supported (k := 3) (standardMap_mem 2) (h₃ i))
    let ℓ : Fin 4 → (Fin 2 → ℝ) → Fin 3 → ℝ := fun i x =>
      Fin.tail (FunOnFinite.linearMap ℝ ℝ i.succAbove (Manifold.barycentric x))
    have hℓ : ∀ i, ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (ℓ i) := fun i =>
      (contDiff_pi.2 fun j : Fin 3 => ((contDiff_apply ℝ ℝ j.succ).comp
        ((LinearMap.toContinuousLinearMap
          (FunOnFinite.linearMap ℝ ℝ i.succAbove)).contDiff.comp
            (Manifold.contDiff_barycentric 2)))).contMDiff
    have hface : ∀ i, (⟨ℓ i, (hℓ i).continuous⟩ : C(Fin 2 → ℝ, Fin 3 → ℝ)).comp (standardMap 2) =
        (standardMap 3).comp (face 2 i) := fun i => ContinuousMap.ext fun t => by
      show Fin.tail (FunOnFinite.linearMap ℝ ℝ i.succAbove (Manifold.barycentric (Fin.tail t.1))) =
        Fin.tail (stdSimplex.map i.succAbove t).1
      rw [Manifold.barycentric_tail t.2.2]
      rfl
    have key : d = single (Manifold.SmoothSimplex.standard 3) 1 - Manifold.chainBoundary 3 u -
        ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • Manifold.pushChain (hℓ i) 3 (v i) := by
      refine Manifold.toSChain_injective (hd.trans ?_)
      simp only [map_sub (Manifold.toSChain 3), map_sum (Manifold.toSChain 3),
        map_smul (Manifold.toSChain 3), map_sub (real (standardMap 3) 3),
        map_sum (real (standardMap 3) 3), map_smul (real (standardMap 3) 3),
        Manifold.toSChain_pushChain, hv, push_real, hface,
        ← Manifold.sbdry_toSChain, hu, sbdry_real, real_vertices, face_eq_affine,
        real_comp_affine]
      congr 2
      exact (Finsupp.mapDomain_single (f := fun σ : Manifold.SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ)
        (Fin 3 → ℝ) 3 => (⟨σ.1, σ.continuous⟩ : C(Splx 3, Fin 3 → ℝ)))).symm
    simp only [key, map_sub, map_sum, map_zsmul, cubicPeriod_chainBoundary,
      cubicPeriod_pushChain_plane, smul_zero, Finset.sum_const_zero, sub_zero]

end Gauge

end
