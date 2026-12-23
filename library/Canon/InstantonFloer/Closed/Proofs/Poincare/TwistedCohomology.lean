/-
The twisted cohomology of degree one of flat connections from exactness in a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.CovariantForms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.FrameBridge
import Canon.Lemmas.Gauge.CohomologyInvariance
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.TwistedSignature.MetricIndependence
import Canon.Lemmas.InstantonFloer.Closed.ClosedForms
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# The first twisted cohomology from exactness in a frame

Where every `b` with `*d_A b = 0` is `d_A φ`, the first cohomology of the covariant derivative
complex of the connection with the components `A` vanishes.  This holds at the trivial connection
over a perfect fundamental group, so at every reducible flat connection of a homology sphere.

## Main results

* `InstantonFloer.Closed.Poincare.subsingleton_twistedCohomology_one_of_exact`: from exactness.
* `InstantonFloer.Closed.Poincare.exists_covDeriv_trivial_eq`: exactness at the trivial connection.
* `InstantonFloer.Closed.Poincare.subsingleton_twistedCohomology_one`: all flat connections of a
  homology sphere whose irreducible ones are exact.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)
open FarTopology.InstantonClosed

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M}

/-- **The first cohomology vanishes where closed components are exact.** -/
theorem subsingleton_twistedCohomology_one_of_exact (hA : IsConnection A)
    (hex : ∀ b, IsConnection b → starCovCurl e A b = 0 →
      ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ x, (φ x).re = 0) ∧
        covDeriv e A φ = b) :
    Subsingleton ((gaugeConnection e hA).twistedCohomology 1) := by
  rw [Gauge.Connection.subsingleton_twistedCohomology_succ_iff]
  intro η hη hd
  have hmat : ∀ (x : M) v, toMatrix (ofMatrixCLM (η x v)) = η x v ∧
      (ofMatrixCLM (η x v)).re = 0 := fun x v => by
    obtain ⟨q, h0, hq⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra (hη.2 x v)
    rw [← hq, Quaternion.ofMatrixCLM_toMatrix]
    exact ⟨rfl, h0⟩
  set b : Form M := fun a x => ofMatrixCLM (η x ![e.toFun a x]) with hb'
  have hb : IsConnection b := fun a => ⟨ofMatrixCLM.contDiff.comp_contMDiff
    (Manifold.IsSmoothForm.contMDiff_apply_vectorField hη.1 (e.contMDiff_toFun a)),
    fun x => (hmat x _).2⟩
  have hform : η = Manifold.ofFrame e.isFrame fun k y => toMatrix (b k y) := funext fun x =>
    oneForm_eq_of_frame (e := e) _ _ fun a => by
      rw [Manifold.ofFrame_apply_frame, hb', (hmat x _).1]
  have hcl : starCovCurl e A b = 0 := funext fun a => funext fun x =>
    Quaternion.toMatrix_injective <| by
      rw [← covariantExtDeriv_oneForm_frame hA (fun k => (hb k).1) a x, ← hform, hd]
      exact (map_zero toMatrix).symm
  obtain ⟨φ, hφ, hφ0, hdφ⟩ := hex b hb hcl
  refine ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0)
    (toMatrix (φ y)), ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).2
      (toMatrixCLM.contDiff.comp_contMDiff hφ), fun x _ => Submodule.subset_span
        (Quaternion.toMatrix_mem_lieAlgebra (hφ0 x))⟩, ?_⟩
  funext x
  refine oneForm_eq_of_frame (e := e) _ _ fun a => ?_
  rw [covariantExtDeriv_function_frame hA hφ, hdφ, hform, Manifold.ofFrame_apply_frame]

/-- **Closed components are exact at the trivial connection** over a perfect fundamental group. -/
theorem exists_covDeriv_trivial_eq [T2Space M] [CompactSpace M] [ConnectedSpace M] {x₀ : M}
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) {b : Form M} (hb : IsConnection b)
    (hcl : starCovCurl e 0 b = 0) :
    ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ x, (φ x).re = 0) ∧
      covDeriv e 0 φ = b := by
  let B := Module.finBasis ℝ ℍ[ℝ]
  let L : Fin (Module.finrank ℝ ℍ[ℝ]) → (ℍ[ℝ] →L[ℝ] ℝ) := fun c =>
    LinearMap.toContinuousLinearMap (B.coord c)
  have hd : ∀ (K : ℍ[ℝ] →L[ℝ] ℝ) {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ k x,
      Manifold.frameDeriv e.toFun k (fun y => K (f y)) x = K (e.deriv k f x) := fun K _ hf k x =>
    deriv_clm_comp e K ((hf x).mdifferentiableAt (by simp)) k
  have hreal : ∀ c, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ k x, Manifold.frameDeriv e.toFun k f x = L c (b k x) := fun c =>
    exists_frameDeriv_eq_of_frameCurl_eq_zero e hπ
      (fun k => (L c).contDiff.comp_contMDiff (hb k).1) fun k x => by
        have h := congrArg (L c) (congrFun (congrFun hcl k) x)
        simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self,
          add_zero, sub_zero, map_sub, map_sum, map_smul, map_zero, smul_eq_mul] at h
        simp only [Manifold.frameCurl, hd _ (hb _).1]
        exact h
  choose f hf hfd using hreal
  let P₀ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    Quaternion.imaginaryPart.subtypeL.comp Quaternion.imaginaryProjection
  have hterm : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f c x • B c := fun c =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (B c)).contDiff.comp_contMDiff (hf c)
  have hsum : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ∑ c, f c x • B c :=
    contMDiff_finsetSum fun c _ => hterm c
  refine ⟨fun x => P₀ (∑ c, f c x • B c), P₀.contDiff.comp_contMDiff hsum, fun x => ?_, ?_⟩
  · exact (Quaternion.imaginaryProjection _).2
  funext k x
  have hderiv : e.deriv k (fun x => ∑ c, f c x • B c) x = b k x := by
    refine B.ext_elem fun c => ?_
    have h := hd (L c) hsum k x
    have hfun : (fun y => L c (∑ c', f c' y • B c')) = f c := funext fun y => by
      simp only [map_sum, map_smul, L, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c (fun c' _ hne => by simp [hne])
        fun hc => absurd (Finset.mem_univ c) hc]
      simp
    rw [hfun, hfd] at h
    exact h.symm
  simp only [covDeriv, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero]
  refine (deriv_clm_comp e P₀ ((hsum x).mdifferentiableAt (by simp)) k).trans ?_
  rw [hderiv]
  exact Quaternion.imaginaryProjection_apply _ ((hb k).2 x)

/-- **The first cohomology of every flat connection** of a homology sphere vanishes when closed
components at irreducible ones are exact: the reducible ones are trivial up to gauge. -/
theorem subsingleton_twistedCohomology_one [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (e : OrientedFrame o) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hex : ∀ A, IsConnection A → starCurvature e A = 0 → IsIrreducible e A →
      ∀ b, IsConnection b → starCovCurl e A b = 0 →
        ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ x, (φ x).re = 0) ∧
          covDeriv e A φ = b)
    (C : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) (hC : C.IsFlat) :
    Subsingleton (C.twistedCohomology 1) := by
  obtain ⟨A, hA, rfl⟩ := exists_gaugeConnection_eq e C
  have hflat := (isFlat_gaugeConnection_iff hA).1 hC
  by_cases hi : IsIrreducible e A
  · exact subsingleton_twistedCohomology_one_of_exact hA (hex A hA hflat hi)
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hπ := commutator_eq_top_of_isIntegralHomologySphere hM x₀
  obtain ⟨k, hk⟩ := (gaugeEquivalent_gaugeConnection_iff (e := e) isConnection_trivial hA).2
    (exists_eq_gaugeTransform_zero hπ hA hflat hi)
  have h0 : Subsingleton
      ((gaugeConnection e (isConnection_trivial (M := M))).twistedCohomology 1) :=
    subsingleton_twistedCohomology_one_of_exact _ fun b hb hcl =>
      exists_covDeriv_trivial_eq hπ hb hcl
  exact (k.twistedCohomologyEquiv (fun a ha => Gauge.isUnit_and_inverse_mem_specialUnitaryGroup ha)
    hk 1).symm.injective.subsingleton

end InstantonFloer.Closed.Poincare

end
