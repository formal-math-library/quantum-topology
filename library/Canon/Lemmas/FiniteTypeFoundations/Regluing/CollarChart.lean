/-
Coordinates along a surface patch and a transverse velocity.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.GroupTheory.Perm.Fin

/-!
# Coordinates along a surface patch

A smooth patch of a surface in a three-manifold and a velocity transverse to it give coordinates
of the manifold in which the patch is the plane `v 2 = 0` and the velocity is the third axis.
They preserve orientation when the velocity followed by the two axes of the patch is positive.

## Main definitions

* `planePart`: the projection to the first two coordinates.

## Main results

* `exists_collarChart`: the coordinates.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- The first two coordinates of a point of three-space. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      (EuclideanSpace.proj (Fin.castSucc i) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))

/-- The coordinates of the plane part. -/
@[simp]
theorem planePart_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    planePart v i = v i.castSucc := by
  simp [planePart]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {f : EuclideanSpace ℝ (Fin 2) → M}

/-- Coordinates in which a patch is a coordinate plane and a transverse velocity the third
axis. -/
theorem exists_collarChart (hf : Continuous f) (hfs : ContMDiffAt (𝓡 2) (𝓡 3) ∞ f 0)
    {d : TangentSpace (𝓡 3) (f 0)} {B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f 0))}
    (hB0 : B 0 = mfderiv (𝓡 2) (𝓡 3) f 0 (EuclideanSpace.single 0 1))
    (hB1 : B 1 = mfderiv (𝓡 2) (𝓡 3) f 0 (EuclideanSpace.single 1 1)) (hB2 : B 2 = d)
    (hB : oM.toFun (f 0) =
      (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation) :
    ∃ K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M,
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ K.source ∧ K 0 = f 0 ∧
      (∀ v ∈ K.source, v 2 = 0 → K v = f (planePart v)) ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) K 0 ∧
      (Manifold.Orientation.euclidean 3).PreservesAt oM K 0 ∧
      ∀ γ : ℝ → M, γ 0 = f 0 → MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 →
        mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ) = d →
        HasDerivAt (fun t => K.symm (γ t)) (EuclideanSpace.single 2 1) 0 := by
  set χ := chartAt (EuclideanSpace ℝ (Fin 3)) (f 0)
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) f 0
  let d' : EuclideanSpace ℝ (Fin 3) := d
  let B' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := B
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    T.comp planePart + (EuclideanSpace.proj (2 : Fin 3)).smulRight d'
  let A' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv B' (Equiv.refl _)).toContinuousLinearEquiv
  have hA'b : ∀ i, A' (EuclideanSpace.single i 1) = B' i := fun i => by
    simpa [A', EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv_apply i B' (Equiv.refl _)
  have hAb : ∀ i, A (EuclideanSpace.single i 1) = B' i := by
    have h0 : planePart (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    have h1 : planePart (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    have h2 : planePart (EuclideanSpace.single 2 1) = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    intro i
    fin_cases i
    · refine Eq.trans ?_ hB0.symm
      show T (planePart (EuclideanSpace.single 0 1)) +
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 • d' = T _
      simp [h0]
    · refine Eq.trans ?_ hB1.symm
      show T (planePart (EuclideanSpace.single 1 1)) +
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 • d' = T _
      simp [h1]
    · refine Eq.trans ?_ hB2.symm
      show T (planePart (EuclideanSpace.single 2 1)) +
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 • d' = d'
      simp [h2]
  have hAA' : A = (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by
        simpa [EuclideanSpace.basisFun_apply] using (hAb i).trans (hA'b i).symm)
  -- the coordinates read in the preferred chart
  let ℓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v => χ (f (planePart v)) + v 2 • d'
  have hχf : ContDiffAt ℝ ∞ (χ ∘ f) 0 := (contMDiffAt_iff_target.1 hfs).2.contDiffAt
  have hTf : HasFDerivAt (χ ∘ f) T 0 := by
    have h := (hfs.mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, CompTriple.comp_eq,
      Set.range_id] at h
    exact hasFDerivWithinAt_univ.1 h
  have hχf' : ContDiffAt ℝ ∞ (χ ∘ f) (planePart 0) := by rwa [map_zero]
  have hTf' : HasFDerivAt (χ ∘ f) T (planePart 0) := by rwa [map_zero]
  have hℓc : ContDiffAt ℝ ∞ ℓ 0 := (hχf'.comp 0 planePart.contDiff.contDiffAt).add
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).smul
      contDiff_const).contDiffAt
  have hℓd : HasFDerivAt ℓ (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
    hAA' ▸ (hTf'.comp 0 planePart.hasFDerivAt).add
      (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        ).smul_const d')
  have hst := hℓc.hasStrictFDerivAt' hℓd (by simp)
  let K₀ := hst.toOpenPartialHomeomorph ℓ
  have hℓ0 : ℓ 0 = χ (f 0) := by simp [ℓ]
  have hp : f 0 ∈ χ.source := mem_chart_source _ _
  have hO : IsOpen (planePart ⁻¹' (f ⁻¹' χ.source)) :=
    (χ.open_source.preimage hf).preimage planePart.continuous
  let K := (K₀.trans χ.symm).restrOpen _ hO
  have hK₀0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K₀.source := hst.mem_toOpenPartialHomeomorph_source
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K.source := by
    refine ⟨⟨hK₀0, ?_⟩, ?_⟩
    · show ℓ 0 ∈ χ.target
      rw [hℓ0]
      exact χ.map_source hp
    · show f (planePart 0) ∈ χ.source
      rw [map_zero]
      exact hp
  have hKv : ∀ v, K v = χ.symm (ℓ v) := fun v => rfl
  have hK0 : K 0 = f 0 := by rw [hKv, hℓ0, χ.left_inv hp]
  have hKd : HasMFDerivAt (𝓡 3) (𝓡 3) K 0
      (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    refine ⟨K.continuousAt h0, HasFDerivAt.hasFDerivWithinAt ?_⟩
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, CompTriple.comp_eq]
    rw [hK0]
    refine hℓd.congr_of_eventuallyEq ?_
    filter_upwards [hℓc.continuousAt.preimage_mem_nhds
      (χ.open_target.mem_nhds (by rw [hℓ0]; exact χ.map_source hp))] with v hv
    show χ (χ.symm (ℓ v)) = ℓ v
    exact χ.right_inv hv
  refine ⟨K, h0, hK0, fun v hv hv2 => ?_, hKd.mdifferentiableAt, ?_, fun γ hγ0 hγ hγd => ?_⟩
  · rw [hKv]
    show χ.symm (χ (f (planePart v)) + v 2 • d') = _
    rw [hv2, zero_smul, add_zero, χ.left_inv hv.2]
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B' ?_ ?_ ?_
    · exact (Basis.orientation_reindex _ _).symm
    · rw [hK0]
      exact hB
    · have key : (fun i => mfderiv (𝓡 3) (𝓡 3) K 0
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = B' := by
        funext i
        rw [hKd.mfderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        exact hA'b i
      exact lt_of_lt_of_eq one_pos ((congrArg B'.det key).trans B'.det_self).symm
  · have hχγ : HasDerivAt (χ ∘ γ) d' 0 := by
      have h := hγ.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, CompTriple.comp_eq,
        Set.range_id] at h
      rw [hγ0] at h
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ) (𝓡 3) γ 0
      have h' : HasFDerivAt (χ ∘ γ) L 0 := hasFDerivWithinAt_univ.1 h
      exact h'.hasDerivAt.congr_deriv hγd
    have hinv : HasFDerivAt K₀.symm
        (A'.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ((χ ∘ γ) 0) := by
      rw [Function.comp_apply, hγ0, ← hℓ0]
      exact hst.to_localInverse.hasFDerivAt
    have h := hinv.comp_hasDerivAt 0 hχγ
    refine h.congr_deriv ?_
    show A'.symm d' = _
    rw [ContinuousLinearEquiv.symm_apply_eq, hA'b]
    exact hB2.symm

end FiniteTypeFoundations.Regluing
