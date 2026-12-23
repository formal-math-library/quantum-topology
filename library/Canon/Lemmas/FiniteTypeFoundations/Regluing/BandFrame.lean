/-
The positive square of an annulus and of a band in a surface.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Surface.Torus

/-!
# The square of a band

The annulus `Circle × [0, 1]` near the point `(1, 1/2)` is read on the square of angle and height.
This reading preserves orientation, so an orientation preserving band gives a positive frame of
the surface at that point.

## Main definitions

* `annulusSquare`: the reading.

## Main results

* `preservesAt_annulusSquare`, `exists_positive_frame`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

open Manifold (circleExpVelocity)

/-- The point of the annulus with angle `v 0` and height `1/2 + v 1`. -/
def annulusSquare (v : EuclideanSpace ℝ (Fin 2)) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (v 0), projIcc 0 1 zero_le_one (1 / 2 + v 1))

/-- The square is continuous. -/
theorem continuous_annulusSquare : Continuous annulusSquare :=
  (Circle.exp.continuous.comp (PiLp.continuous_apply 2 _ 0)).prodMk
    (continuous_projIcc.comp (continuous_const.add (PiLp.continuous_apply 2 _ 1)))

/-- The square is smooth where its height is inside the segment. -/
theorem contMDiffAt_annulusSquare {v : EuclideanSpace ℝ (Fin 2)} (hv : |v 1| < 1 / 2) :
    ContMDiffAt (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ annulusSquare v := by
  have hv' := abs_lt.1 hv
  refine ContMDiffAt.prodMk
    ((contMDiff_circleExp.comp (PiLp.proj 2 (fun _ => ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
      ).contMDiff).contMDiffAt) ?_
  refine ContMDiffAt.comp (g := projIcc (0 : ℝ) 1 zero_le_one) v
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).contMDiffAt
      (Icc_mem_nhds (by linarith) (by linarith))) ?_
  exact (contDiff_const.add (PiLp.proj 2 (fun _ => ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
    ).contDiff).contMDiff.contMDiffAt

/-- The square is injective near its middle. -/
theorem injOn_annulusSquare : InjOn annulusSquare {v | |v 0| < 1 ∧ |v 1| < 1 / 2} := by
  rintro v ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩ e
  rw [abs_lt] at hv0 hv1 hw0 hw1
  obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 e
  have h0 : v 0 = w 0 := by
    have h2 := Real.two_le_pi
    refine (Circle.arg_exp (x := v 0) (by linarith) (by linarith)).symm.trans
      (Eq.trans ?_ (Circle.arg_exp (x := w 0) (by linarith) (by linarith)))
    exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) e₀
  have h1 : v 1 = w 1 := by
    simp only [annulusSquare] at e₁
    rw [projIcc_of_mem _ (show 1 / 2 + v 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
      projIcc_of_mem _ (show 1 / 2 + w 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at e₁
    simpa using e₁
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

/-- The square preserves orientation at its middle. -/
theorem preservesAt_annulusSquare :
    MDifferentiableAt (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) annulusSquare 0 ∧
      (Manifold.Orientation.euclidean 2).PreservesAt
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) annulusSquare 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let P := projIcc (0 : ℝ) 1 zero_le_one
  let f₁ : EuclideanSpace ℝ (Fin 2) → Circle := fun v => Circle.exp (v 0)
  let f₂ : EuclideanSpace ℝ (Fin 2) → Icc (0 : ℝ) 1 := fun v => P (1 / 2 + v 1)
  have hz : f₁ 0 = Circle.exp 0 := by simp [f₁]
  have hh : ((f₂ 0 : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
    simp only [f₂, P, PiLp.zero_apply, add_zero]
    rw [projIcc_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  have h₁ : HasMFDerivAt (𝓡 2) (𝓡 1) f₁ 0
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).comp p₀) := by
    refine HasMFDerivAt.comp (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0) (0 : EuclideanSpace ℝ (Fin 2))
      ?_ p₀.hasFDerivAt.hasMFDerivAt
    simpa using (Manifold.mdifferentiableAt_circleExp 0).hasMFDerivAt
  -- the differential of the projection to the segment
  have hPd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) P (1 / 2) :=
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt one_ne_zero
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡∂ 1) P (1 / 2)
  have hD : D 1 = EuclideanSpace.single 0 1 := by
    have hval : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (P (1 / 2))
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 (by
        simp only [P]
        rw [projIcc_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
        norm_num)
    have hcomp := hval.comp (1 / 2 : ℝ) hPd.hasMFDerivAt
    have hid : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ) (Subtype.val ∘ P) (1 / 2)
        (ContinuousLinearMap.id ℝ ℝ) := by
      refine (hasMFDerivAt_id (I := 𝓘(ℝ)) (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      show (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t
      rw [projIcc_of_mem _ ht]
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hasMFDerivAt_unique hcomp hid)
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    refine Eq.trans ?_ (this.trans (by simp))
    rfl
  have h₂ : HasMFDerivAt (𝓡 2) (𝓡∂ 1) f₂ 0 (D.comp p₁) := by
    refine HasMFDerivAt.comp (g := P) (f := fun v : EuclideanSpace ℝ (Fin 2) => 1 / 2 + v 1)
      (0 : EuclideanSpace ℝ (Fin 2)) ?_ (p₁.hasFDerivAt.const_add (1 / 2)).hasMFDerivAt
    rw [show 1 / 2 + (0 : EuclideanSpace ℝ (Fin 2)) 1 = (1 / 2 : ℝ) by simp]
    exact hPd.hasMFDerivAt
  have hd := h₁.prodMk h₂
  refine ⟨hd.mdifferentiableAt, ?_⟩
  let e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) (f₁ 0)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 1) (f₂ 0)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  let cf : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := Surface.circleFrame (f₁ 0)
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (cf.prod e).reindex finSumFinEquiv
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hB0 : B 0 = (cf 0, 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_zero cf e
  have hB1 : B 1 = (0, e 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_one cf e
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin hn
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis B ?_ ?_ ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have hi : (Manifold.Orientation.icc (0 : ℝ) 1).toFun (f₂ 0) = Manifold.Orientation.line :=
      if_pos (by rw [hh]; norm_num)
    refine (congrArg (fun w => _root_.Orientation.prod
      (Surface.circleOrientation.toFun (f₁ 0)) w) hi).trans ?_
    exact _root_.Orientation.prod_orientation_of_finrank_eq_one finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin hn cf e B hB0 hB1
  · have key : (fun i => mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) annulusSquare 0
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = B := by
      rw [show annulusSquare = fun v => (f₁ v, f₂ v) from rfl, hd.mfderiv]
      funext i
      have hcf : cf 0 = circleExpVelocity 0 := by
        show (Surface.circleFrame (f₁ 0) 0 : EuclideanSpace ℝ (Fin 1)) = _
        rw [Surface.circleFrame_apply, hz, Surface.circleTangent_exp, one_smul]
      fin_cases i
      · refine Eq.trans ?_ hB0.symm
        refine Prod.ext ?_ ?_
        · show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (p₀ _) = cf 0
          simp [hcf, p₀, circleExpVelocity]
        · show D (p₁ _) = 0
          simp [p₁]
      · refine Eq.trans ?_ hB1.symm
        refine Prod.ext ?_ ?_
        · show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (p₀ _) = 0
          simp [p₀]
          exact map_zero _
        · show D (p₁ _) = e 0
          simp [p₁, hD, e]
    exact lt_of_lt_of_eq one_pos ((congrArg B.det key).trans B.det_self).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {bS : Circle × Icc (0 : ℝ) 1 → S}

/-- An orientation preserving band gives a positive frame at the middle of its core: the
velocities along the angle and along the height. -/
theorem exists_positive_frame (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ bS)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡∂ 2) (bS (annulusSquare 0))),
      b.orientation = o.toFun (bS (annulusSquare 0)) ∧ ∀ i, b i =
        mfderiv (𝓡 2) (𝓡∂ 2) (bS ∘ annulusSquare) 0
          (EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) 1) := by
  obtain ⟨hd, hq⟩ := preservesAt_annulusSquare
  obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.PreservesAt.comp (hor (annulusSquare 0)) hq
    (hsm.mdifferentiableAt (by simp)) hd
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  refine ⟨e.map A, ?_, fun i => ?_⟩
  · refine Eq.trans ?_ hAo
    refine (Basis.orientation_map e A).trans ?_
    refine Eq.trans ?_ (Equiv.congr_fun (_root_.Orientation.reindex_refl
      (R := ℝ) (M := TangentSpace (𝓡∂ 2) ((bS ∘ annulusSquare) 0))) _).symm
    exact congrArg (fun z => (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A) z)
      (Basis.orientation_reindex _ _)
  · refine (Basis.map_apply e A i).trans ((hA _).trans ?_)
    simp [e]

end FiniteTypeFoundations.Regluing
