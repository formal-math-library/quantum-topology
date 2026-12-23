/-
Positive uniformisations have orientation-preserving groups.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The group of a positively oriented hyperbolic structure

Möbius transformations preserve the orientation of the coordinates `(x, y, log t)` and the mirror
reverses it. So the group of a structure whose projection preserves orientation consists of Möbius
transformations.

## Main results

* `Hyperbolic.CompleteStructure.IsPositive.isOriented`.
-/

noncomputable section

open Complex
open scoped Manifold Topology MatrixGroups

namespace Hyperbolic

open CoordinateModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I₀ 1 M]

/-- A map of Euclidean 3-space which preserves orientation at a point is differentiable there. -/
theorem mdifferentiableAt_of_euclidean_preservesAt {o : Manifold.Orientation I₀ M}
    {f : EuclideanSpace ℝ (Fin 3) → M} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o f x) :
    MDifferentiableAt (𝓡 3) I₀ f x := by
  by_contra hf
  obtain ⟨A, hA, -⟩ := h
  have h0 : ∀ v, A v = 0 := fun v => by
    rw [hA, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  exact hv (A.injective ((h0 v).trans (map_zero A).symm))

/-- In the coordinates `(x, y, log t)` a Möbius transformation preserves orientation. -/
theorem preservesAt_moebius_logChart (A : SL(2, ℂ)) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun x => logChartHomeomorph.symm (moebius A (logChart x))) x₀ := by
  let e' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℂ × ℝ :=
    { toFun := fun x => ((x 0 : ℂ) + x 1 * I, x 2)
      invFun := fun y => WithLp.toLp 2 ![y.1.re, y.1.im, y.2]
      map_add' := fun x y => by
        refine Prod.ext ?_ rfl
        simp only [PiLp.add_apply, ofReal_add, Prod.mk_add_mk]
        ring
      map_smul' := fun c x => by
        refine Prod.ext ?_ rfl
        simp only [PiLp.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, Prod.smul_mk,
          real_smul]
        ring
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun y => by simp [re_add_im] }
  let e := e'.toContinuousLinearEquiv
  let g : ℂ × ℝ → ℂ × ℝ := (fun y => (y.1, Real.log y.2)) ∘ coordinateMap (moebius A) ∘
    fun y => (y.1, Real.exp y.2)
  have hψ : (fun x => logChartHomeomorph.symm (moebius A (logChart x))) = e.symm ∘ g ∘ e := by
    funext x
    show _ = e.symm ((coordinateMap (moebius A) ((logChart x).coords)).1,
      Real.log (coordinateMap (moebius A) ((logChart x).coords)).2)
    rw [coordinateMap_coords]
    rfl
  rw [hψ, Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  set p : UpperHalfSpace := logChart x₀
  have hp : p.coords = ((e x₀).1, Real.exp (e x₀).2) := rfl
  set D := fderiv ℝ (coordinateMap (moebius A)) (p.coords)
  let K : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap (Real.exp (e x₀).2 • ContinuousLinearMap.id ℝ ℝ)
  have hin : HasFDerivAt (fun y : ℂ × ℝ => (y.1, Real.exp y.2)) K (e x₀) := by
    refine (hasFDerivAt_fst.prodMk hasFDerivAt_snd.exp).congr_fderiv ?_
    ext <;> simp [K]
  have hs : (0 : ℝ) < ((moebius A p).coords).2 := (moebius A p).t_pos
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap ((moebius A p).t⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hout : HasFDerivAt (fun y : ℂ × ℝ => (y.1, Real.log y.2)) L ((moebius A p).coords) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := (moebius A p).coords)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (moebius A p).coords)).log hs.ne')).congr_fderiv ?_
    ext <;> simp [L]
  have hg : HasFDerivAt g (L.comp (D.comp K)) (e x₀) := by
    have hc : HasFDerivAt (coordinateMap (moebius A)) D ((e x₀).1, Real.exp (e x₀).2) :=
      (differentiableAt_coordinateMap (moebius A) p).hasFDerivAt
    have h := hc.comp (e x₀) hin
    have hv : coordinateMap (moebius A) ((e x₀).1, Real.exp (e x₀).2) = (moebius A p).coords :=
      coordinateMap_coords _ p
    refine HasFDerivAt.comp (e x₀) ?_ h
    rw [Function.comp_apply, hv]
    exact hout
  have hf := e.symm.hasFDerivAt.comp x₀ (hg.comp x₀ e.hasFDerivAt)
  rw [hf.fderiv]
  set F := (e.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp ((L.comp (D.comp K)).comp
    (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ))
  have hb : (fun j => F (EuclideanSpace.single j (1 : ℝ))) =
      F.toLinearMap ∘ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j; simp
  rw [hb, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have hF : F.toLinearMap.det = (L.comp (D.comp K)).toLinearMap.det :=
    LinearMap.det_conj (L.comp (D.comp K)).toLinearMap e'.symm
  rw [hF, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hscale : ∀ c : ℝ, 0 < c → 0 < (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℂ))
      (c • LinearMap.id (R := ℝ) (M := ℝ))).det := fun c hc => by
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
    simpa using hc
  exact mul_pos (hscale _ (inv_pos.2 hs))
    (mul_pos (det_fderiv_moebius_pos A p) (hscale _ (Real.exp_pos _)))

/-- The group of an oriented manifold consists of Möbius transformations: an orientation-reversing
element would make the projection both preserve and reverse the orientation. -/
theorem CompleteStructure.IsPositive.isOriented {o : Manifold.Orientation I₀ M}
    {S : CompleteStructure M} (h : S.IsPositive o) : S.IsOriented := by
  intro γ hγ
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection γ
  · exact ⟨A, hA.symm⟩
  exfalso
  let flip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Matrix.diagonal ![(1 : ℝ), -1, 1])
      (by simp [Matrix.det_diagonal, Fin.prod_univ_three])).toContinuousLinearEquiv
  have flip_apply : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      flip x i = ![(1 : ℝ), -1, 1] i * x i := by
    intro x i
    fin_cases i <;>
      simp [flip, Matrix.toLinearEquiv, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  set f : EuclideanSpace ℝ (Fin 3) → M := fun x => S.proj
    (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))
  set ψ := fun x => logChartHomeomorph.symm (moebius A (logChart x))
  have hflip : ∀ x, logChart (flip x) = reflection (logChart x) := by
    intro x
    refine UpperHalfSpace.ext ?_ ?_
    · simp [logChart, flip_apply]
    · simp [logChart, flip_apply]
  have hf : f = f ∘ ψ ∘ flip := by
    funext x
    show _ = S.proj (logChartHomeomorph (logChartHomeomorph.symm
      (moebius A (logChart (flip x)))))
    rw [Homeomorph.apply_symm_apply, hflip]
    show _ = S.proj ((moebius A * reflection : UpperHalfSpace ≃ᵢ UpperHalfSpace) (logChart x))
    rw [← hA, S.proj_apply_of_mem hγ]
    rfl
  have hdet : LinearMap.det (flip.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have : (flip.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal ![(1 : ℝ), -1, 1]) := rfl
    rw [this, LinearMap.det_toLin]
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  have hrev := (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
    flip).2 hdet 0
  have hψ0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) ψ
      (flip 0) := by
    exact preservesAt_moebius_logChart A _
  have h1 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 hψ0).comp hrev
    (mdifferentiableAt_of_euclidean_preservesAt hψ0)
    ((flip.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt
      one_ne_zero)
  have h2 := Manifold.Orientation.PreservesAt.comp (f := ψ ∘ flip)
    (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (h (ψ (flip 0)))) h1
    (mdifferentiableAt_of_euclidean_preservesAt
      (h (ψ (flip 0))))
    ((mdifferentiableAt_of_euclidean_preservesAt hψ0).comp 0
      ((flip.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt
        one_ne_zero))
  refine (h 0).not_neg ?_
  have h3 : (Manifold.Orientation.euclidean 3).PreservesAt (-o)
      (f ∘ ψ ∘ flip) 0 := h2
  rw [← hf] at h3
  exact h3

end Hyperbolic

end
