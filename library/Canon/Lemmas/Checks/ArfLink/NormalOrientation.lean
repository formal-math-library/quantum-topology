import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Topology.Knot.Seifert.ArfOfLink

/-!
# The orientation of a surface of `ℝ³` by a normal field

A field of normals along a surface of `ℝ³` orients the surface.  The tangent vectors that do not
point outward are the velocities of curves of the surface.

## Main results

* `Checks.ArfLink.exists_hasDerivWithinAt`: the curves.
* `Checks.ArfLink.exists_orientation_normal`: the orientation.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ArfLink

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {f : S → EuclideanSpace ℝ (Fin 3)}

/-- A tangent vector of a surface that does not point outward is the velocity of a curve. -/
theorem exists_hasDerivWithinAt {x : S} (hf : MDifferentiableAt (𝓡∂ 2) (𝓡 3) f x)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : 0 ≤ v 0) :
    ∃ γ : ℝ → S, γ 0 = x ∧ HasDerivWithinAt (fun s => f (γ s))
      (mfderiv (𝓡∂ 2) (𝓡 3) f x v : EuclideanSpace ℝ (Fin 3)) (Ici 0) 0 := by
  set z := extChartAt (𝓡∂ 2) x x with hz
  have hz0 : 0 ≤ z 0 := by
    have h : z ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x (mem_extChartAt_target x)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  refine ⟨fun s => (extChartAt (𝓡∂ 2) x).symm (z + s • v), ?_, ?_⟩
  · show (extChartAt (𝓡∂ 2) x).symm (z + (0 : ℝ) • v) = x
    rw [zero_smul, add_zero]
    exact extChartAt_to_inv x
  · let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡 3) f x
    have h1 : HasFDerivWithinAt (f ∘ (extChartAt (𝓡∂ 2) x).symm) D (range (𝓡∂ 2)) z :=
      hf.hasMFDerivAt.2
    have h2 : HasDerivWithinAt (fun s : ℝ => z + s • v) v (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z).hasDerivWithinAt
    have h3 : HasFDerivWithinAt (f ∘ (extChartAt (𝓡∂ 2) x).symm) D (range (𝓡∂ 2))
        (z + (0 : ℝ) • v) := by rwa [zero_smul, add_zero]
    refine h3.comp_hasDerivWithinAt 0 h2 fun s hs => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ z 0 + s * v 0
    exact add_nonneg hz0 (mul_nonneg hs hv)

private theorem cons_comp_finCongr {X : Type*} {n : ℕ} (h : n = 2) (a : X) (w : Fin n → X) :
    (Fin.cons a w : Fin (n + 1) → X) ∘ finCongr (congrArg (· + 1) h.symm) =
      ![a, w (finCongr h.symm 0), w (finCongr h.symm 1)] := by
  subst h
  funext i
  fin_cases i <;> rfl

private theorem det_basisFun (a u v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, u, v] =
      (Matrix.of ![u.ofLp, v.ofLp, a.ofLp]).det := by
  rw [Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

/-- **The orientation of a surface of `ℝ³` by a normal field.**  A tangent frame is positive if,
followed by the normal, it is a positive frame of `ℝ³`. -/
theorem exists_orientation_normal [IsManifold (𝓡∂ 2) 1 S] (hf : ContMDiff (𝓡∂ 2) (𝓡 3) 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    {N : S → EuclideanSpace ℝ (Fin 3)} (hN : Continuous N) (h0 : ∀ x, N x ≠ 0)
    (hn : ∀ x v, inner ℝ (N x) (mfderiv (𝓡∂ 2) (𝓡 3) f x v : EuclideanSpace ℝ (Fin 3)) = 0) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) S, ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
      0 < (Matrix.of ![(mfderiv (𝓡∂ 2) (𝓡 3) f x (b 0) : EuclideanSpace ℝ (Fin 3)).ofLp,
          (mfderiv (𝓡∂ 2) (𝓡 3) f x (b 1) : EuclideanSpace ℝ (Fin 3)).ofLp, (N x).ofLp]).det ↔
        (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
          o.toFun x := by
  have e : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (congrArg (· + 1) e.symm))
  have hN' : ∀ x, N x ∉ range (mfderiv (𝓡∂ 2) (𝓡 3) f x) := fun x ⟨v, hv⟩ => h0 x (by
    have h := hn x v
    rw [hv] at h
    exact inner_self_eq_zero.1 h)
  refine ⟨.ofTransverse B hf hN hinj hN', fun x b => ?_⟩
  set c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x) :=
    b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hc
  have h1 := Manifold.transverseForm_ne_zero B (hinj x) (hN' x)
  have h2 : Manifold.transverseForm (I := 𝓡∂ 2) B f N x c =
      (Matrix.of ![(mfderiv (𝓡∂ 2) (𝓡 3) f x (b 0) : EuclideanSpace ℝ (Fin 3)).ofLp,
          (mfderiv (𝓡∂ 2) (𝓡 3) f x (b 1) : EuclideanSpace ℝ (Fin 3)).ofLp, (N x).ofLp]).det := by
    rw [Manifold.transverseForm_apply, Basis.det_reindex]
    refine (congrArg _ (cons_comp_finCongr e (N x) fun i =>
      (mfderiv (𝓡∂ 2) (𝓡 3) f x (c i) : EuclideanSpace ℝ (Fin 3)))).trans
        ((det_basisFun _ _ _).trans ?_)
    simp [hc]
  rw [← h2, Manifold.Orientation.ofTransverse_toFun, Basis.orientation, ray_eq_iff]
  exact (sameRay_smul_right_iff_of_ne c.det_ne_zero
    (Manifold.alternatingMap_apply_basis_ne_zero c h1)).symm.trans
    (by rw [← AlternatingMap.eq_smul_basis_det c])

end Checks.ArfLink
