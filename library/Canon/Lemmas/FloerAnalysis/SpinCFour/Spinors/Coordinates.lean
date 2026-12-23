/-
Continuous coordinates in a positive orthonormal frame of a four-manifold.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Frames

/-!
# Coordinates in a frame

The quaternion that a tangent vector has as coordinate in a positive orthonormal frame depends
continuously on the vector.

## Main results

* `FloerAnalysis.IsQuaternionFrame.exists_coord`: the coordinates.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {V : Set X}
  {A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x}

theorem inner_quaternionUnit (q : ℍ[ℝ]) (l : Fin 4) :
    ⟪q, quaternionUnit l⟫ = ![q.re, q.imI, q.imJ, q.imK] l := by
  rw [Quaternion.inner_def, Quaternion.re_mul]
  fin_cases l <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] <;> simp [quaternionUnit]

theorem sum_inner_smul_quaternionUnit (q : ℍ[ℝ]) :
    ∑ l, ⟪q, quaternionUnit l⟫ • quaternionUnit l = q := by
  ext <;> simp only [inner_quaternionUnit, Fin.sum_univ_four, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;> simp [quaternionUnit]

/-- **Coordinates in a frame** depend continuously on the tangent vector. -/
theorem IsQuaternionFrame.exists_coord (hA : IsQuaternionFrame g oX V A) :
    ∃ c : TangentBundle (𝓡∂ 4) X → ℍ[ℝ], ContinuousOn c (TotalSpace.proj ⁻¹' V) ∧
      ∀ x ∈ V, (∀ v : TangentSpace (𝓡∂ 4) x, A x (c ⟨x, v⟩) = v) ∧ ∀ q, c ⟨x, A x q⟩ = q := by
  have hc : ∀ x ∈ V, ∀ q,
      ∑ l, g.inner x (A x q) (A x (quaternionUnit l)) • quaternionUnit l = q := fun x hx q => by
    simp_rw [hA.inner_apply x hx]
    exact sum_inner_smul_quaternionUnit q
  have hl : ∀ l, ContinuousOn (fun p : TangentBundle (𝓡∂ 4) X =>
      g.inner p.1 p.2 (A p.1 (quaternionUnit l))) (TotalSpace.proj ⁻¹' V) := fun l p hp => by
    have hw : ContinuousWithinAt (fun p : TangentBundle (𝓡∂ 4) X =>
        (⟨p.1, A p.1 (quaternionUnit l)⟩ : TangentBundle (𝓡∂ 4) X)) (TotalSpace.proj ⁻¹' V) p :=
      (hA.continuousOn (p.1, quaternionUnit l) ⟨hp, mem_univ _⟩).comp
        (f := fun p : TangentBundle (𝓡∂ 4) X => (p.1, quaternionUnit l))
        ((FiberBundle.continuous_proj _ _).prodMk continuous_const).continuousWithinAt
        fun p' hp' => ⟨hp', mem_univ _⟩
    have h : ContinuousWithinAt (fun p : TangentBundle (𝓡∂ 4) X =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) p.1
          (g.inner p.1 p.2 (A p.1 (quaternionUnit l)))) (TotalSpace.proj ⁻¹' V) p :=
      (g.contMDiff.continuous.continuousAt.comp_continuousWithinAt
        (FiberBundle.continuous_proj _ _).continuousWithinAt).clm_bundle_apply₂
          (F₁ := EuclideanSpace ℝ (Fin 4)) (F₂ := EuclideanSpace ℝ (Fin 4))
          continuousWithinAt_id hw
    simp only [FiberBundle.continuousWithinAt_totalSpace] at h
    exact h.2
  refine ⟨fun p => ∑ l, g.inner p.1 p.2 (A p.1 (quaternionUnit l)) • quaternionUnit l,
    continuousOn_finsetSum _ fun l _ => (hl l).smul continuousOn_const,
    fun x hx => ⟨fun v => ?_, hc x hx⟩⟩
  obtain ⟨q, rfl⟩ := (hA.bijective hx).2 v
  exact congrArg _ (hc x hx q)

end FloerAnalysis
