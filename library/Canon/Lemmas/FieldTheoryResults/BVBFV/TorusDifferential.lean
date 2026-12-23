/-
An exact one-form on the ends of a cylinder over a torus.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory
import Canon.Lemmas.FieldTheory.BVBFV.CylinderGluing
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# An exact one-form on the ends of a cylinder over a torus

The boundary of a cylinder over a torus carries a function `λ` and a one-form `α` with
`∫ dλ ∧ α ≠ 0`, so that the de Rham differential of a boundary field is not zero.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.TorusDifferential

open _root_.BVBFV CylinderGluing

/-- On a cylinder over a torus some function on the ends has a differential. -/
theorem exists_extDeriv_ne_zero :
    ∃ lam : (y : (bothA (torus 2)).N) → TangentSpace (𝓡 2) y [⋀^Fin 0]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) lam ∧ Manifold.extDeriv (𝓡 2) lam ≠ 0 := by
  have : PreconnectedSpace (Manifold.FlatTorus 2) :=
    inferInstanceAs (PreconnectedSpace (Fin 2 → AddCircle (1 : ℝ)))
  let y : Manifold.FlatTorus 2 := fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hy : 0 ≠ y := fun h => by
    have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (congrFun h 0).symm
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)] at h1
    norm_num at h1
  obtain ⟨f, hf, hf', -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 2)
    (s := {(Sum.inl 0 : (bothA (torus 2)).N)}) (t := {(Sum.inl y : (bothA (torus 2)).N)})
    isClosed_singleton isClosed_singleton (by simpa using hy)
  refine ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 2) y) (Fin 0) (f y),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 f.2, fun hd => ?_⟩
  have h : IsLocallyConstant fun p : (bothA (torus 2)).N => f p :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => Manifold.eventually_eq_of_extDeriv_eq_zero
      ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 f.2) hd p
  have h2 := (h.comp_continuous continuous_inl).apply_eq_of_preconnectedSpace 0 y
  have h3 : (0 : ℝ) = 1 := (hf rfl).symm.trans (h2.trans (hf' rfl))
  exact zero_ne_one h3

/-- Its product with some one-form has a non-zero integral. -/
theorem exists_integral_ne_zero :
    ∃ (lam : (y : (bothA (torus 2)).N) → TangentSpace (𝓡 2) y [⋀^Fin 0]→L[ℝ] ℝ)
      (α : sideForms 2 (bothA (torus 2)).N (bothA (torus 2)).aPart 1),
      Manifold.IsSmoothForm (𝓡 2) lam ∧
      Manifold.integral (𝓡 2) (bothA (torus 2)).boundaryOrientation
        (Manifold.wedgeForms (Manifold.extDeriv (𝓡 2) lam) α.1) ≠ 0 := by
  obtain ⟨lam, hl, hd⟩ := exists_extDeriv_ne_zero
  by_contra! H
  refine hd (Manifold.eq_zero_of_forall_integral_wedge_eq_zero
    (bothA (torus 2)).boundaryOrientation (p := 1) rfl hl.extDeriv fun κ hκ => ?_)
  have h := H lam ⟨κ, hκ, fun _ h => absurd (Set.mem_univ _) h⟩ hl
  rw [Manifold.LocalCohomology.wedgeForms_comm, Manifold.LocalCohomology.integral_smul_form _ _ _
    finrank_euclideanSpace_fin.symm]
  exact mul_eq_zero_of_right _ h

/-- The free theory on the cylinder. -/
abbrev free : BFLikeTheory 2 (bothA (torus 2)).M (1 : Unit → ℤ) where
  Monomial := Empty
  fintypeMonomial := inferInstance
  arity := Empty.elim
  field t := t.elim
  coeffDegree := Empty.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim
  masterEquation _ _ _ _ := Finset.sum_empty

end FieldTheoryResults.BVBFV.TorusDifferential

end
