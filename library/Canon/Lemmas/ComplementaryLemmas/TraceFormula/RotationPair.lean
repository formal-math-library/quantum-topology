/-
Rotations among the real-linear automorphisms of the complex plane.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.RotationFinite
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The group `GL(2, ℝ)` as a Lie group

The real-linear automorphisms of `ℂ` are the units of a normed algebra, so Mathlib makes them a Lie
group. They are the invertible real matrices of size two. A pair of inverse rotations is the same at
a finite function of compact support and at its finite conjugates, but not at all smooth functions.

## Main statements

* `ComplementaryLemmas.TraceFormula.planeEquiv`: the matrices are the automorphisms.
* `ComplementaryLemmas.TraceFormula.exists_bump`: smooth functions of compact support separate points.
-/

open Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TraceFormula

/-- The invertible real matrices of size two are the real-linear automorphisms of `ℂ`. -/
def planeEquiv : GL (Fin 2) ℝ ≃* (ℂ →L[ℝ] ℂ)ˣ :=
  Units.mapEquiv ((toLinAlgEquiv Complex.basisOneI).trans
    (Module.End.toContinuousLinearMap ℂ)).toMulEquiv

/-- The matrices and the automorphisms have the same topology. -/
def planeHomeomorph : GL (Fin 2) ℝ ≃ₜ (ℂ →L[ℝ] ℂ)ˣ where
  toEquiv := planeEquiv.toEquiv
  continuous_toFun := Continuous.units_map _ (LinearMap.continuous_of_finiteDimensional
    ((toLinAlgEquiv Complex.basisOneI).trans (Module.End.toContinuousLinearMap ℂ)).toLinearMap)
  continuous_invFun := Continuous.units_map _ (LinearMap.continuous_of_finiteDimensional
    ((toLinAlgEquiv Complex.basisOneI).trans (Module.End.toContinuousLinearMap ℂ)).symm.toLinearMap)

/-- If finitely many functions span the `u i`, then finitely many span their compositions with a
map. -/
theorem finiteDimensional_span_comp {ι κ α β : Type*} {u : ι → α → ℂ}
    (hu : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u))) (φ : β → α) {v : κ → β → ℂ}
    (h : ∀ k, ∃ i, v k = u i ∘ φ) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := by
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ (Set.range u)).map (LinearMap.funLeft ℂ ℂ φ))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
  obtain ⟨i, hi⟩ := h k
  exact ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hi.symm⟩

/-- The group of the rotations of `ℂ`. -/
def rotations : Subgroup (ℂ →L[ℝ] ℂ)ˣ :=
  MonoidHom.range (G := Multiplicative ℝ)
    { toFun θ := planeEquiv (rotation θ.toAdd)
      map_one' := by simp [rotation_zero]
      map_mul' θ η := by simp [rotation_add] }

/-- The rotations are a compact group. -/
theorem isCompact_rotations : IsCompact (rotations : Set (ℂ →L[ℝ] ℂ)ˣ) :=
  (periodic_rotation.comp planeEquiv).compact_of_continuous Real.two_pi_pos.ne'
    (planeHomeomorph.continuous.comp continuous_rotation)

/-- **Finite conjugates fix a pair of rotations.**  If a function of compact support and its
conjugate by `y` are both finite under the rotations on the left, then `y` carries every rotation to
itself or to its inverse. -/
theorem conj_planeEquiv_rotation {f : (ℂ →L[ℝ] ℂ)ˣ → ℂ} (hf : HasCompactSupport f) (h0 : f ≠ 0)
    (y : (ℂ →L[ℝ] ℂ)ˣ)
    (h1 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (θ : ℝ) x =>
      f (planeEquiv (rotation θ) * x))))
    (h2 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (θ : ℝ) x =>
      f (y * (planeEquiv (rotation θ) * x) * y⁻¹)))) (θ : ℝ) :
    y * planeEquiv (rotation θ) * y⁻¹ = planeEquiv (rotation θ) ∨
      y * planeEquiv (rotation θ) * y⁻¹ = (planeEquiv (rotation θ))⁻¹ := by
  have h1' := finiteDimensional_span_comp h1 planeEquiv
    (v := fun θ x => (f ∘ planeEquiv) (rotation θ * x)) fun θ => ⟨θ, funext fun x => by simp⟩
  have h2' := finiteDimensional_span_comp h2 planeEquiv (v := fun θ x => (f ∘ planeEquiv)
    ((planeEquiv.symm y)⁻¹⁻¹ * (rotation θ * x) * (planeEquiv.symm y)⁻¹))
    fun θ => ⟨θ, funext fun x => by simp⟩
  have h := conj_rotation_eq_or_eq_inv (f := f ∘ planeEquiv)
    (hf.comp_homeomorph planeHomeomorph) (fun h => h0 (funext fun x => ?_))
    (planeEquiv.symm y)⁻¹ θ
  · simpa only [← planeEquiv.injective.eq_iff, map_mul, map_inv, inv_inv,
      MulEquiv.apply_symm_apply] using h
  · simpa using congrFun h (planeEquiv.symm x)

/-- Smooth functions of compact support separate a point from finitely many others. -/
theorem exists_bump {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] {x : M} {A : Set M} (hA : A.Finite) (hx : x ∉ A) :
    ∃ f : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f ∧ f x = 1 ∧ ∀ a ∈ A, f a = 0 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hA.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨fun y => (f y : ℝ), Complex.ofRealCLM.contDiff.contMDiff.comp f.contMDiff,
    f.hasCompactSupport.comp_left Complex.ofReal_zero, by simp, fun a ha => ?_⟩
  simp [image_eq_zero_of_notMem_tsupport fun h => hf h ha]

end ComplementaryLemmas.TraceFormula
