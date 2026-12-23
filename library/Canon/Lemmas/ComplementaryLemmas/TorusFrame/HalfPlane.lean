/-
Charts with values in the half-plane from parametrised pieces of a space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts from parametrised pieces

A piece of a space that is parametrised by an open part of the half-plane `{z : ℂ | 0 ≤ re z}` is
the domain of a chart with values in the half-plane `EuclideanHalfSpace 2`.

## Main results

* `ComplementaryLemmas.TorusFrame.exists_chart`
-/

open Set Topology

noncomputable section

namespace ComplementaryLemmas.TorusFrame

/-- The half-plane of complex numbers with nonnegative real part is the half-plane of the charts
of a surface with boundary. -/
def halfPlane : {z : ℂ // 0 ≤ z.re} ≃ₜ EuclideanHalfSpace 2 where
  toFun z := ⟨!₂[z.1.re, z.1.im], z.2⟩
  invFun v := ⟨⟨v.1 0, v.1 1⟩, v.2⟩
  left_inv _ := rfl
  right_inv v := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun v : EuclideanHalfSpace 2 =>
        ((v.1 0 : ℝ) : ℂ) + (v.1 1 : ℝ) * Complex.I := by fun_prop
    refine this.congr fun v => ?_
    apply Complex.ext <;> simp

/-- A piece of a space that is parametrised by an open part of the half-plane is the domain of a
chart, whose first coordinate is the real part of the parameter. -/
theorem exists_chart {S : Type*} [TopologicalSpace S] {W : Set ℂ} (hW : IsOpen W)
    {f : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W} → S} (hf : IsOpenEmbedding f)
    (z : {z : {z : ℂ // 0 ≤ z.re} // z.1 ∈ W}) :
    ∃ e : OpenPartialHomeomorph S (EuclideanHalfSpace 2), f z ∈ e.source ∧
      (e (f z)).1 0 = z.1.1.re := by
  let U : TopologicalSpace.Opens {z : ℂ // 0 ≤ z.re} :=
    ⟨{z | z.1 ∈ W}, hW.preimage continuous_subtype_val⟩
  have hU : Nonempty U := ⟨z⟩
  let e₁ : OpenPartialHomeomorph U S := IsOpenEmbedding.toOpenPartialHomeomorph (X := U) f hf
  let e₂ : OpenPartialHomeomorph U {z : ℂ // 0 ≤ z.re} := U.openPartialHomeomorphSubtypeCoe hU
  let e := (e₁.symm.trans e₂).trans halfPlane.toOpenPartialHomeomorph
  have h1 : e₁.symm (f z) = z := e₁.left_inv (mem_univ z)
  refine ⟨e, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact e₁.map_source (mem_univ z)
    · exact mem_univ _
  · show (halfPlane (e₂ (e₁.symm (f z)))).1 0 = _
    rw [h1]
    rfl

end ComplementaryLemmas.TorusFrame
