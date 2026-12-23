import Canon.Geometry.Manifold.Euclidean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Homeomorph.Lemmas

open Set
open scoped ContDiff

namespace HT.Witnesses.Geometry.Manifold.Euclidean.Basic

open CoordinateSpace

/-- The identity parametrization of `ℝⁿ = univ ⊆ ℝ^(Fin n)` by `ℝⁿ`. -/
noncomputable def idParam (n : ℕ) : LocalParametrization (univ : Set (Fin n → ℝ)) n where
  toOpenPartialHomeomorph := (Homeomorph.Set.univ (Fin n → ℝ)).symm.toOpenPartialHomeomorph
  smoothOn a := (contDiff_apply ℝ ℝ a).contDiffOn
  linearIndependent u _ := by
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
    funext i a
    rw [Pi.basisFun_apply]
    show fderiv ℝ (fun w : Fin n → ℝ => w a) u (Pi.single i 1) = _
    rw [(hasFDerivAt_apply (𝕜 := ℝ) a u).fderiv]
    rfl

/-- The reflection `x ↦ -x` of the line `ℝ¹ = univ ⊆ ℝ^(Fin 1)`, as a bijection of
`ℝ¹` onto itself: it is its own inverse, and it is smooth along the identity parametrization.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 2, opening paragraph;
Definition 2.1.
Catalogue: ht-def-diffeomorphism. -/
noncomputable def reflection : (univ : Set (Fin 1 → ℝ)) ≃ (univ : Set (Fin 1 → ℝ)) where
  toFun x := ⟨-(x : Fin 1 → ℝ), mem_univ _⟩
  invFun x := ⟨-(x : Fin 1 → ℝ), mem_univ _⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

/-- The reflection, which is its own inverse, is smooth at every point of the line. -/
theorem reflection_smooth (x : (univ : Set (Fin 1 → ℝ))) :
    SmoothAt (univ : Set (Fin 1 → ℝ)) (fun z => (reflection z).1) x :=
  ⟨1, idParam 1, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
    fun a => (contDiff_apply ℝ ℝ a).neg.contDiffOn⟩

/-- The reflection is not the identity: it sends `1` to `-1`. -/
theorem reflection_ne_refl :
    reflection ≠ Equiv.refl _ := by
  intro h
  have := congrArg (fun e : (univ : Set (Fin 1 → ℝ)) ≃ (univ : Set (Fin 1 → ℝ)) =>
    ((e ⟨fun _ => 1, mem_univ _⟩ : (univ : Set (Fin 1 → ℝ))) : Fin 1 → ℝ) 0) h
  norm_num [reflection] at this

end HT.Witnesses.Geometry.Manifold.Euclidean.Basic

