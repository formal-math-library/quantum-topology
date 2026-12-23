import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism
import Canon.OblomkovRozansky.Closure

/-!
# The closure map to `𝒳_2`

Cutting out the locus of `𝒳_2` where `g₁⁻¹ X g₁` is upper triangular is the first step of the inverse
of the Knörrer functor; the matrix `Y'` of the first copy is the variable along which its second step
pushes forward.  On this locus the closure map `(X, Y) ↦ (X, e, Y)` lifts to
`((X, Y, v), Y') ↦ (X, 1, Y', 1, Y)`.

## Main definitions

* `FurtherTheory.closureSlice n`: the map `((X, Y, v), Y') ↦ (X, 1, Y', 1, Y)`.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

open FreeTriple (matrixPart)

variable {n : ℕ}

theorem comp_matrixPart_mem {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun h : EquivGroup Unit n 1 => a (matrixPart h)) ∈ equivGroupRing unitFunctions n 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨p, rfl⟩ | rfl
    · exact matrixPart_mem p.1 p.2
    · convert Subalgebra.prod_mem (equivGroupRing unitFunctions n 1)
        (t := Finset.univ) fun (i : Fin n) _ =>
          (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, i), rfl⟩)) :
            (fun h : EquivGroup Unit n 1 => ((matrixPart h).val i i)⁻¹) ∈
              equivGroupRing unitFunctions n 1) using 1
      funext h
      simp [Matrix.det_of_isUpperTriangular (FreeTriple.blockTriangular_matrixPart h),
        Finset.prod_inv_distrib]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The map `((X, Y, v), Y') ↦ (X, 1, Y', 1, Y)`, equivariant for the diagonal of `B` in
`G × B²`. -/
def closureSlice (n : ℕ) : DiagonalMorphism (restrictedSpace n) (configurationSpace n 2) where
  toFun := closurePoint
  hom := ⟨⟨matrixPart, rfl⟩, fun _ _ => rfl⟩
  regular _ := comp_closurePoint_mem
  regular_hom _ := comp_matrixPart_mem
  map_smul := closurePoint_smul

@[simp]
theorem closureSlice_groupHom (h : EquivGroup Unit n 1) :
    (closureSlice n).groupHom h = closureHom n h :=
  rfl

end FurtherTheory
