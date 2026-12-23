/-
The rational first homology of the standard surface with its intersection form.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Topology.Knot.Kontsevich.Word
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The coefficients of the diagrams of homology cylinders

The series of a homology cylinder over `F_g` are read in diagrams coloured by `H₁(F_g; ℚ)`.  The
isomorphism with the diagrams coloured by `i⁺`, `i⁻` uses the classes of the meridians and the
parallels, whose intersection numbers are those of a symplectic basis.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.RationalHomology g`: the space `H_ℚ`.
* `FiniteTypeFoundations.CylinderLie.rationalMeridian i`, `rationalParallel i`: the classes `α_i`,
  `β_i` in it.
* `FiniteTypeFoundations.CylinderLie.IsIntersectionForm ω`: `ω` is the intersection form on `H_ℚ`.
* `FiniteTypeFoundations.CylinderLie.leftBracketedWord g`: the word used at both ends of a
  homology cylinder.
-/

open scoped TensorProduct

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- The rational first homology `H_ℚ` of `F_g`, as `ℚ ⊗ H₁(F_g; ℤ)`.  It is the singular homology of
`F_g` with rational coefficients, by
`FiniteTypeFoundations.CylinderLie.RationalHomology.existsUnique_linearEquiv_singularHomology`.

See more: chm-functorial-lmo-invariant p.44
Convention: the homology with rational coefficients is written as the tensor product with the integral one. -/
def RationalHomology (g : ℕ) : Type :=
  ℚ ⊗[ℤ] firstHomology (standardSurface g)
deriving AddCommGroup, Module ℚ

/-- The class `α_i` of the meridian of handle `i` in `H₁(F_g; ℚ)`. In singular homology with
rational coefficients it is the class of the loop around the handle, by
`FiniteTypeFoundations.CylinderLie.apply_rationalMeridian_and_rationalParallel`.

See more: chm-functorial-lmo-invariant p.8 -/
def rationalMeridian {g : ℕ} (i : Fin g) : RationalHomology g :=
  (1 : ℚ) ⊗ₜ[ℤ] meridianClass i

/-- The class `β_i` of the parallel of handle `i` in `H₁(F_g; ℚ)`. In singular homology with
rational coefficients it is the class of the loop over the handle, by
`FiniteTypeFoundations.CylinderLie.apply_rationalMeridian_and_rationalParallel`. With the classes of
the meridians these classes are a basis of `H_ℚ`, by
`FiniteTypeFoundations.CylinderLie.exists_basis_rationalHomology`. The direction of the parallel is
that with `α_i · β_i = 1` in the homological intersection form of `F_g`:
`FiniteTypeFoundations.CylinderLie.isIntersectionForm_iff_cupProduct`.

See more: chm-functorial-lmo-invariant p.8 -/
def rationalParallel {g : ℕ} (i : Fin g) : RationalHomology g :=
  (1 : ℚ) ⊗ₜ[ℤ] parallelClass i

/-- `ω` is the **intersection form** on `H_ℚ = H₁(F_g; ℚ)`: the alternating form whose values on
the classes of the meridians and parallels are their intersection numbers, `α_i · β_i = 1` and all
others between two of these classes zero, apart from `β_i · α_i = -1`.  It is the homological
intersection of `F_g`, `(α ∩ [F_g]) · (β ∩ [F_g]) = (α ∪ β)[F_g]` for cocycles `α`, `β` of
`(F_g, ∂F_g)` and the orientation whose boundary is the rim run anticlockwise seen from above:
`FiniteTypeFoundations.CylinderLie.isIntersectionForm_iff_cupProduct`.

See more: chm-functorial-lmo-invariant p.8
Convention: given by the intersection numbers of the system of meridians and parallels, which is a basis of the homology; the sign is that of the orientation of F_g by the normal out of V_g. -/
def IsIntersectionForm {g : ℕ}
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) : Prop :=
  (∀ x, ω x x = 0) ∧ ∀ i j,
    ω (rationalMeridian i) (rationalMeridian j) = 0 ∧
      ω (rationalParallel i) (rationalParallel j) = 0 ∧
      ω (rationalMeridian i) (rationalParallel j) = if i = j then 1 else 0

/-- The left-bracketed word `(⋯((••)•)⋯•)` of length `n` in the letter `•`. The word of length
`n + 1` is that of length `n` times one letter:
`FurtherTheory.CylinderValues.leftBracketedWord_succ`.

See more: chm-functorial-lmo-invariant p.43
Convention: the empty word for `n = 0`. -/
def leftBracketedWord (n : ℕ) : NonAssocWord Unit :=
  NonAssocWord.standard (FreeMonoid.ofList (List.replicate n ()))

end FiniteTypeFoundations.CylinderLie

end
