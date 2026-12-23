import Canon.Hopf.FDRep.Braided

/-!
# The braiding determined by a universal R-matrix

For a quasitriangular Hopf algebra `(A, R)` over a field, the family of isomorphisms
`c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` of finite-dimensional representations obtained by acting with `R`
and then flipping the two factors.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The braiding determined by a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ` of a Hopf algebra `A` over
a field `k`: for finite-dimensional representations `X` and `Y` of `A`, the isomorphism
`c_{X,Y}` of representations from `X ⊗ Y` to `Y ⊗ X` that acts by `R` on `X ⊗ Y` and then
flips the two factors, `c_{X,Y} (x ⊗ y) = ∑ bᵢ y ⊗ aᵢ x`.  It is the component at `X` and `Y`
of the braiding of the braided monoidal category `Hopf.FDRep.braidedCategory hR` of
finite-dimensional representations of `A`.

See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.216 -/
noncomputable def rMatrixBraiding (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    X ⊗ Y ≅ Y ⊗ X :=
  (braidedCategory hR).braiding X Y

end FDRep

end Hopf
