/-
The degree of the bimodule of crossed red strands, after Webster, Knot invariants and higher
representation theory, §6.1.
-/
import Canon.KLR.BraidingBimodule

/-!
# The degree on `B_w`

## Main definitions

* `KLR.BraidingBimodule.degreePiece Q lam w ν d z`: the piece of degree `z` of `B_w`.
-/

universe u v

open scoped TensorProduct

namespace KLR.BraidingBimodule

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
  (ν : Multiset I)

/-- The scalars act on `B_w` through the algebras. -/
noncomputable instance instModule : Module k (BraidingBimodule Q lam w ν) :=
  Module.compHom _ (algebraMap k
    (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ))

/-- The scalars of `B̃_w` are those of the algebras. -/
theorem algebraMap_smul_mk (r : k) (x : LocalWQuotient Q lam w ν) :
    LocalWQuotient.action Q lam w ν (algebraMap k _ r) x = r • x :=
  LinearMap.congr_fun ((LocalWQuotient.action Q lam w ν).commutes r) x

/-- The quotient map to `B_w` respects the scalars. -/
theorem mk_smul (r : k) (x : LocalWQuotient Q lam w ν) :
    (Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam w ν) (r • x) :
      BraidingBimodule Q lam w ν) =
      r • (show BraidingBimodule Q lam w ν from
        Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam w ν) x) :=
  congrArg (Submodule.Quotient.mk
    (p := LocalWQuotient.violatedSubbimodule Q lam w ν)) (algebraMap_smul_mk Q lam w ν r x).symm

/-- The quotient map from `B̃_w`. -/
noncomputable def mk : LocalWQuotient Q lam w ν →ₗ[k] BraidingBimodule Q lam w ν where
  toFun := Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam w ν)
  map_add' _ _ := rfl
  map_smul' := mk_smul Q lam w ν

/-- The piece of degree `z` of `B_w` for the degree `d` of diagrams: the image in `B_w` of the span
of the `w`-Stendhal diagrams of degree `z`. -/
noncomputable def degreePiece {A : Type*} (d : WStendhalModule.Index lam w ν → A) (z : A) :
    Submodule k (BraidingBimodule Q lam w ν) :=
  Submodule.span k
    ((fun x => mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of x))) '' {x | d x = z})

end KLR.BraidingBimodule
