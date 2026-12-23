/-
Extended type D structures and extendable type D structures.
-/
import Canon.BorderedFloer.TypeD
import Canon.BorderedFloer.ExtendedTorusAlgebra

/-!
# Extended and extendable type D structures

The extended torus algebra allows one passage of the base point, that is one further letter `ρ₀`.
An extended type D structure is a structure over the extended algebra whose differential squares
to `U`, and a type D structure is extendable when it comes from one by setting `ρ₀` to zero.

## Main definitions

* `BorderedFloer.ExtendedTypeD`: extended type D structures.
* `BorderedFloer.TypeD.IsExtendable`: type D structures that have an extension.
* `BorderedFloer.TypeD.IsReduced`: type D structures without coefficients at an idempotent.
-/

namespace BorderedFloer

namespace ExtendedTorusAlgebra

/-- The homomorphism `Ã → A` that sets `ρ₀` to zero.

See more: hrw-bordered-floer-homology p.23 ; hrw-bordered-floer-homology p.29
Convention: it sets U to zero in every matrix entry, which kills exactly the ideal of ρ₀. -/
def reduce : extendedTorusSubalgebra →ₐ[ZMod 2] torusSubalgebra :=
  ((TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).mapMatrix.comp
    extendedTorusSubalgebra.val).codRestrict torusSubalgebra fun a => a.2

/-- The inclusion `A → Ã` of the elements whose paths avoid the base point. -/
def ofTorus : torusSubalgebra →ₐ[ZMod 2] extendedTorusSubalgebra :=
  ((Algebra.ofId (ZMod 2) (DualNumber (ZMod 2))).mapMatrix.comp torusSubalgebra.val).codRestrict
    extendedTorusSubalgebra fun a => by
      show (a.1.map (algebraMap (ZMod 2) (DualNumber (ZMod 2)))).map TrivSqZeroExt.fst ∈
        torusSubalgebra
      simp only [Matrix.map_map, Function.comp_def, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.fst_inl]
      exact a.2

/-- The element of `Ã` that is `ε` times the matrix `B`: a combination of the paths that pass the
base point once. -/
def epsPart (B : Matrix (Fin 4) (Fin 4) (ZMod 2)) : extendedTorusSubalgebra :=
  ⟨B.map TrivSqZeroExt.inr, by
    show (B.map TrivSqZeroExt.inr).map TrivSqZeroExt.fst ∈ torusSubalgebra
    simp only [Matrix.map_map, Function.comp_def, TrivSqZeroExt.fst_inr]
    exact torusSubalgebra.zero_mem⟩

/-- The idempotent `ι₀` or `ι₁` of the extended algebra. -/
def ι (i : ZMod 2) : extendedTorusSubalgebra :=
  ofTorus (TorusAlgebra.ι i)

/-- The central element `U = ρ₁₂₃₀ + ρ₂₃₀₁ + ρ₃₀₁₂ + ρ₀₁₂₃`.

See more: hrw-bordered-floer-homology p.23
Convention: in the matrix presentation it is ε times the identity matrix. -/
def U : extendedTorusSubalgebra :=
  epsPart 1

theorem reduce_ofTorus (a : torusSubalgebra) : reduce (ofTorus a) = a :=
  Subtype.ext (Matrix.ext fun i j => TrivSqZeroExt.fst_inl (ZMod 2) (a.1 i j))

theorem reduce_epsPart (B : Matrix (Fin 4) (Fin 4) (ZMod 2)) : reduce (epsPart B) = 0 :=
  Subtype.ext (Matrix.ext fun i j => TrivSqZeroExt.fst_inr (ZMod 2) (B i j))

end ExtendedTorusAlgebra

open ExtendedTorusAlgebra in
/-- An extended type D structure with the finite basis `G`: every generator lies in one of the
two idempotents, `δ` has in the entry `(x, y)` the coefficient in `ι(x) Ã ι(y)` of `y` in the
image of `x`, and the induced map on `Ã ⊗ V` squares to multiplication by `U`.

See more: hrw-bordered-floer-homology p.23
Convention: finite-dimensional over ZMod 2, presented by a basis adapted to the idempotents; ungraded. -/
structure ExtendedTypeD (G : Type*) [Fintype G] [DecidableEq G] where
  /-- The idempotent of a generator. -/
  idem : G → ZMod 2
  /-- The structure matrix: at `(x, y)` the coefficient of `y` in the image of `x`. -/
  δ : Matrix G G extendedTorusSubalgebra
  /-- The coefficient of `y` in the image of `x` lies in `ι(x) Ã ι(y)`. -/
  idem_mul_δ_mul_idem : ∀ x y, ι (idem x) * δ x y * ι (idem y) = δ x y
  /-- The structure equation. -/
  δ_mul_δ : δ * δ = Matrix.diagonal fun x => U * ι (idem x)

namespace ExtendedTypeD

variable {G : Type*} [Fintype G] [DecidableEq G]

open ExtendedTorusAlgebra in
/-- The underlying type D structure of an extended one: set `ρ₀` to zero in every coefficient.

See more: hrw-bordered-floer-homology p.24 ; hrw-bordered-floer-homology p.29 -/
def underlying (E : ExtendedTypeD G) : TypeD G where
  idem := E.idem
  δ := E.δ.map reduce
  idem_mul_δ_mul_idem x y := by
    have h := congrArg reduce (E.idem_mul_δ_mul_idem x y)
    simpa [ExtendedTorusAlgebra.ι, reduce_ofTorus] using h
  δ_mul_δ := by
    rw [← Matrix.map_mul, E.δ_mul_δ, Matrix.diagonal_map (map_zero reduce)]
    simp [U, reduce_epsPart]

end ExtendedTypeD

namespace TypeD

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The type D structure is extendable: it is the underlying structure of an extended one.

See more: hrw-bordered-floer-homology p.24 ; hrw-bordered-floer-homology p.29
Convention: the extension has the same basis and the coefficients agree; p.24 equivalently allows the underlying structure to be isomorphic, and either form only depends on the isomorphism class. -/
def IsExtendable (N : TypeD G) : Prop :=
  ∃ E : ExtendedTypeD G, E.underlying = N

/-- The type D structure is reduced: no coefficient of `δ¹` has a component at an idempotent, so
no edge of its decorated graph has the empty label.

See more: hrw-bordered-floer-homology p.13 ; hrw-bordered-floer-homology p.14
Convention: stated for the structure in its given basis. -/
def IsReduced (N : TypeD G) : Prop :=
  ∀ x y, TorusAlgebra.e₀ (N.δ x y) = 0 ∧ TorusAlgebra.e₁ (N.δ x y) = 0

end TypeD

end BorderedFloer
