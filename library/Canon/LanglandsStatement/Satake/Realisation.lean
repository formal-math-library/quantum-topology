/-
Faithful matrix realisations of an affine group.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.Comodule.Dual

/-!
# Matrix realisations of an affine group

A finite family of representations `ρ j : G → GL_{n j}` of an affine group `G = Spec H`, given by
their matrices of coefficients, such that `G → ∏ GL_{n j}` is a closed immersion.  It embeds the
affine Grassmannian of `G` in a product of Grassmannians of lattices.

## Main definitions

* `LanglandsStatement.MatrixRealisation k H`.
* `LanglandsStatement.MatrixRealisation.matrix`: the matrix of a point.
-/

noncomputable section

universe u

namespace LanglandsStatement

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A **faithful matrix realisation** of the affine group `G = Spec H`: finitely many
representations of `G`, given by their matrices of coefficients `c`, which together give a closed
immersion of `G` into a product of general linear groups; that is, the entries of the matrices and
of their inverses generate `H`.

See more: zhu-intro-affine-grassmannians p.11
Convention: a finite family of representations instead of the one faithful representation of the source; their direct sum is one. -/
structure MatrixRealisation where
  /-- The number of representations. -/
  count : ℕ
  /-- The dimension of a representation. -/
  size : Fin count → ℕ
  /-- The coefficients of a representation. -/
  coeff : ∀ j, Fin (size j) → Fin (size j) → H
  /-- They are matrices of coefficients: comultiplicative and counital. -/
  isComatrix : ∀ j, FDComod.IsComatrix (k := k) (coeff j)
  /-- The coefficients and their antipodes generate `H`. -/
  generates : Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
    ({coeff j a b, HopfAlgebra.antipode k (coeff j a b)} : Set H)) = ⊤

variable {k H} (ρ : MatrixRealisation k H) {A : Type u} [CommRing A] [Algebra k A]

/-- The matrix of a point of `G` in a representation of the realisation. -/
def MatrixRealisation.matrix (g : HopfAlgebra.Points k H A) (j : Fin ρ.count) :
    Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) A :=
  Matrix.of fun a b => g.val.ofConv (ρ.coeff j a b)

end LanglandsStatement

end
