/-
Coboundary, quasitriangular and triangular quantized universal enveloping algebras.
-/
import Canon.Hadic.QUEAlgebra
import Canon.Hadic.Quasitriangular

/-!
# Coboundary, quasitriangular and triangular QUE-algebras

Let `k` be a field, `h = X` the variable of `k⟦X⟧`, and `A` a QUE-algebra over `k⟦X⟧` with
coproduct `Δ`.  An element `R` of the completed tensor square `A ⊗̂ A` with `R ≡ 1` modulo `h`
makes `(A, R)` a coboundary, a quasitriangular or a triangular QUE-algebra when `(A, R)` is a
coboundary, a quasitriangular or a triangular Hopf algebra.

## Main definitions

* `Hadic.IsQuasitriangularQUEAlgebra k Δ ε S R`: the pair `(A, R)` is a quasitriangular
  QUE-algebra.
* `Hadic.IsTriangularQUEAlgebra k Δ ε S R`: the pair `(A, R)` is a triangular QUE-algebra.
* `Hadic.IsCoboundaryQUEAlgebra k Δ ε S R`: the pair `(A, R)` is a coboundary QUE-algebra.
-/

open PowerSeries

universe u

namespace Hadic

/-- A quasitriangular QUE-algebra.  Let `A` be an algebra over `k⟦X⟧`, `h = X`, separated and
complete, with a coproduct `Δ : A → A ⊗̂ A`, a counit `ε` and an antipode `S`, and let `R` be an
element of the completed tensor square `A ⊗̂ A`.  The pair `(A, R)` is a quasitriangular
QUE-algebra when `A` is a QUE-algebra, `(A, R)` is a quasitriangular Hopf algebra, that is, `R`
is a universal R-matrix: invertible with `R Δ(x) = Δᵒᵖ(x) R` for all `x`,
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`, and `R ≡ 1` modulo `h`, that is, `R - 1`
lies in `h (A ⊗̂ A)`.

See more: standard textbooks
Convention: the page has `k = ℂ`; here `k` is any field. -/
structure IsQuasitriangularQUEAlgebra (k : Type*) [Field k] {A : Type u} [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) : Prop where
  /-- `A` is a QUE-algebra. -/
  isQUEAlgebra : IsQUEAlgebra k Δ ε S
  /-- The pair `(A, R)` is a quasitriangular Hopf algebra. -/
  isUniversalRMatrix : IsUniversalRMatrix k Δ R
  /-- `R ≡ 1` modulo `h`. -/
  exists_eq_one_add_X_smul :
    ∃ c : completedTensor k A A, R = 1 + (X : k⟦X⟧) • c

/-- A triangular QUE-algebra.  Let `A` be an algebra over `k⟦X⟧`, `h = X`, separated and
complete, with a coproduct `Δ : A → A ⊗̂ A`, a counit `ε` and an antipode `S`, and let `R` be an
element of the completed tensor square `A ⊗̂ A`.  The pair `(A, R)` is a triangular QUE-algebra
when `A` is a QUE-algebra, `(A, R)` is a triangular Hopf algebra, that is, a quasitriangular
Hopf algebra with `R₁₂ R₂₁ = 1`, where `R₂₁` is the flip of `R`, and `R ≡ 1` modulo `h`: it is
a quasitriangular QUE-algebra with `R₁₂ R₂₁ = 1`.

See more: standard textbooks
Convention: the page has `k = ℂ`; here `k` is any field. -/
structure IsTriangularQUEAlgebra (k : Type*) [Field k] {A : Type u} [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) : Prop where
  /-- The pair `(A, R)` is a quasitriangular QUE-algebra. -/
  isQuasitriangularQUEAlgebra : IsQuasitriangularQUEAlgebra k Δ ε S R
  /-- `R₁₂ R₂₁ = 1`. -/
  mul_comm : R * completedTensorComm k A A R = 1

/-- A coboundary QUE-algebra.  Let `A` be an algebra over `k⟦X⟧`, `h = X`, separated and
complete, with a coproduct `Δ : A → A ⊗̂ A`, a counit `ε` and an antipode `S`, and let `R` be an
element of the completed tensor square `A ⊗̂ A`.  The pair `(A, R)` is a coboundary QUE-algebra
when `A` is a QUE-algebra, `(A, R)` is a coboundary Hopf algebra, that is,
`R Δ(x) = Δᵒᵖ(x) R` for all `x`, where `Δᵒᵖ` is `Δ` followed by the flip, `R₁₂ R₂₁ = 1`, where
`R₂₁` is the flip of `R`, and `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`, and `R ≡ 1` modulo `h`,
that is, `R - 1` lies in `h (A ⊗̂ A)`.

The three conditions on `R` are those under which the maps `x ⊗ y ↦ R₂₁ (y ⊗ x)` form a
coboundary structure on the modules of `A`.  The left side of the third is an element of
`(A ⊗̂ A) ⊗̂ A` and the right side one of `A ⊗̂ (A ⊗̂ A)`; they are compared by the associativity
map of the completed tensor product.

See more: standard textbooks
Convention: the page has `k = ℂ`; here `k` is any field. A coboundary Hopf algebra is given in Drinfeld's form, by its element `R`; the normalisation `(ε ⊗ ε)(R) = 1` is not asked: it follows from `R₁₂ R₂₁ = 1` and `R ≡ 1` modulo `h`. -/
structure IsCoboundaryQUEAlgebra (k : Type*) [Field k] {A : Type u} [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) : Prop where
  /-- `A` is a QUE-algebra. -/
  isQUEAlgebra : IsQUEAlgebra k Δ ε S
  /-- `R Δ(x) = Δᵒᵖ(x) R`. -/
  mul_comul (x : A) : R * Δ x = completedTensorComm k A A (Δ x) * R
  /-- `R₁₂ R₂₁ = 1`. -/
  mul_comm : R * completedTensorComm k A A R = 1
  /-- `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`. -/
  mul_comul_fst : completedTensorAssoc k A
      (inl k (completedTensor k A A) A R * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R) =
    inr k A (completedTensor k A A) R * completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ R
  /-- `R ≡ 1` modulo `h`. -/
  exists_eq_one_add_X_smul :
    ∃ c : completedTensor k A A, R = 1 + (X : k⟦X⟧) • c

end Hadic
