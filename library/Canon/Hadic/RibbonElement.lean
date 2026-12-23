/-
Ribbon elements of quasitriangular Hopf algebras, ordinary or topological, and of Hopf-∗-algebras.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.RibbonLaws

/-!
# Ribbon elements

Let `A` be a quasitriangular Hopf algebra with coproduct `Δ`, counit `ε`, antipode `S` and
universal R-matrix `R = ∑ R₁ ⊗ R₂`, and let `u = ∑ S(R₂) R₁` be its Drinfeld element
(`Hadic.drinfeldElement`).  A ribbon element is a central element `v` of `A` with `v² = u S(u)`,
`S(v) = v`, `ε(v) = 1` and `Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`, where `R₂₁` is the flip of `R`; the Hopf
algebra together with `v` is a ribbon Hopf algebra.  In a Hopf-∗-algebra with a unitary R-matrix
a ribbon element is moreover asked to be unitary, `v* = v⁻¹`.

The algebra is taken over a power series ring `k⟦X⟧`, with `h = X`; it is separated and complete
and its tensor square is completed `h`-adically, as for the quantized enveloping algebras.  The
counit takes its values in the ground ring `Λ`, a commutative `k⟦X⟧`-algebra.  For a topological
Hopf algebra over `k⟦X⟧` the ground ring is `k⟦X⟧`.  An ordinary Hopf algebra over `k` is a
`k⟦X⟧`-algebra on which `h` acts as zero; its ground ring is `k`, on which `h` acts as zero too,
and its completed tensor square is its tensor square over `k`, in which all sums are finite.

## Main definitions

* `Hadic.IsRibbonElement k Δ ε S R v`: `R` is a universal R-matrix for `Δ` and `v` is a ribbon
  element.
* `Hadic.IsStarRibbonElement k Δ ε S R v`: `v` is a ribbon element of a Hopf-∗-algebra.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {Λ : Type*}
  [CommRing Λ] [Algebra k⟦X⟧ Λ]

/-- A ribbon element of a quasitriangular Hopf algebra `A` with coproduct `Δ`, counit `ε`,
antipode `S` and universal R-matrix `R = ∑ R₁ ⊗ R₂`: an element `v` of `A` that commutes with
every element of `A` and satisfies `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and
`R₂₁ R Δ(v) = v ⊗̂ v`, that is, `Δ(v) = (R₂₁ R)⁻¹ (v ⊗̂ v)`.  Here `u = ∑ S(R₂) R₁` is the
Drinfeld element of `R` and `R₂₁ = ∑ R₂ ⊗ R₁` is the flip of `R`.  The Hopf algebra `A` together
with `R` and such an element `v` is a ribbon Hopf algebra.

See more: alekseev-grosse-schomerus-i p.16
See more: alekseev-grosse-schomerus-i p.38
Convention: `ε` has values in the ground ring `Λ`: `k⟦X⟧` for a topological Hopf algebra `A` over `k⟦X⟧`; `k` for an ordinary one over `k`, on which `X` acts as zero, so that `A ⊗̂ A` is `A ⊗ A` over `k`. The Hopf algebra axioms for `Δ`, `ε`, `S` are not part of the predicate. -/
structure IsRibbonElement [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] Λ) (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (v : A) : Prop
    extends IsUniversalRMatrix k Δ R where
  /-- `v` commutes with every element of `A`. -/
  central : ∀ x : A, v * x = x * v
  /-- `v² = u S(u)`. -/
  sq : v * v = drinfeldElement k S R * S (drinfeldElement k S R)
  /-- `S(v) = v`. -/
  antipode_eq : S v = v
  /-- `ε(v) = 1`. -/
  counit_eq : ε v = 1
  /-- `R₂₁ R Δ(v) = v ⊗̂ v`. -/
  comul : completedTensorComm k A A R * R * Δ v = tmul k v v

/-- A ribbon element of a quasitriangular Hopf-∗-algebra `A` with a unitary universal R-matrix
`R`: a ribbon element `v` of the Hopf algebra `A` that is unitary, `v* v = 1`; as `v` is central
this says that `v` is invertible with `v* = v⁻¹`.  The Hopf-∗-algebra `A` together with `R` and
such an element `v` is a ribbon Hopf-∗-algebra.

See more: alekseev-grosse-schomerus-i p.16
See more: alekseev-grosse-schomerus-i p.38
Convention: the involution is that of the ∗-ring `A`; that `Δ`, `ε`, `S` are compatible with it and that `R` is unitary, `R* = R⁻¹` for `(ξ ⊗ η)* = η* ⊗ ξ*`, is the standing assumption of the ∗-case and, like the Hopf algebra axioms, not part of the predicate. -/
structure IsStarRibbonElement [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] [StarRing A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] Λ) (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (v : A) : Prop
    extends IsRibbonElement k Δ ε S R v where
  /-- `v* v = 1`. -/
  star_mul_self : star v * v = 1

end Hadic
