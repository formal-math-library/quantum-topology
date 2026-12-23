/-
The idempotent completion of the Kac–Moody 2-category of Khovanov and Lauda.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.Lemmas.KacMoody.GrothendieckFree
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The 2-category `U̇` of Khovanov and Lauda

Let `U` be the 2-category `KacMoody.U` of a Cartan datum, graded by the degrees of diagrams
(`KacMoody.U.grading`). Khovanov and Lauda let the 1-morphisms be formal finite direct sums of
shifted 1-morphisms, keep the 2-morphisms of degree zero, and then split the idempotents in
every category of 1-morphisms.

* `KacMoody.U.idempotentCompletion`: the resulting 2-category `U̇`, with the comparison
  pseudofunctor into it, its grading shifts and its graded 2-homs.
* `KacMoody.U.completedHom`: the category `U̇(λ, μ)` of its 1-morphisms from `λ` to `μ`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.LocalIdempotentCompletion

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]

/-- The categories of 1-morphisms of the idempotent completion have finite biproducts when those
of the bicategory have them. -/
instance (a b : LocalIdempotentCompletion B) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (Idempotents.Karoubi (as a ⟶ as b)))

/-- The categories of 1-morphisms of the idempotent completion have binary biproducts when those
of the bicategory have finite biproducts. -/
instance (a b : LocalIdempotentCompletion B) : HasBinaryBiproducts (a ⟶ b) :=
  hasBinaryBiproducts_of_finite_biproducts _

end CategoryTheory.Bicategory.LocalIdempotentCompletion

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The 2-category `U̇` of Khovanov and Lauda. Its objects are the weights. Its category of
1-morphisms from `λ` to `μ` is the Karoubi envelope of the category whose objects are the
formal finite direct sums of shifted 1-morphisms `x{t}` of `U` from `λ` to `μ` and whose
morphisms are the matrices of 2-morphisms that preserve the degree, an entry from `x{t}` to
`y{t'}` having degree `t - t'`. Composition is induced by that of `U`.

The value consists of three components: the comparison pseudofunctor into `U̇` from the
2-category of formal direct sums of shifted 1-morphisms, the grading shifts `x ↦ x{s}` of the
categories of 1-morphisms of `U̇`, and the graded 2-homs `⨁ s : ℤ, Hom(x{s}, y)`.

See more: khovanov-lauda-iii p.39
See more: khovanov-lauda-iii p.39
Convention: stated over a commutative ring, for every matrix `Q` with zero diagonal whose entries are homogeneous of the degrees of the Cartan datum and all bubble parameters of `KacMoody.U`, the source's case being a field and the `Q` of a graph; composition is written in diagrammatic order. -/
noncomputable def idempotentCompletion (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    letI := grading k α h Q c C hα hQ0 hQ
    Pseudofunctor (FormalSums (Shifted (U k α h Q c)))
        (LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c)))) ×
      (∀ a b : LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c))),
        ℤ → (a ⟶ b) ⥤ (a ⟶ b)) ×
      (∀ {a b : LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c)))},
        (a ⟶ b) → (a ⟶ b) → ModuleCat k) :=
  letI := grading k α h Q c C hα hQ0 hQ
  Shifted.completeIdempotents k (U k α h Q c) fun r _ hx =>
    smul_mem_grading_deg C hα hQ0 hQ r hx

/-- The category `U̇(λ, μ) = Kar(U(λ, μ))` of the 1-morphisms of `U̇` from `λ` to `μ`, with their
2-morphisms: its objects are the pairs of a formal finite direct sum of shifted 1-morphisms of
`U` from `λ` to `μ` and an idempotent matrix of 2-morphisms on it that preserves the degree.

See more: khovanov-lauda-iii p.39
Convention: stated at the generality of `idempotentCompletion`, of which it is the hom category; it is given as a category, and its inherited additive `k`-linear structure (entrywise sums and scalar multiples of matrices of 2-morphisms) consists of the instances that follow. -/
noncomputable def completedHom (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (lam mu : X) :
    Cat.{_, _} :=
  letI := grading k α h Q c C hα hQ0 hQ
  Cat.of ((idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj
      (FormalSums.of ⟨obj k α h Q c lam⟩) ⟶
    (idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj (FormalSums.of ⟨obj k α h Q c mu⟩))

section Instances

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))} {lam mu : X}

variable [Fact (IsBubbleCompatible α h Q c)]

/-- `U̇(λ, μ)` is preadditive. -/
noncomputable instance : Preadditive (completedHom k α h Q c C hα hQ0 hQ lam mu) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  delta completedHom
  exact (fun a b => (inferInstance : Preadditive (a ⟶ b))) _ _

/-- `U̇(λ, μ)` is linear over `k`: a scalar multiplies every entry of a matrix. -/
noncomputable instance : Linear k (completedHom k α h Q c C hα hQ0 hQ lam mu) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  let _ := Shifted.formalSumsHomLinear k (U k α h Q c) fun r _ hx =>
    smul_mem_grading_deg C hα hQ0 hQ r hx
  delta completedHom
  exact (fun a b => (inferInstance : Linear k (a ⟶ b))) _ _

/-- `U̇(λ, μ)` has finite biproducts. -/
instance : Limits.HasFiniteBiproducts (completedHom k α h Q c C hα hQ0 hQ lam mu) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  delta completedHom
  exact (fun a b => (inferInstance : Limits.HasFiniteBiproducts (a ⟶ b))) _ _

/-- `U̇(λ, μ)` has binary biproducts. -/
instance : Limits.HasBinaryBiproducts (completedHom k α h Q c C hα hQ0 hQ lam mu) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

end Instances

end KacMoody.U
