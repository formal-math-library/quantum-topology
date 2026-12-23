/-
Integrals of a Hopf object with values in an invertible object, and Kuperberg's rule for them.
-/
import Canon.Kuperberg.HopfObject

/-!
# Integrals of arbitrary type

The integrals of a Hopf algebra are linear forms and its cointegrals are vectors. The integrals of
a Hopf object of a symmetric monoidal category need not be morphisms to the unit object: the
exterior algebra of a line, as a Hopf object of super vector spaces, has only odd ones. Such an
integral is a morphism `H ⟶ L` to an invertible object `L`, here the odd line, and a cointegral is
a morphism `L ⟶ H`. The symmetry exchanges two factors `L` with a scalar `σ`, and this scalar is the
sign with which two integrals change places.

## Main definitions

* `Kuperberg.TypedIntegrals H L`: a system of right and left integrals and cointegrals of the Hopf
  object `H` with the invertible object `L` in the place of the unit object. For `L` the unit
  object these are the systems `Kuperberg.Integrals H`.
* `Kuperberg.TypedIntegrals.contraction`: the composite which Kuperberg's rule attaches to the code
  of a framed Heegaard diagram, an endomorphism of a tensor power of `L`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A *system of integrals of type `L`* of the Hopf object `H`: a right integral `μ_R` and a left
integral `μ_L`, which are morphisms `H ⟶ L`, and a right cointegral `e_R` and a left cointegral
`e_L`, which are morphisms `L ⟶ H`, such that `μ_R ∘ e_R`, `μ_R ∘ e_L` and `μ_L ∘ e_R` are the
identity of `L`. The object `L` is invertible: it has an inverse for the tensor product.

Convention: one system of all four, normalised as on p.30: `μ_R ∘ e_R = μ_R ∘ e_L = μ_L ∘ e_R = 1`; an integral has an invertible object `L` for type, a cointegral the dual type, so `P_R` (p.22) is `μ_R` followed by `e_R` up to a scalar; the pivotal hypothesis is dropped, as p.17 allows for acyclic equations.

The four laws are those of p. 20, for integrals of the type `L`, and the three normalisations are
those of p. 30. The left integral and the left cointegral are determined by the right ones
(`Supplements.TypedSystem.existsUnique_system`).

In Sweedler notation the four laws read `μ_R(x₁) ⊗ x₂ = μ_R(x) ⊗ 1`, `x₁ ⊗ μ_L(x₂) = 1 ⊗ μ_L(x)`,
`e_R x = ε(x) e_R` and `x e_L = ε(x) e_L`.

For the unit object `L = 𝟙_ C` the integrals are forms and the cointegrals vectors, as for a Hopf
algebra; this is `Kuperberg.Integrals` (`Kuperberg.Integrals.typed_bijective`). For the odd line of
the category of super vector spaces they are odd. In general `μ_R` followed by `e_R` is, up to the
sign of `L`, the tensor `P_R` that the source builds
(`Supplements.TypedSystem.integralTensor_eq_comp`), and there is such a system whenever
idempotents split (`Supplements.TypedSystem.exists_typedIntegrals`).

See more: kuperberg-noninvolutory-hopf p.20
See more: kuperberg-noninvolutory-hopf p.22
See more: kuperberg-noninvolutory-hopf p.30 -/
structure TypedIntegrals (H : C) [HopfObj H] (L : C) where
  /-- The right integral `μ_R` on `H`. -/
  rightIntegral : H ⟶ L
  /-- The left integral `μ_L` on `H`. -/
  leftIntegral : H ⟶ L
  /-- The right cointegral `e_R` in `H`. -/
  rightCointegral : L ⟶ H
  /-- The left cointegral `e_L` in `H`. -/
  leftCointegral : L ⟶ H
  /-- The object `L` has an inverse for the tensor product. -/
  exists_inverse : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)
  /-- `μ_R` is a right integral: `(μ_R ⊗ id) ∘ Δ = μ_R ⊗ η`. -/
  comul_rightIntegral : Δ ≫ rightIntegral ▷ H = rightIntegral ≫ (ρ_ L).inv ≫ L ◁ η
  /-- `μ_L` is a left integral: `(id ⊗ μ_L) ∘ Δ = η ⊗ μ_L`. -/
  comul_leftIntegral : Δ ≫ H ◁ leftIntegral = leftIntegral ≫ (λ_ L).inv ≫ η ▷ L
  /-- `e_R` is a right cointegral: `μ ∘ (e_R ⊗ id) = e_R ⊗ ε`. -/
  rightCointegral_mul : rightCointegral ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ rightCointegral
  /-- `e_L` is a left cointegral: `μ ∘ (id ⊗ e_L) = ε ⊗ e_L`. -/
  leftCointegral_mul : H ◁ leftCointegral ≫ μ = ε ▷ L ≫ (λ_ L).hom ≫ leftCointegral
  /-- The normalisation `μ_R ∘ e_R = 1`. -/
  rightCointegral_rightIntegral : rightCointegral ≫ rightIntegral = 𝟙 L
  /-- The normalisation `μ_R ∘ e_L = 1`. -/
  leftCointegral_rightIntegral : leftCointegral ≫ rightIntegral = 𝟙 L
  /-- The normalisation `μ_L ∘ e_R = 1`. -/
  rightCointegral_leftIntegral : rightCointegral ≫ leftIntegral = 𝟙 L

namespace TypedIntegrals

variable {H : C} [HopfObj H] {L : C}

/-- The integer powers of a vector `x : 𝟙_ C ⟶ H` of a Hopf object: `xᵐ` for `m ≥ 0` and the power
`-m` of `𝒮 ∘ x` for `m < 0`. For a group-like vector `𝒮 ∘ x` is its inverse. -/
def elementZPow (x : 𝟙_ C ⟶ H) : ℤ → (𝟙_ C ⟶ H)
  | Int.ofNat m => elementPow x m
  | Int.negSucc m => elementPow (x ≫ 𝒮) (m + 1)

/-- The integer convolution powers of a form `f : H ⟶ 𝟙_ C` on a Hopf object: the `m`-th power of
`f` for `m ≥ 0` and the power `-m` of `f ∘ 𝒮` for `m < 0`. For a form which respects products
`f ∘ 𝒮` is its inverse. -/
def formZPow (f : H ⟶ 𝟙_ C) : ℤ → (H ⟶ 𝟙_ C)
  | Int.ofNat m => formPow f m
  | Int.negSucc m => formPow (𝒮 ≫ f) (m + 1)

variable (P : TypedIntegrals H L)

/-- The vector `a : 𝟙_ C ⟶ H` is the *phase element* of the system of integrals: in Sweedler
notation, `e₁ ⊗ μ_R(e₂) = a ⊗ id` for `e = e_R`. Since `L` is invertible, there is exactly one. -/
def IsPhase (a : 𝟙_ C ⟶ H) : Prop :=
  P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral = (λ_ L).inv ≫ a ▷ L

/-- The form `α : H ⟶ 𝟙_ C` is the *dual phase element* of the system of integrals:
`μ_R(x e_R) = α(x) id`. Since `L` is invertible, there is exactly one. -/
def IsDualPhase (α : H ⟶ 𝟙_ C) : Prop :=
  H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral = α ▷ L ≫ (λ_ L).hom

/-- The twisted integral `x ↦ μ_R(x aᵐ)` for the phase element `a`, which the source writes
`μ_{m - 1/2}`. -/
def twistedIntegral (a : 𝟙_ C ⟶ H) (m : ℤ) : H ⟶ L :=
  (ρ_ H).inv ≫ H ◁ elementZPow a m ≫ μ ≫ P.rightIntegral

/-- The twisted cointegral `e₁ αᵐ(e₂)` for `e = e_R` and the dual phase element `α`, which the
source writes `e_{m - 1/2}`. -/
def twistedCointegral (α : H ⟶ 𝟙_ C) (m : ℤ) : L ⟶ H :=
  P.rightCointegral ≫ Δ ≫ H ◁ formZPow α m ≫ (ρ_ H).hom

/-- The morphism of the lower circles: for every circle `(m, l)` of the list the cointegral `e m`,
followed by the coproduct with one factor for each crossing of `l` and by the endomorphism `f x` on
the factor of the crossing `x`; the circles stand side by side in the order of the list. -/
def lowerHom {X : Type w} (e : ℤ → (L ⟶ H)) (f : X → (H ⟶ H)) : (lower : List (ℤ × List X)) →
    (tensorPow L lower.length ⟶ tensorPow H (lower.flatMap Prod.snd).length)
  | [] => 𝟙 _
  | c :: cs =>
    ((e c.1 ≫ comulPow H c.2.length ≫ tensorMap H f c.2) ⊗ₘ lowerHom e f cs) ≫
      (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom

/-- The morphism of the upper circles: for every circle `(m, l)` of the list the product of the
factors of the crossings of `l`, in the order of `l`, followed by the integral `i m`; the circles
stand side by side in the order of the list. -/
def upperHom {X : Type w} (i : ℤ → (H ⟶ L)) : (upper : List (ℤ × List X)) →
    (tensorPow H (upper.flatMap Prod.snd).length ⟶ tensorPow L upper.length)
  | [] => 𝟙 _
  | c :: cs =>
    (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv ≫
      ((mulPow H c.2.length ≫ i c.1) ⊗ₘ upperHom i cs)

/-- Kuperberg's contraction for a Hopf object `H` with a system `P` of integrals of type `L`, with
the phase elements `a` and `α`. The framed Heegaard diagram enters through its code.

Every lower circle is a pair `(m, l)` of an integer and the list of the crossings on the circle; it
gives the twisted cointegral `e₁ αᵐ(e₂)` on a factor `L` of its own, followed by the coproduct with
one factor for each crossing, in the order of `l`. Every crossing `x` gives the endomorphism `f x`
on its factor. Every upper circle is a pair `(m, l)`; it gives the product of the factors of its
crossings, in the order of `l`, followed by the twisted integral `x ↦ μ_R(x aᵐ)` to a factor `L` of
its own. The lower and the upper circles list the same crossings (`h`). The factor of each crossing
is led from its lower circle to its upper circle; where two factors change places, the symmetry of
the category is applied.

The result is a morphism from the tensor power of `L` with one factor for each lower circle to the
one with one factor for each upper circle. -/
def contraction {X : Type w} [DecidableEq X] (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C) (f : X → (H ⟶ H))
    (lower upper : List (ℤ × List X))
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    tensorPow L lower.length ⟶ tensorPow L upper.length :=
  lowerHom (P.twistedCointegral α) f lower ≫
    swapWord H _ (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0) ≫
    eqToHom (congrArg (tensorPow H) h.length_eq) ≫ upperHom (P.twistedIntegral a) upper

end TypedIntegrals

end Kuperberg
