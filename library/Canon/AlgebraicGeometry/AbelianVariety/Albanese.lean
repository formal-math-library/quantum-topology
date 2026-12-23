import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.AlgebraicGeometry.AbelianVariety.TateModule

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

/-- A morphism `φ : X ⟶ A` from a `k`-scheme pointed by `x ∈ X(k)` to an abelian variety `A` is
an Albanese map if `φ(x) = 0` and `(A, φ)` is initial among such pairs. That is, for every
abelian variety `B` and every `ψ : X ⟶ B` with `ψ(x) = 0` there is a unique homomorphism
`f : A ⟶ B` with `f ∘ φ = ψ`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.7.14.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Theorem 4.1.6 and
following paragraph; Bhatt, Abelian varieties; Poonen, Lectures on rational points on curves,
Theorem 5.3.1.
Catalogue: nt-def-albanese-variety-2. -/
structure IsAlbaneseMap {X A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (φ : X ⟶ A) : Prop where
  /-- `φ(x) = 0`. -/
  point_comp : x ≫ φ = η[A]
  /-- Every pointed map to an abelian variety factors uniquely through a homomorphism. -/
  universal (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B] (ψ : X ⟶ B) :
    x ≫ ψ = η[B] → ∃! f : A ⟶ B, IsMonHom f ∧ φ ≫ f = ψ

/-- The Albanese variety `Alb_{X/k}` of a `k`-scheme `X` pointed by `x ∈ X(k)` is the initial
object of the category of pairs `(A, φ)`, with `A` an abelian variety and `φ : X ⟶ A` sending
`x` to `0`. It is the pair `(A, φ)` with `φ` an Albanese map; as an initial object it is unique
up to unique isomorphism.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.7.14.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Theorem 4.1.6 and
following paragraph; Bhatt, Abelian varieties; Poonen, Lectures on rational points on curves,
Theorem 5.3.1.
Catalogue: nt-def-albanese-variety-2. -/
structure PointedAlbaneseVariety (X : Over (Spec (.of k))) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) where
  /-- The abelian variety `Alb_{X/k}`. -/
  A : Over (Spec (.of k))
  /-- The group law of `Alb_{X/k}`. -/
  [grpObj : GrpObj A]
  /-- `Alb_{X/k}` is an abelian variety. -/
  [isAbelianVariety : IsAbelianVariety A]
  /-- The Albanese map `φ : X ⟶ Alb_{X/k}`. -/
  map : X ⟶ A
  /-- `φ` is initial among pointed maps to abelian varieties. -/
  isAlbaneseMap : IsAlbaneseMap x map

attribute [instance] PointedAlbaneseVariety.grpObj PointedAlbaneseVariety.isAbelianVariety

/-- A morphism `F : C × C ⟶ J` to an abelian variety is an Albanese map in Lang's
basepoint-free sense (for `C` a complete nonsingular curve, `(J, F)` is the Albanese variety of
`C`) if `F` vanishes on the diagonal, `F(P, P) = 0`, and is universal among such maps. That is,
every `φ : C × C ⟶ B` to an abelian variety with `φ(P, P) = 0` is `ψ ∘ F` for a unique
homomorphism `ψ : J ⟶ B`.
Original citation: Milne (2008), Abelian Varieties, Remark 6.5.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (14.38) and the
paragraph before it; Poonen, Lectures on rational points on curves, Theorem 5.3.1.
Catalogue: nt-def-albanese-variety. -/
structure IsAlbaneseDifferenceMap {C J : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J]
    (F : C ⊗ C ⟶ J) : Prop where
  /-- `F(P, P) = 0`. -/
  diagonal_comp : lift (𝟙 C) (𝟙 C) ≫ F = toUnit C ≫ η[J]
  /-- Every map vanishing on the diagonal factors uniquely through a homomorphism. -/
  universal (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B] (φ : C ⊗ C ⟶ B) :
    lift (𝟙 C) (𝟙 C) ≫ φ = toUnit C ≫ η[B] → ∃! ψ : J ⟶ B, IsMonHom ψ ∧ F ≫ ψ = φ

/-- An isogeny `α : A ⟶ B` is separable if the extension of function fields `k(A) ⊇ k(B)`,
read as `κ(η_A) / κ(α(η_A))` through `α`, is separable. Equivalently, `α` is étale.
Original citation: Milne (2008), Abelian Varieties, Remark 8.12.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (5.6)(i), (5.7).
Catalogue: nt-def-separable-isogeny. -/
structure IsSeparableIsogeny {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IrreducibleSpace A.left] (f : A ⟶ B) : Prop extends IsIsogeny f where
  /-- `k(A) / k(B)` is separable. -/
  isSeparable : letI := (f.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
    Algebra.IsSeparable (B.left.residueField (f.left (genericPoint A.left)))
      (A.left.residueField (genericPoint A.left))

/-- Condition (*) on an abelian variety `A` over `k` and a prime `ℓ ≠ char k`: up to isomorphism
there are only finitely many abelian varieties `B` with an isogeny `A ⟶ B` of degree
a power `ℓ^m` of `ℓ`. That is, there are `B₁, …, Bₙ` with every such `B` isomorphic to some
`Bᵢ`. Finiteness I, the same without the condition on the degree, implies it.
Original citation: Milne (2008), Abelian Varieties, §2.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (16.16); Totaro,
Recent progress on the Tate conjecture.
Catalogue: nt-def-condition-finiteness-of-abelian-varieties-isogenous-to-a-by. -/
def FinitelyManyIsogenousOfDegreePow (A : Over (Spec (.of k))) [GrpObj A]
    [IrreducibleSpace A.left] (ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Fin n → AbelianVarietyCat k), ∀ B' : AbelianVarietyCat k,
    (∃ (f : A ⟶ B'.obj.X) (m : ℕ), IsIsogeny f ∧ isogenyFunctionFieldDegree f = ℓ ^ m) →
      ∃ i, Nonempty (B i ≅ B')

end AlgebraicGeometry
