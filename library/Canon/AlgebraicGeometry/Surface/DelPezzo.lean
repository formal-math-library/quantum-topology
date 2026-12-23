import Canon.AlgebraicGeometry.Surface.Classification
import Canon.AlgebraicGeometry.Projective.Lefschetz
import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Canon.AlgebraicGeometry.Surface.Basic

universe u

open CategoryTheory MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry

open Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A del Pezzo surface: a (nice) Fano variety of dimension two, i.e. a nice surface `X` over `k`
whose anticanonical divisor `-K` is ample.

Original citation: Poonen, Rational Points on Varieties, Definition 9.4.1.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 1.5; Fehm and Javanpeykar,
Hilbert properties of varieties, arXiv:2511.18431, Example 5.15; Liedtke, Algebraic surfaces in
positive characteristic, arXiv:0912.4291, 4.6.
Catalogue: nt-def-del-pezzo-surface. -/
def IsDelPezzo (f : X ⟶ Spec (.of k)) : Prop :=
  IsFano f ∧ topologicalKrullDim X = 2

/-- `X` is a del Pezzo surface of degree `d`: `X` is del Pezzo and `d = K.K = (-K).(-K)` for a
canonical divisor `K = Σ_x K(x) [C_x]`, i.e. `d = Σ_x K(x) n_x` where `n_x = C_x.K` is the
intersection number of `K` with the integral closed subscheme `C_x` with generic point `x`.

Original citation: Poonen, Rational Points on Varieties, §9.4.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 1.5; Fehm and Javanpeykar,
Hilbert properties of varieties, arXiv:2511.18431, Example 5.15; Liedtke, Algebraic surfaces in
positive characteristic, arXiv:0912.4291, 4.6.
Catalogue: nt-def-degree-of-a-del-pezzo-surface. -/
def IsDelPezzoDegree [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) (d : ℤ) :
    Prop :=
  IsDelPezzo f ∧ ∃ (K : AlgebraicCycle X ℤ) (n : X → ℤ), IsCanonicalDivisor f K ∧
    (∀ x, K x ≠ 0 → ∃ (Z : X.IdealSheafData) (_ : IsIntegral Z.subscheme)
      (_ : IsLocallyNoetherian Z.subscheme), Z.subschemeι (genericPoint Z.subscheme) = x ∧
        Z.IsIntersectionNumber (Z.subschemeι ≫ f) K (n x)) ∧
    d = ∑ᶠ x, K x * n x

/-- `P` is the canonical point of the degree `1` del Pezzo surface `X`: for every canonical
divisor `K`, any two distinct divisors `D, D'` of the anticanonical linear system `|-K|` meet
exactly in `P` (`Supp D ∩ Supp D' = {P}`).

Original citation: Poonen, Rational Points on Varieties, §9.4.11.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, §1.5.4.
Catalogue: nt-def-canonical-point-of-a-degree-1-del-pezzo-surface. -/
def IsCanonicalPoint [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) (P : X) :
    Prop :=
  IsDelPezzoDegree f 1 ∧ ∀ K, IsCanonicalDivisor f K →
    ∀ D ∈ completeLinearSystem (-K), ∀ D' ∈ completeLinearSystem (-K), D ≠ D' →
      {y | (∃ x, D x ≠ 0 ∧ x ⤳ y) ∧ ∃ x, D' x ≠ 0 ∧ x ⤳ y} = {P}

end AlgebraicGeometry

namespace Projectivization

variable {k : Type*} [Field k] {r : ℕ}

/-- Points `P₁, …, P_r ∈ ℙ²(k)` are in general position (for del Pezzo surfaces) if they are
distinct and (i) no three lie on a line, (ii) no six lie on a conic, (iii) no eight lie on a
singular cubic with one of the eight at a singular point. A curve is a nonzero homogeneous form
`F ∈ k[x₀, x₁, x₂]` of degree `1, 2, 3`; it passes through `Pᵢ` if it vanishes at every
representative of `Pᵢ`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.4.3.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, §1.4, first paragraph.
Catalogue: nt-def-points-in-general-position-for-del-pezzo-surfaces. -/
def IsInDelPezzoGeneralPosition (P : Fin r → ℙ k (Fin 3 → k)) : Prop :=
  Function.Injective P ∧
    (∀ (s : Finset (Fin r)) (F : MvPolynomial (Fin 3) k), s.card = 3 → F.IsHomogeneous 1 →
      F ≠ 0 → ¬ ∀ i ∈ s, ∀ (v : Fin 3 → k) (hv : v ≠ 0), mk k v hv = P i → eval v F = 0) ∧
    (∀ (s : Finset (Fin r)) (F : MvPolynomial (Fin 3) k), s.card = 6 → F.IsHomogeneous 2 →
      F ≠ 0 → ¬ ∀ i ∈ s, ∀ (v : Fin 3 → k) (hv : v ≠ 0), mk k v hv = P i → eval v F = 0) ∧
    (∀ (s : Finset (Fin r)) (F : MvPolynomial (Fin 3) k), s.card = 8 → F.IsHomogeneous 3 →
      F ≠ 0 → ∀ j ∈ s, (∀ (v : Fin 3 → k) (hv : v ≠ 0), mk k v hv = P j →
        ∀ l, eval v (pderiv l F) = 0) →
      ¬ ∀ i ∈ s, ∀ (v : Fin 3 → k) (hv : v ≠ 0), mk k v hv = P i → eval v F = 0)

end Projectivization
