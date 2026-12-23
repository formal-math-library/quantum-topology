/-
The structure of the varieties of Cautis and Kamnitzer: statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.LinearAlgebra.TwoBlockJordanType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Connected.Basic

/-!
# The varieties `Y_n` as iterated projective line bundles

Statement that the functor of chains is represented by a smooth connected projective variety of
dimension `n`, independent of `N ≥ n`, that it is an iterated `ℙ¹`-bundle, and that it contains
the two-block Springer fibres.
-/

open CategoryTheory AlgebraicGeometry

namespace CautisKamnitzer

/-- **The varieties `Y_n`.**  For `n ≤ N` the chains are the points of a scheme over `ℂ`, and every
such scheme is a smooth, connected, projective variety of dimension `n`.  All members of a chain
lie in `ker z^n`, the span of the first `n` vectors of each block, and so the schemes for different
`N ≥ n` agree.  `Y_0` is a point.  For a chain of length `k < N` the quotient
`z⁻¹(L_k)/L_k` is a vector bundle of rank two, and the chains of length `k + 1` over it are, through
their last member, the line subbundles of this bundle, so that the forgetful morphism
`Y_{k+1} → Y_k` is its projectivisation; `Y_1` is `ℙ¹`.  For `2m ≤ N` the restriction of `z` to
`ker z^m` has Jordan type `(m, m)` and the flags of its Springer fibre form the closed subscheme
`L_{2m} = ker z^m` of `Y_{2m}`.

Catalogue: qt-thm-w-the-cautiskamnitzer-varieties-y-n-are-iterated-p
First proved or stated (we believe): Cautis–Kamnitzer (2007), Knot homology via derived categories of coherent sheaves I. -/
theorem exists_pointsModel_isIteratedLineBundle :
    (∀ N n : ℕ, n ≤ N →
      (∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), Nonempty (PointsModel N n p)) ∧
      (∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), PointsModel N n p →
        SmoothOfRelativeDimension n p ∧ IsIntegral Y ∧ ConnectedSpace Y ∧
          IsProjectiveOverComplex p) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A],
        LinearMap.ker (shift A N ^ n) =
            Submodule.span A {v | ∃ (b : Fin 2) (j : Fin N), (j : ℕ) < n ∧ v = Pi.single (b, j) 1} ∧
          ∀ (L : Chain A N n) (i : Fin (n + 1)), L.space i ≤ LinearMap.ker (shift A N ^ n)) ∧
      (∀ N' : ℕ, n ≤ N' → ∀ (Y Y' : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (p' : Y' ⟶ Spec (.of ℂ))
        (P : PointsModel N n p) (P' : PointsModel N' n p'),
        ∃ e : Y ≅ Y', e.hom ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
          (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ e.hom →
            (P.pointsEquiv A g).AgreeBelow n (P'.pointsEquiv A g'))) ∧
    (∀ (N : ℕ) (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), PointsModel N 0 p → IsIso p) ∧
    (∀ N k : ℕ, k + 1 ≤ N →
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N k),
        L.space (Fin.last k) ≤ L.preimageLast ∧ Module.Finite A L.lastQuotient ∧
          Module.Projective A L.lastQuotient ∧
          (∀ q : PrimeSpectrum A, Module.rankAtStalk L.lastQuotient q = 2) ∧
          (∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (L' : Chain B N k),
            IsBaseChange f.toRingHom L L' → L'.preimageLast =
              Submodule.span B ((fun v => f ∘ v) '' (L.preimageLast : Set (Fin 2 × Fin N → A)))) ∧
          (∀ L₁ : Chain A N (k + 1), L₁.truncate = L →
            L.IsLineSubbundle (L₁.space (Fin.last (k + 1)))) ∧
          ∀ P, L.IsLineSubbundle P →
            ∃! L₁ : Chain A N (k + 1), L₁.truncate = L ∧ L₁.space (Fin.last (k + 1)) = P) ∧
      (∀ (Y Y₁ : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (p₁ : Y₁ ⟶ Spec (.of ℂ))
        (P : PointsModel N k p) (P₁ : PointsModel N (k + 1) p₁),
        ∃ π : Y₁ ⟶ Y, π ≫ p = p₁ ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
          (g : complexAlgebraPoints p A) (g₁ : complexAlgebraPoints p₁ A), g.1 = g₁.1 ≫ π →
            P.pointsEquiv A g = (P₁.pointsEquiv A g₁).truncate)) ∧
    (∀ (N : ℕ) (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), 1 ≤ N → PointsModel N 1 p →
      Nonempty (Over.mk p ≅ complexProjectiveSpace 1)) ∧
    ∀ N m : ℕ, 2 * m ≤ N →
      (∃ hz : ∀ v ∈ LinearMap.ker (shift ℂ N ^ m), shift ℂ N v ∈ LinearMap.ker (shift ℂ N ^ m),
        Module.End.HasTwoBlockJordanType ((shift ℂ N).restrict hz) m) ∧
      ∃ (S : Scheme.{0}) (s : S ⟶ Spec (.of ℂ)) (PS : PointsModel m (2 * m) s),
        ∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (P : PointsModel N (2 * m) p),
          ∃ ι : S ⟶ Y, IsClosedImmersion ι ∧ ι ≫ p = s ∧
            ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A),
              ((∃ h, g.1 = h ≫ ι) ↔
                (P.pointsEquiv A g).space (Fin.last (2 * m)) = LinearMap.ker (shift A N ^ m)) ∧
              ∀ h : complexAlgebraPoints s A, g.1 = h.1 ≫ ι →
                (PS.pointsEquiv A h).AgreeBelow m (P.pointsEquiv A g) := by
  sorry

end CautisKamnitzer
