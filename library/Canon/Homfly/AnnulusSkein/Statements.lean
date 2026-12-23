/-
The product of the skein of the annulus is commutative.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Homfly.AnnulusSkein.LocalRelations

/-!
# The skein algebra of the annulus

* `Homfly.Annulus.exists_mul_comm`: the product of the skein of the annulus is well defined,
  associative, unital and commutative.
-/

noncomputable section

namespace Homfly.Annulus

open FurtherTheory in
/-- Let `C` be the framed Homfly skein of the annulus `A`: the module of framed oriented links over
`A`, the empty one included, in which `x⁻¹ D₊ - x D₋ = z D₀` for every crossing triple and
`D' = x v⁻¹ D` for every inserted positive curl. The rule `D₁ · D₂ = φ_out(D₁) ∪ φ_in(D₂)` gives a
well-defined bilinear product on `C`; it is associative, the empty diagram is its unit, and it is
commutative.

The coefficient ring `ℤ[x^±1, v^±1, z^±1]` is one case: `R` is any commutative ring, `x`, `v` any
units and `z` any element of it.

Catalogue: qt-thm-w-the-homflypt-skein-algebra-of-the-annulus-is-com
Convention: diagrams up to Reidemeister II and III are taken as framed links in A × ℝ up to isotopy.
First proved or stated (we believe): Turaev (1988), The Conway and Kauffman modules of a solid torus. -/
theorem exists_mul_comm (R : Type*) [CommRing R] (x v : Rˣ) (z : R) :
    (∀ Dp Dm D₀ : ClosedLink region, IsCrossingTriple Dp Dm D₀ →
      (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z Dp - (x : R) • CrossingCurlSkein.mk x v z Dm =
        z • CrossingCurlSkein.mk x v z D₀) ∧
    (∀ D D' : ClosedLink region, IsCurlInsertion D D' →
      CrossingCurlSkein.mk x v z D' = ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z D) ∧
    ∃ μ : CrossingCurlSkein region x v z →ₗ[R]
        CrossingCurlSkein region x v z →ₗ[R] CrossingCurlSkein region x v z,
      (∀ D₁ D₂ : ClosedLink region,
        μ (CrossingCurlSkein.mk x v z D₁) (CrossingCurlSkein.mk x v z D₂) =
          CrossingCurlSkein.mk x v z (stack D₁ D₂)) ∧
      (∀ a b c, μ (μ a b) c = μ a (μ b c)) ∧
      (∀ a, μ (CrossingCurlSkein.mk x v z (ClosedLink.empty region)) a = a ∧
        μ a (CrossingCurlSkein.mk x v z (ClosedLink.empty region)) = a) ∧
      ∀ a b, μ a b = μ b a := sorry

end Homfly.Annulus
