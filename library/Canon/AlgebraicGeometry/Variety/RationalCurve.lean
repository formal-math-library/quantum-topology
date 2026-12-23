import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

universe u

open CategoryTheory Polynomial LaurentPolynomial
open scoped DualNumber

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A morphism `ℙ¹_R → X` of `k`-schemes, `R` a `k`-algebra, given on the standard charts
`ℙ¹_R = Spec R[t] ∪ Spec R[s]`: two `k`-morphisms `Spec R[t] ⟶ X` agreeing on the overlap
`Spec R[t, t⁻¹]`, glued by `s = t⁻¹`. For `R = k` this is a (possibly constant) rational curve
`ℙ¹ → X`, as a morphism.

Original citation: Poonen, Rational Points on Varieties, §9.2.2.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690; Araujo and Kollár, Rational curves
on varieties, arXiv:math/0203173, Definition 8.
Catalogue: nt-def-free-rational-curve. -/
structure ProjectiveLineMap (f : X ⟶ Spec (.of k)) (R : Type u) [CommRing R] [Algebra k R] where
  /-- The map on the chart `ℙ¹ ∖ {∞} = Spec R[t]`. -/
  chart₀ : Spec (.of R[X]) ⟶ X
  /-- The map on the chart `ℙ¹ ∖ {0} = Spec R[s]`, `s = t⁻¹`. -/
  chart₁ : Spec (.of R[X]) ⟶ X
  /-- The first chart is a morphism over `k`. -/
  chart₀_over : chart₀ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R[X]))
  /-- The second chart is a morphism over `k`. -/
  chart₁_over : chart₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R[X]))
  /-- The charts agree on `Spec R[t, t⁻¹]`, where `t ↦ t` and `s ↦ t⁻¹`. -/
  glue : Spec.map (CommRingCat.ofHom toLaurent) ≫ chart₀ =
    Spec.map (CommRingCat.ofHom ((invert (R := R)).toAlgHom.toRingHom.comp toLaurent)) ≫ chart₁

namespace ProjectiveLineMap

variable {f : X ⟶ Spec (.of k)}

/-- A first-order deformation of a rational curve `φ : ℙ¹ → X`: a morphism `ℙ¹_{k[ε]} → X` over
`k` restricting to `φ` at `ε = 0`. For smooth `X` these are the global sections of `φ^*T_X`.

Original citation: Poonen, Rational Points on Varieties, §9.2.2.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690; Araujo and Kollár, Rational curves
on varieties, arXiv:math/0203173, Definition 8.
Catalogue: nt-def-free-rational-curve. -/
structure Deformation (φ : ProjectiveLineMap f k) extends ProjectiveLineMap f k[ε] where
  /-- On the first chart the deformation restricts to `φ` at `ε = 0`. -/
  restrict₀ : Spec.map (CommRingCat.ofHom (mapRingHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ≫
    chart₀ = φ.chart₀
  /-- On the second chart the deformation restricts to `φ` at `ε = 0`. -/
  restrict₁ : Spec.map (CommRingCat.ofHom (mapRingHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ≫
    chart₁ = φ.chart₁

/-- A rational curve `φ : ℙ¹ → X` on a smooth `k`-scheme `X` is free if `φ^*T_X ≅ ⊕ 𝒪(a_i)` with
every `a_i ≥ 0`: every tangent vector `v : Spec k[ε] → X` at `φ(0)` is the value at `t = 0` of a
first-order deformation of `φ` (a section of `φ^*T_X`).

Original citation: Poonen, Rational Points on Varieties, §9.2.2.
See more: Araujo and Kollár, Rational curves on varieties, arXiv:math/0203173, Definition 8; Debarre,
Introduction to Mori theory.
Catalogue: nt-def-free-rational-curve. -/
def IsFree (φ : ProjectiveLineMap f k) : Prop :=
  Smooth f ∧ ∀ v : Spec (.of k[ε]) ⟶ X,
    v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) →
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ v =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₀ →
    ∃ F : φ.Deformation, Spec.map (CommRingCat.ofHom (evalRingHom (0 : k[ε]))) ≫ F.chart₀ = v

/-- A rational curve `φ : ℙ¹ → X` on a smooth `k`-scheme `X` is very free if `φ^*T_X ≅ ⊕ 𝒪(a_i)`
with every `a_i ≥ 1`: any tangent vectors `v` at `φ(0)` and `w` at `φ(∞)` are the values at
`t = 0` and at `s = 0` of one first-order deformation of `φ`.

Original citation: Poonen, Rational Points on Varieties, §9.2.2.
See more: Araujo and Kollár, Rational curves on varieties, arXiv:math/0203173, Definition 8; Debarre,
Introduction to Mori theory.
Catalogue: nt-def-very-free-rational-curve. -/
def IsVeryFree (φ : ProjectiveLineMap f k) : Prop :=
  Smooth f ∧ ∀ v w : Spec (.of k[ε]) ⟶ X,
    v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) →
    w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) →
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ v =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₀ →
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ w =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₁ →
    ∃ F : φ.Deformation, Spec.map (CommRingCat.ofHom (evalRingHom (0 : k[ε]))) ≫ F.chart₀ = v ∧
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k[ε]))) ≫ F.chart₁ = w

end ProjectiveLineMap

end AlgebraicGeometry
