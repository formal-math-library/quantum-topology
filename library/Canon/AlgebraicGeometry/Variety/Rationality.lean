import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.FieldTheory.Separable

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace Scheme

/-- A scheme `X` over `S` is stably rational over `S` if for some `m : ℕ` the product
`X ×_S 𝔸ᵐ_S = 𝔸ᵐ_X` is rational over `S`. Poonen takes `X × ℙᵐ`, which is birational to
`X × 𝔸ᵐ`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.1.
See more: Beauville, The Lüroth problem, arXiv:1507.02476, §5, Definition 4.
Catalogue: nt-def-stably-rational-variety. -/
def IsStablyRationalOver {S : Scheme.{u}} (sX : X ⟶ S) : Prop :=
  ∃ m : ℕ, IsRationalOver (𝔸(ULift.{u} (Fin m); X) ↘ X ≫ sX)

/-- A rational map `φ : Y ⇢ X` from an irreducible scheme to an integral scheme is separably
dominant if it is dominant and the function field `k(Y)` is a finite separable extension of `k(X)`
through the field map `ι : k(X) → k(Y)` induced by `φ`: the restriction `Spec k(Y) ⟶ X` of `φ` to
the generic point factors as `Spec k(Y) ⟶ Spec k(X) ⟶ X` by `Spec ι`.

Original citation: Poonen, Rational Points on Varieties, Remark 9.2.7.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.1 and footnote 1;
Debarre, Introduction to Mori theory, Definition 9.1; Liedtke, Algebraic surfaces in positive
characteristic, arXiv:0912.4291.
Catalogue: nt-def-separably-dominant-rational-map. -/
def RationalMap.IsSeparablyDominant {Y : Scheme.{u}} [IrreducibleSpace Y] [IsIntegral X]
    (φ : Y ⤏ X) : Prop :=
  φ.IsDominant ∧ ∃ ι : X.functionField ⟶ Y.functionField,
    φ.fromFunctionField = Spec.map ι ≫ X.fromSpecStalk (genericPoint X) ∧
      letI := ι.hom.toAlgebra
      Module.Finite X.functionField Y.functionField ∧
        Algebra.IsSeparable X.functionField Y.functionField

end Scheme

/-- A `k`-scheme `X` is separably unirational (over `k`) if it is integral and receives a separably
dominant `k`-rational map `𝔸ⁿ_k ⇢ X` from affine `n`-space over `k`. Poonen takes `ℙⁿ`, birational
to `𝔸ⁿ`, with `n = dim X`; here `n` is free, and finiteness of `k(x₁, …, xₙ)` over `k(X)` forces
`n = dim X`.

Original citation: Poonen, Rational Points on Varieties, Remark 9.2.7.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.1; Debarre,
Introduction to Mori theory, Definition 9.1.
Catalogue: nt-def-separably-unirational-variety. -/
def IsSeparablyUnirational (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (_ : IsIntegral X) (n : ℕ) (φ : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⤏ X),
    φ.IsSeparablyDominant ∧ (letI : X.Over (Spec (.of k)) := ⟨f⟩; φ.IsOver (Spec (.of k)))

/-- A `k`-scheme `X` is ruled (over `k`) if it is birational over `k` to `Y × 𝔸¹ = 𝔸¹_Y` for some
integral `k`-variety `Y` (an integral separated `k`-scheme of finite type). Poonen takes `Y × ℙ¹`,
which is birational to `Y × 𝔸¹`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.8.
See more: Smith, Rational and non-rational algebraic varieties, arXiv:alg-geom/9707013, Definition
4.2.
Catalogue: nt-def-ruled-variety. -/
def IsRuled (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)), IsIntegral Y ∧ IsAlgebraicScheme g ∧ IsSeparated g ∧
    Scheme.BirationalOver f (𝔸(ULift.{u} (Fin 1); Y) ↘ Y ≫ g)

/-- A `k`-scheme `X` is uniruled (over `k`) if there is a dominant `k`-rational map
`Y × 𝔸¹ ⇢ X` for some integral `k`-variety `Y` with `dim Y + 1 = dim X` (Poonen: `Y × ℙ¹`,
birational to `Y × 𝔸¹`, and `dim Y = n − 1` for `n = dim X`). A point is not uniruled.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.8.
See more: Smith, Rational and non-rational algebraic varieties, arXiv:alg-geom/9707013, Definition
4.2.
Catalogue: nt-def-uniruled-variety. -/
def IsUniruled (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)), IsIntegral Y ∧ IsAlgebraicScheme g ∧ IsSeparated g ∧
    topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
    letI : 𝔸(ULift.{u} (Fin 1); Y).Over (Spec (.of k)) := ⟨𝔸(ULift.{u} (Fin 1); Y) ↘ Y ≫ g⟩
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    ∃ φ : 𝔸(ULift.{u} (Fin 1); Y) ⤏ X, φ.IsDominant ∧ φ.IsOver (Spec (.of k))

/-- A `k`-scheme `X` is separably uniruled (over `k`) if it is integral and there is a separably
dominant `k`-rational map `Y × 𝔸¹ ⇢ X` for some integral `k`-variety `Y` with `dim Y + 1 = dim X`.

Original citation: Poonen, Rational Points on Varieties, Remark 9.2.10.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.3; Debarre,
Introduction to Mori theory.
Catalogue: nt-def-separably-uniruled-variety. -/
def IsSeparablyUniruled (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (_ : IsIntegral X) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y),
    IsAlgebraicScheme g ∧ IsSeparated g ∧ topologicalKrullDim Y + 1 = topologicalKrullDim X ∧
    letI : 𝔸(ULift.{u} (Fin 1); Y).Over (Spec (.of k)) := ⟨𝔸(ULift.{u} (Fin 1); Y) ↘ Y ≫ g⟩
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    ∃ φ : 𝔸(ULift.{u} (Fin 1); Y) ⤏ X, φ.IsSeparablyDominant ∧ φ.IsOver (Spec (.of k))

/-- Poonen's convention over an arbitrary field: a `k`-scheme `X` has a rationality-type property
`P` (such as those listed below) geometrically if its base change
`X_{kᵃˡ} = X ×_k Spec kᵃˡ` to `kᵃˡ = AlgebraicClosure k` has `P` over `kᵃˡ`. The
`k`-prefixed form is `P f` itself: `IsGeometrically (fun s ↦ Scheme.IsRationalOver s) f` says
that `X_{kᵃˡ}` is rational over `kᵃˡ`, while `Scheme.IsRationalOver f` says that `X` is
`k`-rational; likewise with `IsSeparablyUnirational`, `IsRuled`, `IsUniruled`,
`IsSeparablyUniruled`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.26.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), 13.1.
Catalogue: nt-def-rationality-type-properties-over-a-non-algebraically-closed. -/
def IsGeometrically (P : ∀ {K : Type u} [Field K] {Y : Scheme.{u}}, (Y ⟶ Spec (.of K)) → Prop)
    (f : X ⟶ Spec (.of k)) : Prop :=
  P (Scheme.geometricBaseChange f ↘ Spec (.of (AlgebraicClosure k)))

end AlgebraicGeometry
