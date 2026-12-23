import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Birational.Composition

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

namespace Scheme

/-- The dominant `S`-rational self-maps `φ : X ⇢ X` of an `S`-scheme `sX : X ⟶ S`. Under
composition they form a monoid, whose units are the birational self-maps of `X` over `S`.

Original citation: Poonen, Rational Points on Varieties, Definition 3.6.8.
See more: Stacks Project, Tag 01RR, Definitions 29.49.10–29.49.11; for the name Bir(X): Kraft,
arXiv:1808.08729, §1.1; Ranganathan, Eight Weeks of Algebraic Geometry, Definition 8.11; Poonen,
Lectures on rational points on curves, Definition 1.5.5.
Catalogue: nt-def-birational-automorphism-group. -/
@[ext]
structure DominantRationalEnd (sX : X ⟶ S) where
  /-- The underlying rational map `X ⇢ X`. -/
  toRationalMap : X ⤏ X
  /-- The rational map is dominant. -/
  isDominant : toRationalMap.IsDominant
  /-- The rational map commutes with the structure map to `S`. -/
  isOver : letI : X.Over S := ⟨sX⟩; toRationalMap.IsOver S

/-- For integral `X`, dominant `S`-rational self-maps form a monoid with `φ * ψ = φ ∘ ψ` (first `ψ`,
then `φ`, which is `ψ.comp φ` in Mathlib's diagrammatic order) and unit the identity rational map.

Original citation: Poonen, Rational Points on Varieties, Definition 3.6.8.
See more: Stacks Project, Tag 01RR, Definitions 29.49.10–29.49.11; for the name Bir(X): Kraft,
arXiv:1808.08729, §1.1; Ranganathan, Eight Weeks of Algebraic Geometry, Definition 8.11; Poonen,
Lectures on rational points on curves, Definition 1.5.5.
Catalogue: nt-def-birational-automorphism-group. -/
noncomputable instance DominantRationalEnd.instMonoid [IsIntegral X] (sX : X ⟶ S) :
    Monoid (DominantRationalEnd sX) :=
  letI : X.Over S := ⟨sX⟩
  { mul φ ψ :=
      haveI := φ.isDominant
      haveI := ψ.isDominant
      haveI : φ.toRationalMap.IsOver S := φ.isOver
      haveI : ψ.toRationalMap.IsOver S := ψ.isOver
      ⟨ψ.toRationalMap.comp φ.toRationalMap, inferInstance, inferInstance⟩
    one := ⟨RationalMap.id X, inferInstance, inferInstance⟩
    mul_assoc φ ψ χ := by
      have := ψ.isDominant
      have := χ.isDominant
      ext1
      exact (RationalMap.comp_assoc _ _ _).symm
    one_mul φ := by
      have := φ.isDominant
      ext1
      exact RationalMap.comp_id _
    mul_one φ := by
      ext1
      exact RationalMap.id_comp _ }

/-- The group of birational automorphisms of an integral `S`-scheme `sX : X ⟶ S`: the dominant
`S`-rational maps `X ⇢ X` with a dominant `S`-rational two-sided inverse, under composition
`φ * ψ = φ ∘ ψ`. For an integral `k`-variety `f : X ⟶ Spec k` this is Poonen's `Bir X`, which is
isomorphic to `Aut(k(X)/k)` (Poonen, Corollary 3.6.7).

Original citation: Poonen, Rational Points on Varieties, Definition 3.6.8.
See more: Stacks Project, Tag 01RR, Definitions 29.49.10–29.49.11; for the name Bir(X): Kraft,
arXiv:1808.08729, §1.1; Ranganathan, Eight Weeks of Algebraic Geometry.
Catalogue: nt-def-birational-automorphism-group. -/
abbrev BirationalAut [IsIntegral X] (sX : X ⟶ S) : Type u :=
  (DominantRationalEnd sX)ˣ

/-- Integral `S`-schemes `sX : X ⟶ S` and `sY : Y ⟶ S` are stably birational (over `S`) if
`X × 𝔸ᵐ = 𝔸ᵐ_X` and `Y × 𝔸ⁿ = 𝔸ⁿ_Y` are birational over `S` for some `m, n : ℕ`. Poonen takes
`X × ℙᵐ` and `Y × ℙⁿ`, which are birational to `X × 𝔸ᵐ` and `Y × 𝔸ⁿ`.

Original citation: Poonen, Rational Points on Varieties, Remark 4.5.18.
See more: Mustaţă, Zeta functions in algebraic geometry; Colliot-Thélène and Skorobogatov, The
Brauer–Grothendieck group (31 Oct 2019 draft), Proposition 6.1.5(ii), Corollary 5.2.6.
Catalogue: nt-def-stably-birational. -/
def StablyBirationalOver {Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) : Prop :=
  ∃ m n : ℕ, BirationalOver (𝔸(ULift.{u} (Fin m); X) ↘ X ≫ sX) (𝔸(ULift.{u} (Fin n); Y) ↘ Y ≫ sY)

end Scheme

/-- The Cremona group `Bir ℙⁿ_k` in dimension `n` over a field `k`,
realised as `Bir 𝔸ⁿ_k` for `𝔸ⁿ_k = Spec k[x₁, …, xₙ]` over `Spec k` (the two groups are identified
by conjugation with the birational inclusion `𝔸ⁿ ⊆ ℙⁿ`). It is trivial for `n = 0`.

Original citation: Poonen, Rational Points on Varieties, Example 3.6.9.
See more: Blanc and Furter, Topologies and structures of the Cremona groups, arXiv:1210.6960, §1.
Catalogue: nt-def-cremona-group. -/
abbrev CremonaGroup (k : Type u) [Field k] (n : ℕ) : Type u :=
  Scheme.BirationalAut (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))

end AlgebraicGeometry
