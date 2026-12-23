import Canon.CharacterVariety.Character
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ring of characters

A parameterization of the `SL₂(ℂ)`-characters of a group `G` is a finite family `g_1, …, g_m`
of elements of `G` whose trace functions generate all the trace functions as polynomials.  For
such a family the map `χ ↦ (t_{g_1}(χ), …, t_{g_m}(χ))` identifies the set of characters with a
closed algebraic set in `ℂ^m`, and the coordinate ring of that set, the polynomial ring modulo
the polynomials vanishing on it, is the ring of characters.  Two parameterizations give
isomorphic rings.

## Main definitions

* `CharacterVariety.ringOfCharacters.IsParameterization g`: the family `g` is a
  parameterization.
* `CharacterVariety.ringOfCharacters g`: the coordinate ring for the parameterization `g`.
* `CharacterVariety.ringOfCharacters.mk g`: the class of a polynomial.
-/

namespace CharacterVariety

/-- A family `g_1, …, g_m` of elements of a group `G` is a parameterization of the set of
`SL₂(ℂ)`-characters of `G` when the trace function `t_γ` of each element `γ` of `G` is a
polynomial in `t_{g_1}, …, t_{g_m}`: some polynomial `P` in `m` variables has
`t_γ(χ) = P(t_{g_1}(χ), …, t_{g_m}(χ))` at every character `χ`. -/
def ringOfCharacters.IsParameterization {G : Type*} [Group G] {m : ℕ} (g : Fin m → G) : Prop :=
  ∀ γ : G, ∃ P : MvPolynomial (Fin m) ℂ, ∀ χ : characterSet G,
    traceFunction γ χ = MvPolynomial.eval (fun i => traceFunction (g i) χ) P

/-- The ring of characters `R(M)` of a group `G`, formed from a parameterization
`g_1, …, g_m` of the set of its `SL₂(ℂ)`-characters: the coordinate ring of the algebraic set
in `ℂ^m` of the points `(t_{g_1}(χ), …, t_{g_m}(χ))`, where `χ` runs over the characters of
`G` and `t_γ` is the trace function of `γ`, that is, the polynomial ring `ℂ[x_1, …, x_m]`
divided by the ideal of all polynomials that vanish at every point of that set.

See more: bullock-characters p.3; bullock-characters p.3
Convention: the source's group is the finitely generated fundamental group of a manifold `M`; here `G` is any group with a parameterization `g`, which is a parameter, and the rings of two parameterizations are isomorphic. -/
def ringOfCharacters {G : Type*} [Group G] {m : ℕ}
    (g : {g : Fin m → G // ringOfCharacters.IsParameterization g}) : Type :=
  MvPolynomial (Fin m) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ
    (Set.range fun χ : characterSet G => fun i => traceFunction (g.1 i) χ)

namespace ringOfCharacters

variable {G : Type*} [Group G] {m : ℕ} (g : {g : Fin m → G // IsParameterization g})

noncomputable instance : CommRing (ringOfCharacters g) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin m) ℂ ⧸ _))

noncomputable instance : Algebra ℂ (ringOfCharacters g) :=
  inferInstanceAs (Algebra ℂ (MvPolynomial (Fin m) ℂ ⧸ _))

/-- The class in the ring of characters of a polynomial in the coordinates `x_i`. -/
noncomputable def mk : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ringOfCharacters g :=
  Ideal.Quotient.mkₐ ℂ _

end ringOfCharacters

end CharacterVariety
