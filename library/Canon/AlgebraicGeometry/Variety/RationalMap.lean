import Canon.AlgebraicGeometry.Variety.Nonsingular
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Birational.Dominant
import Mathlib.Topology.KrullDimension

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- An algebraic variety over a field `k`: a `k`-scheme `f : X ⟶ Spec k` that is a separated
prevariety, i.e. locally of finite type, quasi-compact (a finite cover by affine varieties),
geometrically reduced and separated. Milne describes
varieties also as ringed spaces `(V, 𝒪_V)`; that the two descriptions agree is not shown here. See
also Milne, Introduction to Shimura varieties, pp. 35–36. A variety need not be connected.

Original citation: Milne, Abelian Varieties.
See more: Stacks Project, Tag 020C.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), §3, unnumbered, p. 290.
See more: Milne, Introduction to Shimura varieties, p. 35, prose, unnumbered (algebraic variety).
See more: Milne, Introduction to Shimura varieties, p. 35, prose, unnumbered (separated prevariety).
See more: Reichstein and Scavia, Specialization and rigidity, arXiv:2506.22314, §2 (Notational
conventions); Bhatt, Abelian varieties, 1.1.
Original citation: Milne, Lectures on Étale Cohomology, p. 4.
See more: Reichstein and Scavia, Specialization and rigidity, arXiv:2506.22314, §2 (Notational
conventions; scheme-theoretic form); Javanpeykar and Kamenova, Demailly's notion of algebraic
hyperbolicity, arXiv:1807.03665; Borovoi (appendix Gagliardi), Equivariant models of spherical
varieties, arXiv:1710.02471, 2.1.
Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi (appendix Gagliardi), Equivariant models of spherical varieties, arXiv:1710.02471,
Notation and assumptions (end of Introduction); Liu and Tong, Néron models of algebraic curves,
arXiv:1312.4822.
Catalogue: nt-def-algebraic-variety. -/
class IsAlgebraicVariety (f : X ⟶ Spec (.of k)) : Prop extends IsPrevariety f, IsSeparated f

/-- An algebraic space over a field `k` in Milne's sense: a `k`-scheme `f : X ⟶ Spec k` that is
locally of finite type and quasi-compact, i.e. finitely covered by `Spec R` with `R` an arbitrary
finitely generated `k`-algebra. Unlike an algebraic variety it need be neither (geometrically)
reduced nor separated. This is not an algebraic space in the sense of Artin, and the class is
named after the standard term ⸢algebraic `k`-scheme⸣ (a scheme of finite type over `k`) so as not to
take the name of Artin's algebraic spaces.

Original citation: Milne, Abelian Varieties.
See more: Stacks Project, Tag 020C.
Catalogue: nt-def-algebraic-space. -/
class IsAlgebraicScheme (f : X ⟶ Spec (.of k)) : Prop extends LocallyOfFiniteType f, QuasiCompact f

/-- The geometric base change `V_{kᵃˡ} = X ×_k Spec kᵃˡ` of a `k`-scheme `f : X ⟶ Spec k` is a
`kᵃˡ`-scheme by the second projection `X ×_k Spec kᵃˡ ⟶ Spec kᵃˡ`. Rational maps into `V_{kᵃˡ}`
over `Spec kᵃˡ` (`φ.IsOver (Spec kᵃˡ)`) refer to this structure.

Original citation: Milne, Abelian Varieties, §3.
See more: Debarre, Introduction to Mori theory, §9.2, Definition 9.1 and following sentence; Debarre,
Rational curves on algebraic varieties, Definition 2.1.
Catalogue: nt-def-unirational-variety. -/
noncomputable instance Scheme.geometricBaseChangeOver (f : X ⟶ Spec (.of k)) :
    (Scheme.geometricBaseChange f).Over (Spec (.of (AlgebraicClosure k))) :=
  ⟨pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))⟩

/-- Milne's unirational variety: a `k`-scheme `f : X ⟶ Spec k` is unirational if its base change
`V_{kᵃˡ} = X ×_k Spec kᵃˡ` to `kᵃˡ = AlgebraicClosure k` receives a dominant `kᵃˡ`-rational map
`𝔸ⁿ ⇢ V_{kᵃˡ}` from affine `n`-space over `kᵃˡ`, with `n = dim V`, the Krull dimension of the
space `V_{kᵃˡ}` (`topologicalKrullDim`). Equivalently, `kᵃˡ(V)` embeds in a purely
transcendental extension `kᵃˡ(X₁, …, Xₙ)`; that equivalence is not proved here. Over a non-closed
field this is weaker than unirationality over `k` (`AlgebraicGeometry.IsUnirational`).

Original citation: Milne, Abelian Varieties, §3.
See more: Debarre, Introduction to Mori theory, §9.2, Definition 9.1 and following sentence; Debarre,
Rational curves on algebraic varieties, Definition 2.1.
Catalogue: nt-def-unirational-variety. -/
def IsGeometricallyUnirational (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (φ : 𝔸(ULift.{u} (Fin n); Spec (.of (AlgebraicClosure k))) ⤏
      Scheme.geometricBaseChange f),
    φ.IsDominant ∧ φ.IsOver (Spec (.of (AlgebraicClosure k))) ∧
      (n : WithBot ℕ∞) = topologicalKrullDim (Scheme.geometricBaseChange f)

namespace Scheme

/-- The constant family of varieties with fibre `V` over a base `T`: for `k`-schemes
`f : X ⟶ Spec k` and `g : T ⟶ Spec k`, the second projection `q : X ×_k T ⟶ T` of the fibre
product over `Spec k`. Its fibre over `t ∈ T` is `V_{κ(t)} = X ×_k Spec κ(t)`, which is `V` itself
when `κ(t) = k`.

Original citation: Milne, Abelian Varieties, §5.14.
See more: Stacks Project, Tag 01JW.
Catalogue: nt-con-constant-family-of-varieties-over-a-base. -/
noncomputable def constantFamily {T : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (g : T ⟶ Spec (.of k)) : pullback f g ⟶ T :=
  pullback.snd f g

end Scheme

end AlgebraicGeometry
