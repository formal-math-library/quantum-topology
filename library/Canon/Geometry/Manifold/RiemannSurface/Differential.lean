import Canon.Geometry.Manifold.RiemannSurface.Examples
import Mathlib.MeasureTheory.Integral.CircleIntegral

open Filter Set
open scoped Real Topology

namespace Complex

/-- A meromorphic 1-form (differential form) `ω = f(z) dz` on a subset `U` of `ℂ`, recorded by its
coefficient `f`, a function meromorphic on `U`. Values of `f` off `U` and at its poles carry no
meaning. The usual definition takes `U` open; the definition is stated for any `U`. Equality `ω = η` of two
terms is equality of the coefficients at every point of `ℂ`; it is finer than equality of forms,
which is the relation `MeromorphicOneForm.SameForm`.
Original citation: Milne, Modular Functions and Modular Forms, p. 17.
See more: Looijenga, Riemann Surfaces, Chapter 4, §1 (before Definition 4.3).
Catalogue: nt-def-meromorphic-1-form. -/
structure MeromorphicOneForm (U : Set ℂ) where
  /-- The coefficient `f` of `ω = f(z) dz`. -/
  coeff : ℂ → ℂ
  /-- The coefficient is meromorphic on `U`. -/
  meromorphicOn : MeromorphicOn coeff U

namespace MeromorphicOneForm

variable {U U' : Set ℂ}

/-- The differential `df = (df/dz) dz` of a function `f` meromorphic on `U`.
Original citation: Milne, Modular Functions and Modular Forms, p. 17.
See more: Looijenga, Riemann Surfaces, Chapter 4, §1 (before Definition 4.3).
Catalogue: nt-def-exterior-derivative-of-a-meromorphic-function-df. -/
noncomputable def d (f : ℂ → ℂ) (hf : MeromorphicOn f U) : MeromorphicOneForm U :=
  ⟨deriv f, hf.deriv⟩

/-- The pullback `w^*(ω) = f(w(z)) (dw/dz) dz` of `ω = f(z') dz'` on `U'` along a map
`w : U → U'`, `z' = w(z)`, holomorphic on a neighbourhood of each point of `U` (for `U` open:
holomorphic on `U`, the usual standing assumption).
Original citation: Milne, Modular Functions and Modular Forms, p. 17.
See more: Looijenga, Riemann Surfaces, Chapter 4, §1 (before Definition 4.3).
Catalogue: nt-def-pullback-of-a-1-form. -/
noncomputable def pullback (w : ℂ → ℂ) (hw : AnalyticOnNhd ℂ w U) (hwU : MapsTo w U U')
    (ω : MeromorphicOneForm U') : MeromorphicOneForm U :=
  ⟨fun z => ω.coeff (w z) * deriv w z, fun z hz =>
    ((ω.meromorphicOn (w z) (hwU hz)).comp_analyticAt (hw z hz)).mul (hw z hz).deriv.meromorphicAt⟩

/-- The order `ord_{z₀}(ω)` of `ω = f(z) dz` at `z₀`: the order of `f` at `z₀` (`-m` at a pole of
order `m`, `⊤` for the zero form).
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-first-kind-holomorphic-differential. -/
noncomputable def order (ω : MeromorphicOneForm U) (z₀ : ℂ) : WithTop ℤ :=
  meromorphicOrderAt ω.coeff z₀

/-- The residue of `ω = f(z) dz` at `z₀`: the limit as `r → 0⁺` of
`(2πi)⁻¹ ∮_{|z - z₀| = r} f(z) dz`, the coefficient of `(z - z₀)⁻¹` in the Laurent expansion of `f`
at `z₀` (the integral is constant for small `r` when `f` is meromorphic at `z₀`).
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-second-kind. -/
noncomputable def residue (ω : MeromorphicOneForm U) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => (2 * π * I)⁻¹ * ∮ z in C(z₀, r), ω.coeff z

/-- The coefficient of `df` is the derivative of `f`.
Original citation: Milne, Modular Functions and Modular Forms, p. 17.
See more: Looijenga, Riemann Surfaces, Chapter 4, §1 (before Definition 4.3).
Catalogue: nt-def-exterior-derivative-of-a-meromorphic-function-df. -/
@[simp] lemma d_coeff (f : ℂ → ℂ) (hf : MeromorphicOn f U) : (d f hf).coeff = deriv f := rfl

/-- The coefficient of `w^*(f(z') dz')` is `f(w(z)) (dw/dz)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 17.
See more: Looijenga, Riemann Surfaces (2007 course notes), Chapter 4, §1 (before Definition 4.3);
Gathmann, Algebraic Topology of Smooth Manifolds, Definition 13.6; Robbin and Salamon, Introduction
to Differential Topology.
Catalogue: nt-def-pullback-of-a-1-form. -/
@[simp] lemma pullback_coeff (w : ℂ → ℂ) (hw : AnalyticOnNhd ℂ w U) (hwU : MapsTo w U U')
    (ω : MeromorphicOneForm U') :
    (pullback w hw hwU ω).coeff = fun z => ω.coeff (w z) * deriv w z := rfl
/-- "The same form": two terms `ω`, `η` of `MeromorphicOneForm U` are the same meromorphic form
on `U` when their coefficients agree off a discrete subset of `U`, stated as eventual equality
along `Filter.codiscreteWithin U`. A standard treatment defines a meromorphic function on an open `U`
and a differential form on `U`; the coefficient has no value at a pole. Here the
coefficient is a function on all of `ℂ`, so `ω = η` (the coefficients agree at every point of `ℂ`)
is finer than this relation, and a statement about "the same form", "exactly one form" or one
quantifying over every form is made with `SameForm`, not with `=`. For `U` open, the usual
setting, the relation says that the coefficients agree on a punctured neighbourhood of every
point of `U`. That two forms are equal exactly when this holds is a convention of this library;
no part of the usual definition settles it.
Original citation: Milne, Modular Functions and Modular Forms, pp. 15.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.2 (Forms).
Catalogue: nt-def-meromorphic-1-form. -/
def SameForm (ω η : MeromorphicOneForm U) : Prop :=
  ω.coeff =ᶠ[codiscreteWithin U] η.coeff

end MeromorphicOneForm

end Complex

namespace RiemannSurface

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A meromorphic 1-form (differential form) on a space `X` charted over `ℂ` (a Riemann surface in
the usual setting): for each chart `(U_i, z_i)` of the atlas a form `ω_i = f_i(z_i) dz_i` on `z_i(U_i)`,
such that on overlaps `w_ij^*(ω_i) = ω_j` for the transition `w_ij = z_i ∘ z_j⁻¹`, i.e.
`f_j(z_j) = f_i(w_ij(z_j)) w_ij'(z_j)` off a discrete subset of `z_j(U_i ∩ U_j)`. Equality `ω = η`
of two terms is equality of every local coefficient at every point of `ℂ`; it is finer than
equality of forms, which is the relation `MeromorphicOneForm.SameForm`.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 7, Definition 7.1; Looijenga,
Riemann Surfaces.
Catalogue: nt-def-meromorphic-1-form-on-a-riemann-surface. -/
structure MeromorphicOneForm where
  /-- The local form `ω_i = f_i(z_i) dz_i` on `z_i(U_i)` for the chart `z_i`. -/
  localForm : (e : atlas ℂ X) → Complex.MeromorphicOneForm (e : OpenPartialHomeomorph X ℂ).target
  /-- The gluing condition `w_ij^*(ω_i) = ω_j` on `z_j(U_i ∩ U_j)`, `w_ij = z_i ∘ z_j⁻¹`. -/
  pullback_eq : ∀ e e' : atlas ℂ X,
    (localForm e').coeff =ᶠ[codiscreteWithin (e'.1.symm.trans e.1).source]
      fun z => (localForm e).coeff ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z

namespace MeromorphicOneForm

variable {X}

/-- The order `ord_P(ω)` of a meromorphic 1-form at `P`, read in the chart `z` at `P`: the order
at `z(P)` of the local form `f(z) dz` (`-m` at a pole of order `m`, `⊤` for the zero form).
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-first-kind-holomorphic-differential. -/
noncomputable def order (ω : MeromorphicOneForm X) (P : X) : WithTop ℤ :=
  (ω.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).order (chartAt ℂ P P)

/-- The residue `res_P(ω)` of a meromorphic 1-form at `P`, read in the chart `z` at `P`: the
residue at `z(P)` of the local form `f(z) dz`.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-second-kind. -/
noncomputable def residue (ω : MeromorphicOneForm X) (P : X) : ℂ :=
  (ω.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).residue (chartAt ℂ P P)

/-- A differential of the first kind (holomorphic differential): a meromorphic 1-form with no
poles, `ord_P(ω) ≥ 0` at every point `P`. The zero form is of the first kind. The same notion is
declared on pointwise one-forms `η : X → ℂ` as `TopologicalRecursion.IsFirstKind` (module
`Canon.Analysis.Complex.TopologicalRecursion.Variation`, not imported here); no declaration of
this module relates the two carriers.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-first-kind-holomorphic-differential. -/
def IsFirstKind (ω : MeromorphicOneForm X) : Prop :=
  ∀ P : X, 0 ≤ ω.order P

/-- A differential of the second kind: a meromorphic 1-form whose residue is `0` at each point
where it has a pole. Differentials of the first kind are of the second kind.
`TopologicalRecursion.IsSecondType` (module `Canon.Analysis.Complex.TopologicalRecursion.Variation`,
not imported here) is another notion, Eynard–Orantin's second type, which also asks vanishing
`A`-periods.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-second-kind. -/
def IsSecondKind (ω : MeromorphicOneForm X) : Prop :=
  ∀ P : X, ω.order P < 0 → ω.residue P = 0

/-- A differential of the third kind: a meromorphic 1-form not of the second kind, i.e. with a pole
at which the residue is nonzero. `TopologicalRecursion.IsThirdType` (module
`Canon.Analysis.Complex.TopologicalRecursion.Variation`, not imported here) is another notion,
Eynard–Orantin's third type: only simple poles and vanishing `A`-periods.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definitions 1.2,
1.4, 1.5; Theorem 1.1.
Catalogue: nt-def-differential-of-the-third-kind. -/
def IsThirdKind (ω : MeromorphicOneForm X) : Prop :=
  ¬ ω.IsSecondKind

/-- "The same form" on `X`: two terms `ω`, `η` of `MeromorphicOneForm X` are the same meromorphic
form when in every chart of the atlas their local forms are the same form on the chart's target
(`Complex.MeromorphicOneForm.SameForm`: the coefficients agree off a discrete subset). A standard treatment
gives a form by local data on the charts, each with a meromorphic coefficient; `ω = η`
asks the coefficients to agree at every point of `ℂ` in every chart, which is finer, and a
statement about "the same form" is made with `SameForm`, not with `=`. That two forms are equal
exactly when this holds is a convention of this library; no part of the usual definition
settles it.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 7, Definition 7.1; Looijenga,
Riemann Surfaces.
Catalogue: nt-def-meromorphic-1-form-on-a-riemann-surface. -/
def SameForm (ω η : MeromorphicOneForm X) : Prop :=
  ∀ e : atlas ℂ X, (ω.localForm e).SameForm (η.localForm e)

end MeromorphicOneForm

end RiemannSurface
