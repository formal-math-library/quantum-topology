/-
Classical observables of a local L∞ algebra: the Chevalley–Eilenberg complex, products, smooth
first derivatives and the shifted Poisson bracket.
-/
import Canon.FieldTheory.BV.LocalLInfinity

/-!
# Classical observables

The classical observables on an open `U` are the Taylor sequences of functionals with compact
support in `U` (`BVTheory.IsClassicalObservable`).  Here are the operations on them.  Each
operation takes the value zero on arrays that are not smooth, so that its values are functionals
again.

## Main definitions

* `BVTheory.SectionOver`: the sections on which observables are evaluated.
* `BVTheory.LInfinityTheory.ceDifferential`: the Chevalley–Eilenberg differential.
* `BVTheory.observableMul`, `BVTheory.observableOne`: the product and the unit.
* `BVTheory.HasSmoothFirstDerivative`: functionals with smooth first derivative.
* `BVTheory.LInfinityTheory.smoothObservables`: the observables with such derivatives.
* `BVTheory.LInfinityTheory.poissonBracket`: their bracket.
* `BVTheory.observableValue`: the values on sections over an open set.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- An array on a power of `M` that is smooth over the same power of `U`: a representative of a
smooth section over `U^k` of the ambient trivial bundle.

See more: standard notion (smooth maps on an open subset of a product manifold, given by representatives)
Convention: as for `BVTheory.Kernel`, the projectors are not asked, since functionals see only the projection; the values off `U^k` are arbitrary, and observables with compact support in `U` do not see them. -/
structure SectionOver (E : FieldBundle n M) (U : Set M) where
  /-- The number of factors. -/
  degree : ℕ
  /-- The array. -/
  kernel : Kernel E degree
  /-- It is smooth over the power of `U`. -/
  contMDiffOn : ContMDiffOn (powModel n degree) 𝓘(ℝ, (Fin degree → Fin E.size) → ℝ) ∞ kernel
    (Set.univ.pi fun _ => U)

open scoped Classical in
/-- A functional with its values off the smooth arrays replaced by zero. -/
def onSmooth {k : ℕ} (F : Functional E k) : Functional E k :=
  fun s => if IsSmoothKernel s then F s else 0

/-- The unit observable: the constant function `1` on the fields.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (unit of the completed symmetric algebra) -/
def observableOne (E : FieldBundle n M) : Jet E
  | 0 => fun s => s Fin.elim0 Fin.elim0
  | _ + 1 => 0

/-- The **product of classical observables**: the product of the completed symmetric algebra.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (product of the completed symmetric algebra)
Convention: its values on arrays that are not smooth are zero, as those of functionals are. -/
def observableMul (A B : Jet E) : Jet E :=
  fun m => onSmooth (jetMul A B m)

open scoped Classical in
/-- The **pairing of an observable with a section over `U^k`**: a distribution with compact
support in `U^k`, here the coefficient of degree `k`, applied to a smooth section over `U^k`.  Its
value is the one that the distribution takes at every smooth array on all of `M^k` that agrees
with the section near the support.  These pairings are the functionals that define the bounded
sets of observables; they are not values at solutions, which enter only through the differential.

See more: standard textbooks
See more: standard notion (compactly supported distributions as the dual of the smooth sections over an open set)
Convention: a pairing with one coefficient, not a value at a solution; for open U and a coefficient with compact support in U an extension exists and, by locality, every one gives the same value; on other inputs the value is zero. -/
def observableValue (U : Set M) (a : SectionOver E U) (O : Jet E) : ℝ :=
  if h : IsOpen U ∧ IsDistribution (O a.degree) ∧ HasCompactSupportIn (O a.degree) U ∧
      ∃ c, O a.degree '' {t | IsSmoothKernel t ∧ t =ᶠ[𝓝ˢ (distSupport (O a.degree))] a.kernel} = {c}
  then h.2.2.2.choose else 0

variable [MeasurableSpace M]

/-- An observable has **smooth first derivative**: the derivative of each coefficient is given by
sections that depend smoothly on the point where it is taken.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, functionals with smooth first derivative) -/
def HasSmoothFirstDerivative (μ : Measure M) (O : Jet E) : Prop :=
  ∀ k, ∃ δ, IsFirstDerivative μ (O (1 + k)) δ

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The **Chevalley–Eilenberg differential**: minus `(-1)^|O|` times the composite of `O` with
the coderivation that the brackets generate.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, Appendix A: cochains of an L∞ algebra)
Convention: the sign is that of the differential of a graded dual, so that the linear bracket `Q` acts by `BVTheory.opDerivation`; values on arrays that are not smooth are zero. -/
def ceDifferential (O : Jet T.bundle) : Jet T.bundle :=
  fun m => onSmooth fun w => ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
    O (1 + p.1.2) (applyFirst (T.bracket p.1.1)
      (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm (parity w))))

/-- The **bracket of degree one** of observables with smooth first derivative: their first
derivatives paired through the inverse of the pairing.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, the P₀ bracket on functionals with smooth first derivative)
Convention: the sign is that of `BVTheory.bracketId`; values on arrays that are not smooth are zero, and without smooth first derivatives the value is unspecified. -/
def poissonBracket (A B : Jet T.bundle) : Jet T.bundle :=
  fun m => onSmooth (bracketId T.density T.coevaluation A B m)

/-- The classical observables of degree `d` on `U`, as a set (`BVTheory.IsClassicalObservable`). -/
def observables (U : TopologicalSpace.Opens M) (d : ℤ) : Set (Jet T.bundle) :=
  {O | IsClassicalObservable U d O}

/-- The classical observables of degree `d` on `U` with smooth first derivative.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, functionals with smooth first derivative) -/
def smoothObservables (U : TopologicalSpace.Opens M) (d : ℤ) : Set (Jet T.bundle) :=
  {O | O ∈ T.observables U d ∧ HasSmoothFirstDerivative T.density O}

end LInfinityTheory

end BVTheory
