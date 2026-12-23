import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.KashiwaraVergne.AssExtend

/-!
# Free Lie algebras, cyclic words and tangential derivations

The objects attached to the algebra `KV.Ass K X` of noncommutative formal series that enter the
Kashiwara–Vergne problem.

## Main definitions

* `KV.lie K X`: the completed free Lie algebra, as the Lie subalgebra of Lie series.
* `KV.ch a b`: the Campbell–Hausdorff series `log (exp a * exp b)`.
* `KV.tr K X`, `KV.tr.mk`: the space `tr` of series modulo commutators and constants, and the
  projection onto it.
* `KV.tr.degreePart K X d`: the part of degree `d` of `tr`, spanned by the classes of the words
  of length `d`.
* `KV.Ass.partialDeriv k`: the operator `∂_k`, determined by `a = a₀ + ∑ k, (∂_k a) x_k`.
* `KV.tupleDer a`: the tangential derivation `x_k ↦ [x_k, a_k]` attached to a tuple of series.
-/

namespace KV

/-! ### Lie series -/

attribute [local instance] LieRing.ofAssociativeRing in
/-- The completed free Lie algebra on the letters `X` over the field `K`, as a Lie subalgebra
of the noncommutative formal series with the commutator bracket: the series `a₁ + a₂ + ⋯` in
which every homogeneous term `a_d` is a Lie polynomial, that is, lies in the image of the free
Lie algebra on `X` under the Lie algebra map to the free associative algebra that sends each
generator to the corresponding letter. Lie polynomials have no constant term, so these series
start in degree one. For `n` letters, `KV.lie K (Fin n)` is the Lie algebra `lie_n` of the
source.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.4 -/
noncomputable def lie (K : Type*) [Field K] (X : Type*) : LieSubalgebra K (Ass K X) where
  toSubmodule := ⨅ d, (FreeLieAlgebra.lift K (FreeAlgebra.ι K (X := X))).range.toSubmodule.comap
    (GradedCompletion.component (FreeAlgebra.gradedPart K X) d)
  lie_mem' := by
    intro f g hf hg
    simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid, Submodule.mem_iInf, Submodule.mem_comap] at hf hg ⊢
    intro d
    rw [Ass.component_lie]
    exact Submodule.sum_mem _ fun p _ => LieSubalgebra.lie_mem _ (hf p.1) (hg p.2)

variable {K : Type*} [Field K] {X : Type*}

/-! ### The Campbell–Hausdorff series -/

/-- The Campbell–Hausdorff series `ch(a, b) = log (exp a * exp b)` of two noncommutative formal
series `a`, `b` without constant term, where `exp a = ∑ a ^ k / k!` and
`log (1 + c) = ∑ (-1) ^ (k + 1) c ^ k / k`. The series `ch(x, y)` of the source is
`KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1)` in `KV.Ass K (Fin 2)`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.4
Convention: for series with a constant term the value is the one given by the finite sums that define `GradedCompletion.exp` and `GradedCompletion.log`, and has no meaning. -/
noncomputable def ch [CharZero K] (a b : Ass K X) : Ass K X :=
  GradedCompletion.log (GradedCompletion.exp a * GradedCompletion.exp b)

/-! ### Cyclic words -/

/-- The subspace of the noncommutative formal series spanned by the constant series `1` and by
all commutators `a * b - b * a`. -/
noncomputable def trKer (K : Type*) [Field K] (X : Type*) : Submodule K (Ass K X) :=
  Submodule.span K ({1} ∪ {c | ∃ a b : Ass K X, c = a * b - b * a})

noncomputable section

/-- The vector space `tr` of the source for the letters `X`: the quotient of the vector space
of noncommutative formal series by the linear span of the constant series `1` and of all
commutators `a * b - b * a`, with the vector space structure of the quotient. It is only a
vector space: the product does not descend to it. For `n` letters, `KV.tr K (Fin n)` is the
space `tr_n`: in characteristic zero the class of a series vanishes exactly when, for every
nonempty word, the coefficients of its cyclic rotations add up to zero, so that `tr_n` consists
of the formal combinations of the words up to cyclic rotation. It is graded by the length of
the words: the part of degree `d` is `KV.tr.degreePart K X d`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.5
Convention: all series are divided by the span of `1` and the commutators: this is the source's quotient of the series without constant term by the commutators, with the projection defined on all series. The grading is `KV.tr.degreePart`: degree `d` is spanned by the classes of words of length `d`. -/
def tr (K : Type*) [Field K] (X : Type*) : Type _ :=
  Ass K X ⧸ trKer K X
deriving AddCommGroup, Module K

end

/-- The natural projection from the noncommutative formal series onto the space `tr`, written
`tr` in the source: it is linear, kills the constants and satisfies `tr (a * b) = tr (b * a)`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.5 -/
noncomputable def tr.mk : Ass K X →ₗ[K] tr K X :=
  (trKer K X).mkQ

/-- The part of degree `d` of the graded vector space `tr`, the space `tr^d_n` of the source
for `n` letters: the span of the classes of the words of length `d`, the products of `d`
generators. An element of `tr` lies in it exactly when it is the class of a series in which
only words of length `d` occur, so this is the grading that the quotient `tr` inherits from
the degree of series. The part of degree zero is zero. With finitely many letters and in
characteristic zero, the classes of the words of length `d ≥ 1` up to cyclic rotation form a
basis of the part of degree `d`, the parts of different degrees are linearly independent, and
`tr` is the product of its parts: every element has a component in each degree, is determined
by its components, and every family of components occurs.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.5 -/
noncomputable def tr.degreePart (K : Type*) [Field K] (X : Type*) (d : ℕ) :
    Submodule K (tr K X) :=
  Submodule.span K ((fun w : List X => tr.mk (w.map Ass.gen).prod) '' {w | w.length = d})

/-! ### The operators `∂_k` -/

/-- The operator `∂_k` on noncommutative formal series: `∂_k a` collects the words of `a` that
end with the letter `k`, with that last letter removed, so that every series decomposes as
`a = a₀ + ∑ k, (∂_k a) x_k` with `a₀` its constant term. In coefficients, the coefficient of a
word `w` in `∂_k a` is the coefficient of `w` followed by `k` in `a`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.4 -/
noncomputable def Ass.partialDeriv [DecidableEq X] (k : X) : Ass K X →ₗ[K] Ass K X :=
  Ass.mkLinear fun e =>
    ((FreeAlgebra.basisFreeMonoid K X).constr K fun w =>
      if (FreeMonoid.toList w).getLast? = some k
      then FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (FreeMonoid.toList w).dropLast)
      else 0) ∘ₗ GradedCompletion.component (FreeAlgebra.gradedPart K X) (e + 1)

/-! ### Tangential derivations -/

/-- The derivation `u` of the algebra of noncommutative formal series in `n` variables with
`u(x_k) = [x_k, a_k] = x_k a_k - a_k x_k` for every generator `x_k`, attached to a tuple
`a = (a_1, …, a_n)` of series. When the `a_k` are Lie series, `u` maps Lie series to Lie series,
and on them it is the tangential derivation of `lie_n` given by the tuple, which the source
extends to all series in this way. -/
noncomputable def tupleDer {n : ℕ} :
    (Fin n → Ass K (Fin n)) → Module.End K (Ass K (Fin n)) :=
  fun a => Ass.der fun k => Ass.gen k * a k - a k * Ass.gen k

end KV
