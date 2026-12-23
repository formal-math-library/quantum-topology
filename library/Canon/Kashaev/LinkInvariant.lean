/-
Kashaev's invariant of a link, the common scalar of the operators of the braids that present it.
-/
import Canon.Braid.Closure
import Canon.Kashaev.Invariant
import Canon.Knot.Sphere

/-!
# Kashaev's invariant as the scalar of a braid operator

Fix an integer `N ≥ 2` and put `s = exp (πi / N)`.  Murakami and Murakami obtain Kashaev's
invariant of a link from the enhanced Yang–Baxter operator `S_K = (R_K, μ_K, -s, 1)` built on
Kashaev's R-matrix.  A braid `ξ` on `n` strings acts on the `n`-th tensor power of `ℂ^N` through
`R_K`; this operator is multiplied by `1 ⊗ μ_K ⊗ ⋯ ⊗ μ_K`, all tensor factors but the first are
traced out, and the operator left on `ℂ^N` is multiplied by `(-s)^{-w(ξ)}`, where `w(ξ)` is the
exponent sum.  The result `T(ξ)` is a multiple of the identity, and the multiple depends only on
the link that is the closure of `ξ`.  That number is Kashaev's invariant `⟨L⟩_N`.

## Main definition

* `Kashaev.linkInvariant L N`: the complex number `⟨L⟩_N` for a link `L` of the 3-sphere.
-/

open scoped Manifold

namespace Kashaev

open Classical in
/-- **Kashaev's invariant** `⟨L⟩_N` of the oriented link `L` in the 3-sphere: the complex number
`c` for which the operator `T(w) = (-s)^{-e} Tr_{2, …, m} (b(w) (1 ⊗ μ_K ⊗ ⋯ ⊗ μ_K))` on `ℂ^N` is
`c` times the identity for every braid word `w` that presents `L`.  Here `s = exp (πi / N)`, a
word `w` on `m` strands acts on the `m`-th tensor power of `ℂ^N` by the operator `b(w)`, in which
a generator is Kashaev's R-matrix `R_K` on two neighbouring factors and an inverse generator is
the inverse matrix, `e` is the exponent sum of `w`, and the partial trace runs over all tensor
factors but the first.  The word presents `L` when its braid has a closure `L₀`, a link of `ℝ³`,
whose image in the 3-sphere `ℝ³ ∪ {∞}` is isotopic to `L`.

Every link is presented by a braid word, every `T(w)` is a scalar operator and the scalar is
the same for all words that present `L`, so for `N ≥ 1` there is exactly one such `c`.

See more: murakami-murakami-colored-jones-volume p.10
See more: murakami-murakami-colored-jones-volume p.15
See more: murakami-murakami-colored-jones-volume p.10
See more: murakami-murakami-colored-jones-volume p.15
Convention: `L` is a smooth oriented link in `S³ ⊂ ℝ⁴` with at least one component; the value is `0` where no unique such `c` exists (only for `N = 0`); generators are numbered from 0; a word acts by the product of its letters' matrices in word order; `δ_{i,j+1}` in `μ_K` is read modulo `N`; `β^{-n}` is `1`. -/
noncomputable def linkInvariant {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (N : ℕ) : ℂ :=
  if h : ∃! c : ℂ, ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        (-s N) ^ (-YangBaxter.wordExponent w) •
            YangBaxter.oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
          c • (1 : Matrix (Fin N) (Fin N) ℂ)
  then h.choose else 0

end Kashaev
