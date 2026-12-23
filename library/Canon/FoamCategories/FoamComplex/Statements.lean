/-
Invariance of the sl_n foam complexes of coloured framed links.
-/
import Canon.FoamCategories.Foamation
import Canon.FoamCategories.FoamHomology
import Canon.FoamCategories.FoamComplex

/-!
# Invariance of the `sl_n` foam complexes of coloured links

* `FoamCat.foamComplex_invariance`: framed isotopic diagrams have homotopy equivalent complexes
  at all large stages, and so the same bigraded homology of foams out of the empty web.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody

namespace FoamCat

universe u

/-- **Invariance of the `sl_n` foam complexes of coloured framed links** (Queffelec–Rose).  Let
`k` be a field of characteristic zero and `n ≥ 2`.  There is a foamation of `gl_m` for every
`m ≥ 1`.  If two coloured ladder diagrams are related by framed Reidemeister moves and planar
isotopy then there is a stage from which on, for every foamation of `gl_{2s}`, the complex of a
diagram is a bounded complex of sums of shifted webs, the two complexes are homotopy equivalent by
maps that preserve the quantum degree, and the homology of foams of `nFoam•` out of the identity
web `q^j` of the stabilised empty diagram is the same in every homological degree `i` and quantum
degree `j`.

Catalogue: qt-thm-w-invariance-of-sl-n-foam-complexes-of-coloured-li
Convention: the limit over stabilisations is all large stages `s` (`s` labels `n`, `s` labels `0`); the homology is that of foams in `nFoam•`, before the source's dual; the foamation is any with the source's values (`IsFoamation`), one existing; complexes live in the idempotent completion, full on sums of webs; a crossing with a strand to the right is built from left-directed ones with cups and caps, as in the source.
First proved or stated (we believe): Queffelec, Rose (2014), The sl_n foam 2-category. -/
theorem foamComplex_invariance (n : ℕ) (hn : 2 ≤ n) (k : Type u) [Field k] [CharZero k] :
    (∀ m, 1 ≤ m → ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamation n Φ) ∧
      ∀ D D' : LinkDiagram n, FramedIsotopic D D' → ∃ s₀, ∀ s, s₀ ≤ s →
        ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
          IsWebComplex (foamComplex hΦ D) ∧
          Nonempty (HomotopyEquiv (foamComplex hΦ D) (foamComplex hΦ D')) ∧
          ∀ i j : ℤ, Nonempty (foamHomology (foamComplex hΦ D) i j ≅
            foamHomology (foamComplex hΦ D') i j) :=
  sorry

end FoamCat
