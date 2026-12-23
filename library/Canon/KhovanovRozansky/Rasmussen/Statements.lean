import Canon.KhovanovRozansky.Rasmussen
import Canon.KhovanovRozansky.Rasmussen.CollapsedHHH
import Canon.KhovanovRozansky.Rasmussen.FilteredComplex
import Canon.KhovanovRozansky.LinkHomology
import Canon.Braid.Closure
import Canon.Braid.ClosureDiagram

/-!
# Rasmussen's spectral sequence from triply graded homology to `sl(n)` homology: statement

For every `n ≥ 1` and every braid word `w`, with closed braid `D`, Rasmussen's complex `C(n, D)`
(`KhovanovRozansky.Rasmussen.filteredComplex`) is the homology `H⁺(D)` of the differential `d₊` of
the matrix-factorization cube of `D`, with the differential induced by `d₋ + d_v`
(`IsInducedDifferential`) and the filtration by minus the `a`-exponent, a filtered complex of
graded rational vector spaces. It has a spectral sequence whose second page is the triply
graded homology of the Rouquier complex of `w`, which converges to the homology of `C(n, D)`, the
`sl(n)` homology of Khovanov and Rozansky of the diagram `D`, and whose pages from the second on
depend only on the oriented link that `w` closes to.

* `KhovanovRozansky.rasmussen_spectral_sequence`: the statement.
-/

open scoped Manifold

namespace KhovanovRozansky

/-- **Rasmussen's spectral sequence.** Let `n ≥ 1`. For every braid word `w` on `m` strands, with
closed braid `D`, let `C(n, D)` be Rasmussen's filtered complex `filteredComplex n w`: a filtered
complex of rational vector spaces with a homological degree `i` and a quantum degree `j`. Its
differential is the map of `H⁺(D)` induced by `d₋ + d_v`, and its filtration has finite
length. The page `E_k^{i,j}` of the spectral sequence of this filtration is the
sum over the filtration degrees `p` of the terms `E_k^p` at the bidegree `(i, j)`. The differential
`d_k` induced by the differential of `C(n, D)` raises `p` by `k` and `i` by one and preserves `j`,
and at every term the kernel of the outgoing `d_k` modulo the image of the incoming `d_k` is
isomorphic to the term of `E_(k+1)` in the same degrees. The page `E_2^{i,j}` is isomorphic to the
triply graded homology of the Rouquier complex of `w` in the homological degree `i` and the quantum
degree `j` of the bigrading to which its triple grading collapses. The spectral sequence
converges, the limit page `E_∞^{i,j}` is isomorphic to the homology of `C(n, D)` in bidegree
`(i, j)`, and that homology is isomorphic to the `sl(n)` homology `Hₙ^{i,j}` of the diagram `D` of
the closed braid, oriented along the braid. Finally, if the braids of two braid words have closures
that are equivalent as oriented links, that is, isotopic after a renumbering of the components,
their pages `E_k^{i,j}` are isomorphic for every `k ≥ 2` and all `i`, `j`.

The filtration degree is minus the `a`-exponent, which moves in steps of two, so the pages `1` and
`2` agree and the pages `2k - 1` and `2k` are the term that Rasmussen, filtering in steps of one,
calls `E_k`.

Catalogue: qt-thm-newst-079
Convention: `C(n, D)` is Rasmussen's `(H⁺(D), d₋* + d_v*)`, filtered by minus the `a`-exponent in steps of two, so pages `1`, `2` agree.
First proved or stated (we believe): Rasmussen (2006), Some differentials on Khovanov-Rozansky homology; Khovanov (2005), Triply-graded link homology and Hochschild homology of Soergel bimodules. -/
theorem rasmussen_spectral_sequence (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Rasmussen.IsInducedDifferential n w (Rasmussen.filteredComplex n w).differential ∧
      (Rasmussen.filteredComplex n w).HasFiniteLength ∧
      (∀ k i j p : ℤ,
        Nonempty ((↥(LinearMap.ker (FilteredComplex.pageDifferential
            (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j))
            ((Rasmussen.filteredComplex n w).piece (i + 2, j))
            (Rasmussen.filteredComplex n w).differential_comp_self
            (Rasmussen.filteredComplex n w).differential_comp_self k (p + k))) ⧸
          (LinearMap.range (FilteredComplex.pageDifferential
            (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 2, j))
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j))
            (Rasmussen.filteredComplex n w).differential_comp_self
            (Rasmussen.filteredComplex n w).differential_comp_self k p)).submoduleOf _) ≃ₗ[ℚ]
          FilteredComplex.page (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j)) (k + 1) (p + k))) ∧
      (∀ i j : ℤ, Nonempty ((DirectSum ℤ fun p =>
          FilteredComplex.page (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j)) 2 p) ≃ₗ[ℚ]
        Rasmussen.collapsedHHH n w i j)) ∧
      (∀ i j : ℤ,
        FilteredComplex.Converges (Rasmussen.filteredComplex n w).differential
          (Rasmussen.filteredComplex n w).differential
          ((Rasmussen.filteredComplex n w).piece (i - 1, j))
          ((Rasmussen.filteredComplex n w).piece (i, j))
          ((Rasmussen.filteredComplex n w).piece (i + 1, j)) ∧
        Nonempty ((DirectSum ℤ fun p =>
          FilteredComplex.pageInfty (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j)) p) ≃ₗ[ℚ]
          Rasmussen.homology n w i j) ∧
        Nonempty (Rasmussen.homology n w i j ≃ₗ[ℚ]
          linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j))) ∧
    ∀ (m m' c : ℕ) (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L →
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L' → L.Equivalent L' →
      ∀ k : ℤ, 2 ≤ k → ∀ i j : ℤ,
        Nonempty ((DirectSum ℤ fun p =>
          FilteredComplex.page (Rasmussen.filteredComplex n w).differential
            (Rasmussen.filteredComplex n w).differential
            ((Rasmussen.filteredComplex n w).piece (i - 1, j))
            ((Rasmussen.filteredComplex n w).piece (i, j))
            ((Rasmussen.filteredComplex n w).piece (i + 1, j)) k p) ≃ₗ[ℚ]
        DirectSum ℤ fun p =>
          FilteredComplex.page (Rasmussen.filteredComplex n w').differential
            (Rasmussen.filteredComplex n w').differential
            ((Rasmussen.filteredComplex n w').piece (i - 1, j))
            ((Rasmussen.filteredComplex n w').piece (i, j))
            ((Rasmussen.filteredComplex n w').piece (i + 1, j)) k p) := sorry

end KhovanovRozansky
