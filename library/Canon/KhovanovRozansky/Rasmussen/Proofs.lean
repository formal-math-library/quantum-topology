/-
Rasmussen's spectral sequence from triply graded homology to `sl(n)` homology: proof.
-/
import Canon.KhovanovRozansky.Rasmussen.Statements
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Complex
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Convergence
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Limit

/-!
# Rasmussen's spectral sequence: proof

The complex `C(n, D) = (H⁺(D), d₋* + d_v*)` of a braid word is compared with the Soergel
bimodules of the word.  The homology of `d₊` on the cube of resolutions, with the maps induced
by `d₋` and `d_v` and the filtration, is the complex of Koszul cochains of a model of the
Rouquier complex of the word, with the differential built from the same two maps.  On that
side the second page is the triply graded homology, a homotopy equivalence of complexes of
bimodules is an isomorphism from the second page on, and the Markov moves are such maps.  The
limit is computed on the model as well: the Koszul homology of its terms is concentrated in the
top degree, which turns the homology of the complex into the homology of `d_v` on the homology
of `d₊ + d₋`, the `sl(n)` homology of the closure diagram.
-/

open scoped Manifold

namespace KhovanovRozansky

/-- **Rasmussen's spectral sequence**, proved.

Route: the source builds the spectral sequence from the filtration of `(H⁺, d₋* + d_v*)` by the
`a`-exponent, names its first term with Khovanov's theorem that the homology of `d₊` with `d_v*` is
the Hochschild homology of the Rouquier complex, computes the limit with its decomposition of braid
graphs, and derives the invariance from the maps of the braid-like Reidemeister moves and of the
Markov moves. Here the filtered complex is `Rasmussen.filteredComplex`, whose laws are the lemmas
`Rasmussen.differential_comp_differential`, `Rasmussen.filtration_antitone`,
`Rasmussen.filtration_le_comap_differential` and `Rasmussen.isInternal_iSup_filtration`; its
differential is induced by `d₋ + d_v` (`Rasmussen.isInducedDifferential_differential`) and it is
bounded (`Rasmussen.filtration_finiteLength`); the pages are the homology of the page differentials
by `Rasmussen.nonempty_homology_pageDifferential_equiv`, and the bounded filtration gives
`Rasmussen.converges` and `Rasmussen.directSum_pageInfty_equiv_homology`. Khovanov's theorem is used
in the form `Rasmussen.nonempty_iso_bfc_modelBFC`: Rasmussen's complex is isomorphic, with its
filtration, to the complex of Koszul cochains of a model of the Rouquier complex, and
`Rasmussen.nonempty_page_two_bfc_equiv_HHH` reads the second page off it
(`Rasmussen.e2Equiv_modelBFC_rouquierBFC` passes from the model to the Rouquier complex). Departure:
the limit is not computed by the decomposition of braid graphs; the Koszul homology of the terms of
the model is concentrated in the top degree (`Soergel.isConcentrated_rouquierModel`, by induction on
the strands), which gives
`Rasmussen.nonempty_homology_modelBFC_equiv_totalHomology_of_isConcentrated`, and the cube of
resolutions with `d₊ + d₋` and `d_v` is compared with the complex of the closure diagram by
`Rasmussen.nonempty_krHomology_linearEquiv_totalHomology` and
`Rasmussen.nonempty_linkHomology_linearEquiv_krHomology`, together
`Rasmussen.nonempty_homology_equiv_linkHomology`. Departure: the invariance is proved on the side of
the bimodules, where the braid relations are homotopy equivalences and conjugation and stabilisation
are maps that are isomorphisms on the second page (`Rasmussen.e2Equiv_rouquierBFC_of_isotopic`, with
Markov's theorem, `Braid.markovEquiv_of_equivalent_closures`), and such maps are isomorphisms on all
later pages; this gives `Rasmussen.nonempty_page_equiv_of_isotopicB` for closures that are isotopic
with their numbering, and a closure with its components renumbered is again a closure
(`Braid.IsClosure.reindex`), which gives the clause for equivalent closures. The hypothesis `1 ≤ n`
of the source is not used. -/
theorem rasmussen_spectral_sequence_proved (n : ℕ) (_hn : 1 ≤ n) :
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
            ((Rasmussen.filteredComplex n w').piece (i + 1, j)) k p) := by
  refine ⟨fun m w => ⟨Rasmussen.isInducedDifferential_differential n w,
    (Rasmussen.filtration_finiteLength n w).imp fun _ h =>
      h.imp fun _ h q p => h q.1 q.2 p,
    fun k i j p => Rasmussen.nonempty_homology_pageDifferential_equiv n w k i j p,
    fun i j => Rasmussen.nonempty_page_two_bfc_equiv_HHH n w i j,
    fun i j => ⟨Rasmussen.converges n w i j, Rasmussen.directSum_pageInfty_equiv_homology n w i j,
      Rasmussen.nonempty_homology_equiv_linkHomology n w i j⟩⟩,
    fun m m' c w w' L L' hL hL' h k hk i j => ?_⟩
  obtain ⟨σ, hσ⟩ := h
  exact Rasmussen.nonempty_page_equiv_of_isotopicB n m m' c w w' (L.reindex σ) L'
      (hL.reindex σ) hL' hσ k hk i j

end KhovanovRozansky
