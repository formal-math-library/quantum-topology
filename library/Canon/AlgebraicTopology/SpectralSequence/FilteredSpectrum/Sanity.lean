import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.Comparison

/-!
# Test for the spectral sequence of a filtered spectrum

The pages and the differentials of a filtered spectrum are those of a spectral sequence in the sense
of Mathlib, that of its spectral object.
-/

namespace FilteredSpectrum

open CategoryTheory SymmetricSpectrum ComplementaryLemmas

universe w v u

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) (X : FilteredSpectrum C)

/-- The page `E_r^{s,t}` with its differential `d_r` is the page `r` of the spectral sequence of the
tower at `(s, -t)`. -/
theorem exists_addEquiv_page :
    ∃ e : ∀ (r s t : ℤ) (hr : 1 ≤ r), X.page S r s t hr ≃+
        ((Tower.filteredSpectralSequence S X).page r).X (s, -t),
      ∀ r s t hr z, e r (s + r) (t + r - 1) hr (X.differential S r s t hr z) =
        ((Tower.filteredSpectralSequence S X).page r).d (s, -t) (s + r, -(t + r - 1))
          (e r s t hr z) :=
  ⟨Tower.pageEquiv S X, Tower.pageEquiv_differential S X⟩

end FilteredSpectrum
