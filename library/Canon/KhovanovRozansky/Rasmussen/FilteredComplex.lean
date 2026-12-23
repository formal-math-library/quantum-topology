import Canon.Homology.FilteredComplex
import Canon.KhovanovRozansky.Rasmussen
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Bigrading

/-!
# Rasmussen's filtered complex `C(n, D)` of a closed braid diagram

The space `H⁺(D)`, its differential induced by `d₋ + d_v` and its filtration by minus the
`a`-exponent together form a filtered complex of graded rational vector spaces, of shape `ComplexShape.up' (1, 0)` on the pairs `(i, j)`.

## Main definitions

* `KhovanovRozansky.Rasmussen.filteredComplex`: the filtered complex `C(n, D)`.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-- **Rasmussen's filtered complex `C(n, D)`** of the closed braid diagram `D` of the braid word
`w`: the rational vector space `H⁺(D)` (`homologyPlus`), the homology of `d₊` on the cube of
matrix factorizations, with the differential induced by `d₋ + d_v` (`differential`), bigraded by
the homological degree `i` and the quantum degree `j`, each component filtered by minus the
`a`-exponent (`filtration`). It is a filtered complex of graded vector spaces: the term of
index `(i, j)` is the component of that bidegree, and the differential leads from `(i, j)` to
`(i + 1, j)`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 5
Convention: the diagram is given by its braid word; degrees are those of `filtration`: `d₋` (exterior multiplication) raises the exterior degree and `d_v` the cube degree by one, so both raise `i` by one; the filtration degree, minus the `a`-exponent, rises by two under `d₋` and is kept by `d_v`. -/
noncomputable def filteredComplex (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    FilteredComplex.OfModules ℚ (ComplexShape.up' ((1, 0) : ℤ × ℤ)) where
  space := homologyPlus n w
  differential := differential n w
  component q := ⨆ p, filtration n w q.1 q.2 p
  piece q := filtration n w q.1 q.2
  antitone q := filtration_antitone n w q.1 q.2
  piece_le_component q p := le_iSup (filtration n w q.1 q.2) p
  iSupIndep_component := (isInternal_iSup_filtration n w).submodule_iSupIndep
  iSup_component := (isInternal_iSup_filtration n w).submodule_iSup_eq_top
  differential_comp_self := differential_comp_differential n w
  component_le_comap := by
    rintro ⟨i, j⟩ _ rfl
    simpa using FilteredComplex.iSup_le_comap_iSup (filtration_le_comap_differential n w i j)
  component_le_ker q h := absurd rfl (h (q + (1, 0)))
  piece_le_comap := by
    rintro ⟨i, j⟩ _ p rfl
    simpa using filtration_le_comap_differential n w i j p

end Rasmussen
end KhovanovRozansky
