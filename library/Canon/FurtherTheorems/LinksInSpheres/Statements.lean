/-
Khovanov–Rozansky homology extends to links in 3-spheres.
-/
import Canon.FurtherTheorems.LinksInSpheres.Extension

/-!
# Khovanov–Rozansky homology for links in 3-spheres

For every `N ≥ 1` the integral Khovanov–Rozansky homology of links of `ℝ³` extends to a functor on
the links in oriented 3-spheres and their cobordisms.

## Main statements

* `FurtherTheorems.LinksInSpheres.exists_extendsKhR`: this extension.
-/

namespace FurtherTheorems.LinksInSpheres

/-- For every `N ≥ 1` the integral Khovanov–Rozansky homology `KhR_N` extends to a link homology for
links in 3-spheres.

Catalogue: qt-thm-w-part-mww-skein-lasagna-1 -/
theorem exists_extendsKhR (N : ℕ) (hN : 1 ≤ N) : ∃ F : LinkHomology, ExtendsKhR N F := sorry

end FurtherTheorems.LinksInSpheres
