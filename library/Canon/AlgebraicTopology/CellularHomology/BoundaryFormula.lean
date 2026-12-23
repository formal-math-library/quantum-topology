/-
CW complexes that are Moore spaces, characterised through singular homology.
-/
import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# CW complexes as Moore spaces

Fix an abelian group `G` and an integer `n ≥ 1`. A space is a Moore space of type `(G, n)` when
its homology with integer coefficients is `G` in degree `n` and agrees with the homology of a
point in all other degrees.

## Main definitions

* `Topology.IsCWMooreSpace G n X`: the property that a CW complex `X` is a Moore space of type
  `(G, n)`.
-/
open CategoryTheory Limits

namespace Topology

/-- The property that a CW complex `X` is a Moore space of type `(G, n)`, where `n ≥ 1`. It asks
that the integral singular homology of `X` be isomorphic to `G` in degree `n` and zero in all
remaining positive degrees, that the augmentation map `H₀(X) → ℤ` be an isomorphism, and, if
`n > 1`, that `X` be simply connected. -/
structure IsCWMooreSpace (G : Type) [AddCommGroup G] (n : ℕ) [NeZero n]
    (X : Type) [TopologicalSpace X] [CWSpace X] : Prop where
  /-- In degree `n`, the homology is isomorphic to `G`. -/
  nonempty_iso_homology :
    Nonempty ((TopCat.singularHomology ℤ n).obj (TopCat.of X) ≅ ModuleCat.of ℤ G)
  /-- In any positive degree different from `n`, the homology is zero. -/
  isZero_homology (k : ℕ) (hk : k ≠ 0) (hkn : k ≠ n) :
    IsZero ((TopCat.singularHomology ℤ k).obj (TopCat.of X))
  /-- The augmentation identifies the homology in degree `0` with `ℤ`. -/
  isIso_augmentation :
    IsIso (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of ℤ ℤ))
  /-- The space is simply connected as soon as `n` exceeds `1`. -/
  simplyConnectedSpace (one_lt : 1 < n) : SimplyConnectedSpace X

end Topology
