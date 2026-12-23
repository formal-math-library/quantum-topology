/-
Bigraded exact couples.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs
import Mathlib.Algebra.DirectSum.Module

/-!
# Bigradings of exact couples

An exact couple `⟨D, E; i, j, k⟩` is bigraded when `D` and `E` are direct sums of submodules indexed
by pairs of integers and the three maps are homogeneous.  The standard (homological) bigrading is
the one in which `i`, `j`, `k` have bidegrees `(1, -1)`, `(0, 0)`, `(-1, 0)`.  The bigradings that
the derived couples inherit are in `Canon.Algebra.Homology.SpectralSequence.ExactCouple`.

## Main definitions

* `ExactCouple.Bigrading C a b c`: a bigrading of `C` in which `i`, `j`, `k` have bidegrees
  `a`, `b`, `c`.
* `ExactCouple.StandardBigrading C`: the case `a = (1, -1)`, `b = (0, 0)`, `c = (-1, 0)`.
-/

universe u v

namespace ExactCouple

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- A bigrading of the exact couple `C = ⟨D, E; i, j, k⟩` in which the maps `i`, `j`, `k` are
homogeneous of bidegrees `a`, `b`, `c`: families of submodules `D_{p,q}` of `D` and `E_{p,q}` of
`E`, indexed by `ℤ × ℤ`, of which `D` and `E` are the direct sums, with `i(D_x) ⊆ D_{x+a}`,
`j(D_x) ⊆ E_{x+b}` and `k(E_x) ⊆ D_{x+c}` for every bidegree `x`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §2, last paragraph
Convention: the passage's first part only, `D` and `E` bigraded with `i`, `j`, `k` homogeneous, of bidegrees `a`, `b`, `c` left as parameters; the standard bidegrees are `StandardBigrading`, the induced bigrading of a derived couple is `Bigrading.derived`, the bidegrees of all of them `StandardBigrading.iter`. -/
structure Bigrading (a b c : ℤ × ℤ) where
  /-- The summands `D_{p,q}`. -/
  gradeD : ℤ × ℤ → Submodule R C.D
  /-- The summands `E_{p,q}`. -/
  gradeE : ℤ × ℤ → Submodule R C.E
  /-- `D` is the direct sum of the `D_{p,q}`. -/
  isInternal_D : DirectSum.IsInternal gradeD
  /-- `E` is the direct sum of the `E_{p,q}`. -/
  isInternal_E : DirectSum.IsInternal gradeE
  /-- `i` has bidegree `a`. -/
  map_i : ∀ x, (gradeD x).map C.i.hom ≤ gradeD (x + a)
  /-- `j` has bidegree `b`. -/
  map_j : ∀ x, (gradeD x).map C.j.hom ≤ gradeE (x + b)
  /-- `k` has bidegree `c`. -/
  map_k : ∀ x, (gradeE x).map C.k.hom ≤ gradeD (x + c)

/-- A standard bigrading of the exact couple `C`, in the homological convention: a bigrading in
which `i` has bidegree `(1, -1)`, `j` has bidegree `(0, 0)` and `k` has bidegree `(-1, 0)`, that
is, `i(D_{p,q}) ⊆ D_{p+1,q-1}`, `j(D_{p,q}) ⊆ E_{p,q}` and `k(E_{p,q}) ⊆ D_{p-1,q}`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §2, last paragraph
Convention: the passage's requirement on the bidegrees only, `deg i = (1, -1)`, `deg j = (0, 0)`, `deg k = (-1, 0)` on a bigraded couple `Bigrading`; the induced bigradings of the derived couples, with their bidegrees `(1, -1)`, `(-(r-1), r-1)`, `(-1, 0)`, are `StandardBigrading.iter`. -/
abbrev StandardBigrading := C.Bigrading (1, -1) (0, 0) (-1, 0)

end ExactCouple
