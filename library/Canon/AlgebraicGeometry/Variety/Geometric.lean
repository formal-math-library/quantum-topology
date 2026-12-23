import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.AlgebraicGeometry.Variety.Zariski
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.KrullDimension

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A variety of pure dimension `n` (an `n`-fold): a nonempty `k`-variety all of whose
irreducible components `Z` have dimension `dim Z = n` (`topologicalKrullDim`, subspace
topology). Curves, surfaces and 3-folds are the cases `n = 1, 2, 3`.
Original citation: Poonen, Rational Points on Varieties, Definition 2.1.3.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-3-fold. -/
class Scheme.Hom.IsPureDimensional (n : ℕ) (f : X ⟶ Spec (.of k)) : Prop extends
    IsVariety f where
  nonempty : Nonempty X
  dim_eq : ∀ Z ∈ irreducibleComponents X, topologicalKrullDim Z = (n : WithBot ℕ∞)

/-- A curve over `k`: a `k`-variety of pure dimension `1`.
Original citation: Poonen, Rational Points on Varieties, Definition 2.1.3.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-curve. -/
abbrev Scheme.Hom.IsCurve (f : X ⟶ Spec (.of k)) : Prop :=
  Scheme.Hom.IsPureDimensional 1 f

/-- A surface over `k`: a `k`-variety of pure dimension `2`.
Original citation: Poonen, Rational Points on Varieties, Definition 2.1.3.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-surface. -/
abbrev Scheme.Hom.IsSurface (f : X ⟶ Spec (.of k)) : Prop :=
  Scheme.Hom.IsPureDimensional 2 f

/-- A 3-fold over `k`: a `k`-variety of pure dimension `3`.
Original citation: Poonen, Rational Points on Varieties, Definition 2.1.3.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-3-fold. -/
abbrev Scheme.Hom.IsThreefold (f : X ⟶ Spec (.of k)) : Prop :=
  Scheme.Hom.IsPureDimensional 3 f

/-- A projective variety over `k`: a `k`-variety `f : X ⟶ Spec k` isomorphic over `k` to a
closed subscheme of a projective space, i.e. admitting a closed immersion `i : X ⟶ ℙᴺ_k` with
`i` followed by the structure morphism of `ℙᴺ_k = Proj k[x₀, …, x_N]` equal to `f`. The sources'
projective complex manifolds (closed submanifolds of `ℙᴺ(ℂ)`) are not covered.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties, p. 291,
unnumbered.
See more: Milne, Introduction to Shimura varieties, p. 37, prose, unnumbered.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.1, unnumbered, p. 80, prose.
Catalogue: nt-def-projective-variety. -/
class Scheme.Hom.IsProjectiveVariety (f : X ⟶ Spec (.of k)) : Prop extends
    IsVariety f where
  exists_isClosedImmersion : ∃ N : ℕ,
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
    ∃ i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k), IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = f

/-- A `k`-scheme `f : X ⟶ Spec k` is geometrically regular if `X_{k̄} = X ×_k Spec k̄`, with
`k̄ = AlgebraicClosure k`, is a regular scheme (`Scheme.IsRegular`): locally noetherian with every
local ring `𝒪_{X_{k̄}, x}` a regular local ring. The empty scheme is geometrically regular.
Original citation: Poonen, Rational Points on Varieties, Definition 2.2.4.
See more: Stacks Project, Tag 038S.
Catalogue: nt-def-geometrically-regular. -/
class GeometricallyRegular (f : X ⟶ Spec (.of k)) : Prop where
  isRegular :
    (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).IsRegular

/-- A nice variety over `k`: a `k`-variety which is smooth, projective and geometrically
integral (in particular nonempty).
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.68.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, §1.1, Notation.
Catalogue: nt-def-nice-variety. -/
class Scheme.Hom.IsNice (f : X ⟶ Spec (.of k)) : Prop extends
    Scheme.Hom.IsProjectiveVariety f, Smooth f, GeometricallyIntegral f

end AlgebraicGeometry
