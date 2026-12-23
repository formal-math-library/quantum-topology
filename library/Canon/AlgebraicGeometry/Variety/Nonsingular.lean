import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Topology.KrullDimension
/-!
# Nonsingular varieties

Prevarieties over a field, nonsingular varieties, nonsingular points of a scheme over a field, and
the étale cohomology of the base change to an algebraic closure.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A prevariety over a field `k`: a `k`-scheme `f : X ⟶ Spec k` which is locally of finite type,
quasi-compact (covered by finitely many affine varieties) and geometrically reduced. Milne's
ringed space `(V, 𝒪_V)` covered by finitely many affine varieties is the space of closed points
of such a scheme.

See more: Milne, Introduction to Shimura varieties, §3, p. 35, prose, unnumbered.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), §3, unnumbered, pp. 289–290.
Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Stacks Project, Tag 06LF.
Catalogue: nt-def-prevariety. -/
class IsPrevariety (f : X ⟶ Spec (.of k)) : Prop extends
    LocallyOfFiniteType f, QuasiCompact f, GeometricallyReduced f

/-- A nonsingular (smooth) variety over a field `k`: a separated prevariety over `k` whose
structure morphism is smooth. Equivalently, at every point of `V(kᵃ)` the tangent space has
dimension equal to that of the connected component containing it.

See more: Milne, Introduction to Shimura varieties, §3, p. 36, prose, unnumbered.
Original citation: Milne, Lectures on Étale Cohomology, p. 91.
See more: Stacks Project, Tag 04QM.
See more: Miličić, Lectures on D-modules, p. 66, prose.
Catalogue: nt-def-nonsingular-smooth-variety. -/
class IsNonsingularVariety (f : X ⟶ Spec (.of k)) : Prop extends
    IsPrevariety f, IsSeparated f, Smooth f

/-- A nonsingular (smooth) point of a `k`-scheme `f : X ⟶ Spec k`, in the form with the local ring:
a closed point `x` at which the cotangent space `𝔪ₓ/𝔪ₓ²` of the stalk at `x` is finite-dimensional
over the residue field `κ(x)`, of dimension equal to the Krull dimension of the local ring
`𝒪_{X,x}`. Miličić, p. 64, has two wordings; this is the second, written as the equality of the
dimension of `𝔪ₓ/𝔪ₓ²` with the Krull dimension of the local ring; the tangent space `T_x(X)` of the
page is the dual of the cotangent space (p. 62). The first wording, with the local dimension
`dim_x X` of the space, is not the body of this declaration. When the local ring at `x` is
noetherian, the equality is Mathlib's `IsRegularLocalRing` of the stalk, by Mathlib's
`IsRegularLocalRing.iff_finrank_cotangentSpace`; Mathlib's class itself is declared with
`Submodule.spanFinrank` of the maximal ideal in place of the dimension of `𝔪ₓ/𝔪ₓ²`. The page fixes
its ground field and its varieties at the head of the section (p. 62). This declaration is typed
wider: any scheme over any field, every closed point, the dimension of the cotangent space taken
over the residue field `κ(x)`; `f` and `k` do not enter the three fields. The other notion.
`IsComponentNonsingularAt` differs from this predicate in two clauses: it compares the dimension of
the cotangent space with the Krull dimension of the connected component of `x`, where this predicate
compares it with the Krull dimension of the local ring at `x`; and it asks that `x` be `k`-rational
through `f` (its field `isRational`). No comparison of the two predicates is declared in this
module.

See more: Miličić, Lectures on D-modules, pp. 62 and 64, prose.
Catalogue: nt-def-nonsingular-smooth-variety. -/
structure IsNonsingularAt (f : X ⟶ Spec (.of k)) (x : X) : Prop where
  isClosed : IsClosed ({x} : Set X)
  finrank_eq : (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (IsLocalRing.CotangentSpace (X.presheaf.stalk x)) : WithBot ℕ∞) =
    ringKrullDim (X.presheaf.stalk x)
  finite : Module.Finite (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (IsLocalRing.CotangentSpace (X.presheaf.stalk x))

/-- A nonsingular point of a `k`-scheme `f : X ⟶ Spec k`, in the form with the connected component:
a closed point `x` at which the Zariski tangent space has the dimension of the connected component
of `X` that contains `x` (Milne, p. 36). The dimension of the tangent space is read as
`dim_{κ(x)} 𝔪ₓ/𝔪ₓ²`, the dimension of the cotangent space of the stalk at `x`, which is required to
be finite-dimensional (a reading of this library: the tangent space is the dual of the cotangent
space); the dimension of the connected component is its Krull dimension as a subspace of `X`. The
page speaks of the points of `V(k)`: the field `isRational` asks that the residue field map
`κ(f x) = k → κ(x)` be surjective, so that `x` is a `k`-rational point through `f` and the dimension
taken over `κ(x)` is the dimension over `k`. The ambient `X` is typed wider than the page's variety:
any scheme over any field (a regime; `IsComponentNonsingularAt.atSource` is the predicate at the
page's own variety). The page uses the word to define the nonsingular variety; the variety-level
declaration of this module is `IsNonsingularVariety`. The other notion. `IsNonsingularAt` differs
from this predicate in two clauses: it compares the dimension of the cotangent space with the Krull
dimension of the local ring at `x`, where this predicate compares it with the Krull dimension of the
connected component of `x`; and it does not ask that `x` be `k`-rational (this predicate's field
`isRational`). No comparison of the two predicates is declared in this module.

See more: Milne, Introduction to Shimura varieties, §3, p. 36, prose, unnumbered.
Catalogue: nt-def-nonsingular-smooth-variety. -/
structure IsComponentNonsingularAt (f : X ⟶ Spec (.of k)) (x : X) : Prop where
  isClosed : IsClosed ({x} : Set X)
  finrank_eq : (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (IsLocalRing.CotangentSpace (X.presheaf.stalk x)) : WithBot ℕ∞) =
    topologicalKrullDim (connectedComponent x)
  finite : Module.Finite (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (IsLocalRing.CotangentSpace (X.presheaf.stalk x))
  isRational : Function.Surjective (f.residueFieldMap x).hom

namespace Scheme

/-- The geometric base change `X_{k̄} = X ×_{Spec k} Spec k̄` of a `k`-scheme `f : X ⟶ Spec k`,
with `k̄ = AlgebraicClosure k`; it lies over `Spec k̄` by `pullback.snd`.

See more: Caraiani–Scholze, On the generic part of the cohomology (compact case), p. 91,
footnote 34.
Catalogue: nt-not-convention-cohomology-means-tale-cohomology-after-base-chang. -/
noncomputable def geometricBaseChange (f : X ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- The convention for the cohomology of a scheme over a field: `Hⁿ(X, Λ)` for a `k`-scheme
`f : X ⟶ Spec k` and an abelian group `Λ` is the étale cohomology `Hⁿ_ét(X_{k̄}, Λ)` of the constant
sheaf `Λ` on the small étale site of the geometric base change `X_{k̄}`.

See more: Caraiani–Scholze, On the generic part of the cohomology (compact case), p. 91,
footnote 34.
Catalogue: nt-not-convention-cohomology-means-tale-cohomology-after-base-chang. -/
noncomputable def geometricEtaleCohomology (f : X ⟶ Spec (.of k)) (Λ : Type u)
    [AddCommGroup Λ] (n : ℕ) : Type u :=
  Sheaf.H ((constantSheaf (geometricBaseChange f).smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of Λ)) n

/-- The geometric étale cohomology groups `Hⁿ_ét(X_{k̄}, Λ)` are abelian groups.

See more: Caraiani–Scholze, On the generic part of the cohomology (compact case), p. 91,
footnote 34.
Catalogue: nt-not-convention-cohomology-means-tale-cohomology-after-base-chang. -/
noncomputable instance (f : X ⟶ Spec (.of k)) (Λ : Type u) [AddCommGroup Λ] (n : ℕ) :
    AddCommGroup (geometricEtaleCohomology f Λ n) :=
  inferInstanceAs <| AddCommGroup <|
    Sheaf.H ((constantSheaf (geometricBaseChange f).smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of Λ)) n

end Scheme

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- `IsComponentNonsingularAt` at the source's own object: a point of an algebraic variety over
`k`, that is of a separated prevariety `f : X ⟶ Spec k` (Milne, p. 36). The two instance binders
carry the page's standing hypothesis on `V`; the body is `IsComponentNonsingularAt f x`, whose field
`isRational` carries `p ∈ V(k)`.

See more: Milne, Introduction to Shimura varieties, §3, p. 36, prose, unnumbered.
Catalogue: nt-def-nonsingular-smooth-variety. -/
def IsComponentNonsingularAt.atSource {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsPrevariety f] [IsSeparated f] (x : X) : Prop :=
  IsComponentNonsingularAt f x

end AlgebraicGeometry
