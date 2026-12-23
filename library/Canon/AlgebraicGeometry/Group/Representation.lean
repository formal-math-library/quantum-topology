import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.Spectrum.Prime.Topology


universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGroup

variable {K : Type u} [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- The affine group `G` over the perfect field `K`, a functor from commutative `K`-algebras to
groups that is corepresented by its coordinate ring `A`, is a **reductive algebraic group**: `A`
is of finite type over `K` and geometrically reduced, so that `G` is an affine group variety,
and `G` has no closed normal connected subgroup variety, other than the trivial one, all of
whose points over the algebraic closure `K̄` are unipotent.

Here a closed subgroup is an ideal `I` of `A` whose zero sets `H R` in the groups `G(R)`, the
points whose algebra map `A → R` kills `I`, are subgroups; it is normal when every `H R` is a
normal subgroup, connected when the spectrum of `A ⧸ I` is connected, and a variety when `A ⧸ I`
is geometrically reduced.  A point `h` of `G(K̄)` is unipotent when `ρ(h) - 1` is nilpotent for
every representation `ρ` of `G` on a finite-dimensional vector space over `K`.  The condition is
that `H K̄` is trivial for every such subgroup.  The group `G` itself need not be connected.

Original citation: Milne (2008), Abelian Varieties, p.71.
See more: Conrad, Reductive group schemes, Definition 1.1.11; Hoskins, Moduli problems and geometric
invariant theory, Definition 4.8
Convention: unipotent means that ρ(u) − 1 is nilpotent for every finite-dimensional representation ρ over K, tested on the points over the algebraic closure; a subgroup variety is trivial when its group of points over the algebraic closure is. -/
def IsReductive [PerfectField K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX ∧
  Algebra.IsGeometricallyReduced K (G ⋙ forget GrpCat).coreprX ∧
  ∀ (I : Ideal (G ⋙ forget GrpCat).coreprX) (H : ∀ R : CommAlgCat.{u} K, Subgroup (G.obj R)),
    (∀ (R : CommAlgCat.{u} K) (g : G.obj R), g ∈ H R ↔
      I ≤ RingHom.ker ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom) →
    (∀ R, (H R).Normal) →
    ConnectedSpace (PrimeSpectrum ((G ⋙ forget GrpCat).coreprX ⧸ I)) →
    Algebra.IsGeometricallyReduced K ((G ⋙ forget GrpCat).coreprX ⧸ I) →
    (∀ h ∈ H K̄, ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V),
        IsNilpotent (((ρ.app K̄).hom h).1 - 1)) →
    H K̄ = ⊥

end AlgebraicGroup

namespace AlgebraicGeometry.AffineGroupScheme.Representation

variable {K : Type u} [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V] [Module K V]

def orbit (ρ : Representation G V) (v : V) : Set (AlgebraicClosure K ⊗[K] V) :=
  Set.range fun g : G.obj K̄ => ((ρ.app K̄).hom g).1 (1 ⊗ₜ v)

def IsClosedOrbit [FiniteDimensional K V] (ρ : Representation G V) (v : V) : Prop :=
  ∃ S : Set (AlgebraicClosure K ⊗[K] V → AlgebraicClosure K),
    S ⊆ Algebra.adjoin (AlgebraicClosure K) (Set.range fun f :
      Module.Dual (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V) => ⇑f) ∧
    ρ.orbit v = {w | ∀ p ∈ S, p w = 0}

end AlgebraicGeometry.AffineGroupScheme.Representation
