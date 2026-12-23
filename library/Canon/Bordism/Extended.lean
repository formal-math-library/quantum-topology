/-
Extended surfaces and extended bordisms: Lagrangian subspaces and integer weights.
-/
import Canon.Bordism.Gluing
import Canon.Bordism.Reverse
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Lagrangian
import Canon.LinearAlgebra.MaslovIndex

/-!
# Extended surfaces and extended bordisms

The quantum invariants of 3-manifolds of Witten, Reshetikhin and Turaev give a topological quantum
field theory only for manifolds with an additional structure, which resolves the framing anomaly.
This file contains the structure used by Walker, Turaev and Blanchet, Costantino, Geer and
Patureau-Mirand: a surface carries a Lagrangian subspace of its first real homology, a 3-manifold
carries an integer, its weight or signature defect, and when two 3-manifolds are glued along a
surface the weights add up to a correction, the Maslov index of three Lagrangian subspaces.  The
extended structures are another form of the framings, the `p₁`-structures or 2-framings, of Atiyah
and of Blanchet, Habegger, Masbaum and Vogel.

Homology classes of a closed oriented surface are replaced by their Poincaré dual cohomology
classes, as in `Canon.Bordism.Lagrangian`: the classes of the boundary of a 3-manifold `W` that
die in `W` are the restrictions of the classes of `W`.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsLagrangianB S L`: the subspace `L` of `H¹(S; ℝ)` is Lagrangian
  for the intersection form of the surface `S`.
* `BordismB.ExtendedSurface`: a closed oriented surface with a Lagrangian subspace;
  `BordismB.ExtendedSurface.sum`, the disjoint union of two of them, and
  `BordismB.ExtendedSurface.empty`, the empty one.
* `BordismB.pushLagrangian W L`, `BordismB.pullLagrangian W L`: the subspace carried through a
  bordism from one end to the other.
* `BordismB.ExtendedBordismB M N`: a bordism from `M` to `N` with a weight.
* `BordismB.ExtendedBordismB.IsGluing W₁ W₂ X j₁ j₂`: the maps `j₁` and `j₂` make `X` a gluing of
  `W₁` and `W₂`, with the weight corrected by the Maslov index.
* `BordismB.ExtendedBordismB.sum`, `BordismB.ExtendedBordismB.reverse`: disjoint unions and
  orientation reversal.
* `BordismB.ExtendedBordismB.cylinder`, `BordismB.ExtendedBordismB.mappingCylinder`: the cylinder
  over a surface between two Lagrangian subspaces and the mapping cylinder of a diffeomorphism
  of surfaces.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- The subspace `L` of the first real cohomology of the closed oriented surface `S` is
Lagrangian for the intersection form of `S`: it is a Lagrangian subspace for a bilinear form `β`
which is an intersection form `(a, b) ↦ ⟨a ∪ b, [S]⟩` of `S`. -/
def IsLagrangianB (S : ClosedOrientedManifold 2)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) : Prop :=
  ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
    S.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L

/-- In the first cohomology of a surface without points every subspace is Lagrangian. -/
theorem isLagrangian_of_isEmpty (S : ClosedOrientedManifold 2) [IsEmpty S.carrier]
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) : S.IsLagrangianB L :=
  S.exists_isIntersectionForm_isLagrangian_of_isEmpty L

/-- The direct sum of two Lagrangian subspaces is a Lagrangian subspace of the first cohomology
of the disjoint union. -/
theorem IsLagrangianB.sum {S S' : ClosedOrientedManifold 2}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    (hL : S.IsLagrangianB L) (hL' : S'.IsLagrangianB L') :
    (S.sum S').IsLagrangianB (sumLagrangian L L') :=
  exists_isIntersectionForm_isLagrangian_sum hL hL'

end ClosedOrientedManifold

/-- An **extended surface**: a closed oriented surface together with a Lagrangian subspace of its
first real cohomology, for the form `(a, b) ↦ ⟨a ∪ b, [S]⟩`.  Under Poincaré duality this is a
Lagrangian subspace of the first real homology for the intersection form.

See more: schommer-pries-invertible-tft p.61
Convention: a Lagrangian subspace is one for the cup product pairing, evaluated on the fundamental class, on the whole first real cohomology, which the source leaves unnamed; the surface may be disconnected or empty, with no base points, and the subspace need not be a direct sum over the components. -/
structure ExtendedSurface where
  /-- The closed oriented surface. -/
  surface : ClosedOrientedManifold 2
  /-- The Lagrangian subspace, in the first real cohomology. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ surface.carrier ℝ 1)
  /-- The subspace is Lagrangian for the intersection form. -/
  isLagrangian : surface.IsLagrangianB lagrangian

namespace ExtendedSurface

/-- The disjoint union of two extended surfaces, which are closed: the disjoint union of the surfaces
with the direct sum of the two Lagrangian subspaces, the classes whose restrictions to the two
surfaces lie in the two subspaces.  It is the tensor product of Blanchet, Costantino, Geer and
Patureau-Mirand for such surfaces.  Surfaces with boundary circles have the disjoint union
`FurtherNotions.surfaceSum`, which is this one if there are no circles, and their morphisms have
`FurtherNotions.morphismSum`.

See more: standard textbooks
Convention: the disjoint union of Walker and of Turaev for closed surfaces with no marked points and no cohomology class, first surface first, with the direct sum of the Lagrangian subspaces, the classes whose restrictions lie in them; `FurtherNotions.surfaceSum` is the union of surfaces with boundary circles. -/
def sum (S S' : ExtendedSurface) : ExtendedSurface where
  surface := S.surface.sum S'.surface
  lagrangian := sumLagrangian S.lagrangian S'.lagrangian
  isLagrangian := S.isLagrangian.sum S'.isLagrangian

instance (S S' : ExtendedSurface) [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier] :
    IsEmpty (S.sum S').surface.carrier :=
  ⟨fun x => Sum.elim isEmptyElim isEmptyElim x⟩

/-- The **empty extended surface**: the empty surface, whose first real cohomology is zero, with
the zero subspace.  It is the unit for the disjoint union of extended surfaces.

See more: standard textbooks
Convention: the empty surface is an extended surface in one way only: its first real cohomology is zero, and the zero subspace is Lagrangian. -/
def empty : ExtendedSurface where
  surface := ClosedOrientedManifold.empty 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

/-- The surface of the empty extended surface has no point. -/
@[instance] theorem isEmpty_surface_empty : IsEmpty empty.surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

end ExtendedSurface

/-- The subspace of the first real cohomology of the outgoing end `N` obtained by carrying a
subspace `L` of the first real cohomology of the incoming end `M` through the bordism `W`: the
restrictions to `N` of the classes of `W` whose restriction to `M` lies in `L`.

In terms of homology this is the subspace `W_*(L)` of the source: the classes of `N` which are
homologous in `W` to a class of `L`.

See more: bcgp-non-semisimple-tqft p.12
Convention: written for the Poincaré dual cohomology classes; the classes `(x, y)` of the two ends that become equal in the homology of `W` are dual to the pairs of restrictions of the cohomology classes of `W`. -/
def pushLagrangian {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
  (L.comap (singularCohomologyB.map ℝ ℝ 1 W.inEnd)).map (singularCohomologyB.map ℝ ℝ 1 W.outEnd)

/-- The subspace of the first real cohomology of the incoming end `M` obtained by carrying a
subspace `L` of the first real cohomology of the outgoing end `N` back through the bordism `W`:
the restrictions to `M` of the classes of `W` whose restriction to `N` lies in `L`.

In terms of homology this is the subspace `W^*(L)` of the source: the classes of `M` which are
homologous in `W` to a class of `L`.

See more: bcgp-non-semisimple-tqft p.12
Convention: written for the Poincaré dual cohomology classes, as for `BordismB.pushLagrangian`. -/
def pullLagrangian {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
  (L.comap (singularCohomologyB.map ℝ ℝ 1 W.outEnd)).map (singularCohomologyB.map ℝ ℝ 1 W.inEnd)

/-- An **extended bordism** from the extended surface `M` to the extended surface `N`: a bordism
from the surface of `M` to the surface of `N`, that is a compact oriented 3-manifold with collars
of its two ends, together with an integer, its weight.  The weight stands for the signature of a
4-manifold bounded by the 3-manifold: it is the framing of the 3-manifold in the form given by the
signature cocycle, in place of a `p₁`-structure.

See more: schommer-pries-invertible-tft p.61
Convention: the pair of a bordism and an integer of the source, the second version of Walker's category there; collars identify the two ends with the two surfaces, as in `BordismB`; the Lagrangian subspaces of the surfaces enter only when extended bordisms are glued. -/
structure ExtendedBordismB (M N : ExtendedSurface) where
  /-- The underlying bordism. -/
  toBordismB : BordismB M.surface N.surface
  /-- The weight. -/
  weight : ℤ

namespace ExtendedBordismB

variable {M N P : ExtendedSurface}

/-- The maps `j₁` and `j₂` make the extended bordism `X` a **gluing** of the extended bordisms
`W₁ : M → N` and `W₂ : N → P` along `N`: they make the bordism of `X` a gluing of the bordisms
of `W₁` and `W₂`, and the weight of `X` is

`n₁ + n₂ - μ(W₁_*(L_M), L_N, W₂^*(L_P))`,

the sum of the weights of `W₁` and `W₂` minus the Maslov index, for the intersection form of
`N`, of three subspaces: the Lagrangian subspace of `M` carried through `W₁`, the Lagrangian
subspace of `N`, and the Lagrangian subspace of `P` carried back through `W₂`.

See more: schommer-pries-invertible-tft p.61
Convention: composition as a relation between representatives; the correction term, made explicit here, is, as we read it, that of Turaev and of Blanchet, Costantino, Geer and Patureau-Mirand: minus the Maslov index of the three subspaces in this order, for the cup product form of the middle surface. -/
def IsGluing (W₁ : ExtendedBordismB M N) (W₂ : ExtendedBordismB N P) (X : ExtendedBordismB M P)
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier) : Prop :=
  BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂ ∧
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1),
      N.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      X.weight = W₁.weight + W₂.weight -
        β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
          (W₂.toBordismB.pullLagrangian P.lagrangian)

/-- The disjoint union of two extended bordisms: the disjoint union of the bordisms, with the
sum of the two weights.

See more: standard textbooks
Convention: the disjoint union of Walker and of Turaev, the first bordism first: the weights add up, with no correction term; it is the tensor product of Blanchet, Costantino, Geer and Patureau-Mirand for decorated cobordisms with no ribbon graph and no cohomology class. -/
def sum {M' N' : ExtendedSurface} (W : ExtendedBordismB M N) (W' : ExtendedBordismB M' N') :
    ExtendedBordismB (M.sum M') (N.sum N') where
  toBordismB := W.toBordismB.sum W'.toBordismB
  weight := W.weight + W'.weight

/-- The extended bordism `W` from `M` to `N` with the opposite orientation, an extended bordism
from `N` to `M`: the reversed bordism with the opposite weight.

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: atiyah-tqft-1988 p.8
Convention: the manifold `-M` of the source for a 3-manifold with boundary, as for `BordismB.reverse`: the two surfaces keep their orientations and Lagrangian subspaces and exchange their roles; the weight changes sign, as the signature of a 4-manifold does when its orientation is reversed. -/
def reverse (W : ExtendedBordismB M N) : ExtendedBordismB N M where
  toBordismB := W.toBordismB.reverse
  weight := -W.weight

/-- The **cylinder** over a closed oriented surface `S` between two Lagrangian subspaces `L` and
`L'`: the cylinder `[0, 1] × S` of `BordismB.cylinder`, in which the segment is the first factor,
with the weight `0`, as an extended bordism from the extended surface `(S, L)` to the extended
surface `(S, L')`.  For `L = L'` it is the cylinder over an extended surface, the identity for
the gluing of extended bordisms. -/
def cylinder (S : ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L') : ExtendedBordismB ⟨S, L, hL⟩ ⟨S, L', hL'⟩ where
  toBordismB := BordismB.cylinder S
  weight := 0

/-- The **mapping cylinder** of an orientation-preserving diffeomorphism `f` from the surface of
`S` onto the surface of `S'`, an extended bordism from `S` to `S'`: the cylinder `[0, 1] × S'`
over the surface of `S'`, whose incoming end is identified with the surface of `S` by `f` and
whose outgoing end is the surface of `S'` itself, with the weight `0`.  The diffeomorphism need
not carry the Lagrangian subspace of `S` onto that of `S'`, as the two Lagrangian subspaces of
`ExtendedBordismB.cylinder` need not be equal.

See more: bcgp-non-semisimple-tqft p.13
Convention: with no ribbon graph and no cohomology class; the weight is `0` and the incoming end is the one that is twisted by `f`, as in the source; the segment is the first factor, as in `BordismB.cylinder`; `f` need not respect the Lagrangian subspaces, which makes it the source's mapping cylinder composed with its cylinder between two Lagrangian subspaces of one surface. -/
def mappingCylinder {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) : ExtendedBordismB S S' where
  toBordismB := (BordismB.cylinder S'.surface).relabelIn f hf
  weight := 0

end ExtendedBordismB

end BordismB
