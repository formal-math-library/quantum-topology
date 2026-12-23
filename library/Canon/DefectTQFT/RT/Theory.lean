/-
The Reshetikhin–Turaev theory of a modular category, with its data bundled.
-/
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.Surface.MappingClassGroup
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Reshetikhin–Turaev theories

The graph field theory of a modular category lives on decorated surfaces, which carry a Lagrangian
subspace and coloured marked points, and on decorated cobordisms, which carry a ribbon graph and
an integer weight.  Here its data form one structure, from which one reads the vector of a filling
of a surface, the number of a closed cobordism and the action of diffeomorphisms of surfaces.

## Main definitions

* `DefectTQFT.RTTheory k θ D`: a Reshetikhin–Turaev theory of `(C, θ, D)`.
* `DefectTQFT.fillingVector`: the vector of a cobordism out of the empty surface.
* `DefectTQFT.closedValue`: the number of a closed cobordism.
* `DefectTQFT.IsCylinderOperator`: the operator of a diffeomorphism, read from mapping cylinders.
* `DefectTQFT.IsQuantumRepresentation`: the projective representation of a mapping
  class group on a state space.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT

/-- A **Reshetikhin–Turaev theory** of the category `C` with twist `θ` and the square root `D` of
its dimension: a vector space for every decorated surface and a linear map for every decorated
cobordism, forming a symmetric monoidal functor which is the one of the universal construction on
the invariant `(D / Δ)^n τ(M, T)` of closed cobordisms. By
`DefectTQFT.RTTheory.exists_isRadicalQuotient` its spaces and maps are those of the source: the
space of a surface `S` is the free space on the cobordisms from the empty surface to `S` modulo the
right radical of the pairing by the invariant of closed cobordisms, and the maps are given by
gluing.  Conversely, over an algebraically closed field these quotients are the spaces of a theory,
by `DefectTQFT.exists_isGraphTQFT_iff_isRadicalQuotient`. Over `ℂ` the space of a closed surface
without marked points has the dimension that the Verlinde formula gives:
`ReshetikhinTuraev.natCast_finrank_obj`.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: no data exist unless `C` is modular with twist `θ` and `D²` its dimension, so no hypothesis; any such data count: a theory is meant up to monoidal isomorphism; `k` and morphisms share a universe; finite-dimensional spaces, as in the source, are a theorem, no field: statements add them as a conjunct. -/
structure RTTheory (k : Type v) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (D : k) where
  /-- The state space of a decorated surface. -/
  obj : DecoratedSurface C → ModuleCat.{v} k
  /-- The linear map of a decorated cobordism. -/
  map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)
  /-- The isomorphisms that make the theory monoidal. -/
  μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)
  /-- The space of the empty surface is the line. -/
  unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty
  /-- The data are the graph field theory of `(C, θ, D)`. -/
  isGraphTQFT : ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ unit

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) {S T : DecoratedSurface C}

/-- The vector `Z(M, ∅, S)(1)` of a decorated cobordism `M` from the empty surface to `S`, a
filling of `S`.  In a theory no other vector takes under every cobordism `N` from `S` to the empty
surface the invariant of the closed cobordism glued from `M` and `N`:
`DefectTQFT.RTTheory.eq_fillingVector_iff`.  At the connecting manifold of a world sheet it is the
correlator of the sheet.

See more: ffrs-tft-construction-rcft p.51
Convention: generalised to every filling `M`: the source's `C(X)` is this vector at `M = M_X`, the connecting manifold of a world sheet `X`, which is `DefectTQFT.FRS.IsCorrelator`; `1` is carried to the space of the empty surface by the unit isomorphism; read on any data, so also on those of a theory. -/
def fillingVector (M : DecoratedCobordism DecoratedSurface.empty S) : obj S :=
  (u.hom ≫ map M).hom (1 : k)

/-- The number of a closed decorated cobordism `M` in a theory: its map is this multiple of the
identity of the line. For connected `M` it is the invariant of the ribbon graph in `M` times the
anomaly factor of the weight (`FieldTheoryResults.Orbifold.closedValue_eq_anomalyFactor_mul`); over vector
spaces this is the contraction of the coupons of the graph
(`DefectTQFT.RTTheory.closedValue_eq_contraction`).

See more: cmrss-reshetikhin-turaev-tqfts p.14
Convention: read at `1` through the unit isomorphism; on any data, so also on those of a theory, where it is the source's invariant of `(M, n)` when `M` is connected. -/
def closedValue (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : k :=
  u.inv.hom (fillingVector map u M)

/-- The linear map `φ` is the **operator** of the diffeomorphism `f : S → T`: the image under
the theory of a mapping cylinder of `f`. In a field theory a diffeomorphism that carries orientation
and marked points has exactly one operator, which is invertible, by
`DefectTQFT.MappingCylinder.exists_isCylinderOperator`.

See more: ffrs-tft-construction-rcft p.10
Convention: weight `0`, incoming end read through `f`; `f` need not carry one Lagrangian subspace to the other; read on any data; no operator where `f` has no cylinder. -/
def IsCylinderOperator (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (φ : obj S ⟶ obj T) : Prop :=
  ∃ M : DecoratedCobordism S T, M.IsMappingCylinder f ∧ map M = φ

/-- The homomorphism `ρ` is the **quantum representation** of the mapping class group of the
surface of `S`, which has no marked points, on the state space of `S`: on the class of an
orientation-preserving diffeomorphism it is the class, modulo the centre, of an automorphism which
is an operator of that diffeomorphism. A field theory has exactly one, by
`DefectTQFT.MappingCylinder.existsUnique_isQuantumRepresentation`.

See more: alekseev-schomerus-representation-theory-chern p.17
See more: detcherry-kalfagianni-gromov-norm p.10
Convention: the special setting of a closed surface without marked points, the domain, where `PM(g,0)` is the whole group; with points see `IsCylinderOperator`; classes of diffeomorphisms stand for those of homeomorphisms, automorphisms modulo centre for the projective group; right factor first. -/
def IsQuantumRepresentation (S : DecoratedSurface C) (_hS : S.marks = ∅)
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (obj S ≃ₗ[k] obj S) ⧸ Subgroup.center (obj S ≃ₗ[k] obj S)) : Prop :=
  ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)),
    ∃ e : obj S ≃ₗ[k] obj S, IsCylinderOperator map f (ModuleCat.ofHom e.toLinearMap) ∧
      ρ (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk e


end DefectTQFT

end
