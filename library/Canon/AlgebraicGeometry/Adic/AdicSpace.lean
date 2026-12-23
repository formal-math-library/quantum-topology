import Canon.AlgebraicGeometry.Adic.StructurePresheaf
import Canon.Topology.Algebra.HuberRing
import Mathlib.Topology.QuasiSeparated
import Mathlib.Geometry.RingedSpace.SheafedSpace

/-!
# Sheafy Huber pairs and taut spaces

A Huber pair `(A, A⁺)` is sheafy when the structure presheaf of `Spa(A, A⁺)` is a sheaf of
topological rings; `Spa.toStructureSections` maps `A` to the sections over a subset. A
quasiseparated space is taut when the closures of its quasicompact opens are quasicompact.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- A Huber pair `(A, A⁺)` is sheafy when the structure presheaf of its adic spectrum satisfies
the sheaf condition in topological rings: sections over a union are the compatible families over
the members of a cover, with the topology induced from the product.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 3.1.11.
Catalogue: nt-def-sheafy-huber-pair. -/
def HuberPair.IsSheafy (P : HuberPair A) : Prop :=
  (Spa.structurePresheaf P).IsSheaf

namespace Spa

/-- The map `A → 𝒪_X(W)`, `a ↦ (a)_{(T,s)}`, sending `a` to its images in the rings `A⟨T/s⟩`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 3.2.1.
Catalogue: nt-def-adic-space-2. -/
def toStructureSections (P : HuberPair A) (W : Set (Spa P)) : A →+* structureSections P W :=
  (RingHom.pi fun p : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W} =>
    p.1.toCompletedRing).codRestrict (structureSections P W) fun a _ _ _ _ _ hc =>
      RingHom.congr_fun hc a

end Spa

/-- A taut space: a quasiseparated space in which every quasicompact open has quasicompact
closure. An adic space is taut when the space underlying it is.
See more: Scholze, *Perfectoid spaces*, Definition 2.23.
Catalogue: nt-def-taut-adic-space. -/
class TautSpace (X : Type*) [TopologicalSpace X] : Prop extends QuasiSeparatedSpace X where
  /-- The closure of a quasicompact open subset is quasicompact. -/
  isCompact_closure {U : Set X} : IsOpen U → IsCompact U → IsCompact (closure U)
