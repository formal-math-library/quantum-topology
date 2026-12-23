/-
Topological quantum field theories as symmetric monoidal functors on the bordism category.
-/
import Canon.Bordism.Monoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Topological quantum field theories

A topological quantum field theory is a symmetric monoidal functor from the category of closed
oriented manifolds and bordism classes to a symmetric monoidal category `D`: a functor with
comparison maps `𝟙 ⟶ Z ∅` and `Z E ⊗ Z F ⟶ Z (E ⊔ F)` which are compatible with the associators,
the unitors and the symmetries, and which are isomorphisms.  The theories with values in `D` form
a category whose morphisms are the monoidal natural transformations.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u

noncomputable section

namespace BordismB

/-- A topological quantum field theory with values in a symmetric monoidal category `D`: a
symmetric monoidal functor from the category of closed oriented `m`-manifolds and classes of
oriented bordisms between them, with the disjoint union as tensor product, to `D`.  The functor
comes with a unit comparison `ε : 𝟙 ⟶ Z ∅` and tensor comparisons `μ : Z E ⊗ Z F ⟶ Z (E ⊔ F)`,
compatible with the associators, the unitors and the symmetries of the two categories, and these
comparisons are isomorphisms.

See more: carqueville-runkel-introductory-lectures-tqft p.8
Convention: the index `m` is the dimension of the objects, so the source's `n`-dimensional theories are the case `m = n - 1`; the target is any symmetric monoidal category, the source's case being the category of vector spaces `ModuleCat k`. -/
structure TQFT (m : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    extends ClosedOrientedManifold m ⥤ D where
  /-- The unit and tensor comparison maps of the functor, which are compatible with the
  associators, the unitors and the symmetries. -/
  [laxBraided : toFunctor.LaxBraided]
  /-- The unit comparison `𝟙 ⟶ Z ∅` is an isomorphism. -/
  [isIso_ε : IsIso (ε toFunctor)]
  /-- Every tensor comparison `Z E ⊗ Z F ⟶ Z (E ⊔ F)` is an isomorphism. -/
  [isIso_μ : ∀ E F : ClosedOrientedManifold m, IsIso (μ toFunctor E F)]

namespace TQFT

variable {m : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The functor underlying a theory is symmetric monoidal, in the sense of the class
`CategoryTheory.Functor.Braided`: the inverses of the comparison maps are the comparison maps in
the other direction. -/
instance toFunctorBraided (Z : TQFT m D) : Z.toFunctor.Braided :=
  letI := Z.laxBraided
  letI := Z.isIso_ε
  letI := Z.isIso_μ
  { Functor.Monoidal.ofLaxMonoidal Z.toFunctor with
    toLaxMonoidal := Z.laxBraided.toLaxMonoidal
    braided := Z.laxBraided.braided }

/-- The theory whose functor is a given symmetric monoidal functor, in the sense of the class
`CategoryTheory.Functor.Braided`: its comparison maps are those of the functor, which are
isomorphisms. -/
abbrev ofBraided (F : ClosedOrientedManifold m ⥤ D) (h : F.Braided) : TQFT m D :=
  letI := h
  { toFunctor := F }

/-- The category of topological quantum field theories with values in `D`: a morphism from `Z`
to `Z'` is a monoidal natural transformation from the functor of `Z` to the functor of `Z'`, that
is a natural transformation which is compatible with the unit and the tensor comparison maps of
the two functors.  Identities and composites are those of natural transformations.

See more: carqueville-runkel-introductory-lectures-tqft p.16 -/
instance category : Category (TQFT m D) :=
  inferInstanceAs
    (Category (InducedCategory _ fun Z : TQFT m D => LaxMonoidalFunctor.of Z.toFunctor))

end TQFT

end BordismB
