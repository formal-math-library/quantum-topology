import Canon.AlgebraicTopology.FactorizationHomology.Disk
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

open CategoryTheory Limits MonoidalCategory Topology TopologicalSpace Metric

noncomputable section

/-- `ℝⁿ`. -/ local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe w v u

namespace FintypeCat.Cocartesian

/-- `(Fin, ⊔)`: the cocartesian monoidal structure on finite sets (scoped, so that it does not
compete with a cartesian one).
See more: Ayala–Francis, *Factorization homology of topological manifolds*, p. 28, prose
(start of §5.1).
See more: Ayala–Francis, *A factorization homology primer*, §5.2, unnumbered (prose).
Catalogue: qt-con-forgetful-functor-from-commutative-algebras-to-disk-b-n-alge. -/
scoped instance monoidalCategory : MonoidalCategory FintypeCat.{0} :=
  monoidalOfHasFiniteCoproducts FintypeCat

/-- `(Fin, ⊔)` is symmetric, braided by the swap of summands.
See more: Ayala–Francis, *Factorization homology of topological manifolds*, p. 28, prose
(start of §5.1).
See more: Ayala–Francis, *A factorization homology primer*, §5.2, unnumbered (prose).
Catalogue: qt-con-forgetful-functor-from-commutative-algebras-to-disk-b-n-alge. -/
scoped instance symmetricCategory : SymmetricCategory FintypeCat.{0} :=
  symmetricOfHasFiniteCoproducts FintypeCat

end FintypeCat.Cocartesian

namespace TopMfldBd

variable {k : ℕ} [NeZero k]

/-- The objects of `Disk^∂_{k/N}`: opens `U ≃ Fin a × ℝᵏ ⊔ Fin b × ℝ_{≥0} × ℝᵏ⁻¹` of `N`.
See more: Ayala–Francis, *Factorization homology of topological manifolds*, Construction 2.21.
Catalogue: qt-con-pushforward-of-disk-algebras-along-a-map-of-manifolds-f-1. -/
def IsDiskOpen (N : TopMfldBd k) : ObjectProperty (Opens N) := fun U ↦
  ∃ a b : ℕ, Nonempty (U ≃ₜ (Fin a × 𝔼 k) ⊕ Fin b × EuclideanHalfSpace k)

end TopMfldBd

namespace TopMfld

variable {n k : ℕ} [NeZero k] {M : TopMfld n} {N : TopMfldBd k}

/-- The preimages `f⁻¹U ⊆ M` of the disk opens `U ⊆ N` under a continuous map `f : M → N`, as a
functor between the sets of opens ordered by inclusion.

This is only a part of the multi-functor `f⁻¹ : Disk^∂_{k/N} → Mfld_{n/M}` of the source, and no
theorem uses it. It says nothing of the operations from several disjoint opens to one that contains
them (that `f⁻¹` keeps unions and disjointness is the lemma `diskPreimage_obj_eq_sup`). `M` has no
boundary, neither manifold is framed, and `k` is not `0`. Nor are the spaces of embeddings there: the
source takes `f` to be a bundle over the interior and over the boundary of `N`, so that isotopic
disks have equivalent preimages, and passes to the operads in which isotopic disks are equivalent.
See more: Ayala–Francis, *Factorization homology of topological manifolds*, Construction 2.21.
Catalogue: qt-con-pushforward-of-disk-algebras-along-a-map-of-manifolds-f-1. -/
def diskPreimage (f : C(M, N)) : N.IsDiskOpen.FullSubcategory ⥤ Opens M :=
  ObjectProperty.ι _ ⋙ Opens.map (TopCat.ofHom f)

end TopMfld
