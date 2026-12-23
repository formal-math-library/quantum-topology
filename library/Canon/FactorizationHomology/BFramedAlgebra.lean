/-
Algebras over the disks with a tangential structure.
-/
import Canon.FactorizationHomology.BFramedDisk
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Algebras over `B`-framed disks

Let `B` be a space with a vector bundle `E` of rank `n`, that is, a tangential structure for
manifolds of dimension `n`, and let `q : V ⟶ N(Fin_*)` present a symmetric monoidal ∞-category.
An algebra over the `B`-framed disks in `V` assigns an object to every `B`-framed disk, turns
disjoint unions into tensor products and follows embeddings up to coherent isotopy; that is, it
is a symmetric monoidal functor out of `FactorizationHomology.BFrMfld.diskOp n E`.  For an
orientation these are the framed `E_n`-algebras and for a framing the `E_n`-algebras.

## Main definitions

* `FactorizationHomology.BFrMfld.IsDiskAlgebra n E q A`: the map `A` is an algebra over the
  `B`-framed disks in `V`.
* `FactorizationHomology.BFrMfld.diskAlgebras n E q`: the ∞-category of these algebras and
  their symmetric monoidal natural transformations.
-/

open CategoryTheory MonoidalCategory Bundle Simplicial

noncomputable section

namespace FactorizationHomology

namespace BFrMfld

variable (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {V : SSet.{1}} (q : V ⟶ InfinityCat.NFin.{1})

/-- A map `A` of simplicial sets from the `B`-framed disks to `V` is a *`Disk_n^B`-algebra* in
`q : V ⟶ N(Fin_*)` when `q` is a symmetric monoidal ∞-category and `A` is a symmetric monoidal
functor: it commutes with the two maps to `N(Fin_*)` and it sends coCartesian edges to
coCartesian edges, so a disjoint union of disks goes to the tensor product of the values at the
disks and the empty manifold to the unit.  The tangential structure is arbitrary.

See more: cooke-excision-skein-categories p.22
See more: cooke-excision-skein-categories p.2; ayala-francis-primer p.15 ; entries p.8070
Convention: a G-structure is a space B with the rank n vector bundle E classified by B → BO(n); a symmetric monoidal ∞-category is given by its map to N(Fin_*), and the relation is false when q is none. -/
def IsDiskAlgebra (A : (diskOp n E).1 ⟶ V) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧ InfinityCat.IsSymMonFunctor (diskOp n E).2 q A

/-- The ∞-category `Alg_{Disk_n^B}(V) = Fun^⊗(Disk_n^B, V)` of algebras over the `B`-framed
disks in the symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)`: inside the simplicial set of maps
from the disks to `V`, its objects are the `Disk_n^B`-algebras and its morphisms and higher
simplices are the natural transformations between them that lie over `N(Fin_*)`.

See more: ayala-francis-factorization-homology p.14
See more: ayala-francis-primer p.15; ayala-francis-factorization-homology p.14
Convention: a map B → BO(n) is given by the bundle E that it classifies; V is given by its map to N(Fin_*), and symmetric monoidal transformations are the homotopies over N(Fin_*) through symmetric monoidal functors. -/
def diskAlgebras [InfinityCat.IsSymmetricMonoidal q] :
    ((ihom (diskOp n E).1).obj V).Subcomplex :=
  InfinityCat.FunTensor (diskOp n E).2 q

end BFrMfld

end FactorizationHomology
