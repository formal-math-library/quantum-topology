import Canon.HigherCat.CompositionFunctor
import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherCat.NCategory
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Suspension of k-tuply monoidal n-categories

The k-tuply monoidal weak n-categories form a category `HoKTuplyMonoidalNCat k n`, in which a
map is a weak monoidal functor up to equivalence. Forgetting one monoidal product is a functor
from `HoKTuplyMonoidalNCat (k + 1) n` to `HoKTuplyMonoidalNCat k n`, and suspension is a left
adjoint of it: it adds one monoidal product freely.

## Main definitions

* `HigherCat.KTuplyMonoidalNCat k n`: k-tuply monoidal n-categories with their strict maps.
* `HigherCat.HoKTuplyMonoidalNCat k n`: the same objects with weak maps up to equivalence.
* `HigherCat.HoKTuplyMonoidalNCat.forget k n`: forgetting one monoidal product.
* `HigherCat.IsSuspension S`: the functor `S` is a suspension functor.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The category of k-tuply monoidal weak n-categories and their strict monoidal functors. An
object is an n-category with a k-tuply monoidal structure, that is, a k-fold delooping; a map is
a map of deloopings. No base object is chosen: for `0 < k` the objects of a delooping form a
weakly contractible space, and for `k = 0` an object is an n-category and nothing more, possibly
empty. The completeness condition is not asked in the first `k` directions of a delooping, so a
map is no functor up to natural isomorphism of one-object categories: conjugate homomorphisms
of monoids are different maps. -/
abbrev KTuplyMonoidalNCat (k n : ℕ) : Type (u + 1) :=
  InducedCategory (NUpleSimplicialSpace.{u} (k + n))
    fun C : Σ D : {D : NUpleSimplicialSpace.{u} n // IsNCategory D},
      KTuplyMonoidalStructure k D.1 => C.2.delooping

namespace KTuplyMonoidalNCat

variable {k n : ℕ}

/-- A k-tuply monoidal n-category from an n-category and a structure on it. -/
abbrev mk (D : NUpleSimplicialSpace.{u} n) (hD : IsNCategory D)
    (S : KTuplyMonoidalStructure k D) : KTuplyMonoidalNCat.{u} k n :=
  ⟨⟨D, hD⟩, S⟩

/-- The n-category under a k-tuply monoidal n-category. -/
abbrev carrier (C : KTuplyMonoidalNCat.{u} k n) : NUpleSimplicialSpace.{u} n :=
  C.1.1

/-- The monoidal structure, as a k-fold delooping. -/
abbrev monoidal (C : KTuplyMonoidalNCat.{u} k n) : KTuplyMonoidalStructure k C.carrier :=
  C.2

/-- The weak equivalences: the strict monoidal functors that are weak homotopy equivalences in
every level of the deloopings. -/
def weakEquivalences (k n : ℕ) : MorphismProperty (KTuplyMonoidalNCat.{u} k n) :=
  fun _ _ f => NUpleSimplicialSpace.levelwiseWeakEquivalences (k + n) f.hom

/-- The multi-index `(1, a_1, …, a_{k+n})` of a multi-index `(a_1, …, a_{k+n})`. -/
def forgetIndexFunctor (k n : ℕ) :
    (Fin (k + n) → SimplexCategory) ⥤ (Fin (k + 1 + n) → SimplexCategory) :=
  consAt (k + n) ⦋1⦌ ⋙ castIndexFunctor (Nat.succ_add k n).symm

/-- Putting `k` ones and then one more in front is putting `k + 1` ones in front. -/
theorem shiftIndexFunctor_comp_forgetIndexFunctor (k n : ℕ) :
    shiftIndexFunctor k n ⋙ forgetIndexFunctor k n = shiftIndexFunctor (k + 1) n := by
  refine Functor.pi_ext _ _ fun i => ?_
  show (shiftIndexFunctor k n ⋙ consAt (k + n) ⦋1⦌) ⋙
      Pi.eval (fun _ => SimplexCategory) (Fin.cast (Nat.succ_add k n) i) = _
  induction i using Fin.addCases with
  | left i =>
    simp only [shiftIndexFunctor, Functor.pi'_eval, Fin.addCases_left]
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      show Functor.pi' _ ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.castAdd n i) = _
      simp only [Functor.pi'_eval, Fin.addCases_left]
  | right j =>
    rw [show Fin.cast (Nat.succ_add k n) (Fin.natAdd (k + 1) j) = (Fin.natAdd k j).succ from
      Fin.ext (Nat.add_right_comm k 1 j)]
    simp only [shiftIndexFunctor, Functor.pi'_eval, Fin.addCases_right]
    show Functor.pi' _ ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.natAdd k j) = _
    simp only [Functor.pi'_eval, Fin.addCases_right]

/-- A (k+1)-tuply monoidal n-category as a k-tuply monoidal one: the n-category is the same,
and the delooping is the level `(1, •, …, •)` of the old one, the arrows from the only
object to itself. -/
def forgetObj (C : KTuplyMonoidalNCat.{u} (k + 1) n) : KTuplyMonoidalNCat.{u} k n :=
  .mk C.carrier C.1.2
    { delooping := (forgetIndexFunctor k n).op ⋙ C.monoidal.delooping
      isKMonoidal :=
        (C.monoidal.isKMonoidal.reindex (Nat.succ_add k n).symm).curry_obj_one
      shiftIso := eqToIso (congrArg (fun F : (Fin n → SimplexCategory) ⥤ _ =>
          F.op ⋙ C.monoidal.delooping) (shiftIndexFunctor_comp_forgetIndexFunctor k n)) ≪≫
        C.monoidal.shiftIso }

/-- The functor that forgets one monoidal product, on strict monoidal functors. -/
def forget (k n : ℕ) : KTuplyMonoidalNCat.{u} (k + 1) n ⥤ KTuplyMonoidalNCat.{u} k n where
  obj := forgetObj
  map f := InducedCategory.homMk (Functor.whiskerLeft (forgetIndexFunctor k n).op f.hom)

end KTuplyMonoidalNCat

/-- The category of k-tuply monoidal weak n-categories: the k-tuply monoidal n-categories,
with the weak equivalences between them inverted. A map is a weak monoidal functor up to
equivalence. -/
abbrev HoKTuplyMonoidalNCat (k n : ℕ) : Type (u + 1) :=
  (KTuplyMonoidalNCat.weakEquivalences.{u} k n).Localization

/-- Forgetting one monoidal product sends weak equivalences to isomorphisms of the category of
k-tuply monoidal weak n-categories. -/
theorem KTuplyMonoidalNCat.isInvertedBy_forget (k n : ℕ) :
    (weakEquivalences.{u} (k + 1) n).IsInvertedBy (forget k n ⋙ (weakEquivalences k n).Q) :=
  fun _ _ f hf => Localization.inverts (weakEquivalences k n).Q (weakEquivalences k n)
    ((forget k n).map f) fun _ => hf _

/-- The forgetful functor from (k+1)-tuply monoidal weak n-categories to k-tuply monoidal ones,
which discards one monoidal product. -/
noncomputable def HoKTuplyMonoidalNCat.forget (k n : ℕ) :
    HoKTuplyMonoidalNCat.{u} (k + 1) n ⥤ HoKTuplyMonoidalNCat.{u} k n :=
  Localization.Construction.lift
    (KTuplyMonoidalNCat.forget k n ⋙ (KTuplyMonoidalNCat.weakEquivalences k n).Q)
    (KTuplyMonoidalNCat.isInvertedBy_forget k n)

/-- A suspension functor: a functor `S` from the category of k-tuply monoidal weak n-categories
to the category of (k+1)-tuply monoidal ones, in the direction opposite to the forgetful
functor, that is left adjoint to the forgetful functor. For `k = n = 0` it is the free monoid
on a set.

See more: baez-dolan-higher-dimensional-algebra-tqft p.17
See more: baez-dolan-higher-dimensional-algebra-tqft p.17
Convention: `k` here is the source's `k - 1`; the category nCat_k has as objects the weak n-categories with a k-tuply monoidal structure, given by a k-fold delooping, and as maps weak monoidal functors up to equivalence: strict maps of deloopings with the levelwise weak equivalences inverted (a delooping is not completed in its first `k` directions and has one object up to contractible choice, so no base point is needed); the forgetful functor keeps the n-category and takes the level `1` of the delooping in its first direction. -/
def IsSuspension {k n : ℕ} (S : HoKTuplyMonoidalNCat.{u} k n ⥤ HoKTuplyMonoidalNCat.{u} (k + 1) n) :
    Prop :=
  Nonempty (S ⊣ HoKTuplyMonoidalNCat.forget k n)

end HigherCat
