import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechSystem
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AugmentedComparison
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The maps of the augmented Čech system

The maps of the system from `s` to `insert j s` are invertible on a sheaf when the restrictions
between the points are bijective on its homology and so is the counit at the point of `{j}`; then
its augmented complex is exact.

## Main results

* `DerivedGeometry.Prestack.CoverPoints.isAugmentedExact_system`: the criterion.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

namespace RingModule

/-- The groups of algebras with modules. -/
def moduleFunctor {k : Type u} [CommRing k] : RingModule k ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of M.module
  map f := AddCommGrpCat.ofHom f.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map is invertible on the groups exactly when it is bijective. -/
theorem isIso_moduleFunctor_map_iff {k : Type u} [CommRing k] {M N : RingModule k} (f : M ⟶ N) :
    IsIso (moduleFunctor.map f) ↔ Function.Bijective f.map :=
  ConcreteCategory.isIso_iff_bijective _

end RingModule

namespace Prestack.CoverPoints

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y} {κ : Type w}
  {P : κ → Set (X.points _⦋0⦌)} (D : CoverPoints f P)
  (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)

/-- The components of the system act as those of homology of sheaves. -/
theorem isIso_system_map_iff
    (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) {s t : Finset κ}
    (h : s ⟶ t) :
    IsIso (((D.system G ε hR).obj M).map h) ↔
      IsIso (((CategoryTheory.evaluation _ _).obj M ⋙ RingModule.moduleFunctor).map
        ((FinsetComplex.augmentedSystem (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X))
          (D.augmentation G ε 0)).map h)) :=
  (ConcreteCategory.isIso_iff_bijective _).trans
    (Iff.trans Iff.rfl (RingModule.isIso_moduleFunctor_map_iff _).symm)

variable [LinearOrder κ] [Fintype κ]

/-- **Exactness of the augmented complex of a sheaf**, from bijectivity at one index. -/
theorem isAugmentedExact_system
    (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) (j : κ)
    (hε : Function.Bijective
      ((counitHomologyIn f G ε 0 (D.structureArrow ⟨{j}, Finset.singleton_nonempty j⟩)).app M).map)
    (hres : ∀ s : {s : Finset κ // s.Nonempty}, Function.Bijective
      ((sheafHomologyIn 0 X).map (Prod.mkHom (D.arrow (s := s)
        (t := ⟨insert j s.1, Finset.insert_nonempty j s.1⟩) (Finset.subset_insert j s.1))
          (𝟙 M))).map) :
    FinsetComplex.IsAugmentedExact ((D.system G ε hR).obj M) := by
  have : ∀ s, IsIso (FinsetComplex.trans ((D.system G ε hR).obj M)
      (Finset.subset_insert j s)) := fun s => by
    have : IsIso (((CategoryTheory.evaluation _ _).obj M ⋙ RingModule.moduleFunctor).map
        ((D.augmentation G ε 0).app ⟨{j}, Finset.singleton_nonempty j⟩)) :=
      (RingModule.isIso_moduleFunctor_map_iff _).2 hε
    exact (D.isIso_system_map_iff G ε hR M _).2
      (FinsetComplex.isIso_map_augmentedSystem_map_insert
        (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X)) (D.augmentation G ε 0)
        ((CategoryTheory.evaluation _ _).obj M ⋙ RingModule.moduleFunctor) j
        (fun s => (RingModule.isIso_moduleFunctor_map_iff _).2 (hres s)) s)
  exact FinsetComplex.IsAugmentedExact.of_isIso_insert j

end Prestack.CoverPoints

end DerivedGeometry

end
