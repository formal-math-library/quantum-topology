import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleExchange
import Canon.Lemmas.IntegralTransform.Surface.TupleComparison

/-!
# One entry of a functor of tuples that computes sheaves

Let `F` compute sheaves.  Then it is entrywise, the functor of a map of one entry is pullback up
to equivalence, so between perfect stacks it has a right adjoint and keeps universal arrows along
fibre products by paths (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.TupleComparison.isEntrywise`
* `DerivedGeometry.Prestack.TupleComparison.isHomUniversal_entryMap_iff`
* `DerivedGeometry.Prestack.TupleComparison.entryHasRightAdjoint`
* `DerivedGeometry.Prestack.TupleComparison.keepsHomUniversal_fibreProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.PointedTuple InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace DerivedGeometry.Prestack.TupleComparison

variable {k : Type u} [CommRing k] {F : PointedTuple (Prestack k) ⥤ SSet.{u + 1}}
  (T : TupleComparison F)

include T

/-- A functor that computes sheaves is entrywise. -/
theorem isEntrywise : IsEntrywise F :=
  ⟨T.quasicategory, T.components⟩

/-- The value at one entry is sheaves, on homotopy categories. -/
theorem isEquivalence_mapHomotopyCategory_eval (Y : Prestack k) :
    (mapHomotopyCategory ((truncation 2).map (T.eval Y))).IsEquivalence := by
  have := T.quasicategory ((constant 1).obj (op Y))
  have : Quasicategory (QC Y : SSet.{u + 1}) := (T.eval_isEquivalence Y).2.1
  exact isEquivalence_hoFunctor_map (T.eval_isEquivalence Y)

/-- An arrow is universal for the functor of a map of one entry exactly when the arrow of sheaves
is universal for pullback. -/
theorem isHomUniversal_entryMap_iff {Y' Y : Prestack k} (g : Y' ⟶ Y)
    {c : (F.obj ((constant 1).obj (op Y))) _⦋0⦌} {d : (F.obj ((constant 1).obj (op Y'))) _⦋0⦌}
    (α : Edge ((entryMap F g).app _ c) d)
    (β : Edge
      ((InfinityCat.underlyingMap (qcPullback g) (qcPullback_proj g)).app _ ((T.eval Y).app _ c))
      ((T.eval Y').app _ d)) (hβ : β.edge = (T.eval Y').app _ α.edge) :
    IsHomUniversal (InfinityCat.underlyingMap (qcPullback g) (qcPullback_proj g)) β ↔
      IsHomUniversal (entryMap F g) α := by
  have := T.isEquivalence_mapHomotopyCategory_eval Y
  have := T.isEquivalence_mapHomotopyCategory_eval Y'
  have : Quasicategory (QC Y' : SSet.{u + 1}) := (T.eval_isEquivalence Y').2.1
  exact isHomUniversal_iff_of_equivalences (T.eval_natural g) α β hβ

/-- The functor of a map of one entry is an equivalence when pullback is. -/
theorem isEquivalence_entryMap {Y' Y : Prestack k} (g : Y' ⟶ Y)
    (hg : InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (qcPullback g) (qcPullback_proj g))) :
    InfinityCat.IsEquivalence (entryMap F g) := by
  refine (T.eval_isEquivalence Y').of_comp_right ?_
  exact (T.eval_natural g).symm ▸ (T.eval_isEquivalence Y).comp hg

/-- The functor of a map of one entry between perfect stacks has a right adjoint. -/
theorem entryHasRightAdjoint {Y' Y : Prestack k} (g : Y' ⟶ Y) (hY' : IsPerfectQC Y')
    (hY : IsPerfectQC Y) : T.isEntrywise.EntryHasRightAdjoint g := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_qcPullback hq g hY' hY
  have : Quasicategory (QC Y' : SSet.{u + 1}) := (T.eval_isEquivalence Y').2.1
  exact exists_rightAdjoint_of_equivalence (C := T.isEntrywise.entryQCat Y)
    (D := T.isEntrywise.entryQCat Y') (ObjectProperty.homMk (entryMap F g)) adj
    (ΦC := ObjectProperty.homMk (T.eval Y)) (ΦD := ObjectProperty.homMk (T.eval Y'))
    (T.eval_isEquivalence Y) (T.eval_isEquivalence Y')
    (T.eval_natural g ▸ areNaturallyEquivalent_refl (entryMap F g ≫ T.eval Y'))

/-- A square of single entries keeps universal arrows when that of pullbacks does. -/
theorem keepsHomUniversal_entryMap {A A' B B' : Prestack k} {b : A' ⟶ A} {b' : B' ⟶ B}
    {f : B ⟶ A} {f' : B' ⟶ A'}
    (h : KeepsHomUniversal (InfinityCat.underlyingMap (qcPullback b) (qcPullback_proj b))
      (InfinityCat.underlyingMap (qcPullback b') (qcPullback_proj b'))
      (InfinityCat.underlyingMap (qcPullback f) (qcPullback_proj f))
      (InfinityCat.underlyingMap (qcPullback f') (qcPullback_proj f'))) :
    KeepsHomUniversal (entryMap F b) (entryMap F b') (entryMap F f) (entryMap F f') := by
  have := T.isEquivalence_mapHomotopyCategory_eval
  have : Quasicategory (QC A' : SSet.{u + 1}) := (T.eval_isEquivalence A').2.1
  have : Quasicategory (QC B' : SSet.{u + 1}) := (T.eval_isEquivalence B').2.1
  exact KeepsHomUniversal.of_equivalence_squares (T.eval_natural b) (T.eval_natural b')
    (T.eval_natural f) (T.eval_natural f') h

/-- **Base change for one entry along a fibre product by paths of perfect stacks.** -/
theorem keepsHomUniversal_fibreProduct {A A' W : Prestack k} (b : A' ⟶ A) (f : W ⟶ A)
    (hA : IsPerfectQC A) (hA' : IsPerfectQC A') (hW : IsPerfectQC W) :
    KeepsHomUniversal (entryMap F (pathReplacement.proj b)) (entryMap F (fibreProduct.fst f b))
      (entryMap F f) (entryMap F (fibreProduct.toPathReplacement f b)) := by
  refine T.keepsHomUniversal_entryMap ?_
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨_, ⟨adjp⟩⟩ := exists_adjunction_qcPullback hq (pathReplacement.proj b)
    (isPerfectQC_pathReplacement_of_perfect hA' hA b) hA
  obtain ⟨_, ⟨adjb⟩⟩ := exists_adjunction_qcPullback hq (fibreProduct.fst f b)
    (isPerfectQC_fibreProduct hW hA hA' f b) hW
  have hs := (underlyingFunctor_qcPullback_comp hq (fibreProduct.toPathReplacement f b)
    (pathReplacement.proj b)).trans ((congrArg (fun v => underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq v))
      (fibreProduct.toPathReplacement_proj f b)).trans
    (underlyingFunctor_qcPullback_comp hq _ f).symm)
  exact adjp.keepsHomUniversal_of_isExchangeEquivalence adjb (congrArg (·.hom) hs)
    (isExchangeEquivalence_qc_fst hq hA hA' f b adjp adjb)

end DerivedGeometry.Prestack.TupleComparison
