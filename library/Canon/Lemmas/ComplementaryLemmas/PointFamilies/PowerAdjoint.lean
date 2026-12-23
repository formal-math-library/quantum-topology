import Canon.Lemmas.ComplementaryLemmas.PointFamilies.Power
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.ColimitAdjunction
import Canon.Lemmas.InfinityCat.FunctorEvaluation
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.MainEquivalence.Kunneth.ProductAdjoints
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Stable powers and restriction of families

The families of objects of a stable infinity-category are stable.  If it has small colimits, then
families are restricted along a map of index sets by a functor that preserves small colimits and has
a left adjoint: the sums over the fibres of the map.

## Main results

* `ComplementaryLemmas.PointFamilies.power.isStableCategory`
* `ComplementaryLemmas.PointFamilies.power.preservesSmallColimits_restrict`
* `ComplementaryLemmas.PointFamilies.power.exists_isLeftAdjoint_restrict`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.PointFamilies.power

variable {D : SSet.{u + 1}} {X Y : Type u}

variable (D X) in
/-- Families are diagrams on a discrete simplicial set. -/
def isoDiagrams : power D X ≅
    (ihom ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} X) : SSet.{u + 1})).obj D where
  hom := MonoidalClosed.curry
    { app n := ↾fun z => z.2 z.1.down
      naturality _ _ _ := rfl }
  inv := lift fun x => SSet.evalAt D ⟨x⟩
  hom_inv_id := hom_ext fun x => by
    rw [Category.assoc, lift_π, curry_comp_evalAt]
    rfl
  inv_hom_id := MonoidalClosed.uncurry_injective (by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rfl)

/-- The families of objects of a stable infinity-category are stable. -/
theorem isStableCategory (hD : IsStableCategory D) : IsStableCategory (power D X) :=
  isStableCategory_of_iso (isoDiagrams D X).symm (isStableCategory_ihom _ hD)

variable [Quasicategory D] (hD : SSet.IsCocomplete.{u} D)
include hD

/-- The members of a family preserve small colimits. -/
theorem preservesSmallColimits_π (x : X) : SSet.PreservesSmallColimits.{u} (π (D := D) x) :=
  (preservesSmallColimits_iff _).2 fun _ hK =>
    preservesColimitsOfShape_fan_proj (isLimitFan D X)
      (fun _ => hasColimitsOfShape_of_isCocomplete hD hK) x

/-- Restriction of families preserves small colimits. -/
theorem preservesSmallColimits_restrict (g : X → Y) :
    SSet.PreservesSmallColimits.{u} (restrict (D := D) g) :=
  (preservesSmallColimits_iff _).2 fun K hK h x hh =>
    .of_isLimit_fan (isLimitFan D X) (ι₁_comp_comp_eq_const _ hh.1) fun i =>
      (preservesSmallColimits_iff _).1 (preservesSmallColimits_π hD (g i)) K hK h x hh

/-- The families of objects have small colimits. -/
theorem hasSmallColimits : HasSmallColimits.{u} (power D X) :=
  (isEquivalence_of_isIso (isoDiagrams D X).inv).hasSmallColimits_iff.1
    (exists_isColimitCocone_functors hD)

/-- The constant families have a left adjoint, the sum. -/
theorem exists_adjunction_const (X : Type u) :
    ∃ (L : (⟨power D X, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D, inferInstance⟩)
      (G : (⟨D, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ ⟨power D X, inferInstance⟩),
      Nonempty (Adjunction L G) ∧ ∀ x, G.hom ≫ π x = 𝟙 D := by
  let K : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} X)
  let E : SSet.QCat.{u + 1} := ⟨D, inferInstance⟩
  let P : SSet.QCat.{u + 1} := ⟨power D X, inferInstance⟩
  obtain ⟨S, ⟨a⟩⟩ := exists_adjunction_constFunctor (K := K) (E := E)
    (hasColimitsOfShape_of_isCocomplete hD fun _ =>
      inferInstanceAs (Small.{u} (ULift.{u + 1} X)))
  let e : P ⟶ funQCat K E := ObjectProperty.homMk (isoDiagrams D X).hom
  let e' : funQCat K E ⟶ P := ObjectProperty.homMk (isoDiagrams D X).inv
  refine ⟨e ≫ S, constQCatMap K E ≫ e', (Adjunction.ofIso e e' (isoDiagrams D X).hom_inv_id
    (isoDiagrams D X).inv_hom_id).nonempty_comp a, fun x => ?_⟩
  exact (curry_comp_evalAt (snd K D) (⟨x⟩ : ULift.{u + 1} X)).trans (lift_snd _ _)

/-- **Restriction of families has a left adjoint**, the sum over the fibres. -/
theorem exists_isLeftAdjoint_restrict (g : X → Y) :
    ∃ L : power D X ⟶ power D Y, IsLeftAdjoint L (restrict g) := by
  choose L G a hG using fun y => exists_adjunction_const hD {x // g x = y}
  let E y : power D X ⟶ power D {x // g x = y} := restrict Subtype.val
  have hE : IsLimit (Fan.mk (power D X) E) := Fan.IsLimit.mk _
    (fun s => lift fun x => s.proj (g x) ≫ π ⟨x, rfl⟩)
    (fun s y => hom_ext fun ⟨x, hx⟩ => by
      subst hx
      rfl)
    fun s m hm => hom_ext fun x => congrArg (· ≫ π (X := {z // g z = g x}) ⟨x, rfl⟩) (hm (g x))
  let F : (⟨power D X, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ ⟨power D Y, inferInstance⟩ :=
    ObjectProperty.homMk (lift fun y => E y ≫ (L y).hom)
  obtain ⟨R, b, hR⟩ := Adjunction.exists_of_isLimit_fan (F := F) (Fs := L) (G := G) hE
    (isLimitFan D Y) (fun _ => rfl) fun y => (a y).some
  have h : R.hom = restrict g := hom_ext fun x =>
    (congrArg (· ≫ π (X := {z // g z = g x}) ⟨x, rfl⟩) (hR (g x))).trans
      (congrArg (π (g x) ≫ ·) (hG (g x) ⟨x, rfl⟩))
  exact ⟨F.hom, h ▸ b.isLeftAdjoint⟩

end ComplementaryLemmas.PointFamilies.power
