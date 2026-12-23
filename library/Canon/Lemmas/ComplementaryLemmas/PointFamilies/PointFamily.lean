import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PowerAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Families of objects indexed by the maps to an object

For an object `p` of a category `C` and an infinity-category `D` the families of objects of `D` that
are indexed by the maps to `p` form a coCartesian fibration over the nerve of `C`.

## Main definitions and results

* `ComplementaryLemmas.PointFamilies.pointFamily D p`: the fibration, with projection `pointFamily.proj`.
* `ComplementaryLemmas.PointFamilies.pointFamily.fibreIso`: its fibres.
* `ComplementaryLemmas.PointFamilies.pointFamily.exists_associatedFunctor`: the functors between them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Monadicity

noncomputable section

namespace ComplementaryLemmas.PointFamilies

variable {C : Type (u + 1)} [Category.{u} C] (D : SSet.{u + 1}) (p : C)

/-- The families indexed by the maps to an object, as a functor. -/
def pointPowers : AsSmall.{u + 1} C ⥤ SSet.{u + 1} where
  obj c := power D (AsSmall.down.obj c ⟶ p)
  map f := power.restrict fun x => AsSmall.down.map f ≫ x
  map_id _ := power.hom_ext fun x => congrArg power.π (Category.id_comp x)
  map_comp _ _ := power.hom_ext fun x => congrArg power.π (Category.assoc _ _ x)

/-- The families of objects indexed by the maps to an object. -/
def pointFamily : SSet.{u + 1} :=
  Export.relativeNerve (pointPowers D p)

namespace pointFamily

/-- The object of `C` over which a family lies. -/
def proj : pointFamily D p ⟶ nerve C :=
  Export.relativeNerve.proj (pointPowers D p) ≫ nerveOfAsSmall C

instance : IsIso (nerveOfAsSmall C) :=
  ⟨⟨nerveToAsSmall C, rfl, rfl⟩⟩

variable {p} in
/-- The fibre over an object consists of the families indexed by its maps to the given object. -/
def fibreIso (c : C) :
    power D (c ⟶ p) ≅ (fibre (proj D p) (nerveEquiv.symm c) : SSet.{u + 1}) :=
  fibreValueIso (pointPowers D p) (nerveOfAsSmall C) (AsSmall.up.obj c)

variable [Quasicategory D]

/-- The families form a coCartesian fibration. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj D p) :=
  isCoCartesianFibration_proj_comp (F := pointPowers D p)
    (fun _ => inferInstanceAs (Quasicategory (power D _))) (nerveOfAsSmall C)

variable {D p} {c c' : C} (f : c ⟶ c')

/-- The functor associated to a map is restriction of families.  If `D` has small colimits, it
preserves them and has a left adjoint. -/
theorem exists_associatedFunctor (hD : SSet.IsCocomplete.{u} D) :
    ∃ F, IsAssociatedFunctor (proj D p) (nerve.edgeMk f) F ∧ SSet.PreservesSmallColimits.{u} F ∧
      ∃ G, IsLeftAdjoint G F := by
  let r : power D (c ⟶ p) ⟶ power D (c' ⟶ p) := power.restrict (f ≫ ·)
  have := (isCoCartesianFibration_proj D p).1
  have hq (c : C) : Quasicategory (fibre (proj D p) (nerveEquiv.symm c) : SSet.{u + 1}) :=
    quasicategory_fibre (proj D p) _
  have := hq c
  have := hq c'
  obtain ⟨L, hL⟩ := power.exists_isLeftAdjoint_restrict hD (fun x : c' ⟶ p => f ≫ x)
  let Q (c : C) : SSet.QCat.{u + 1} := ⟨power D (c ⟶ p), inferInstance⟩
  let Z (c : C) : SSet.QCat.{u + 1} := ⟨fibre (proj D p) (nerveEquiv.symm c), hq c⟩
  let i (c : C) : Q c ⟶ Z c := ObjectProperty.homMk (fibreIso D c).hom
  let j (c : C) : Z c ⟶ Q c := ObjectProperty.homMk (fibreIso D c).inv
  obtain ⟨a⟩ := (show IsLeftAdjoint (ObjectProperty.homMk L : Q c' ⟶ Q c).hom
    (ObjectProperty.homMk r : Q c ⟶ Q c').hom from hL).nonempty_adjunction
  obtain ⟨b⟩ := a.nonempty_comp (Adjunction.ofIso (i c) (j c) (fibreIso D c).hom_inv_id
    (fibreIso D c).inv_hom_id)
  obtain ⟨b'⟩ := (Adjunction.ofIso (j c') (i c') (fibreIso D c').inv_hom_id
    (fibreIso D c').hom_inv_id).nonempty_comp b
  refine ⟨(fibreIso D c).inv ≫ r ≫ (fibreIso D c').hom,
    isAssociatedFunctor_fibreTransport (F := pointPowers D p)
      (e := nerveOfAsSmall C) (AsSmall.up.map f)
      (fun _ => inferInstanceAs (Quasicategory (power D _))) _
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm), ?_,
    _, b'.isLeftAdjoint⟩
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh => ?_
  have h₁ := (preservesSmallColimits_iff _).1
    (isEquivalence_of_isIso (fibreIso D c).inv).preservesSmallColimits K hK h x hh
  have h₂ := (preservesSmallColimits_iff _).1 (power.preservesSmallColimits_restrict hD
    (fun x : c' ⟶ p => f ≫ x)) K hK _ _ h₁
  have h₃ := (preservesSmallColimits_iff _).1
    (isEquivalence_of_isIso (fibreIso D c').hom).preservesSmallColimits K hK _ _ h₂
  rwa [Category.assoc, Category.assoc] at h₃

end pointFamily

end ComplementaryLemmas.PointFamilies
