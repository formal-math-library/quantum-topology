import Canon.Topology.Category.DeltaGenerated
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Types.Basic

/-!
# Path components at a level are invariant under levelwise weak homotopy equivalences

For a category `J` and an object `k` of `J`, taking the path components of the value at `k` is a
functor on `J`-diagrams of Delta-generated spaces which inverts the levelwise weak homotopy
equivalences.  So two diagrams which become isomorphic in the localisation at these maps have as
many path components at `k`.
-/

universe u v w

open CategoryTheory

namespace DeltaGenerated

variable {J : Type v} [Category.{w} J]

/-- The path components of the value at `k` of a diagram of Delta-generated spaces. -/
noncomputable def componentsAt (k : J) : (J ⥤ DeltaGenerated.{u}) ⥤ Type u where
  obj X := ZerothHomotopy (X.obj k)
  map f := TypeCat.ofHom (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ (f.app k).hom.hom)
    fun _ _ p => ZerothHomotopy.sound (p.map (f.app k).hom.hom.continuous))
  map_id X := by
    ext a
    induction a using ZerothHomotopy.rec with | mk p => rfl
  map_comp f g := by
    ext a
    induction a using ZerothHomotopy.rec with | mk p => rfl

/-- The path components at a level invert levelwise weak homotopy equivalences. -/
theorem componentsAt_isInvertedBy (k : J) :
    (weakHomotopyEquivalences.functorCategory J).IsInvertedBy (componentsAt.{u} k) :=
  fun _ _ _ hf => (isIso_iff_bijective _).2 (hf k).1

/-- Diagrams isomorphic in the localisation at the levelwise weak homotopy equivalences have
the same path components at every level. -/
theorem nonempty_zerothHomotopy_equiv_of_iso_Q (k : J) {X Y : J ⥤ DeltaGenerated.{u}}
    (e : (weakHomotopyEquivalences.functorCategory J).Q.obj X ≅
      (weakHomotopyEquivalences.functorCategory J).Q.obj Y) :
    Nonempty (ZerothHomotopy (X.obj k) ≃ ZerothHomotopy (Y.obj k)) :=
  ⟨((Localization.Construction.lift (componentsAt.{u} k) (componentsAt_isInvertedBy k)).mapIso
    e).toEquiv⟩

/-- If a map of diagrams factors in the localisation through a diagram that has one path component
at a level, then its values at that level are joined by paths. -/
theorem joined_of_map_comp_eq (k : J) {X Y Z : J ⥤ DeltaGenerated.{u}}
    (hY : Subsingleton (ZerothHomotopy (Y.obj k))) (p : X ⟶ Y) (f : X ⟶ Z)
    (g : (weakHomotopyEquivalences.functorCategory J).Q.obj Y ⟶
      (weakHomotopyEquivalences.functorCategory J).Q.obj Z)
    (h : (weakHomotopyEquivalences.functorCategory J).Q.map p ≫ g =
      (weakHomotopyEquivalences.functorCategory J).Q.map f) (a b : X.obj k) :
    Joined ((f.app k).hom.hom a) ((f.app k).hom.hom b) := by
  let F := Localization.Construction.lift (componentsAt.{u} k) (componentsAt_isInvertedBy k)
  have e : ∀ x : X.obj k,
      F.map g ((componentsAt k).map p (.mk x)) = (componentsAt k).map f (.mk x) := fun x =>
    ConcreteCategory.congr_hom ((F.map_comp _ _).symm.trans (congrArg F.map h)) (.mk x)
  exact Quotient.exact ((e a).symm.trans ((congrArg (F.map g) (hY.elim _ _)).trans (e b)))

end DeltaGenerated
