import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionPushout
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The split index

Splitting off the first entry of a multi-index is an equivalence of index categories, so it
preserves mapping spaces and exponentials.

## Main definitions and results

* `HigherFusion.Condensation.splitEquivalence`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_whiskerLeft_iff`
* `HigherFusion.Condensation.isWeakEquivalence_postcomp_inverse_iff`
* `HigherFusion.Condensation.nonempty_inverse_diagramExp_iso`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace Canon

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- Splitting off the first entry of a multi-index. -/
def splitEquivalence (n : ℕ) : SplitIndex n ≌ (Fin (n + 1) → SimplexCategory)ᵒᵖ where
  functor := (prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op
  inverse :=
    { obj := fun K => (op (K.unop 0), op (restIndex K.unop))
      map := fun f => Prod.mkHom (f.unop 0).op (restHom f.unop).op }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id f).trans (Category.id_comp f).symm
  counitIso := NatIso.ofComponents
    (fun K => Iso.op (Pi.isoMk (Fin.cases (Iso.refl (K.unop 0)) fun j => Iso.refl (K.unop j.succ))))
    fun {K K'} f => Quiver.Hom.unop_inj (funext fun i => by
      induction i using Fin.cases with
      | zero => exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
      | succ j =>
        exact (Category.id_comp (f.unop j.succ)).trans (Category.comp_id (f.unop j.succ)).symm)
  functor_unitIso_comp p := Quiver.Hom.unop_inj (funext fun i => by
    induction i using Fin.cases with
    | zero => exact Category.comp_id (𝟙 p.1.unop)
    | succ j => exact Category.comp_id (𝟙 (p.2.unop j)))

variable {I J : Type} [SmallCategory I] [SmallCategory J] (e : I ≌ J)

/-- Along an equivalence of indices, mapping spaces are those of the restricted diagrams. -/
noncomputable def mapSpaceWhisker (X Z : J ⥤ SSet.{u}) :
    mapSpace X Z ⟶ mapSpace (e.functor ⋙ X) (e.functor ⋙ Z) where
  app _ := ↾fun φ => Functor.whiskerLeft e.functor φ
  naturality _ _ _ := rfl

instance isIso_mapSpaceWhisker (X Z : J ⥤ SSet.{u}) : IsIso (mapSpaceWhisker e X Z) := by
  have : ∀ l, IsIso ((mapSpaceWhisker e X Z).app l) := fun l =>
    (isIso_iff_bijective _).2 ⟨(e.congrLeft (E := SSet.{u})).inverse.map_injective,
      (e.congrLeft (E := SSet.{u})).inverse.map_surjective⟩
  exact NatIso.isIso_of_isIso_app _

/-- Restriction is an equivalence exactly when it is one after restricting the indices along an
equivalence. -/
theorem isWeakEquivalence_precomp_whiskerLeft_iff {X X' : J ⥤ SSet.{u}} (f : X ⟶ X')
    (Z : J ⥤ SSet.{u}) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft e.functor f) (e.functor ⋙ Z)) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp f Z) := by
  rw [← Canon.IsWeakEquivalence.comp_iff_left (f := mapSpace.precomp f Z)
    (Canon.IsWeakEquivalence.of_isIso (mapSpaceWhisker e X Z))]
  exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
    (mapSpaceWhisker e X' Z))).symm

/-- Composition with a map moved along the inverse is an equivalence exactly when composition
with the map is one out of the restricted diagram. -/
theorem isWeakEquivalence_postcomp_inverse_iff (W : J ⥤ SSet.{u}) {A B : I ⥤ SSet.{u}}
    (g : A ⟶ B) :
    Canon.IsWeakEquivalence (mapSpace.postcomp W (Functor.whiskerLeft e.inverse g)) ↔
      Canon.IsWeakEquivalence (mapSpace.postcomp (e.functor ⋙ W) g) :=
  mapSpace.isWeakEquivalence_postcomp_map_iff
    (e.congrLeft (E := SSet.{u})).symm.toAdjunction W g

/-- Along an equivalence of indices, the restriction of an exponential is the exponential of the
restrictions. -/
theorem nonempty_inverse_diagramExp_iso (W Z : I ⥤ SSet.{u}) :
    Nonempty (e.inverse ⋙ diagramExp W Z ≅ diagramExp (e.inverse ⋙ W) (e.inverse ⋙ Z)) := by
  let F := (e.congrLeft (E := SSet.{u})).functor
  have : MonoidalClosedFunctor F :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts F
      (e.congrLeft (E := SSet.{u})).symm.toAdjunction
  exact ⟨(asIso (expComparison F W).natTrans).app Z⟩

end HigherFusion.Condensation
