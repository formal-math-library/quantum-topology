import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge.Dolbeault
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Higgs fields without differentials

If all functions are constants, there are no differentials. So every Higgs field is zero, and the
inverse image of a Higgs sheaf is that of its sheaf. For families relative to `T` this happens on a
scheme that is isomorphic to `T`.

## Main results

* `ComplementaryLemmas.DolbeaultPoint.isZero_twist_differentials`: there are no Higgs fields.
* `ComplementaryLemmas.DolbeaultPoint.isInverseImage_iff`: inverse images of Higgs sheaves.
* `ComplementaryLemmas.DolbeaultPoint.surjective_inverseImageAdjunct`: isomorphisms have no differentials.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Opposite MonoidalCategory TensorProduct
open PresheafOfModules.DifferentialsConstruction (relativeDifferentials')

noncomputable section

namespace ComplementaryLemmas.DolbeaultPoint

variable {Y : Scheme.{u}} {S : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ : S ⟶ Y.presheaf}

/-- If all functions on an open set are constants, it has no differentials. -/
theorem subsingleton_differentials {U : Y.Opensᵒᵖ} (h : Function.Surjective (φ.app U)) :
    Subsingleton ((relativeDifferentials' φ).obj U) :=
  letI := (φ.app U).hom.toAlgebra
  KaehlerDifferential.subsingleton_of_surjective (S.obj U) (Y.presheaf.obj U) h

/-- A sheaf tensored with a presheaf without sections is zero. -/
theorem isZero_twist {Q : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)}
    (hQ : ∀ U, Subsingleton (Q.obj U)) (E : Y.Modules) : IsZero ((Modules.twist Q).obj E) := by
  let P : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    tensorObj (C := PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)) E.val Q
  have hP : IsZero P := by
    rw [IsZero.iff_id_eq_zero]
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have := hQ U
    have : Subsingleton (P.obj U) :=
      let : Module (Y.presheaf.obj U) (E.val.obj U) := (E.val.obj U).isModule
      inferInstanceAs (Subsingleton (E.val.obj U ⊗[Y.presheaf.obj U] Q.obj U))
    exact Subsingleton.elim _ _
  exact (@PresheafOfModules.sheafification.{u} _ _ _ _ _ (𝟙 Y.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).map_isZero
      hP

/-- If all functions are constants, then a sheaf tensored with the differentials is zero. -/
theorem isZero_twist_differentials (h : ∀ U, Function.Surjective (φ.app U)) (E : Y.Modules) :
    IsZero ((Modules.twist (relativeDifferentials' φ)).obj E) :=
  isZero_twist (fun U => subsingleton_differentials (h U)) E

/-- The zero sheaf has no sections. -/
theorem subsingleton_sections {E : Y.Modules} (h : IsZero E) (U : Y.Opens) :
    Subsingleton Γ(E, U) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have := congrArg (fun f : E ⟶ E => f.app U x) ((IsZero.iff_id_eq_zero E).1 h)
  exact this

/-- If all functions are constants, then the inverse image of a Higgs sheaf is that of its sheaf. -/
theorem isInverseImage_iff {Y' : Scheme.{u}} {S' : Y'.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {φ' : S' ⟶ Y'.presheaf} (h : ∀ U, Function.Surjective (φ'.app U)) (g : Y' ⟶ Y) {E : Y.Modules}
    (θ : E ⟶ (Modules.twist (relativeDifferentials' φ)).obj E) {E' : Y'.Modules}
    (θ' : E' ⟶ (Modules.twist (relativeDifferentials' φ')).obj E') :
    IsInverseImage φ φ' g θ θ' ↔ Nonempty ((Modules.pullback g).obj E ≅ E') := by
  refine ⟨fun ⟨i, _⟩ => ⟨i⟩, fun ⟨i⟩ => ⟨i, fun _ _ _ _ => ?_⟩⟩
  have := subsingleton_sections (isZero_twist_differentials h E')
  exact Subsingleton.elim _ _

/-- Over an isomorphism all functions are constants. -/
theorem surjective_inverseImageAdjunct {T : Scheme.{u}} (f : Y ⟶ T) [IsIso f] (U : Y.Opensᵒᵖ) :
    Function.Surjective (f.inverseImageAdjunct.app U) := by
  obtain ⟨V, rfl⟩ : ∃ V : T.Opens, U = op (f ⁻¹ᵁ V) := by
    refine ⟨inv f ⁻¹ᵁ U.unop, congrArg op ?_⟩
    rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]
  let adj := TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  have h : adj.unit.app T.presheaf ≫ (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).map
      f.inverseImageAdjunct = f.c :=
    (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  have h' := congrArg (fun g => g.app (op V)) h
  intro y
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).2 y
  exact ⟨(adj.unit.app T.presheaf).app (op V) x, (congrArg (fun g => g x) h').trans hx⟩

end ComplementaryLemmas.DolbeaultPoint
