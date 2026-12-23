/-
Shifts in one variable of localised bifunctors.
-/
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Shifts in one variable of localised bifunctors

Suppose a localised bifunctor has a shift isomorphism in its first variable, natural in both, that
is induced by one of a bifunctor `G` before localisation.  If a functor commuting with shifts is
induced by one which is isomorphic to `G` with the second variable fixed, compatibly with the shift
isomorphisms, then the induced comparison respects the shift isomorphism natural in both
variables, and the shift structure transported along it is that isomorphism.

## Main results

* `CategoryTheory.Functor.localisedShift_compatibility`
* `CategoryTheory.Functor.ofIso_commShiftIso_hom_app_eq`
-/

open CategoryTheory Category

namespace CategoryTheory.Functor

variable {C₁ C₂ C D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* C] [Category* D₁]
  [Category* D₂] [Category* E] {A : Type*} [AddMonoid A] [HasShift C₁ A] [HasShift C A]
  [HasShift D₁ A] [HasShift E A] {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L : C ⥤ E} [L₁.CommShift A]
  [L.CommShift A] {T : C₁ ⥤ C} [T.CommShift A] {Fd : D₁ ⥤ E} [Fd.CommShift A]
  {G : C₁ ⥤ C₂ ⥤ C} {G' : D₁ ⥤ D₂ ⥤ E}

/-- **A comparison induced by one compatible with shifts is compatible with shifts.** -/
theorem localisedShift_compatibility (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
    (fac : L₁ ⋙ Fd ≅ T ⋙ L) [NatTrans.CommShift fac.hom A] {X : C₂}
    (e : T ⟶ G.flip.obj X) {s : A} (τ : shiftFunctor C₁ s ⋙ G ⟶
      G ⋙ (whiskeringRight _ _ _).obj (shiftFunctor C s))
    (l : (((whiskeringLeft₂ E).obj L₁).obj L₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj L)
    (hτ : ∀ K, (T.commShiftIso s).hom.app K ≫ (e.app K)⟦s⟧' =
      e.app (K⟦s⟧) ≫ (τ.app K).app X)
    (σ : shiftFunctor D₁ s ⋙ G' ⟶ G' ⋙ (whiskeringRight _ _ _).obj (shiftFunctor E s))
    (hσ : ∀ K, (σ.app (L₁.obj K)).app (L₂.obj X) =
      (G'.map ((L₁.commShiftIso s).inv.app K)).app (L₂.obj X) ≫ (l.hom.app (K⟦s⟧)).app X ≫
        L.map ((τ.app K).app X) ≫ (L.commShiftIso s).hom.app ((G.obj K).obj X) ≫
          ((l.inv.app K).app X)⟦s⟧' )
    (ε : Fd ⟶ G'.flip.obj (L₂.obj X))
    (hε : ∀ K, ε.app (L₁.obj K) = fac.hom.app K ≫ L.map (e.app K) ≫ (l.inv.app K).app X)
    (M : D₁) :
    (Fd.commShiftIso s).hom.app M ≫ (ε.app M)⟦s⟧' =
      ε.app (M⟦s⟧) ≫ (σ.app M).app (L₂.obj X) := by
  have hσn {M M' : D₁} (g : M ⟶ M') := NatTrans.congr_app (σ.naturality g) (L₂.obj X)
  let σ' : shiftFunctor D₁ s ⋙ G'.flip.obj (L₂.obj X) ⟶
      G'.flip.obj (L₂.obj X) ⋙ shiftFunctor E s :=
    { app := fun M => (σ.app M).app (L₂.obj X), naturality := fun _ _ g => hσn g }
  suffices h : (Fd.commShiftIso s).hom ≫ whiskerRight ε _ = whiskerLeft _ ε ≫ σ' from
    NatTrans.congr_app h M
  refine Localization.natTrans_ext L₁ W₁ fun K => ?_
  have hf := NatTrans.shift_app_comm fac.hom s K
  simp only [commShiftIso_comp_hom_app, assoc] at hf
  have hl := congrArg (fun t => L.map t) (hτ K)
  have hn := (L.commShiftIso s).hom.naturality (e.app K)
  have hε' := ε.naturality ((L₁.commShiftIso s).hom.app K)
  dsimp [σ'] at hn hε' hl ⊢
  simp only [L.map_comp] at hl
  rw [← cancel_epi (Fd.map ((L₁.commShiftIso s).hom.app K)), hε, map_comp, map_comp, reassoc_of% hf,
    ← reassoc_of% hn, reassoc_of% hl, reassoc_of% hε', hε, hσ]
  simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- **The shift structure transported along a compatible comparison is the natural one.** -/
theorem ofIso_commShiftIso_hom_app_eq {B B' : D₂} (ε : Fd ≅ G'.flip.obj B') (i : B' ≅ B) {s : A}
    (σ : shiftFunctor D₁ s ⋙ G' ⟶ G' ⋙ (whiskeringRight _ _ _).obj (shiftFunctor E s))
    (h : ∀ M, (Fd.commShiftIso s).hom.app M ≫ (ε.hom.app M)⟦s⟧' =
      ε.hom.app (M⟦s⟧) ≫ (σ.app M).app B') (M : D₁) :
    letI := CommShift.ofIso (ε ≪≫ G'.flip.mapIso i) A
    ((G'.flip.obj B).commShiftIso s).hom.app M = (σ.app M).app B := by
  have hn := (σ.app M).naturality i.hom
  dsimp at hn h
  rw [CommShift.ofIso_commShiftIso_hom_app]
  dsimp
  rw [assoc, map_comp, reassoc_of% (h M), Iso.inv_hom_id_app_assoc, ← hn, ← assoc,
    ← map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id]
  exact id_comp _

end CategoryTheory.Functor
