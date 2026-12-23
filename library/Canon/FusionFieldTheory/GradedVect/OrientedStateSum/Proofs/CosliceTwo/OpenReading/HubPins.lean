/-
The hub at the units among the resolved pinned steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant

/-!
# The hub among the pinned steps

The curried cells with both ends at units are the cells with one step and both ends pinned at the
units, which the resolution carries by weak equivalences to the resolved steps pinned at any
replacement of the units; the cells closed at the ends of a cell of the unit go there through the
hub.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.hubPinsIso`, `hubPins`: **the hub among the pinned steps.**
* `FusionFieldTheory.CosliceTwo.stepsPins`, `closedHubMap_hubPins`: the closed cells.
* `FusionFieldTheory.CosliceTwo.sameClass_of_hubPins`: **homotopies descend to the hub.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Homotopy fibre products along isomorphisms of cospans are isomorphic. -/
theorem isIso_hoPullback_map {X Y W X' Y' W' : SSet.{0}} {f : X ⟶ W} {g : Y ⟶ W} {f' : X' ⟶ W'}
    {g' : Y' ⟶ W'} (a : X ⟶ X') (b : Y ⟶ Y') (c : W ⟶ W') (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') [IsIso a] [IsIso b] [IsIso c] : IsIso (hoPullback.map a b c h₁ h₂) := by
  have k₁ : f' ≫ inv c = inv a ≫ f := by rw [IsIso.comp_inv_eq, Category.assoc, h₁,
    IsIso.inv_hom_id_assoc]
  have k₂ : g' ≫ inv c = inv b ≫ g := by rw [IsIso.comp_inv_eq, Category.assoc, h₂,
    IsIso.inv_hom_id_assoc]
  refine ⟨hoPullback.map (inv a) (inv b) (inv c) k₁ k₂, ?_, ?_⟩
  · rw [hoPullback.map_comp]
    exact (hoPullback.map_congr _ _ (IsIso.hom_inv_id a) (IsIso.hom_inv_id b)
      (IsIso.hom_inv_id c)).trans (hoPullback.map_id f g)
  · rw [hoPullback.map_comp]
    exact (hoPullback.map_congr _ _ (IsIso.inv_hom_id a) (IsIso.inv_hom_id b)
      (IsIso.inv_hom_id c)).trans (hoPullback.map_id f' g')

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The hub of the unit at a label, over the grids. -/
abbrev hubCells : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hubPlace.op ⋙ relHom ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))

/-- The steps with both ends pinned strictly at the units. -/
abbrev strictClosedSteps : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (stepEnds Z m) (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌)

/-- The cells of the unit are carried to those of the unit, on both ends. -/
theorem stepsUnit_hubIso_tensor :
    (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) ≫
        ((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom) =
      ((hubIso Z 0 ⦋0⦌).hom ⊗ₘ (hubIso Z 0 ⦋0⦌).hom) ≫ Functor.whiskerLeft hubPlace.op
        ((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))).app
            (op ⦋0⦌) ⊗ₘ
          (curryMap ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))).app
            (op ⦋0⦌)) := by
  rw [tensorHom_comp_tensorHom, stepsUnit_hubIso]
  exact NatTrans.ext (funext fun q ↦ (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- **The hub is the steps with both ends pinned at the units.** -/
def hubPinsIso : strictClosedSteps Z m ≅ hubCells Z m :=
  NatIso.ofComponents
    (fun q ↦
      have h₁ := NatTrans.congr_app (stepEnds_hubIso Z m) q
      have h₂ := NatTrans.congr_app (stepsUnit_hubIso_tensor Z m) q
      @asIso _ _ _ _ (hoPullback.map ((hubIso Z m ⦋1⦌).hom.app q)
        (((hubIso Z 0 ⦋0⦌).hom ⊗ₘ (hubIso Z 0 ⦋0⦌).hom).app q)
        (((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom).app q) h₁ h₂) (by
        have hI : ∀ r, IsIso (((hubIso Z r ⦋0⦌).hom ⊗ₘ (hubIso Z r ⦋0⦌).hom).app q) := fun r ↦
          inferInstanceAs (IsIso ((hubIso Z r ⦋0⦌).hom.app q ⊗ₘ (hubIso Z r ⦋0⦌).hom.app q))
        have := hI 0
        have := hI m
        exact isIso_hoPullback_map _ _ _ h₁ h₂))
    fun {q q'} v ↦ (hoPullbackFunctor.map (hubIso Z m ⦋1⦌).hom
      ((hubIso Z 0 ⦋0⦌).hom ⊗ₘ (hubIso Z 0 ⦋0⦌).hom)
      ((hubIso Z m ⦋0⦌).hom ⊗ₘ (hubIso Z m ⦋0⦌).hom) (stepEnds_hubIso Z m)
      (stepsUnit_hubIso_tensor Z m)).naturality v

variable {Z} {m}
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z m ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z m ⦋0⦌)

/-- The strictly pinned steps, resolved and pinned at a replacement of the units. -/
def strictToPins : strictClosedSteps Z m ⟶ closedPins k :=
  hoPullbackFunctor.map (resolve (stepEnds Z m)) (j₀ ⊗ₘ j₀) (𝟙 _)
    (by rw [Category.comp_id, resolve_image])
    (by rw [Category.comp_id, tensorHom_comp_tensorHom, hj])

/-- **The hub among the pinned steps.** -/
def hubPins : hubCells Z m ⟶ closedPins k :=
  (hubPinsIso Z m).inv ≫ strictToPins hj

variable (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ' in
/-- The hub is fibrant. -/
theorem isInjectivelyFibrant_hubCells : Canon.IsInjectivelyFibrant (hubCells Z m) :=
  have h := isInjectivelyFibrant_stepCells m hZ'
  have h₀ := isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌
  HigherCat.Bridge.isInjectivelyFibrant_of_iso (hubPinsIso Z m)
    (isInjectivelyFibrant_hoPullbackFunctor (h ⦋1⦌) (Canon.isInjectivelyFibrant_tensor h₀ h₀)
      (Canon.isInjectivelyFibrant_tensor (h ⦋0⦌) (h ⦋0⦌)))

variable (hK : Canon.IsInjectivelyFibrant K) (hj₀ : ∀ q, IsWeakEquivalence (j₀.app q))

include hZ' hK hj₀ in
/-- The hub maps to the pinned steps by weak equivalences. -/
theorem isWeakEquivalence_hubPins (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hubPins hj).app q) := by
  have h := isInjectivelyFibrant_stepCells m hZ'
  have h₂ := Canon.isInjectivelyFibrant_tensor (h ⦋0⦌) (h ⦋0⦌)
  have := (h ⦋1⦌).kanComplex_obj q
  have := h₂.kanComplex_obj q
  have := ((isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)).kanComplex_obj q
  have := kanComplex_tensor ((stepCells Z 0 ⦋0⦌).obj q) ((stepCells Z 0 ⦋0⦌).obj q)
  have := hK.kanComplex_obj q
  have := kanComplex_tensor (K.obj q) (K.obj q)
  have := (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)
    (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)).kanComplex_obj q
  have := (Canon.isInjectivelyFibrant_tensor hK hK).kanComplex_obj q
  have := kanComplex_resolved (fun q ↦ (h ⦋1⦌).kanComplex_obj q) h₂ (stepEnds Z m) q
  refine (isWeakEquivalence_of_isIso ((hubPinsIso Z m).inv.app q)).comp ?_
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_resolve_app (fun q ↦ (h ⦋1⦌).kanComplex_obj q) h₂ (stepEnds Z m) q)
    (isWeakEquivalence_tensorHom_of_kanComplex (hj₀ q) (hj₀ q)) (isWeakEquivalence_id _)
    (NatTrans.congr_app (show stepEnds Z m ≫ 𝟙 _ = resolve (stepEnds Z m) ≫ resolvedImage _ by
      rw [Category.comp_id, resolve_image]) q)
    (NatTrans.congr_app (show (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) ≫ 𝟙 _ =
      (j₀ ⊗ₘ j₀) ≫ (k ⊗ₘ k) by rw [Category.comp_id, tensorHom_comp_tensorHom, hj]) q)

include hZ' hK hj₀ in
/-- **Homotopies among pinned steps descend to the hub.** -/
theorem sameClass_of_hubPins {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {a b : A ⟶ hubCells Z m}
    (h : SameClass (a ≫ hubPins hj) (b ≫ hubPins hj)) : SameClass a b :=
  sameClass_of_postcomp (isInjectivelyFibrant_hubCells hZ')
    (isInjectivelyFibrant_closedPins k hZ' hK)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_hubPins hj hZ' hK hj₀ q)) h

variable (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- The cells closed at the ends of a cell of the unit, resolved and pinned there. -/
def stepsPins : closedSteps m (unitStep y m) ⟶ closedPins k :=
  hoPullbackFunctor.map (resolve (stepEnds Z m))
    (pointMapOf _ y ≫ stepEnds Z 0 ≫ (j₀ ⊗ₘ j₀)) (𝟙 _)
    (by rw [Category.comp_id, resolve_image])
    (by
      rw [Category.comp_id, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hj,
        ← stepsUnit_stepEnds, ← Category.assoc, pointMapOf_comp, pointMapOf_comp]
      rfl)

/-- **The cells closed at a cell of the unit go to the pinned steps through the hub.** -/
theorem closedHubMap_hubPins :
    closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl ≫ hubPins hj =
      stepsPins hj y := by
  have hb : pointMapOf _ (endsPoint m (unitStep y m)) ≫ 𝟙 _ =
      (pointMapOf _ y ≫ stepEnds Z 0) ≫ (stepsUnit Z m ⦋0⦌ ⊗ₘ stepsUnit Z m ⦋0⦌) := by
    rw [Category.comp_id, Category.assoc, ← stepsUnit_stepEnds, ← Category.assoc,
      pointMapOf_comp, pointMapOf_comp]
    rfl
  have ha : stepEnds Z m ≫ 𝟙 _ = 𝟙 _ ≫ stepEnds Z m :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  let c : closedSteps m (unitStep y m) ⟶ strictClosedSteps Z m :=
    hoPullbackFunctor.map (𝟙 _) (pointMapOf _ y ≫ stepEnds Z 0) (𝟙 _) ha hb
  have e : c ≫ (hubPinsIso Z m).hom =
      closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    refine (hoPullback.map_comp _ _ _ (NatTrans.congr_app ha q) (NatTrans.congr_app hb q) _ _ _
      (NatTrans.congr_app (stepEnds_hubIso Z m) q)
      (NatTrans.congr_app (stepsUnit_hubIso_tensor Z m) q)).trans ?_
    refine hoPullback.map_congr _ _ (Category.id_comp _) ?_ (Category.id_comp _)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (NatTrans.congr_app (stepEnds_hubIso Z 0) q))
  refine (congrArg (· ≫ hubPins hj) e.symm).trans ((Category.assoc c _ _).trans ?_)
  refine (congrArg (c ≫ ·) (Iso.hom_inv_id_assoc (hubPinsIso Z m) (strictToPins hj))).trans ?_
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  exact hoPullbackFunctor.map_congr _ _ (Category.id_comp _) (Category.assoc _ _ _)
    (Category.id_comp _)

end FusionFieldTheory.CosliceTwo
