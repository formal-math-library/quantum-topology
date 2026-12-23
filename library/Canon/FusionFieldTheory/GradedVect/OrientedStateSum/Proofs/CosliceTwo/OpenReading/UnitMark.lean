/-
The mark of a point from the label zero in a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedTheta

/-!
# Marks from the label zero

At the label zero the hub has one component of objects.  So values which follow the changes of
label give a point from the label zero a mark whose image in a hub lies in the component of the
units.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.π₀_mk_hub_pointMark`: **the component of the mark.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit toUnit_unique)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))

omit hV in
include hZ hZ' in
/-- Points from the label zero lie in the component of the units in the hub. -/
theorem π₀_mk_hub_closedLabel {m : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (cF : ∀ K, IsWeakEquivalence (toUnit ((F.obj (0 : ℕ)).obj K)))
    (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
    (c : ((closedSteps (Z := Z) 0 (unitStep y 0)).obj (op (zeroIndex 2))) _⦋0⦌)
    (w : (((F.obj (0 : ℕ)).curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌) :
    SSet.π₀.mk (((closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl ≫
        Functor.whiskerLeft hubPlace.op
          (relHomMap (ω.app (0 : ℕ)) (ω.app (m : SegalGamma)) (ω.naturality _))).app
            (op (zeroIndex 2))).app (op ⦋0⦌)
          (((closedLabel (SegalGamma.unitHom (m : ℕ)) y).app (op (zeroIndex 2))).app (op ⦋0⦌) c)) =
      SSet.π₀.mk (((relUnit (F.map (SegalGamma.unitHom (m : ℕ)))).app
        (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) w) := by
  let f : @Quiver.Hom SegalGamma _ (0 : ℕ) (m : ℕ) := SegalGamma.unitHom (m : ℕ)
  let o : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  let G := HigherCat.Bridge.ofGammaSpace Z
  -- the hub at the label zero has one component
  have hb := (isWeakEquivalence_closedHubMap (m := 0) (y := y)
    (p := endsPoint 0 (unitStep y 0)) rfl hZ hZ' o).bijective_mapπ₀
  have hsub := subsingleton_π₀_closedSteps_zero hZ hZ' (unitStep y 0) o
  have cG :=
    (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).1.isWeakEquivalence_toUnit_obj_zero
  obtain ⟨w₀, -⟩ := (cG (op ((consFunctor 2).obj
    (⦋1⦌, hubPlace.obj (zeroIndex 2))))).bijective_mapπ₀.2
      (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨v₀, rfl⟩ := SSet.π₀.mk_surjective w₀
  obtain ⟨d, hd⟩ := hb.2 (SSet.π₀.mk (((relUnit (G.map (SegalGamma.unitHom (0 : ℕ)))).app
    (hubPlace.op.obj o)).app (op ⦋0⦌) v₀))
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
  have hcd : SSet.π₀.mk c = SSet.π₀.mk d := hsub.elim _ _
  let φ := relHomMap (𝟙 _) (G.map f) (unit_comp_map f) ≫
    relHomMap (ω.app (0 : ℕ)) (ω.app (m : SegalGamma)) (ω.naturality _)
  have e : (closedLabel f y).app o ≫ (closedHubMap (m := m) (y := y)
      (p := endsPoint m (unitStep y m)) rfl ≫ Functor.whiskerLeft hubPlace.op
        (relHomMap (ω.app (0 : ℕ)) (ω.app (m : SegalGamma)) (ω.naturality _))).app o =
      (closedHubMap (m := 0) (y := y) (p := endsPoint 0 (unitStep y 0)) rfl).app o ≫
        φ.app (hubPlace.op.obj o) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app
      (closedLabel_closedHubMap f y) o)).trans (Category.assoc _ _ _))
  refine (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) c)).trans
    ((Bridge.π₀_mk_app_eq (φ.app _) ((Bridge.π₀_mk_app_eq _ hcd).trans hd)).trans ?_)
  have eu : relUnit (G.map (SegalGamma.unitHom (0 : ℕ))) ≫ φ =
      (curryMap (ω.app (0 : ℕ))).app (op ⦋1⦌) ≫ relUnit (F.map (SegalGamma.unitHom (m : ℕ))) := by
    rw [← Category.assoc, relUnit_comp_relHomMap, Category.assoc, relUnit_comp_relHomMap,
      curryMap_id, NatTrans.id_app, Category.id_comp]
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    eu (hubPlace.op.obj o)) (op ⦋0⦌)) v₀)).trans ?_
  have : Subsingleton (SSet.π₀ (((F.obj (0 : ℕ)).curry _⦋1⦌).obj (hubPlace.op.obj o))) :=
    have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) :=
      ⟨fun a b ↦ by induction a with | _ a => induction b with | _ b => rfl⟩
    (cF _).bijective_mapπ₀.1.subsingleton
  exact Bridge.π₀_mk_app_eq _ (this.elim _ _)

include hZ hZ' hV in
/-- **The mark of a point from the label zero lies in the component of the units.** -/
theorem π₀_mk_hub_pointMark {m : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (cF : ∀ K, IsWeakEquivalence (toUnit ((F.obj (0 : ℕ)).obj K)))
    (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
    (p : ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋0⦌)) _⦋0⦌)
    (p₀ : ((surfaces Z 0 (unitPointAt z₀ 0)).obj (op ⦋0⦌)) _⦋0⦌)
    (hp : SSet.π₀.mk p = SSet.π₀.mk (((surfacesLabel (SegalGamma.unitHom (m : ℕ))
      (familyTotalLabel_unit (levels Z) (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ z₀)).app (op ⦋0⦌)).app
        (op ⦋0⦌) p₀))
    {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m (unitPointAt z₀ m))}
    (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
    (w : (((F.obj (0 : ℕ)).curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌) :
    SSet.π₀.mk (((closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl ≫
        Functor.whiskerLeft hubPlace.op
          (relHomMap (ω.app (0 : ℕ)) (ω.app (m : SegalGamma)) (ω.naturality _))).app
            (op (zeroIndex 2))).app (op ⦋0⦌)
          (((x ≫ atChain 0 _ ≫ (V m).value).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)) =
      SSet.π₀.mk (((relUnit (F.map (SegalGamma.unitHom (m : ℕ)))).app
        (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) w) := by
  let f : @Quiver.Hom SegalGamma _ (0 : ℕ) (m : ℕ) := SegalGamma.unitHom (m : ℕ)
  let q : (Fin 2 → SimplexCategory)ᵒᵖ := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)
  let o : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  -- the mark is the image of a mark at the label zero
  let T := surfaceRestrict Z m (unitPointAt z₀ m) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ≫
    (V m).valueMap (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have hmark : ∃ c₀, SSet.π₀.mk (((x ≫ atChain 0 _ ≫ (V m).value).app q).app (op ⦋0⦌)
      PUnit.unit) = SSet.π₀.mk (((closedLabel f y).app q).app (op ⦋0⦌) c₀) := by
    refine ⟨(V 0).rectValue (surfaceData p₀) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (isBelow_self _), ?_⟩
    have e : ((x ≫ atChain 0 _ ≫ (V m).value).app q).app (op ⦋0⦌) PUnit.unit =
        T.app (op ⦋0⦌) p :=
      ((V m).markOfMap_value hx).trans ((V m).valueMap_app (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        ((surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))).symm
    rw [e]
    refine (Bridge.π₀_mk_app_eq T hp).trans (congrArg SSet.π₀.mk ?_)
    refine ((V m).valueMap_app (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) _ _).trans ?_
    refine Eq.trans ?_ (map_rectValue_eq (hV f) (surfaceData p₀) _ _ _ _).symm
    rw [← surfaceData_surfacesLabel f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀) p₀]
    rfl
  obtain ⟨c₀, hc₀⟩ := hmark
  let z : q ⟶ o := zeroToPair.op
  have hz : SSet.π₀.mk (((x ≫ atChain 0 _ ≫ (V m).value).app o).app (op ⦋0⦌) PUnit.unit) =
      SSet.π₀.mk (((closedLabel f y).app o).app (op ⦋0⦌)
        (((closedSteps (Z := Z) 0 (unitStep y 0)).map z).app (op ⦋0⦌) c₀)) := by
    have hn : ∀ {A B : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (η : A ⟶ B) (a : (A.obj q) _⦋0⦌),
        (η.app o).app (op ⦋0⦌) ((A.map z).app (op ⦋0⦌) a) =
          (B.map z).app (op ⦋0⦌) ((η.app q).app (op ⦋0⦌) a) := fun η a ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality z) (op ⦋0⦌)) a
    rw [hn (closedLabel f y) c₀]
    refine (congrArg SSet.π₀.mk ((congrArg _ (Subsingleton.elim (α := PUnit) _ _)).trans
      (hn (x ≫ atChain 0 _ ≫ (V m).value) PUnit.unit))).trans ?_
    exact Bridge.π₀_mk_app_eq ((closedSteps (Z := Z) m (unitStep y m)).map z) hc₀
  let ψ := closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl ≫
    Functor.whiskerLeft hubPlace.op
      (relHomMap (ω.app (0 : ℕ)) (ω.app (m : SegalGamma)) (ω.naturality _))
  exact (Bridge.π₀_mk_app_eq (ψ.app o) hz).trans (π₀_mk_hub_closedLabel hZ hZ' cF ω _ w)

end FusionFieldTheory.CosliceTwo.SquareValues
