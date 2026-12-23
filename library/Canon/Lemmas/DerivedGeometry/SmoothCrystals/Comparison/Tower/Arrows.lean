import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.Diagram
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialOutArrows
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Sections over the points under two points are sections over the tower

The tower of thickenings of a point, shifted by one, is a left adjoint among the points under the
point and the universal one: its right adjoint is the order, shifted by one unless it vanishes.
So left fibrations are local along it.  With the point adjoined in front the tower maps to the
arrows out of the point.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.shiftedOrder z`, with
  `DerivedGeometry.SmoothCrystals.ClassicalPoint.towerAdjunction`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.isWeakEquivalence_precomp_towerArrowsMap`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.towerOutArrows_hom`,
  `DerivedGeometry.SmoothCrystals.ClassicalPoint.nerveMap_incl_towerOutArrows`,
  `DerivedGeometry.SmoothCrystals.ClassicalPoint.isWeakEquivalence_precomp_towerOutArrows`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat SSet.ArrowRetraction

namespace DerivedGeometry.SmoothCrystals.ClassicalPoint

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (z : ClassicalPoint k R)

/-- The diagram, as arrows out of its point. -/
abbrev towerOutArrows : nerve TowerIndex.{u} ⟶
    (outArrows (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve (ClassicalPoint k R))).left :=
  initialOutArrows z.towerArrows

/-- The arrows end at the diagram. -/
theorem towerOutArrows_hom :
    z.towerOutArrows ≫
      (outArrows (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve (ClassicalPoint k R))).hom =
      z.towerMap :=
  initialOutArrows_hom z.towerArrows

/-- On the thickenings the arrows are those of the tower of structured arrows. -/
theorem nerveMap_incl_towerOutArrows :
    nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ TowerIndex.{u}) ≫ z.towerOutArrows =
      z.towerArrowsMap ≫
        structuredArrowToPairs.{u, u + 1} z (Under.forget (universal k R)) ≫
          Limits.pullback.fst _ _ :=
  (nerveMap_incl_initialOutArrows z.towerArrows).trans (Category.assoc _ _ _)

/-- **Restriction to the point is a weak equivalence on maps into a left fibration.** -/
theorem isWeakEquivalence_precomp_towerOutArrows {X : SSet.{u + 1}}
    {p : X ⟶ nerve (ClassicalPoint k R)} (hp : SSet.leftFibrations p) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      ((SSet.const (nerveEquiv.symm (WithInitial.star : TowerIndex.{u})) : Δ[0] ⟶ _) ≫
        z.towerOutArrows)
      (π := (outArrows (SSet.const (nerveEquiv.symm z) :
        Δ[0] ⟶ nerve (ClassicalPoint k R))).hom) rfl p) :=
  isWeakEquivalence_precomp_initialOutArrows z.towerArrows hp

variable [Algebra.FiniteType k R]

/-- The index of the thickening that corepresents: the order, shifted unless it vanishes. -/
def shiftedOrder (W : StructuredArrow z (Under.forget (universal k R))) : ℕ :=
  if z.order W = 0 then 0 else z.order W + 1

/-- An index is above the shifted order exactly when its predecessor is above the order. -/
theorem shiftedOrder_le_iff (W : StructuredArrow z (Under.forget (universal k R))) (m : ℕ) :
    z.shiftedOrder W ≤ m ↔ z.order W ≤ m - 1 := by
  unfold shiftedOrder
  split_ifs with h <;> omega

/-- The shifted order can only drop. -/
theorem shiftedOrder_le {W W' : StructuredArrow z (Under.forget (universal k R))} (g : W ⟶ W') :
    z.shiftedOrder W' ≤ z.shiftedOrder W := by
  have := z.order_le g
  unfold shiftedOrder
  split_ifs <;> omega

/-- Maps out of a thickening exist exactly from the order on. -/
theorem nonempty_hom_iff (W : StructuredArrow z (Under.forget (universal k R))) (n : ℕ) :
    Nonempty (z.towerObj n ⟶ W) ↔ z.order W ≤ n :=
  ⟨fun ⟨g⟩ => (z.order_le g).trans (z.order_le_of_pow (z.pow_towerObj n)), fun h =>
    z.exists_fromTower W (eq_bot_iff.2
      ((Ideal.pow_le_pow_right (Nat.succ_le_succ h)).trans (z.pow_order W).le))⟩

/-- The shifted order, as a functor to the index of towers. -/
def shiftedOrderFunctor : AsSmall.{u + 1} (StructuredArrow z (Under.forget (universal k R))) ⥤
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ :=
  AsSmall.down ⋙
    { obj := fun W => op (z.shiftedOrder W)
      map := fun g => (homOfLE (z.shiftedOrder_le g)).op } ⋙ AsSmall.up

/-- **The shifted tower is left adjoint to the shifted order.** -/
def towerAdjunction : (z.towerArrows ⋙ AsSmall.up.{u, u + 1, u + 1}) ⊣ z.shiftedOrderFunctor :=
  have hL : ∀ (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ)
      (W : AsSmall.{u + 1} (StructuredArrow z (Under.forget (universal k R)))),
      Subsingleton ((z.towerArrows ⋙ AsSmall.up.{u, u + 1, u + 1}).obj m ⟶ W) := fun _ _ =>
    ⟨fun _ _ => ULift.ext _ _ (z.tower_hom_ext _ _)⟩
  have hR : ∀ (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ)
      (W : AsSmall.{u + 1} (StructuredArrow z (Under.forget (universal k R)))),
      Subsingleton (m ⟶ z.shiftedOrderFunctor.obj W) := fun _ _ =>
    ⟨fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  Adjunction.mkOfHomEquiv
    { homEquiv := fun m W =>
        { toFun := fun f => AsSmall.up.map (homOfLE ((z.shiftedOrder_le_iff (AsSmall.down.obj W)
            (AsSmall.down.obj m).unop).2
            ((z.nonempty_hom_iff _ _).1 ⟨AsSmall.down.map f⟩))).op
          invFun := fun g => AsSmall.up.map ((z.nonempty_hom_iff _ _).2
            ((z.shiftedOrder_le_iff (AsSmall.down.obj W) (AsSmall.down.obj m).unop).1
              (leOfHom (AsSmall.down.map g).unop))).some
          left_inv := fun _ => (hL _ _).elim _ _
          right_inv := fun _ => (hR _ _).elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => (hL _ _).elim _ _
      homEquiv_naturality_right := fun _ _ => (hR _ _).elim _ _ }

/-- **Left fibrations are local along the tower.** -/
theorem isWeakEquivalence_precomp_towerArrowsMap {B X : SSet.{u + 1}}
    (g : nerve (StructuredArrow z (Under.forget (universal k R))) ⟶ B) {p : X ⟶ B}
    (hp : SSet.leftFibrations p) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp z.towerArrowsMap (p := z.towerArrowsMap ≫ g) rfl p) := by
  let S := StructuredArrow z (Under.forget (universal k R))
  let L : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ AsSmall.{u + 1} S :=
    z.towerArrows ⋙ AsSmall.up.{u, u + 1, u + 1}
  have h := isLocalAlong_nerveMap_of_adjunction.{u + 1, u + 1} z.towerAdjunction
    (nerveOfAsSmall S ≫ g) (W := Over.mk p) hp
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp] at h
  have := hp.kanComplex_mapOver (nerveMap L ≫ nerveOfAsSmall S ≫ g)
  have := hp.kanComplex_mapOver (nerveOfAsSmall S ≫ g)
  have := hp.kanComplex_mapOver g
  have h₁ : HigherCat.IsWeakEquivalence
      (mapOver.precomp (nerveMap L) (p := nerveMap L ≫ nerveOfAsSmall S ≫ g) rfl p) :=
    (isEquivalence_iff_isWeakEquivalence _).1 h
  have hiso : IsIso (nerveOfAsSmall.{u, u + 1} S) := ⟨nerveToAsSmall S, rfl, rfl⟩
  have h₂ := mapOver.isWeakEquivalence_precomp_iso (asIso (nerveOfAsSmall.{u, u + 1} S))
    (g' := g) (g := nerveOfAsSmall S ≫ g) rfl p
  refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_) (h₂.comp h₁)
  exact mapOver.precomp_comp _ _ _ _ _

end DerivedGeometry.SmoothCrystals.ClassicalPoint

end
