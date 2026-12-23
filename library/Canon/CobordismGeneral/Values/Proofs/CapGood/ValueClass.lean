import Canon.CobordismGeneral.Values.Proofs.Reversed.EdgeClasses
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# The classes of edges with constant pins

An edge of a bisimplicial space, as a 1-morphism between its two ends, has the morphism of the
edge in the homotopy category of the column of edges.

## Main results

* `CobordismGeneral.Values.arrow_edgeClass_valueArr`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace CobordismGeneral.Values

variable {H : SimplicialObject (SimplicialObject SSet.{0})}
  (hr : ∀ m, IsSegalSpace (H.obj m))
  (hc : ∀ m, IsSegalSpace (H ⋙ (evaluation _ _).obj m))

/-- The ends of an edge in the column of edges are its ends. -/
theorem edgeSource_zeroColumn (e : levelPoint H 1) :
    edgeSource (zeroColumn H) e = startOf e ∧ edgeTarget (zeroColumn H) e = endOf e :=
  ⟨congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ e)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2)),
    congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ e)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2))⟩

/-- The point with constant paths gives the edge with constant pins. -/
theorem arrowPins_point (e : levelPoint H 1) {x y : levelPoint H 0}
    (hx : edgeSource (zeroColumn H) e = x) (hy : edgeTarget (zeroColumn H) e = y) :
    (arrowPins x y).app (op ⦋0⦌) (mapSpace.point (zeroColumn H) e hx hy) = pinAt e := by
  subst hx hy
  have hT : (SSet.const ((arrowPins _ _).app (op ⦋0⦌)
        (mapSpace.point (zeroColumn H) e rfl rfl)) : Δ[0] ⟶ (pinned H _⦋1⦌) _⦋0⦌) =
      hoPullback.lift (a := SSet.const e) (b := 𝟙 _) (mapSpace.ofEdge_comm (zeroColumn H) e) ≫
        arrowPins (edgeSource (zeroColumn H) e) (edgeTarget (zeroColumn H) e) := by
    rw [← SSet.const_comp]
    exact congrArg (· ≫ _) (eq_const_yonedaEquiv _).symm
  refine pinned_point_ext ?_ fun v => ?_
  · rw [mapPoint_pinnedι_pinAt]
    refine eq_of_const_eq (K := (H _⦋1⦌) _⦋0⦌) ?_
    refine (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hT).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans ?_)
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (hoPullback.lift_fst _)
  · rw [levelMap_const_pinAt]
    refine eq_of_const_eq (K := (pinned H _⦋0⦌) _⦋0⦌) ?_
    rw [const_pinPoint]
    refine (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hT).trans ?_)
    refine Eq.trans (congrArg (· ≫ ((pinned H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
      (op ⦋0⦌)) (hoPullback.lift_map _ _ _ _ _ _)) ?_
    simp only [Bridge.pinned, hoPullbackRows, hoPullbackFunctor.map]
    erw [hoPullback.lift_map]
    refine hoPullback.lift_congr _ ?_ ?_
    · exact (congrArg (· ≫ _) (Category.comp_id _)).trans (SSet.const_comp _ _)
    · refine vertexPower.hom_ext fun u => ?_
      obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl

/-- **The morphism of an edge with constant pins is that of the edge.** -/
theorem arrow_edgeClass_valueArr (e : levelPoint H 1) {x y : levelPoint H 0}
    (hx : startOf e = x) (hy : endOf e = y) :
    HoPoint.arrow (edgeClass hr hc (valueArr hr hc e hx hy)) =
      HoArrow.ofEdge (X := zeroColumn H) e := by
  have h₀ : edgeSource (zeroColumn H) e = x := (edgeSource_zeroColumn e).1.trans hx
  have h₁ : edgeTarget (zeroColumn H) e = y := (edgeSource_zeroColumn e).2.trans hy
  refine Eq.trans (congrArg HoPoint.arrow ?_)
    (HoPoint.arrow_edgeHom (p := edgeHoPoint hc x) (q := edgeHoPoint hc y) e h₀ h₁)
  exact edgeClass_eq_mk hr hc (f := valueArr hr hc e hx hy) (arrowPins_point e h₀ h₁)

end CobordismGeneral.Values
