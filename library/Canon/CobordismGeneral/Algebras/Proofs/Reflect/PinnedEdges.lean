import Canon.CobordismGeneral.Algebras.Proofs.Reflect.MarkedSpace

/-!
# When a map of pinned spaces is an equivalence on edges

A map of bisimplicial Segal spaces whose pinned map makes the pinned edges of the source, at every
level, the homotopy pullback of those of the target along the marks is an equivalence on the
edges between any two marks.

## Main results

* `CobordismGeneral.Algebras.bijective_mapπ₀_pinnedEdges`
* `CobordismGeneral.Algebras.isEquivalence_homFunctor_pinnedMarkMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Algebras

variable {Y' Y : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (H : ∀ b, IsHomotopyPullback (((pinnedMap ψ).app (op ⦋1⦌)).app b)
    (((marksLeg Y').app (op ⦋1⦌)).app b) (((marksLeg Y).app (op ⦋1⦌)).app b)
    (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app (op ⦋1⦌)).app b))

include hr' hr H in
/-- Classes of arrows between pinned edges of the source are the pairs of a class between the
images and a class between the marks. -/
theorem bijective_mapπ₀_pinnedEdges (x y : levelPoint (pinned Y') 1) :
    Function.Bijective fun c => (SSet.mapπ₀ (mapSpace.map ((pinnedMap ψ).app (op ⦋1⦌)) x y) c,
      SSet.mapπ₀ (mapSpace.map ((marksLeg Y').app (op ⦋1⦌)) x y) c) :=
  bijective_mapπ₀_pair (marksRowMap Y (op ⦋1⦌)) (isSegalSpace_pinned_row hr' _)
    (isSegalSpace_pinned_row hr _) (isSegalSpace_marksRow Y' _) (isSegalSpace_marksRow Y _)
    (isWeakEquivalence_marksRowMap Y _) H x y

include H in
/-- The map is an equivalence on the edges between any two marks. -/
theorem isEquivalence_homFunctor_pinnedMarkMap (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).IsEquivalence := by
  have hmarks : ∀ f g : MarkedArr (isMarked_pinned hr' hc') a b,
      marksOf f.edge = marksOf g.edge := fun f g =>
    (marksOf_edge hr' hc' f).trans (marksOf_edge hr' hc' g).symm
  have hd : ∀ (x y : levelPoint (pinned Y') 1)
      (d d' : SSet.π₀ (mapSpace (marksRow Y' (op ⦋1⦌))
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y))), d = d' := fun x y d d' =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (arrow_ext_of_discrete
      (marksRowMap Y' (op ⦋1⦌)) (isSegalSpace_marksRow Y' _)
      (isWeakEquivalence_marksRowMap Y' _) (a := (⟨_, _, d⟩ : HoArrow _)) (b := ⟨_, _, d'⟩)
      rfl rfl)).2)).2
  have : ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).Faithful :=
    ⟨fun {f g} c c' e => (bijective_mapπ₀_pinnedEdges hr' hr H (MarkedArr.edge f)
      (MarkedArr.edge g)).1 (Prod.ext e (hd _ _ _ _))⟩
  have : ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).Full := by
    refine ⟨fun {f g} k => ?_⟩
    obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace (marksRow Y' (op ⦋1⦌))
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge f))
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge g)))) := by
      rw [show ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge f)) =
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge g))
          from hmarks f g]
      exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
    obtain ⟨c, hc₁⟩ := (bijective_mapπ₀_pinnedEdges hr' hr H (MarkedArr.edge f)
      (MarkedArr.edge g)).2 (k, d)
    exact ⟨c, congrArg Prod.fst hc₁⟩
  have : ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).EssSurj := by
    refine ⟨fun g => ?_⟩
    obtain ⟨e, he, hm⟩ := exists_point_of_cover
      (fun l => ((isSegalSpace_pinned_row hr _).kanComplex_obj l))
      (fun l => (isSegalSpace_marksRow Y' (op ⦋1⦌)).kanComplex_obj l)
      (fun l => (isSegalSpace_marksRow Y (op ⦋1⦌)).kanComplex_obj l) H (MarkedArr.edge g)
      ![a.mark, b.mark] (congrArg SSet.π₀.mk ((marksOf_edge hr hc g).trans (funext fun v => by
        fin_cases v <;> rfl)))
    have hm' : marksOf e = ![a.mark, b.mark] := funext fun v => by
      have : SSet.KanComplex (discrete.obj (levelPoint Y' 0)) := discrete_kanComplex _
      obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj (levelPoint Y' 0))
        (π₀_mk_app_eq (vertexPower.π (op ⦋1⦌) (discrete.obj (levelPoint Y' 0)) v) hm)
      exact γ.src_eq.symm.trans γ.tgt_eq
    let E : MarkedArr (isMarked_pinned hr' hc') a b :=
      ⟨e, (marksOf_levelMap _ e _).trans (congrFun hm' 0),
        (marksOf_levelMap _ e _).trans (congrFun hm' 1)⟩
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (hZ := (isPinned_pinned hr hc).segal 1) (p := ⟨mapPoint (pinnedMap ψ) e⟩)
      (q := MarkedArr.point g) he
    exact ⟨E, ⟨isoOfCell (f := (pinnedMarkMap ψ hr' hc' hr hc).arr E) i⟩⟩
  exact {}

end CobordismGeneral.Algebras
