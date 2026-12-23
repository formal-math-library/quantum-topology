import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Erase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# A component coloured by the unit

The value of a framed link with a component in a colour isomorphic to the unit is the value of the
link without that component: in a drawing the component may be erased.

## Main results

* `Canon.RibbonValue.value_substitute_eq_eval`
* `Canon.RibbonValue.value_loops_of_iso_unit`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open EmbeddedRibbonGraph Skein Skein.RibbonLevel SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

omit [Preadditive C] [BraidedCategory C] [RibbonCategory C] in
/-- Colours on the coupons of a graph without coupons. -/
abbrev noBox {κ : Type} (c : κ → C) {s t : List (TangleEnd κ)} (b : NoCoupon κ s t) :
    CouponColour C (s.map (Prod.map c _root_.id)) (t.map (Prod.map c _root_.id)) :=
  b.elim

/-- The value of a labelled graph in given colours is the evaluation of a drawing of it. -/
theorem value_substitute_eq_eval {κ : Type} {G T : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))} {d : SlicedTangle κ (NoCoupon κ) [] []}
    (hiso : G.IsIsotopic T) (hd : IsDrawing (RibbonPicture.ofGraph T.1) d) (c : κ → C) :
    value k (G.substitute c (noBox c)) =
      endScalar k (X := 𝟙_ C) (d.eval c (noCouponMap c)) := by
  have hd' : IsDrawing (RibbonPicture.ofGraph (T.substitute c (noBox c)).1)
      (d.mapColours c (noBox c)) := by
    rw [RibbonPicture.ofGraph_substitute]
    exact hd.mapColours
  rw [value_eq_of_isDrawing hiso.substitute hd', diagramValue]
  refine congrArg (endScalar k) ?_
  have hmap := evalPath_mapColours (F := _root_.id (α := C)) (σ := c)
    (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) (noBox c) d.isPath
  rw [show pullCoupon (_root_.id (α := C)) c (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) (noBox c) =
    noCouponMap c from funext fun _ => funext fun _ => funext fun b => b.elim] at hmap
  refine (Eq.trans hmap ?_).symm
  erw [Category.id_comp, Category.comp_id]
  rfl

open scoped Classical in
/-- **A component in a colour of the unit changes nothing.** -/
theorem value_loops_of_iso_unit {L L' : SpatialFramedLink} (i : Fin L.numComponents)
    (e : Fin L'.numComponents ≃ {l : Fin L.numComponents // l ≠ i})
    (hb : ∀ j, L'.toFramedLink.band j = L.toFramedLink.band (e j).1)
    (c : Fin L.numComponents → C) (hi : c i ≅ 𝟙_ C) :
    value k (withLoops (emptyGraph C) L.toFramedLink c (disjoint_emptyGraph _)) =
      value k (withLoops (emptyGraph C) L'.toFramedLink (fun j => c (e j).1)
        (disjoint_emptyGraph _)) := by
  let G₀ := L.toFramedLink.toRibbonGraph (Coupon := NoCoupon (Fin L.numComponents)) _root_.id
  obtain ⟨T, d, hiso, hdraw, hflat, hq⟩ := RibbonTangle.exists_isIsotopic_isDrawing G₀
  obtain ⟨-, eE, -⟩ := hiso.exists_strandEquiv
  have hedge : ∀ l, T.1.edgeColour l ≠ i := fun l => by
    obtain ⟨z, -⟩ := eE.surjective l
    exact z.elim0
  have hav : CouponsAvoid i d.slices := fun _ _ _ _ box _ => box.elim
  have herase := hdraw.eraseColour T.2 hflat hq hedge hav
  have hkept : ((G₀.eraseColour i).substitute c (noBox c)).IsIsotopic
      (withLoops (emptyGraph C) L'.toFramedLink (fun j => c (e j).1) (disjoint_emptyGraph _)) := by
    refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨((G₀.1.keptLoops i).trans e.symm).trans
        (finCongr (show L'.numComponents = L'.numComponents + 0 from rfl)),
        Equiv.refl _, Equiv.refl _,
        fun l => ?_, fun l => l.elim0, fun l => l.elim0, fun l t => ?_, fun l => l.elim0,
        fun l => l.elim0⟩)
    · show Fin.append (fun j => c (e j).1) _ (Fin.castAdd 0 (e.symm (G₀.1.keptLoops i l))) =
        c (G₀.1.keptLoops i l).1
      exact (Fin.append_left _ _ _).trans (congrArg (fun x => c x.1) (e.apply_symm_apply _))
    · show Fin.append L'.toFramedLink.band _
          (Fin.castAdd 0 (e.symm (G₀.1.keptLoops i l))) t =
        L.toFramedLink.band (G₀.1.keptLoops i l).1 t
      exact ((congrFun (Fin.append_left _ _ _) t).trans (congrFun (hb _) t)).trans
        (congrArg (fun x => L.toFramedLink.band x.1 t) (e.apply_symm_apply _))
  rw [value_eq_of_isIsotopic
      (Relation.EqvGen.symm _ _ (substitute_loops_isIsotopic L.toFramedLink c (noBox c))),
    ← value_eq_of_isIsotopic hkept]
  refine (value_substitute_eq_eval hiso hdraw c).trans
    (Eq.trans ?_ (value_substitute_eq_eval (hiso.eraseColour i) herase c).symm)
  refine congrArg (endScalar k) ?_
  have h := evalPath_erase (F := c) (δ := i) hi (noCouponMap c) d.isPath hav
    (SlicedTangle.IsPath.erase d.isPath hav) .nil .nil
  exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)

end Canon.RibbonValue

end
