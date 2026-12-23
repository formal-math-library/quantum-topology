import Canon.Bridge.Proofs.CGP.RecolourLoops
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours

/-!
# A surgery presentation as the rest with loops

The graph in space of a surgery presentation is isotopic to the graph of its rest with the framed
link of its annuli added as loops, for colours in any rigid category.

## Main definitions

* `RibbonGraphB.Colouring.labelling`: the colours of a colouring as labels of lines of ends.
* `RibbonGraphB.Diagram.Realisation.spaceGraph`: the graph in space of a closed diagram.

## Main results

* `CGP.IsSurgeryPresentation.isIsotopic_withLoops`
-/

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace RibbonGraphB

open RibbonSkein.OtherBridge (lineObj lineObjIso)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of the line of ends at a base of a coupon is the object carried by the base. -/
theorem lineObj_legs (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) :
    lineObj ((Γ.legs c top).map fun b => (col b.1, Γ.upward b !top)) =
      Γ.baseColour col c top := by
  rw [lineObj, baseColour, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour]
  cases Γ.upward b !top <;> rfl

/-- The colours of a colouring, as labels for the lines of ends of its coupons. -/
def Colouring.labelling {Γ : RibbonGraphB} (K : Γ.Colouring C) :
    Γ.Labelling C (Canon.CouponColour C) where
  col := K.ribbon
  lab c := Canon.CouponLabel.mk ((Γ.legs c false).map fun b => (K.ribbon b.1, Γ.upward b true))
    ((Γ.legs c true).map fun b => (K.ribbon b.1, Γ.upward b false))
    ((lineObjIso _).inv ≫ eqToHom (Γ.lineObj_legs K.ribbon c false) ≫ K.coupon c ≫
      eqToHom (Γ.lineObj_legs K.ribbon c true).symm ≫ (lineObjIso _).hom)
  bottom_eq _ := rfl
  top_eq _ := rfl

/-- Coupons with the same ends and the same arrow have the same label. -/
theorem Colouring.labelling_lab_eq {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C) (K' : Γ'.Colouring C)
    (c : Fin Γ.coupons) (c' : Fin Γ'.coupons)
    (he : ∀ top, (Γ.legs c top).map (fun b => (K.ribbon b.1, Γ.upward b !top)) =
      (Γ'.legs c' top).map fun b => (K'.ribbon b.1, Γ'.upward b !top))
    (hf : Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c')) :
    K.labelling.lab c = K'.labelling.lab c' := by
  have key : ∀ (s t s' t' : List (Canon.TangleEnd C)) (X Y X' Y' : C) (g : X ⟶ Y) (g' : X' ⟶ Y')
      (hX : lineObj s = X) (hY : Y = lineObj t) (hX' : lineObj s' = X') (hY' : Y' = lineObj t'),
      s = s' → t = t' → Arrow.mk g = Arrow.mk g' →
      Canon.CouponLabel.mk (Coupon := Canon.CouponColour C) s t
          ((lineObjIso s).inv ≫ eqToHom hX ≫ g ≫ eqToHom hY ≫ (lineObjIso t).hom) =
        Canon.CouponLabel.mk (Coupon := Canon.CouponColour C) s' t'
          ((lineObjIso s').inv ≫ eqToHom hX' ≫ g' ≫ eqToHom hY' ≫ (lineObjIso t').hom) := by
    intro s t s' t' X Y X' Y' g g' hX hY hX' hY' hs ht h
    subst hs ht hX hY hX' hY'
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff g g').1 h
    obtain rfl : g = g' := by simpa using h
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (he false) (he true) hf

namespace Diagram.Realisation

/-- The closed graph in space of a closed diagram in normal form, with its own colours. -/
def spaceGraph {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (R : D.Realisation) :
    Canon.Skein.RibbonLevel.ClosedGraph C :=
  R.embedded D.colourLabelling isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty

end Diagram.Realisation

end RibbonGraphB

namespace CGP.IsSurgeryPresentation

open Lyubashenko RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : InManifold C o}

/-- **The graph of a presentation is that of the rest with the annuli as loops.** -/
theorem isIsotopic_withLoops (h : CGP.IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation)
    (RG : G.Realisation) {X : Fin n → C} (hX : ∀ i, G.colouring.ribbon (κ i) = X i) :
    RG.spaceGraph.IsIsotopic (Canon.RibbonValue.withLoops (restGraph h R)
      (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink X
      (disjoint_framedLink_restGraph h R)) := by
  have hann : ∀ i, G.graph.annular (κ i) = true := fun i => (h.2.2.1 i).1
  let R₀ : h.rest.Realisation := RG.withoutAnnuli h.annular_of_mem
  have hcol : G.annuliColours κ X = G.colouring.ribbon := funext fun r => by
    by_cases hr : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := hr
      exact (G.annuliColours_apply h.2.1 X i).trans (hX i).symm
    · push Not at hr
      exact G.annuliColours_of_ne X hr
  have hfig : G.figure = (G.recolourAnnuli hann X).figure := by
    refine Prod.ext ?_ (G.figure_recolourAnnuli h.2.1 hann X).1.symm
    show {z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (_, _, _, _)} =
      {z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (_, _, _, G.annuliColours κ X r)}
    rw [hcol]
    rfl
  have ho : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3) Skein.ofCoords3 p :=
    preserves_ofCoords3
  have s2 := Diagram.Realisation.isIsotopic_of_figure_eq (Lab := fun K => K.labelling) (F := id)
    isEmbeddingOn_ofCoords3 ho (fun _ _ => rfl) (fun K K' c c' => K.labelling_lab_eq K' c c') RG
    (RG.recolourAnnuli hann X) hfig
  have hd : Disjoint ((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph
        (Coupon := Canon.CouponColour C) X).1.image (restGraph h R).1.image := by
    erw [Canon.FramedLink.image_toRibbonGraph]
    exact disjoint_framedLink_restGraph h R
  have hd₀ : Disjoint ((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph
        (Coupon := Canon.CouponColour C) X).1.image (restGraph h R₀).1.image := by
    rw [image_restGraph h R₀, ← image_restGraph h R]
    exact hd
  have s3 := RG.isCarriedBy_withLoops (Lab := fun K => K.labelling) (F := id) (fun _ _ => rfl)
    (fun K K' c c' => K.labelling_lab_eq K' c c') h.2.1 hann (fun i => (h.2.2.1 i).2.1) X hd₀
  have hc : Canon.EmbeddedRibbonGraph.IsCarriedBy id (restGraph h R₀).1 (restGraph h R).1 :=
    Diagram.Realisation.isCarriedBy_of_image_eq (D := h.rest) (D' := h.rest) id
      (fun _ => rfl) (fun _ => rfl) (fun c c' => Colouring.labelling_lab_eq _ _ c c') R₀ R
      isEmbeddingOn_ofCoords3 (subset_univ _) _ (fun p _ => ho p) isEmbeddingOn_ofCoords3
      (subset_univ _) _ (fun p _ => ho p) rfl
  have s4 := (Canon.EmbeddedRibbonGraph.isCarriedBy_id _).union hc hd₀ hd
  refine Relation.EqvGen.trans _ _ _ s2 (Relation.EqvGen.trans _
    ⟨((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph (Coupon := Canon.CouponColour C)
      X).1.union (restGraph h R₀).1 hd₀, ?_⟩ _ s3.isIsotopic s4.isIsotopic)
  show _ + _ = 0
  rw [((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph (Coupon := Canon.CouponColour C) X).2,
    (restGraph h R₀).2]

end CGP.IsSurgeryPresentation

end
