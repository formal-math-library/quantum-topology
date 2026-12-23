import Canon.Bridge.Proofs.CGP.State.Johnson.MarkLift
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Constant
import Canon.DGGPR.StateSpace.Proofs.GraphValue.CouponLabels
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Coupons

/-!
# Drawings of closed bichrome graphs

A closed bichrome graph is drawn with a colour of its own at each red edge. When the word of the
drawing is opened at one red edge of each cycle, every new colour is that of one cycle.

## Main results

* `DGGPR.AreCycles.exists_edgeLabelling`: the labels of the coupons.
* `DGGPR.AreCycles.isCycleWord_of_equivalent`: every new colour of the word is that of one cycle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Canon Canon.SlicedTangle Lyubashenko Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace RibbonGraphB.Labelling

variable {Γ : RibbonGraphB} {κ κ' : Type*}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} (Λ : Γ.Labelling κ Coupon)
  {col : Fin Γ.ribbons → κ'} {f : κ' → κ} (h : ∀ r, f (col r) = Λ.col r)

/-- Colours of the ribbons that give the colours of a labelling by `f`, with its coupons. -/
def refine : Γ.Labelling κ' fun s t =>
    Coupon (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)) where
  col := col
  lab c := ⟨Γ.baseEnds col c false, Γ.baseEnds col c true, (Λ.lab c).transportBox
    (by rw [Λ.bottom_eq, baseEnds, List.map_map]; exact List.map_congr_left fun b _ => by simp [h])
    (by rw [Λ.top_eq, baseEnds, List.map_map]; exact List.map_congr_left fun b _ => by simp [h])⟩
  bottom_eq _ := rfl
  top_eq _ := rfl

theorem mapColours_refine (c : Fin Γ.coupons) :
    ((Λ.refine h).lab c).mapColours (Coupon' := Coupon) f (fun {_ _} b => b) = Λ.lab c :=
  CouponLabel.mk_transportBox _ _ _

end RibbonGraphB.Labelling

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

variable {m : ℕ} (e : RedEdge G ≃ Fin m)

open Classical in
/-- The colours of the edges, with a new colour for each red edge. -/
def edgeColour (r : Fin G.graph.ribbons) : C ⊕ Fin m :=
  if h : G.colouring.ribbon r = red C then .inr (e ⟨r, h⟩)
  else .inl ((G.colouring.ribbon r).obj ⟨𝟙_ C⟩)

theorem edgeColour_red (r : RedEdge G) : edgeColour e r = .inr (e r) :=
  dif_pos r.2

theorem edgeColour_blue [Nontrivial C] {r : Fin G.graph.ribbons} {V : C}
    (h : G.colouring.ribbon r = blue V) : edgeColour e r = .inl V := by
  rw [edgeColour, dif_neg fun h' => red_ne_blue V (h'.symm.trans h), h]
  rfl

theorem eq_of_edgeColour {r : Fin G.graph.ribbons} {a : Fin m} (h : edgeColour e r = .inr a) :
    r = e.symm a := by
  unfold edgeColour at h
  split_ifs at h
  rw [← Sum.inr.inj h, e.symm_apply_apply]

namespace AreCycles

variable {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z)

/-- The cycles of the red edges. -/
abbrev cycleOf (a : Fin m) : Fin n :=
  hZ.number (e.symm a)

theorem ribbonToCycle_edgeColour (r : Fin G.graph.ribbons) :
    ribbonToCycle C (hZ.cycleOf e) (edgeColour e r) = hZ.colour r := by
  unfold edgeColour colour
  split_ifs <;> simp [cycleOf]

/-- The coupons have labels with a new colour for each red edge. -/
theorem exists_edgeLabelling [Nontrivial C] [BraidedCategory C] [Canon.RibbonCategory C]
    (hG : IsBichrome i G) :
    ∃ Λ : G.graph.Labelling (C ⊕ Fin m) (RibbonBox F (hZ.cycleOf e)), Λ.col = edgeColour e ∧
      ∀ c X, ((Λ.lab c).mapColours (ribbonToCycle C (hZ.cycleOf e))
        (Coupon' := CycleBox F n) (fun {_ _} f => f)).mapColours (Sum.elim _root_.id X)
          (fillBox i X) = ((idTransfer C).labelling (hZ.labelColouring X hG)).lab c := by
  choose lab hb ht hlab using hZ.exists_cycleLabel hG
  let Λ : G.graph.Labelling (C ⊕ Fin n) (CycleBox F n) := ⟨hZ.colour, lab, hb, ht⟩
  exact ⟨Λ.refine (hZ.ribbonToCycle_edgeColour e), rfl, fun c X =>
    (congrArg _ (Λ.mapColours_refine (hZ.ribbonToCycle_edgeColour e) c)).trans (hlab c X)⟩

/-- **Every new colour of an opened word is that of one cycle**, when each red edge has a colour of
its own in the drawing. -/
theorem isCycleWord_of_equivalent
    {Λ : G.graph.Labelling (C ⊕ Fin m) (RibbonBox F (hZ.cycleOf e))} (hΛ : Λ.col = edgeColour e)
    (R : G.Realisation) {S : ClosedEmbeddedRibbonGraph (C ⊕ Fin m) (RibbonBox F (hZ.cycleOf e))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hiso : ClosedEmbeddedRibbonGraph.IsIsotopic
      (R.embedded Λ isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty) S)
    {d : SlicedTangle (C ⊕ Fin m) (RibbonBox F (hZ.cycleOf e)) [] []}
    (hdraw : Skein.IsDrawing (Skein.RibbonPicture.ofGraph S.1) d)
    {ρ : Fin n → Fin m} (hρ : ∀ j, hZ.cycleOf e (ρ j) = j) {V : C}
    (W : SlicedTangle (C ⊕ Fin m) (RibbonBox F (hZ.cycleOf e)) (ribbonLine C ρ V) [(.inl V, true)])
    (hWd : Equivalent (SlicedTangle.closeUp
      ⟨pairCups (List.ofFn fun j => (Sum.inr (ρ j) : C ⊕ Fin m)) [(.inl V, true)] ++ W.slices,
        (isPath_pairCups _ _).append W.isPath⟩) d) : IsCycleWord V (toCycles hρ W) := by
  obtain ⟨T, hT⟩ := Skein.RibbonLevel.exists_graph_isDrawing (SlicedTangle.closeUp
    ⟨pairCups (List.ofFn fun j => (Sum.inr (ρ j) : C ⊕ Fin m)) [(.inl V, true)] ++ W.slices,
      (isPath_pairCups _ _).append W.isPath⟩)
  refine isCycleWord_toCycles hρ W hT ?_ fun β hβ a a' haa' => ?_
  · obtain ⟨eL, eE, he⟩ := hiso.exists_strandEquiv
    obtain ⟨eL', eE', he'⟩ :=
      exists_strandEquiv_of_equivalent (Relation.EqvGen.symm _ _ hWd) hdraw hT
    let ψ := R.strandEquiv Λ isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty
    have key : ∀ a x, T.1.strandColour x = .inr a →
        x = Equiv.sumCongr eL' eE' (Equiv.sumCongr eL eE (ψ.symm (e.symm a).1)) := by
      intro a x hx
      obtain ⟨x, rfl⟩ := (Equiv.sumCongr eL' eE').surjective x
      obtain ⟨x, rfl⟩ := (Equiv.sumCongr eL eE).surjective x
      rw [he', he] at hx
      rw [← eq_of_edgeColour e (r := ψ x)
        ((congrFun hΛ _).symm.trans ((R.strandColour_embedded ..).symm.trans hx)),
        ψ.symm_apply_apply]
    exact fun a x x' hx hx' => (key a x hx).trans (key a x' hx').symm
  · have h := hZ.eq_of_forall_legs (β := fun r => β (e r)) (j := hZ.cycleOf e a) (r := e.symm a)
      (r' := e.symm a') ?_ (hZ.redPiece_subset_iff.2 rfl) (hZ.redPiece_subset_iff.2 haa'.symm)
    · simpa using h
    · intro c top top' b b' r r' hr hr'
      obtain ⟨x, hx, s, t, box, hgen, hs, ht⟩ := Skein.IsDrawing.exists_couponLabel hiso hdraw
        (fun l => l.bottom = G.graph.baseEnds Λ.col c false ∧
          l.top = G.graph.baseEnds Λ.col c true) (j := c) ⟨Λ.bottom_eq c, Λ.top_eq c⟩
      obtain ⟨y, hy, hbox⟩ := (exists_hasCoupon_iff_of_equivalent (fun s t _ =>
        s = G.graph.baseEnds Λ.col c false ∧ t = G.graph.baseEnds Λ.col c true) hWd).2
          ⟨x, hx, by rw [hgen]; exact ⟨hs, ht⟩⟩
      obtain ⟨z, hz, hgen'⟩ : ∃ z ∈ W.slices, z.gen = y.gen := by
        simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight,
          ofGenerator, List.mem_append, List.mem_singleton, List.mem_map] at hy
        rcases hy with rfl | ⟨z, hz | hz, rfl⟩ | rfl
        · exact hbox.elim
        · obtain ⟨c', -, h⟩ := mem_pairCups hz
          exact absurd hbox (by simp [h, Slice.whisker, Generator.HasCoupon])
        · exact ⟨z, hz, rfl⟩
        · exact hbox.elim
      rw [← hgen'] at hbox
      obtain ⟨l, g, r₁⟩ := z
      cases g with
      | @coupon s' t' box' =>
        obtain ⟨rfl, rfl⟩ := hbox
        have hmem : ∀ {r : RedEdge G} {b top : Bool}, (r.1, b) ∈ G.graph.legs c top →
            Sum.inr (e r) ∈ (G.graph.baseEnds Λ.col c false ++ G.graph.baseEnds Λ.col c true).map
              Prod.fst := fun {r b top} hr => by
          have h : (Λ.col r.1, G.graph.upward (r.1, b) !top) ∈ G.graph.baseEnds Λ.col c top :=
            List.mem_map_of_mem (f := fun b => (Λ.col b.1, G.graph.upward b !top)) hr
          have h' : (Λ.col r.1, G.graph.upward (r.1, b) !top) ∈
              G.graph.baseEnds Λ.col c false ++ G.graph.baseEnds Λ.col c true := by
            cases top
            exacts [List.mem_append_left _ h, List.mem_append_right _ h]
          exact (congrFun hΛ _).trans (edgeColour_red e r) ▸ List.mem_map_of_mem (f := Prod.fst) h'
        exact hβ _ hz _ _ box' rfl _ _ (hmem hr) (hmem hr')
      | _ => exact hbox.elim

end AreCycles

end DGGPR

end
