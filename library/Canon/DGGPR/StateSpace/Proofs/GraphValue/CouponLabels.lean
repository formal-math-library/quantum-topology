import Canon.DGGPR.StateSpace.Proofs.GraphValue.Words
import Canon.Lemmas.DGGPR.Bichrome.LabelledGraphs

/-!
# The coupons of a bichrome graph with a colour for every cycle

The coupons of a closed bichrome graph are labels with one new colour for each cycle: blue ones, the
legs of the coend and those of the end. Filling in labels for the new colours gives the coupons of
the labelled graphs.

## Main results

* `DGGPR.AreCycles.exists_cycleLabel`: the label of a coupon.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set CGP.Bridge
open Canon Canon.SlicedTangle Lyubashenko.Bichrome LatticeConjectures.Skein

universe w v u

noncomputable section

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {n : ℕ}
  {Z : Fin n → Set (ℝ × ℝ × ℝ)}

namespace AreCycles

variable (hZ : AreCycles G.figure Z) (X : Fin n → C)

open Classical in
/-- The colour of an edge, with the new colour `j` for red. -/
def newColour (j : Fin n) (c : BichromeColour C) : C ⊕ Fin n :=
  if c = red C then .inr j else .inl (c.obj ⟨𝟙_ C⟩)

omit [RigidCategory C] in
theorem newColour_red (j : Fin n) : newColour j (red C) = .inr j :=
  if_pos rfl

omit [RigidCategory C] in
theorem newColour_blue [Nontrivial C] (j : Fin n) (V : C) : newColour j (blue V) = .inl V :=
  if_neg (red_ne_blue V).symm

theorem baseEnds_colour {c : Fin G.graph.coupons} {top : Bool} {j : Fin n}
    (hj : ∀ (r : RedEdge G) e, (r.1, e) ∈ G.graph.legs c top → hZ.number r = j) :
    G.graph.baseEnds hZ.colour c top = ((G.graph.legs c top).map fun b =>
      (G.colouring.ribbon b.1, G.graph.upward b !top)).map (Prod.map (newColour j) _root_.id) := by
  rw [baseEnds, List.map_map]
  refine List.map_congr_left fun b hb => Prod.ext ?_ rfl
  show hZ.colour b.1 = newColour j (G.colouring.ribbon b.1)
  unfold colour newColour
  split_ifs with h
  · rw [hj ⟨b.1, h⟩ b.2 hb]
  · rfl

theorem baseEnds_labelColouring (hG : IsBichrome i G) (c : Fin G.graph.coupons) (top : Bool) :
    G.graph.baseEnds (hZ.labelColouring X hG).ribbon c top =
      (G.graph.baseEnds hZ.colour c top).map (Prod.map (Sum.elim _root_.id X) _root_.id) := by
  rw [baseEnds, baseEnds, List.map_map]
  exact List.map_congr_left fun b _ => Prod.ext (hZ.ribbon_labelColouring X hG b.1) rfl

theorem colour_blue [Nontrivial C] {r : Fin G.graph.ribbons} {V : C}
    (h : G.colouring.ribbon r = blue V) : hZ.colour r = .inl V := by
  rw [colour, dif_neg fun h' => red_ne_blue V (h'.symm.trans h), h]
  rfl

section Labels

variable [BraidedCategory C] [Canon.RibbonCategory C] [Nontrivial C]

omit [Nontrivial C] in
/-- The label of a coupon with given ends. -/
theorem labelling_lab_eq_mk {Γ : RibbonGraphB} {K : Γ.Colouring C} {c : Fin Γ.coupons}
    {s t : List (TangleEnd C)} {f : RibbonGraphB.tensorList (s.map (endObject _root_.id)) ⟶
      RibbonGraphB.tensorList (t.map (endObject _root_.id))}
    (hs : Γ.baseEnds K.ribbon c false = s) (ht : Γ.baseEnds K.ribbon c true = t)
    (hf : Arrow.mk (K.coupon c) = Arrow.mk f) : ((idTransfer C).labelling K).lab c =
      CouponLabel.mk (Coupon := CouponColour C) s t
        ((endsTensorIso s).inv ≫ f ≫ (endsTensorIso t).hom) := by
  refine ((idTransfer C).boxLabel_eq (hX := Γ.baseColour_eq K.ribbon c false)
    (hY := Γ.baseColour_eq K.ribbon c true) (hX' := rfl) (hY' := rfl) hs ht hf).trans ?_
  refine (translateCoupon_idTransfer _).trans ?_
  simp

/-- The label of a coupon with the colours of the cycles. -/
theorem exists_cycleLabel (hG : IsBichrome i G) (c : Fin G.graph.coupons) :
    ∃ l : CouponLabel (C ⊕ Fin n) (CycleBox F n),
      l.bottom = G.graph.baseEnds hZ.colour c false ∧ l.top = G.graph.baseEnds hZ.colour c true ∧
      ∀ X : Fin n → C, l.mapColours (Sum.elim _root_.id X) (fillBox i X) =
        ((idTransfer C).labelling (hZ.labelColouring X hG)).lab c := by
  rcases hG.coupon c with ⟨hb, f, hf⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · set K := fun X : Fin n → C => (hZ.labelColouring X hG)
    set a := ((idTransfer C).labelling (K fun _ => 𝟙_ C)).lab c
    have hends : ∀ X top, G.graph.baseEnds hZ.colour c top =
        (G.graph.baseEnds (K X).ribbon c top).map (Prod.map Sum.inl _root_.id) := fun X top => by
      rw [baseEnds, baseEnds, List.map_map]
      refine List.map_congr_left fun b hb' => Prod.ext ?_ rfl
      obtain ⟨V, hV⟩ := hb top b hb'
      refine Eq.trans ?_ (congrArg Sum.inl (hZ.ribbon_labelColouring X hG b.1)).symm
      rw [hZ.colour_blue hV]
      rfl
    refine ⟨CouponLabel.mk _ _ (.blue (liftLabel n a).box), ?_, ?_, fun X =>
      (mapColours_liftLabel X a).trans ((idTransfer C).labelling_lab_eq _ _ (fun top => ?_) ?_)⟩
    · exact (congrArg (List.map _) (((idTransfer C).labelling (K fun _ => 𝟙_ C)).bottom_eq c)).trans
        (hends _ false).symm
    · exact (congrArg (List.map _) (((idTransfer C).labelling (K fun _ => 𝟙_ C)).top_eq c)).trans
        (hends _ true).symm
    · exact List.map_injective_iff.2 (Sum.inl_injective.prodMap Function.injective_id)
        ((hends _ top).symm.trans (hends X top))
    · obtain ⟨Y, -, h⟩ := hZ.exists_arrow_labelColouring (fun _ => 𝟙_ C) hG c
      obtain ⟨Y', -, h'⟩ := hZ.exists_arrow_labelColouring X hG c
      exact h.trans (((hf _).trans (hf _).symm).trans h'.symm)
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 (h1.symm ▸ List.mem_cons_self)
    set j := hZ.number ⟨b.1, congrArg Prod.fst h⟩
    have hj : ∀ top (r : RedEdge G) e, (r.1, e) ∈ G.graph.legs c top → hZ.number r = j :=
      fun top r e hr => hZ.number_eq_of_legs hr hb
    have e1 := (hZ.baseEnds_colour (hj false)).trans (congrArg (List.map _) h1)
    have e2 := (hZ.baseEnds_colour (hj true)).trans (congrArg (List.map _) h2)
    simp only [List.map_cons, List.map_nil, Prod.map, newColour_blue, newColour_red] at e1 e2
    refine ⟨CouponLabel.mk _ _ (.coend j), e1.symm, e2.symm, fun X => Eq.symm ?_⟩
    refine (labelling_lab_eq_mk (s := [(X j, false), (X j, true)]) (t := [(F, true)])
      (f := TensorCat.toRightCoendLeg i (X j))
      ((hZ.baseEnds_labelColouring X hG c false).trans (congrArg (List.map _) e1))
      ((hZ.baseEnds_labelColouring X hG c true).trans (congrArg (List.map _) e2)) ?_).trans rfl
    obtain ⟨Y, hY, h'⟩ := hZ.exists_arrow_labelColouring X hG c
    rw [h', hY ⟨b.1, congrArg Prod.fst h⟩ _ b.2 hb]
    exact congrArg (fun f : Arrow (BichromeColour C) => Arrow.mk (f.hom.app ⟨X j⟩)) h3
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 (h2.symm ▸ List.mem_cons_self)
    set j := hZ.number ⟨b.1, congrArg Prod.fst h⟩
    have hj : ∀ top (r : RedEdge G) e, (r.1, e) ∈ G.graph.legs c top → hZ.number r = j :=
      fun top r e hr => hZ.number_eq_of_legs hr hb
    have e1 := (hZ.baseEnds_colour (hj false)).trans (congrArg (List.map _) h1)
    have e2 := (hZ.baseEnds_colour (hj true)).trans (congrArg (List.map _) h2)
    simp only [List.map_cons, List.map_nil, Prod.map, newColour_blue, newColour_red] at e1 e2
    refine ⟨CouponLabel.mk _ _ (.endLeg j), e1.symm, e2.symm, fun X => Eq.symm ?_⟩
    refine (labelling_lab_eq_mk (s := [((Fᘁ : C), true)]) (t := [(X j, true), (X j, false)])
      (f := endLeg i (X j))
      ((hZ.baseEnds_labelColouring X hG c false).trans (congrArg (List.map _) e1))
      ((hZ.baseEnds_labelColouring X hG c true).trans (congrArg (List.map _) e2)) ?_).trans rfl
    obtain ⟨Y, hY, h'⟩ := hZ.exists_arrow_labelColouring X hG c
    rw [h', hY ⟨b.1, congrArg Prod.fst h⟩ _ b.2 hb]
    exact congrArg (fun f : Arrow (BichromeColour C) => Arrow.mk (f.hom.app ⟨X j⟩)) h3

end Labels

end AreCycles

end DGGPR
