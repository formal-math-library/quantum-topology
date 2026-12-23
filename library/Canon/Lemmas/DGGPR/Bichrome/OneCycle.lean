import Canon.Lemmas.DGGPR.Bichrome.Basic
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Shade
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# Bichrome graphs with one red cycle

Being bichrome is read off the figure of a ribbon graph. A graph with one red cycle is labelled by
changing the colours.

## Main results

* `DGGPR.isBichrome_of_figure_eq`: being bichrome is read off the figure.
* `DGGPR.isLabelled_redPart`: graphs with one red cycle are labelled by changing the colours.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)} {D D' : Diagram A B}

/-! ### Figures -/

/-- The edges at a coupon are read off the figure. -/
theorem isCoupon_couponEquiv_iff (h : D.figure = D'.figure) {c : Fin D.graph.coupons}
    {l l' : List (BichromeColour C × Bool)} {f : Arrow (BichromeColour C)} :
    IsCoupon D' (Diagram.couponEquiv h c) l l' f ↔ IsCoupon D c l l' f := by
  have key : ∀ top below, (D'.graph.legs (Diagram.couponEquiv h c) top).map
      (fun b => (D'.colouring.ribbon b.1, D'.graph.upward b below)) =
        (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b below) := by
    intro top below
    rw [Diagram.legs_couponEquiv, List.map_map]
    refine List.map_congr_left fun b hb => ?_
    exact Prod.ext (Diagram.ribbon_ribbonEquiv h b.1)
      (Diagram.upward_baseMap h (D.annular_eq_false_of_mem_legs hb) below)
  rw [IsCoupon, IsCoupon, key, key, Diagram.arrow_couponEquiv]

/-- **Being bichrome is read off the figure** of a ribbon graph. -/
theorem isBichrome_of_figure_eq (h : D.figure = D'.figure) (hD : IsBichrome i D) :
    IsBichrome i D' where
  ribbon r := by
    rw [← (Diagram.ribbonEquiv h).apply_symm_apply r, Diagram.ribbon_ribbonEquiv]
    exact hD.ribbon _
  boundary b hb := by
    obtain ⟨V, hV⟩ := hD.boundary _ ((Diagram.isFree_baseMap h.symm b).2 hb)
    exact ⟨V, (Diagram.ribbon_ribbonEquiv h.symm b.1).symm.trans hV⟩
  coupon c := by
    obtain ⟨c, rfl⟩ := (Diagram.couponEquiv h).surjective c
    simp only [isCoupon_couponEquiv_iff]
    refine (hD.coupon c).imp_left fun ⟨h1, f, hf⟩ => ⟨fun top b hb => ?_, f, fun X => ?_⟩
    · rw [Diagram.legs_couponEquiv] at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨V, hV⟩ := h1 top b' hb'
      exact ⟨V, (Diagram.ribbon_ribbonEquiv h b'.1).trans hV⟩
    · rw [← hf X]
      exact congrArg (fun f : Arrow (BichromeColour C) => Arrow.mk (f.hom.app X))
        (Diagram.arrow_couponEquiv h c)

/-! ### One red cycle -/

/-- The red part is connected if the red edges are. -/
theorem isPathConnected_redPart (h : IsPathConnected (shade (red C) ∅ D.figure)) :
    IsPathConnected (redPart D.figure) := by
  have h0 : shade (red C) ∅ D.figure ⊆ redPart D.figure := by
    rintro p (⟨z, hz, hr, rfl⟩ | ⟨_, _, hw, _⟩)
    exacts [⟨z, hz, hr, .inl rfl⟩, hw.elim]
  obtain ⟨x, hx, h⟩ := h
  refine ⟨x, h0 hx, ?_⟩
  rintro p ⟨z, hz, hr, rfl | ⟨w, hw, hzw, hp⟩⟩
  · exact (h (.inl ⟨z, hz, hr, rfl⟩)).mono h0
  · refine ((h (.inl ⟨z, hz, hr, rfl⟩)).mono h0).trans ?_
    have h1 : IsPathConnected (range w.1) := by
      obtain ⟨c, rfl⟩ := hw
      rw [show range (unitSquare.domRestrict (D.plaque c)) = D.plaque c '' unitSquare from
        range_domRestrict _ _]
      exact (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPathConnected
        ⟨(0, 0), by simp⟩).image (D.plaque_contDiff c).continuous
    exact (h1.joinedIn _ hzw _ hp).mono fun q hq => ⟨z, hz, hr, .inr ⟨w, hw, hzw, hq⟩⟩

/-- A connected red part is the only red cycle. -/
theorem areCycles_redPart (h : _root_.IsConnected (redPart D.figure)) :
    AreCycles D.figure fun _ : Fin 1 => redPart D.figure := by
  refine ⟨Function.injective_of_subsingleton _, ?_⟩
  rw [range_const, image_congr fun x hx => h.isPreconnected.connectedComponentIn hx,
    h.nonempty.image_const]

/-- **A bichrome graph with one red cycle is labelled by changing the colours.** -/
theorem isLabelled_redPart (hD : IsBichrome i D) (X : C) {A' B' : Boundary C} {D' : Diagram A' B'}
    (h : D'.figure = recolour (fun c : BichromeColour C => c.obj ⟨X⟩)
      (fun f => Arrow.mk (f.hom.app ⟨X⟩)) D.figure) :
    IsLabelled D.figure (fun _ : Fin 1 => redPart D.figure) (fun _ => X) D'.figure := by
  have key : ∀ (c : Fin D.graph.coupons) (Y : C),
      (∀ q : unitSquare, D.plaque c q ∈ redPart D.figure → Y = X) →
        Arrow.mk ((D.colouring.coupon c).app ⟨Y⟩) = Arrow.mk ((D.colouring.coupon c).app ⟨X⟩) := by
    intro c Y hY
    have hred : ∀ top b, b ∈ D.graph.legs c top → D.colouring.ribbon b.1 = red C → Y = X := by
      rintro top ⟨r, e⟩ hb hr
      obtain ⟨x, hx, hleg, -⟩ := D.exists_isLegAt hb
      exact hY ⟨_, Diagram.mem_unitSquare_level hx top⟩ ⟨_, ⟨r, level e, Diagram.level_mem e, 1,
        one_pos, 1, one_pos, 0, rfl⟩, hr, .inl hleg⟩
    rcases hD.coupon c with ⟨-, f, hf⟩ | ⟨h1, -, -⟩ | ⟨-, h1, -⟩
    · exact (hf _).trans (hf _).symm
    all_goals
      obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h1.symm ▸ List.mem_cons_self)
      rw [hred _ b hb (congrArg Prod.fst h2)]
  constructor <;> rw [h] <;> ext w
  · constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.2.2, X, hz, fun _ _ => rfl, rfl⟩
    · obtain ⟨p, τ, ν, W⟩ := w
      rintro ⟨c, Y, hz, hY, rfl⟩
      refine ⟨_, hz, ?_⟩
      obtain ⟨r, s, hs, a, ha, b, hb, e, hz'⟩ := hz
      obtain rfl : c = D.colouring.ribbon r := congrArg (fun z => z.2.2.2) hz'
      rcases hD.ribbon r with hr | ⟨V, hV⟩
      · obtain rfl : Y = X := hY 0 ⟨_, ⟨r, s, hs, a, ha, b, hb, e, hz'⟩, hr, .inl rfl⟩
        rfl
      · simp only [hV]
        rfl
  · constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, X, hw, fun _ _ _ => rfl, rfl⟩
    · obtain ⟨κ, f'⟩ := w
      rintro ⟨f, Y, ⟨c, hc⟩, hY, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (key c Y fun q hq => hY 0 q hq).symm⟩

end DGGPR

end
