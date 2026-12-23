/-
Ribbon diagrams between rows with their colours and coupons lifted to the category of graphs.
-/
import Canon.Lemmas.RibbonDiagram.DeformationMoves

/-!
# Lifted diagrams with free ends

A diagram between two boundaries gets the lifted colours and the lifted coupons between any two
boundaries whose points are the lifted points. Deformations lift, and a diagram with the figure
of an expression lifts to one with the figure of the lifted expression.

## Main results

* `Export.isDeformableTo_liftOpen`: deformations lift.
* `Export.figure_liftOpen_eq`: lifts of drawings are drawings of lifts.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

universe v u

namespace Export

attribute [local instance] RibbonDiagramB.Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {A' B' : Boundary (GraphAb C)}

/-- A boundary point with its colour lifted. -/
def liftPoint (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × GraphAb C × Bool :=
  (a.1, a.2.1, liftColour a.2.2.1, a.2.2.2)

/-- A diagram with its colours and coupons lifted, between lifted boundaries. -/
def liftOpen (hA : A'.pts = liftPoint '' A.pts) (hB : B'.pts = liftPoint '' B.pts)
    (D : Diagram A B) : Diagram A' B' where
  graph := D.graph
  colouring := liftColouring D.graph D.colouring
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top
    · obtain ⟨a₀, ha₀, rfl⟩ := hA ▸ (show a ∈ A'.pts from ha)
      exact D.boundary_covered false a₀ ha₀
    · obtain ⟨a₀, ha₀, rfl⟩ := hB ▸ (show a ∈ B'.pts from ha)
      exact D.boundary_covered true a₀ ha₀
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    cases top
    · exact ⟨false, liftPoint a, (by simpa [hA] using mem_image_of_mem liftPoint ha),
        congrArg liftColour h1, h2, h3⟩
    · exact ⟨true, liftPoint a, (by simpa [hB] using mem_image_of_mem liftPoint ha),
        congrArg liftColour h1, h2, h3⟩

variable {hA : A'.pts = liftPoint '' A.pts} {hB : B'.pts = liftPoint '' B.pts}

/-- The coupon of a lifted diagram is the lift of the coupon. -/
theorem isLiftArrow_liftColouring (Γ : RibbonGraphB) (K : Γ.Colouring C) (c : Fin Γ.coupons) :
    IsLiftArrow (Arrow.mk (K.coupon c)) (Arrow.mk ((liftColouring Γ K).coupon c)) :=
  ⟨_, _, _, (arrow_eqToHom_conj _ _ _).symm, arrow_eqToHom_conj _ _ _⟩

/-- The figure of the lifted diagram lifts the figure. -/
theorem isLiftFigure_liftOpen (D : Diagram A B) :
    IsLiftFigure D.figure (liftOpen hA hB D).figure := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  all_goals rintro _ ⟨c, rfl⟩
  all_goals exact ⟨_, ⟨c, rfl⟩, isLiftArrow_liftColouring _ _ c⟩

/-- Diagrams with one figure have lifts with one figure. -/
theorem figure_liftOpen_congr {D D' : Diagram A B} (h : D.figure = D'.figure) :
    (liftOpen hA hB D).figure = (liftOpen hA hB D').figure := by
  refine Prod.ext ?_ ?_
  · rw [(isLiftFigure_liftOpen D).1, (isLiftFigure_liftOpen D').1, h]
  suffices key : ∀ {W X : Diagram A B}, W.figure = X.figure →
      (liftOpen hA hB W).figure.2 ⊆ (liftOpen hA hB X).figure.2 from (key h).antisymm (key h.symm)
  rintro W X h _ ⟨c, rfl⟩
  refine ⟨Diagram.couponEquiv h c,
    Prod.ext (funext fun q => Diagram.plaque_couponEquiv h c q.2) ?_⟩
  refine (arrow_eqToHom_conj _ _ _).trans (Eq.trans ?_ (arrow_eqToHom_conj _ _ _).symm)
  have hl : ∀ top, legEnds X.graph X.colouring.ribbon (Diagram.couponEquiv h c) top =
      legEnds W.graph W.colouring.ribbon c top := by
    intro top
    unfold legEnds
    rw [Diagram.legs_couponEquiv h c top, List.map_map]
    exact List.map_congr_left fun b hb => Prod.ext (Diagram.ribbon_ribbonEquiv h b.1)
      (Diagram.upward_baseMap h (W.annular_eq_false_of_mem_legs hb) _)
  exact arrow_freeCoupon_congr (hl false) (hl true)
    ((arrow_eqToHom_conj _ _ _).trans ((Diagram.arrow_couponEquiv h c).trans
      (arrow_eqToHom_conj _ _ _).symm))

/-- **Deformations lift.** -/
theorem isDeformableTo_liftOpen {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    (liftOpen hA hB D).IsDeformableTo (liftOpen hA hB D') := by
  induction h with
  | rel x y h =>
    rcases h with h | h
    · exact Relation.EqvGen.rel _ _ (Or.inl (figure_liftOpen_congr h))
    · obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨γ, ν, κ, hγ, hν, hκ,
        fun t ht => (hS t ht).elim fun S hSt => ⟨liftOpen hA hB S, congrArg liftData hSt⟩,
        congrArg liftData h0, congrArg liftData h1⟩)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Lifts of drawings are drawings of lifts.** -/
theorem figure_liftOpen_eq [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = E.figure) :
    (liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y)) (boundary_liftRow_pts X)
      (boundary_liftRow_pts Y) D).figure = (liftExpr E).figure := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Diagram (boundary (liftRow X)) (boundary (liftRow Y)),
      D₁.figure = (liftExpr E).figure := isDrawn (liftExpr E)
  have hE := isLiftFigure_figure E
  have hcol : ∀ r, ∃ V : C, D₁.colouring.ribbon r = liftColour V := by
    intro r
    have hz : (D₁.strand r 0, (1 * outward (D₁.graph.dir r)) • deriv (D₁.strand r) 0,
        (1 : ℝ) • D₁.framing r 0 + (0 : ℝ) • deriv (D₁.strand r) 0, D₁.colouring.ribbon r) ∈
        (liftExpr E).figure.1 :=
      hD₁ ▸ ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hE.1] at hz
    obtain ⟨y, -, e⟩ := hz
    exact ⟨y.2.2.2, (congrArg (fun z => z.2.2.2) e).symm⟩
  choose col hcol using hcol
  have hcol' : D₁.colouring.ribbon = fun r => liftColour (col r) := funext hcol
  have hc : ∀ c, ∃ f : obj (listRow (legEnds D₁.graph col c false)) ⟶
      obj (listRow (legEnds D₁.graph col c true)),
      Arrow.mk (D₁.colouring.coupon c) = Arrow.mk (freeCoupon f) := by
    intro c
    obtain ⟨a, -, l, m, f, -, hb⟩ := hE.2.1 (unitSquare.domRestrict (D₁.plaque c),
      Arrow.mk (D₁.colouring.coupon c)) (hD₁ ▸ ⟨c, rfl⟩)
    have hbase : ∀ top, D₁.graph.baseColour D₁.colouring.ribbon c top =
        (⟨(listRow (legEnds D₁.graph col c top) : Row C)⟩ : GraphAb C) := fun top => by
      rw [hcol', baseColour_liftColour]
    obtain rfl : l = legEnds D₁.graph col c false := by
      have e : listRow (legEnds D₁.graph col c false) = listRow l := congrArg FreeAb.obj
        ((hbase false).symm.trans (congrArg (fun φ : Arrow (GraphAb C) => φ.left) hb))
      rw [← ends_listRow l, ← e, ends_listRow]
    obtain rfl : m = legEnds D₁.graph col c true := by
      have e : listRow (legEnds D₁.graph col c true) = listRow m := congrArg FreeAb.obj
        ((hbase true).symm.trans (congrArg (fun φ : Arrow (GraphAb C) => φ.right) hb))
      rw [← ends_listRow m, ← e, ends_listRow]
    exact ⟨f, hb⟩
  choose f hf using hc
  have hpts : ∀ (top : Bool), ∀ a ∈ (if top then boundary Y else boundary X).pts, liftPoint a ∈
      (if top then boundary (liftRow Y) else boundary (liftRow X)).pts := fun top a ha => by
    cases top
    · exact (boundary_liftRow_pts X).symm ▸ mem_image_of_mem liftPoint ha
    · exact (boundary_liftRow_pts Y).symm ▸ mem_image_of_mem liftPoint ha
  let D₀ : Diagram (boundary X) (boundary Y) :=
    { graph := D₁.graph
      colouring := ⟨col, fun c => eqToHom (baseColour_eq_obj _ col c false) ≫ f c ≫
        eqToHom (baseColour_eq_obj _ col c true).symm⟩
      strand := D₁.strand
      framing := D₁.framing
      plaque := D₁.plaque
      boundary_covered := fun top a ha => D₁.boundary_covered top (liftPoint a) (hpts top a ha)
      plaque_upward := D₁.plaque_upward
      strand_contDiff := D₁.strand_contDiff
      framing_contDiff := D₁.framing_contDiff
      plaque_contDiff := D₁.plaque_contDiff
      framing_independent := D₁.framing_independent
      plaque_immersion := D₁.plaque_immersion
      annular_periodic := D₁.annular_periodic
      strand_injective := D₁.strand_injective
      plaque_injective := D₁.plaque_injective
      strand_plaque := D₁.strand_plaque
      legs_attached := D₁.legs_attached
      strand_mem_openCube := D₁.strand_mem_openCube
      plaque_mem_openCube := D₁.plaque_mem_openCube
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2, h3⟩ := D₁.free_end b hb
        cases top
        · obtain ⟨a₀, ha₀, rfl⟩ := boundary_liftRow_pts X ▸
            (show a ∈ (boundary (liftRow X)).pts from ha)
          exact ⟨false, a₀, ha₀, liftColour_injective ((hcol b.1).symm.trans h1), h2, h3⟩
        · obtain ⟨a₀, ha₀, rfl⟩ := boundary_liftRow_pts Y ▸
            (show a ∈ (boundary (liftRow Y)).pts from ha)
          exact ⟨true, a₀, ha₀, liftColour_injective ((hcol b.1).symm.trans h1), h2, h3⟩ }
  have h₀ : (liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
      (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D₀).figure = (liftExpr E).figure := by
    rw [← hD₁]
    refine Prod.ext ?_ (congrArg range (funext fun c => Prod.ext rfl ?_))
    · show (liftOpen _ _ D₀).strandFigure = D₁.strandFigure
      simp only [Diagram.strandFigure, hcol]
      rfl
    · refine (arrow_eqToHom_conj _ _ _).trans (Eq.trans ?_ (hf c).symm)
      exact arrow_freeCoupon_congr rfl rfl
        ((arrow_eqToHom_conj _ _ _).trans (arrow_eqToHom_conj _ _ _))
  refine (figure_liftOpen_congr (hD.trans ?_)).trans h₀
  exact (((h₀ ▸ isLiftFigure_liftOpen D₀ : IsLiftFigure D₀.figure _)).eq_of_lift hθ hE).symm

end Export

end
