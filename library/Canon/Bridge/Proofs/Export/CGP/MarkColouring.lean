/-
Graphs coloured by marks and the colouring that they stand for.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.Export.CGP.MarkRow
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.RibbonGraph.Deformation

/-!
# Marks in place of colours

For a coloured graph `(Γ, K)` the marks number the ribbons and coupons of `Γ`.  A closed diagram
that uses these marks only is a diagram coloured by the category of `K`.

## Main results

* `Export.MarkTable.lift`: the diagram over `C` that a marked closed diagram stands for.
* `Export.MarkTable.figure_lift`: the figure of the diagram over `C`.
* `Export.MarkTable.lift_isDeformationStep`: deformations go over.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A closed diagram with the same geometry in another colouring of its graph. -/
def recolourClosed {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (K : D.graph.Colouring C') :
    Diagram (Boundary.empty : Boundary C') Boundary.empty where
  graph := D.graph
  colouring := K
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered := fun top a ha => by cases top <;> exact absurd ha (notMem_empty _)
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
  free_end := fun b hb => absurd hb (D.not_isFree_empty b)

namespace MarkTable

variable {Γ : RibbonGraphB} (K : Γ.Colouring C)

/-- The row with the single positive mark `p`. -/
abbrev pt {P : Type} (p : P) : MarkRow P := ⟨[(p, true)]⟩

/-- The colouring of a graph by the numbers of its ribbons and coupons. -/
def marks (Γ : RibbonGraphB) : Γ.Colouring (MarkRow (Fin Γ.ribbons)) where
  ribbon := pt
  coupon k := ⟨(k : ℕ) + 1⟩

/-- The colour that a row stands for. -/
def colour (X : MarkRow (Fin Γ.ribbons)) : C :=
  match X.ends with
  | [(p, true)] => K.ribbon p
  | _ => 𝟙_ C

/-- The arrow that a marked morphism stands for. -/
def arrow (f : Arrow (MarkRow (Fin Γ.ribbons))) : Arrow C :=
  open Classical in
  if h : ∃ k : Fin Γ.coupons, (k : ℕ) + 1 = f.hom.down then Arrow.mk (K.coupon h.choose)
  else Arrow.mk (𝟙 (𝟙_ C))

/-- A figure read in the colours that the marks stand for. -/
def figureMap (F : Figure (MarkRow (Fin Γ.ribbons))) : Figure C :=
  ((fun z => (z.1, z.2.1, z.2.2.1, colour K z.2.2.2)) '' F.1,
    (fun w => (w.1, arrow K w.2)) '' F.2)

variable {K}

/-- The arrow of the mark of a coupon is the colour of the coupon. -/
theorem arrow_eq {f : Arrow (MarkRow (Fin Γ.ribbons))} {k : Fin Γ.coupons}
    (h : f = Arrow.mk ((marks Γ).coupon k)) : arrow K f = Arrow.mk (K.coupon k) := by
  have hd : (k : ℕ) + 1 = f.hom.down := by rw [h]; rfl
  have he : ∃ k : Fin Γ.coupons, (k : ℕ) + 1 = f.hom.down := ⟨k, hd⟩
  rw [arrow, dif_pos he]
  obtain rfl : he.choose = k := Fin.ext (by have := he.choose_spec; omega)
  rfl

/-! ### Lists of entries -/

/-- The entries of a product of rows are their entries in turn. -/
theorem ends_tensorList {P : Type} : ∀ l : List (MarkRow P),
    (tensorList l).ends = l.flatMap MarkRow.ends
  | [] => rfl
  | [X] => by simp [tensorList]
  | X :: Y :: l => by
    show X.ends ++ (tensorList (Y :: l)).ends = _
    rw [ends_tensorList (Y :: l)]
    rfl

/-- A list of signed points has the object of its list of marks. -/
theorem ends_tensorList_pts {P : Type} (l : List (P × Bool)) :
    (tensorList (l.map fun q => RibbonDiagramB.signedObj (pt q.1, q.2))).ends = l := by
  rw [ends_tensorList, List.flatMap_map]
  simp only [pt, MarkRow.signedObj_point]
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The object of a base of a coupon is the product of its signed colours. -/
theorem baseColour_eq_signed {C' : Type*} [Category C'] [MonoidalCategory C']
    [RightRigidCategory C'] (Δ : RibbonGraphB) (col : Fin Δ.ribbons → C') (c : Fin Δ.coupons)
    (top : Bool) :
    Δ.baseColour col c top =
      tensorList ((Δ.baseEnds col c top).map RibbonDiagramB.signedObj) := by
  rw [baseColour, baseEnds, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  show Δ.legColour col (!top) b = _
  rw [legColour, Function.comp_apply]
  cases Δ.upward b !top <;> rfl

/-- The entries of a base whose ribbons carry points. -/
theorem ends_baseColour {P : Type} (Δ : RibbonGraphB) (idx : Fin Δ.ribbons → P)
    (c : Fin Δ.coupons) (top : Bool) :
    (Δ.baseColour (fun r => pt (idx r)) c top).ends = Δ.baseEnds idx c top := by
  rw [baseColour_eq_signed]
  refine Eq.trans ?_ (ends_tensorList_pts (Δ.baseEnds idx c top))
  simp only [baseEnds, List.map_map]
  rfl

/-- A base changed along a map of marks. -/
theorem baseEnds_comp {P Q : Type*} (Δ : RibbonGraphB) (f : P → Q) (idx : Fin Δ.ribbons → P)
    (c : Fin Δ.coupons) (top : Bool) :
    Δ.baseEnds (fun r => f (idx r)) c top = (Δ.baseEnds idx c top).map (Prod.map f id) := by
  simp [baseEnds, List.map_map, Function.comp_def]

/-! ### Diagrams -/

/-- The ribbons carry points, and the coupons the numbers of coupons of `Γ`. -/
def IsMarked {Δ : RibbonGraphB} (K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))) : Prop :=
  (∀ r, ∃ p, K'.ribbon r = pt p) ∧
    ∀ c, ∃ k, Arrow.mk (K'.coupon c) = Arrow.mk ((marks Γ).coupon k)

/-- A marked base has the object of the base that it names. -/
theorem baseColour_colour {Δ : RibbonGraphB} {K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))}
    (h : ∀ r, ∃ p, K'.ribbon r = pt p) (c : Fin Δ.coupons) (k : Fin Γ.coupons) (top : Bool)
    (he : Δ.baseColour K'.ribbon c top = Γ.baseColour (marks Γ).ribbon k top) :
    Δ.baseColour (fun r => colour K (K'.ribbon r)) c top = Γ.baseColour K.ribbon k top := by
  choose idx hidx using h
  have hcol : K'.ribbon = fun r => pt (idx r) := funext hidx
  rw [hcol] at he
  have hl : Δ.baseEnds idx c top = Γ.baseEnds id k top :=
    (ends_baseColour Δ idx c top).symm.trans
      ((congrArg MarkRow.ends he).trans (ends_baseColour Γ id k top))
  rw [baseColour_eq_signed, baseColour_eq_signed, hcol]
  show tensorList ((Δ.baseEnds (fun r => K.ribbon (idx r)) c top).map _) = _
  rw [baseEnds_comp Δ K.ribbon idx c top, hl, ← baseEnds_comp Γ K.ribbon id k top]
  rfl

variable (K) in
/-- The colouring that a marked colouring stands for. -/
def colouring {Δ : RibbonGraphB} (K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))) (h : IsMarked K') :
    Δ.Colouring C where
  ribbon r := colour K (K'.ribbon r)
  coupon c :=
    eqToHom (baseColour_colour h.1 c (h.2 c).choose false
        (congrArg Comma.left (h.2 c).choose_spec)) ≫ K.coupon (h.2 c).choose ≫
      eqToHom (baseColour_colour h.1 c (h.2 c).choose true
        (congrArg Comma.right (h.2 c).choose_spec)).symm

variable (K) in
/-- The diagram over `C` that a marked closed diagram stands for. -/
def lift (D : Diagram (Boundary.empty : Boundary (MarkRow (Fin Γ.ribbons))) Boundary.empty)
    (h : IsMarked D.colouring) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  recolourClosed D (colouring K D.colouring h)

variable {D D' : Diagram (Boundary.empty : Boundary (MarkRow (Fin Γ.ribbons))) Boundary.empty}

/-- The colour of a coupon of the diagram over `C`. -/
theorem arrow_colouring {Δ : RibbonGraphB} {K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))}
    (h : IsMarked K') (c : Fin Δ.coupons) :
    Arrow.mk ((colouring K K' h).coupon c) = arrow K (Arrow.mk (K'.coupon c)) := by
  rw [arrow_eq (h.2 c).choose_spec]
  refine (Arrow.mk_eq_mk_iff _ _).2 ⟨?_, ?_, rfl⟩
  · exact baseColour_colour h.1 c _ false (congrArg Comma.left (h.2 c).choose_spec)
  · exact baseColour_colour h.1 c _ true (congrArg Comma.right (h.2 c).choose_spec)

/-- The figure of the diagram over `C`. -/
theorem figure_lift (h : IsMarked D.colouring) : (lift K D h).figure = figureMap K D.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
  · refine ((range_comp (fun w : _ × Arrow (MarkRow (Fin Γ.ribbons)) => (w.1, arrow K w.2))
      _).symm.trans (congrArg range (funext fun c => ?_))).symm
    exact Prod.ext rfl (arrow_colouring h c).symm

/-- Being marked is seen by the figure. -/
theorem IsMarked.of_figure_eq (h : IsMarked D.colouring) (e : D.figure = D'.figure) :
    IsMarked D'.colouring := by
  refine ⟨fun r => ?_, fun c => ?_⟩
  · have hz : (D'.strand r 0, ((1 : ℝ) * outward (D'.graph.dir r)) • deriv (D'.strand r) 0,
        (1 : ℝ) • D'.framing r 0 + (0 : ℝ) • deriv (D'.strand r) 0, D'.colouring.ribbon r) ∈
          D.figure.1 := e.symm ▸ ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨r₀, s, -, a, -, b, -, q, heq⟩ := hz
    simp only [Prod.mk.injEq] at heq
    rw [heq.2.2.2]
    exact h.1 r₀
  · have hw : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (D'.colouring.coupon c)) ∈
        D.figure.2 := e.symm ▸ ⟨c, rfl⟩
    obtain ⟨c₀, hc₀⟩ := hw
    have h2 : Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (D'.colouring.coupon c) :=
      congrArg Prod.snd hc₀
    rw [← h2]
    exact h.2 c₀

/-- Being marked is a property of the coloured graph alone. -/
theorem IsMarked.of_data_eq {Δ : RibbonGraphB} {K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))}
    {γ ν : Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ} {η : Fin Δ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsMarked K') (e : D.data = ⟨Δ, K', γ, ν, η⟩) : IsMarked D.colouring := by
  cases D
  simp only [Diagram.data] at e
  cases e
  exact h

/-- The data of the diagram over `C`. -/
theorem data_lift {Δ : RibbonGraphB} {K' : Δ.Colouring (MarkRow (Fin Γ.ribbons))}
    {γ ν : Fin Δ.ribbons → ℝ → ℝ × ℝ × ℝ} {η : Fin Δ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsMarked K') (hD : IsMarked D.colouring) (e : D.data = ⟨Δ, K', γ, ν, η⟩) :
    (lift K D hD).data = ⟨Δ, colouring K K' h, γ, ν, η⟩ := by
  cases D
  simp only [Diagram.data] at e
  cases e
  rfl

/-- A deformation goes over to the diagrams over `C`. -/
theorem lift_isDeformationStep (hD : IsMarked D.colouring) (hD' : IsMarked D'.colouring)
    (h : D.IsDeformationStep D') : (lift K D hD).IsDeformationStep (lift K D' hD') := by
  obtain ⟨γ, ν, η, h1, h2, h3, hmid, h0, h4⟩ := h
  refine ⟨γ, ν, η, h1, h2, h3, fun t ht => ?_, data_lift hD hD h0, data_lift hD hD' h4⟩
  obtain ⟨S, hS⟩ := hmid t ht
  exact ⟨lift K S (hD.of_data_eq hS), data_lift hD _ hS⟩

end MarkTable

end Export

end
