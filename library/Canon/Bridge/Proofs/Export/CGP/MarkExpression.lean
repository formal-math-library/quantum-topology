/-
Expressions in marks read as expressions over the category of the colours.
-/
import Canon.Bridge.Proofs.Export.CGP.MarkColouring
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.FigureDiagram

/-!
# Expressions that use marks only

An expression in marks of the ribbons and coupons of a coloured graph is, colour by colour, an
expression over the category of the colours, with the figure read in these colours.

## Main results

* `Export.MarkTable.exists_map`
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

namespace Export.MarkTable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} (K : Γ.Colouring C)

/-- A signed colour read in the colours that the marks stand for. -/
def entry (a : MarkRow (Fin Γ.ribbons) × Bool) : C × Bool :=
  (colour K a.1, a.2)

/-- A bracketed row read in the colours that the marks stand for. -/
abbrev row (X : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool)) :
    FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.project fun a => FreeMonoidalCategory.of (entry K a)).obj X

/-- The rebracketing of the rows read in colours. -/
abbrev rowHom {X Y : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool)} (s : X ⟶ Y) :
    row K X ⟶ row K Y :=
  (FreeMonoidalCategory.project fun a => FreeMonoidalCategory.of (entry K a)).map s

/-- A point of a boundary read in colours. -/
def pointMap (a : (ℝ × ℝ) × (ℝ × ℝ) × MarkRow (Fin Γ.ribbons) × Bool) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (a.1, a.2.1, entry K a.2.2)

variable {K}

/-- The entries of a row read in colours. -/
theorem ends_row : ∀ X : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool),
    ends (row K X) = (ends X).map (entry K)
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => by
    show ends (row K X) ++ ends (row K Y) = _
    rw [ends_row X, ends_row Y, ← List.map_append]
    rfl

/-- A row read in colours keeps its places. -/
theorem places_row : ∀ X : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool),
    places (row K X) = places X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => by
    show (places (row K X)).map _ ++ (places (row K Y)).map _ = _
    rw [places_row X, places_row Y]
    rfl

/-- The boundary of a row read in colours has the points of the row read in colours. -/
theorem pts_row : ∀ X : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool),
    (RibbonDiagramB.boundary (row K X)).pts = pointMap K '' (RibbonDiagramB.boundary X).pts
  | .of a => by
    simp only [row, RibbonDiagramB.boundary, RibbonDiagramB.point, image_singleton]
    rfl
  | .unit => (image_empty _).symm
  | .tensor X Y => by
    show Boundary.movePt _ '' (RibbonDiagramB.boundary (row K X)).pts ∪
      Boundary.movePt _ '' (RibbonDiagramB.boundary (row K Y)).pts = _
    rw [pts_row X, pts_row Y, image_image, image_image]
    show _ = pointMap K '' (_ ∪ _)
    rw [image_union, image_image, image_image]
    rfl

/-! ### Figures -/

/-- Reading in colours commutes with moving a figure. -/
theorem figureMap_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure (MarkRow (Fin Γ.ribbons))) :
    figureMap K (F.map h) = (figureMap K F).map h := by
  simp only [figureMap, Figure.map, image_image]

/-- Reading in colours commutes with the union of two figures. -/
theorem figureMap_sup (F F' : Figure (MarkRow (Fin Γ.ribbons))) :
    figureMap K (F ⊔ F') = figureMap K F ⊔ figureMap K F' := by
  simp only [figureMap, Prod.sup_def, sup_eq_union, image_union]

/-- Reading in colours commutes with unions of families of figures. -/
theorem figureMap_iSup {ι : Sort*} (F : ι → Figure (MarkRow (Fin Γ.ribbons))) :
    figureMap K (⨆ i, F i) = ⨆ i, figureMap K (F i) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [figureMap, Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- The straight cylinder over a boundary read in colours. -/
theorem cylinder_map {A : Boundary (MarkRow (Fin Γ.ribbons))} {B : Boundary C}
    (h : B.pts = pointMap K '' A.pts) : B.cylinder = figureMap K A.cylinder := by
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨a', ha', rfl⟩ := h.subset ha
    exact ⟨_, ⟨a', ha', t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, h.superset ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩

/-- A tube over a boundary read in colours. -/
theorem tubeFigure_map {A : Boundary (MarkRow (Fin Γ.ribbons))} {B : Boundary C}
    (h : B.pts = pointMap K '' A.pts) (P : ℝ → Block) :
    B.tubeFigure P = figureMap K (A.tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, figureMap_map, cylinder_map h]

/-- The arcs at an end of a boundary read in colours. -/
theorem arcsFigure_map {A : Boundary (MarkRow (Fin Γ.ribbons))} {B : Boundary C}
    (h : B.pts = pointMap K '' A.pts) (top : Bool) (c : ℝ) :
    B.arcsFigure top c = figureMap K (A.arcsFigure top c) := by
  rw [Boundary.arcsFigure, Boundary.arcsFigure, h, iSup_image, figureMap_iSup]
  refine iSup_congr fun a => ?_
  rw [figureMap_iSup]
  refine iSup_congr fun _ => Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, rfl⟩

/-- The boundary of one point read in colours. -/
theorem point_map (a : MarkRow (Fin Γ.ribbons) × Bool) :
    (RibbonDiagramB.point (entry K a)).pts = pointMap K '' (RibbonDiagramB.point a).pts := by
  simp only [RibbonDiagramB.point, image_singleton]
  rfl

/-- A leg read in colours. -/
theorem legFigure_map (top : Bool) (m : Block) (a : MarkRow (Fin Γ.ribbons) × Bool) :
    legFigure top m (entry K a) = figureMap K (legFigure top m a) := by
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, rfl⟩

/-! ### Coupons -/

/-- A row of points with the object of a base of `Γ` has the colours of that base. -/
theorem tensorList_row {X : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool)}
    (hX : ∀ a ∈ ends X, ∃ p, a.1 = pt p) (k : Fin Γ.coupons) (top : Bool)
    (he : tensorList (endObjs X) = Γ.baseColour (marks Γ).ribbon k top) :
    tensorList (endObjs (row K X)) = Γ.baseColour K.ribbon k top := by
  obtain ⟨l, hl⟩ : ∃ l : List (Fin Γ.ribbons × Bool), ends X = l.map fun q => (pt q.1, q.2) := by
    clear he
    generalize ends X = m at hX
    induction m with
    | nil => exact ⟨[], rfl⟩
    | cons a m ih =>
      obtain ⟨p, hp⟩ := hX a List.mem_cons_self
      obtain ⟨l, rfl⟩ := ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
      exact ⟨(p, a.2) :: l, by rw [List.map_cons, ← hp]⟩
  have hk : l = Γ.baseEnds id k top := by
    refine ((ends_tensorList_pts l).symm.trans ?_).trans (ends_baseColour Γ id k top)
    refine Eq.trans ?_ (congrArg MarkRow.ends he)
    rw [endObjs_eq_map, hl, List.map_map]
    rfl
  rw [endObjs_eq_map, ends_row, hl, hk, baseColour_eq_signed, List.map_map]
  refine congrArg tensorList ?_
  simp only [baseEnds, List.map_map]
  rfl

/-- The arrow is the mark of a coupon of `Γ`. -/
abbrev IsCouponMark (A : Arrow (MarkRow (Fin Γ.ribbons))) : Prop :=
  ∃ k, A = Arrow.mk ((marks Γ).coupon k)

/-- A property of the coupons of a moved figure holds of the coupons of the figure. -/
theorem forall_of_forall_map {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure (MarkRow (Fin Γ.ribbons))}
    {p : Arrow (MarkRow (Fin Γ.ribbons)) → Prop} (H : ∀ v ∈ (F.map h).2, p v.2) :
    ∀ w ∈ F.2, p w.2 :=
  fun w hw => H (h ∘ w.1, w.2) ⟨w, hw, rfl⟩

/-- **An expression that uses marks only is read as an expression over the colours.** -/
theorem exists_map {X Y : FreeMonoidalCategory (MarkRow (Fin Γ.ribbons) × Bool)}
    (T : RibbonDiagramB (MarkRow (Fin Γ.ribbons)) X Y)
    (hc : ∀ V ∈ T.figure.colours, ∃ p, V = pt p)
    (hw : ∀ w ∈ T.figure.2, ∃ k, w.2 = Arrow.mk ((marks Γ).coupon k)) :
    ∃ T' : RibbonDiagramB C (row K X) (row K Y), T'.figure = figureMap K T.figure := by
  induction T with
  | id X => exact ⟨.id _, cylinder_map (pts_row X)⟩
  | comp f g ihf ihg =>
    simp only [figure, Figure.colours_sup, Figure.colours_map] at hc
    obtain ⟨f', hf⟩ := ihf (fun V hV => hc V (Or.inl hV))
      (forall_of_forall_map (p := IsCouponMark) fun v hv => hw v (Or.inl hv))
    obtain ⟨g', hg⟩ := ihg (fun V hV => hc V (Or.inr hV))
      (forall_of_forall_map (p := IsCouponMark) fun v hv => hw v (Or.inr hv))
    exact ⟨f'.comp g', by simp only [figure, hf, hg, figureMap_sup, figureMap_map]⟩
  | tensor f g ihf ihg =>
    simp only [figure, Figure.colours_sup, Figure.colours_map] at hc
    obtain ⟨f', hf⟩ := ihf (fun V hV => hc V (Or.inl hV))
      (forall_of_forall_map (p := IsCouponMark) fun v hv => hw v (Or.inl hv))
    obtain ⟨g', hg⟩ := ihg (fun V hV => hc V (Or.inr hV))
      (forall_of_forall_map (p := IsCouponMark) fun v hv => hw v (Or.inr hv))
    refine ⟨f'.tensor g', ?_⟩
    show f'.figure.map _ ⊔ g'.figure.map _ = _
    rw [hf, hg]
    simp only [figure, figureMap_sup, figureMap_map]
  | @struct X Y s =>
    refine ⟨.struct (rowHom K s), ?_⟩
    simp only [figure, figureMap_iSup, places_row, ends_row]
    rw [List.zip_map_right]
    refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
    · obtain ⟨⟨m, a⟩, hma, rfl⟩ := List.mem_map.1 hz
      exact le_iSup₂_of_le (m, a) hma (tubeFigure_map (point_map a) _).le
    · exact le_iSup₂_of_le (Prod.map id (entry K) z) (List.mem_map.2 ⟨z, hz, rfl⟩)
        (tubeFigure_map (point_map z.2) _).ge
  | crossing X Y =>
    refine ⟨.crossing _ _, ?_⟩
    simp only [figure, Boundary.braidFigure, figureMap_sup]
    exact congrArg₂ (· ⊔ ·) (tubeFigure_map (pts_row X) _) (tubeFigure_map (pts_row Y) _)
  | crossingInv X Y =>
    refine ⟨.crossingInv _ _, ?_⟩
    simp only [figure, figureMap_sup]
    exact congrArg₂ (· ⊔ ·) (tubeFigure_map (pts_row Y) _) (tubeFigure_map (pts_row X) _)
  | twist X => exact ⟨.twist _, tubeFigure_map (pts_row X) _⟩
  | twistInv X => exact ⟨.twistInv _, tubeFigure_map (pts_row X) _⟩
  | cup V => exact ⟨.cup (colour K V), arcsFigure_map (point_map (V, true)) _ _⟩
  | cap V => exact ⟨.cap (colour K V), arcsFigure_map (point_map (V, true)) _ _⟩
  | coupon X Y f =>
    have hsub := strandColours_subset_colours_figure (RibbonDiagramB.coupon X Y f)
    obtain ⟨k, hk⟩ := hw _ (Or.inr rfl)
    have hs := tensorList_row (K := K) (fun a ha => hc _ (hsub (Or.inl ⟨a, ha, rfl⟩))) k false
      (congrArg Comma.left hk)
    have ht := tensorList_row (K := K) (fun a ha => hc _ (hsub (Or.inr ⟨a, ha, rfl⟩))) k true
      (congrArg Comma.right hk)
    refine ⟨.coupon (row K X) (row K Y) ((rowIso (row K X)).inv ≫ eqToHom hs ≫ K.coupon k ≫
      eqToHom ht.symm ≫ (rowIso (row K Y)).hom), ?_⟩
    simp only [figure, figureMap_sup, figureMap_iSup, places_row, ends_row]
    rw [List.zip_map_right, List.zip_map_right]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
    · refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
      · obtain ⟨⟨m, a⟩, hma, rfl⟩ := List.mem_map.1 hz
        exact le_iSup₂_of_le (m, a) hma (legFigure_map _ _ a).le
      · exact le_iSup₂_of_le (Prod.map id (entry K) z) (List.mem_map.2 ⟨z, hz, rfl⟩)
          (legFigure_map _ _ z.2).ge
    · refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
      · obtain ⟨⟨m, a⟩, hma, rfl⟩ := List.mem_map.1 hz
        exact le_iSup₂_of_le (m, a) hma (legFigure_map _ _ a).le
      · exact le_iSup₂_of_le (Prod.map id (entry K) z) (List.mem_map.2 ⟨z, hz, rfl⟩)
          (legFigure_map _ _ z.2).ge
    · refine Prod.ext (image_empty _).symm ?_
      simp only [figureMap, image_singleton, arrow_eq hk]
      refine congrArg (fun A => ({(_, A)} : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C))) ?_
      refine (Arrow.mk_eq_mk_iff _ _).2 ⟨hs, ht, ?_⟩
      simp

end Export.MarkTable

end
