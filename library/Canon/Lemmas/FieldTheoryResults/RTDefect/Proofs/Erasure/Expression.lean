/-
Expressions of tagged colours without their invisible parts.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Figure
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Row

/-!
# Erasing the invisible parts of an expression

An expression of tagged colours is erased letter by letter: an invisible entry becomes the empty
row, an invisible arc a rebracketing of empty rows, and a coupon that is not kept between empty
rows a rebracketing.  For a pure expression the figure is the erased figure and the value is the
value of the expression, read along the identifications of the rows.

## Main definitions

* `FieldTheoryResults.RTDefect.Tagged.eraseExpression`: the erased expression.

## Main results

* `FieldTheoryResults.RTDefect.Tagged.figure_eraseExpression`: its figure is the erased figure.
* `FieldTheoryResults.RTDefect.Tagged.eval_eraseExpression`: its value is the value of the expression.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein (mapPt mapRow mapSigned mapSpaceFigure)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The points of a boundary that stay. -/
def keptPoints (A : Boundary (Tagged C)) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  mapPt forget '' {a ∈ A.pts | a.2.2.1.visible = true}

/-- The vertical ribbons over the points that stay. -/
theorem cylinder_keptPoints {A : Boundary (Tagged C)} {B : Boundary C}
    (h : B.pts = keptPoints A) : B.cylinder = eraseSpace A.cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩
    rw [h] at hb
    obtain ⟨a, ⟨ha, hv⟩, rfl⟩ := hb
    exact ⟨_, ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, hv⟩, rfl⟩
  · rintro ⟨_, ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, hv⟩, rfl⟩
    exact ⟨mapPt forget a, h ▸ mem_image_of_mem _ ⟨ha, hv⟩, t, ht, x, hx, y, hy, w, rfl⟩
  · exact (eq_empty_of_forall_notMem fun _ hw => by
      obtain ⟨w, ⟨hw, -⟩, -⟩ := hw
      exact hw).symm

/-- The tubes over the points that stay. -/
theorem tubeFigure_keptPoints {A : Boundary (Tagged C)} {B : Boundary C}
    (h : B.pts = keptPoints A) (P : ℝ → Block) :
    B.tubeFigure P = eraseSpace (A.tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, eraseSpace_map, cylinder_keptPoints h]

omit [MonoidalCategory C] in
/-- No tube stands over the empty boundary. -/
theorem tubeFigure_empty (P : ℝ → Block) : (Boundary.empty : Boundary C).tubeFigure P = ⊥ :=
  Prod.ext (image_eq_empty.2 (eq_empty_of_forall_notMem fun _ hz => by
    obtain ⟨a, ha, -⟩ := hz
    exact ha)) (image_empty _)

omit [MonoidalCategory C] in
/-- The arc over one point has its colour and no coupon. -/
theorem arcsFigure_point {V : Type*} [Category V] (top : Bool) (c : ℝ) (a : V × Bool) :
    (∀ z ∈ ((point a).arcsFigure top c).1, z.2.2.2 = a.1) ∧
      ((point a).arcsFigure top c).2 = ∅ := by
  have e : (point a).arcsFigure top c =
      arcFigure top c (1 / 2, 1 / 2) (1, 0) (-outward a.2) a.1 := iSup_singleton
  rw [e]
  refine ⟨?_, rfl⟩
  rintro _ ⟨s, hs, x, hx, y, hy, w, rfl⟩
  rfl

/-- The points of an erased row. -/
theorem pts_boundary_eraseRow : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    (boundary (eraseRow.obj X)).pts = keptPoints (boundary X)
  | .of (⟨Y, true, i, e⟩, b) => by
    refine Set.ext fun z => ⟨fun hz => ⟨((1 / 2, 1 / 2), (1, 0), ⟨Y, true, i, e⟩, b),
      ⟨rfl, rfl⟩, hz.symm⟩, ?_⟩
    rintro ⟨_, ⟨rfl, -⟩, rfl⟩
    rfl
  | .of (⟨Y, false, i, e⟩, b) => by
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨_, ⟨rfl, hv⟩, -⟩
    exact Bool.noConfusion hv
  | .unit => (eq_empty_of_forall_notMem fun _ hz => by
      obtain ⟨a, ⟨ha, -⟩, -⟩ := hz
      exact ha).symm
  | .tensor X Y => by
    change Boundary.movePt _ '' (boundary (eraseRow.obj X)).pts ∪
      Boundary.movePt _ '' (boundary (eraseRow.obj Y)).pts = _
    rw [pts_boundary_eraseRow X, pts_boundary_eraseRow Y]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro (⟨_, ⟨a, ⟨ha, hv⟩, rfl⟩, rfl⟩ | ⟨_, ⟨a, ⟨ha, hv⟩, rfl⟩, rfl⟩)
      · exact ⟨_, ⟨Or.inl (mem_image_of_mem _ ha), hv⟩, rfl⟩
      · exact ⟨_, ⟨Or.inr (mem_image_of_mem _ ha), hv⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hv⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨a, ⟨ha, hv⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨a, ⟨ha, hv⟩, rfl⟩, rfl⟩

variable [RightRigidCategory C]

/-- A union over the members of a list that a partial map keeps. -/
theorem iSup_mem_filterMap {α β L : Type*} [CompleteLattice L] (f : α → Option β) (l : List α)
    (g : β → L) : (⨆ z ∈ l.filterMap f, g z) = ⨆ a ∈ l, (f a).elim ⊥ g := by
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun a ha => ?_)
  · obtain ⟨a, ha, he⟩ := List.mem_filterMap.1 hz
    refine le_trans ?_ (le_iSup₂ (f := fun a (_ : a ∈ l) => (f a).elim ⊥ g) a ha)
    rw [he]
    exact le_rfl
  · cases he : f a with
    | none => exact bot_le
    | some z =>
      exact le_iSup₂ (f := fun z (_ : z ∈ l.filterMap f) => g z) z
        (List.mem_filterMap.2 ⟨a, ha, he⟩)

omit [RightRigidCategory C] in
/-- A figure without visible ribbons and without coupons erases to nothing. -/
theorem eraseSpace_eq_bot {T : Figure (Tagged C)} (h₁ : ∀ z ∈ T.1, z.2.2.2.visible = false)
    (h₂ : T.2 = ∅) : eraseSpace T = ⊥ :=
  Prod.ext (eq_empty_of_forall_notMem fun _ hz => by
      obtain ⟨z, ⟨hz, hv⟩, -⟩ := hz
      rw [h₁ z hz] at hv
      exact Bool.noConfusion hv)
    (eq_empty_of_forall_notMem fun _ hw => by
      obtain ⟨w, ⟨hw, -⟩, -⟩ := hw
      exact (h₂.subset hw : _))

omit [RightRigidCategory C] in
/-- A figure with visible ribbons alone and without coupons only forgets its tags. -/
theorem eraseSpace_eq_map {T : Figure (Tagged C)} (h₁ : ∀ z ∈ T.1, z.2.2.2.visible = true)
    (h₂ : ∀ w ∈ T.2, IsKept w.2) : eraseSpace T = mapSpaceFigure forget T :=
  congrArg (mapSpaceFigure forget) (Prod.ext (sep_eq_self_iff_mem_true.2 h₁)
    (sep_eq_self_iff_mem_true.2 h₂))

omit [RightRigidCategory C] in
/-- The erased leg of a coupon. -/
theorem eraseSpace_legFigure (top : Bool) (m : Block) (a : Tagged C × Bool) :
    eraseSpace (legFigure top m a) = (visibleEnd a).elim ⊥ (legFigure top m) := by
  have hc : ∀ z ∈ (legFigure top m a).1, z.2.2.2 = a.1 := by
    rintro _ ⟨s, hs, x, hx, b, hb, c, rfl⟩
    rfl
  by_cases hv : a.1.visible = true
  · rw [visibleEnd, if_pos hv, eraseSpace_eq_map (T := legFigure top m a)
      (fun z hz => by rw [hc z hz, hv]) fun w hw => hw.elim]
    exact (LatticeConjectures.Skein.legFigure_mapSigned forget top m a).symm
  · rw [visibleEnd, if_neg hv]
    exact eraseSpace_eq_bot (fun z hz => by rw [hc z hz]; simpa using hv) rfl

omit [RightRigidCategory C] in
/-- The erased legs of a coupon at a row. -/
theorem eraseSpace_legs (top : Bool) (X : FreeMonoidalCategory (Tagged C × Bool)) :
    eraseSpace (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2) =
      ⨆ z ∈ (places (eraseRow.obj X)).zip (ends (eraseRow.obj X)), legFigure top z.1 z.2 := by
  rw [zip_eraseRow, iSup_mem_filterMap]
  simp only [eraseSpace_iSup, eraseSpace_legFigure]
  exact iSup_congr fun z => iSup_congr fun _ => by cases visibleEnd z.2 <;> rfl

omit [RightRigidCategory C] in
/-- The places that stay, paired for two rows with the same entries. -/
theorem zip_places_eraseRow {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    (h : ends X = ends Y) :
    ((places (eraseRow.obj X)).zip (places (eraseRow.obj Y))).zip (ends (eraseRow.obj X)) =
      (((places X).zip (places Y)).zip (ends X)).filterMap fun z =>
        (visibleEnd z.2).map (Prod.mk z.1) := by
  have hp : ∀ Z : FreeMonoidalCategory (Tagged C × Bool), places (eraseRow.obj Z) =
      (((places Z).zip (ends Z)).filterMap fun z => (visibleEnd z.2).map (Prod.mk z.1)).map
        Prod.fst := fun Z => by
    rw [← zip_eraseRow, List.map_fst_zip (length_places _).le]
  rw [hp X, hp Y, ends_eraseRow]
  have hX := length_places X
  have hY := length_places Y
  rw [h] at hX ⊢
  generalize places X = p, places Y = q, ends Y = e at hX hY
  clear h hp
  induction e generalizing p q with
  | nil => simp
  | cons a e ih =>
    obtain _ | ⟨m, p⟩ := p
    · simp at hX
    obtain _ | ⟨m', q⟩ := q
    · simp at hY
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hX hY
    cases hv : visibleEnd a <;> simp [hv, ih p q hX hY]

open Classical in
/-- An expression without its invisible parts. -/
def eraseExpression : {X Y : FreeMonoidalCategory (Tagged C × Bool)} →
    RibbonDiagramB (Tagged C) X Y → RibbonDiagramB C (eraseRow.obj X) (eraseRow.obj Y)
  | _, _, .id X => .id (eraseRow.obj X)
  | _, _, .comp f g => (eraseExpression f).comp (eraseExpression g)
  | _, _, .tensor f g => (eraseExpression f).tensor (eraseExpression g)
  | _, _, .struct s => .struct (eraseRow.map s)
  | _, _, .crossing X Y => .crossing (eraseRow.obj X) (eraseRow.obj Y)
  | _, _, .crossingInv X Y => .crossingInv (eraseRow.obj X) (eraseRow.obj Y)
  | _, _, .twist X => .twist (eraseRow.obj X)
  | _, _, .twistInv X => .twistInv (eraseRow.obj X)
  | _, _, .cup ⟨W, true, _, _⟩ => .cup W
  | _, _, .cup ⟨_, false, _, _⟩ => .struct (λ_ FreeMonoidalCategory.unit).inv
  | _, _, .cap ⟨W, true, _, _⟩ => .cap W
  | _, _, .cap ⟨_, false, _, _⟩ => .struct (λ_ FreeMonoidalCategory.unit).hom
  | _, _, .coupon X Y f =>
    if h : ends (eraseRow.obj X) = [] ∧ ends (eraseRow.obj Y) = [] ∧
        ¬ IsKept (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) then
      .struct (toUnit _ h.1 ≫ inv (toUnit _ h.2.1))
    else .coupon _ _ ((eraseIso X).inv ≫ toHom f ≫ (eraseIso Y).hom)

/-- The colours of the legs of a coupon are in its figure. -/
theorem isTag_of_mem_ends {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y}
    (hp : IsPureSpace (RibbonDiagramB.coupon X Y f).figure) {a : Tagged C × Bool}
    (ha : a ∈ ends X ∨ a ∈ ends Y) : IsTag a.1 := by
  have key : ∀ (top : Bool) (Z : FreeMonoidalCategory (Tagged C × Bool)), a ∈ ends Z →
      (⨆ z ∈ (places Z).zip (ends Z), legFigure top z.1 z.2) ≤
        (RibbonDiagramB.coupon X Y f).figure → IsTag a.1 := by
    intro top Z hZ hle
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hZ
    have hn' : n < (places Z).length := by rwa [length_places]
    have hm : ((places Z)[n], (ends Z)[n]) ∈ (places Z).zip (ends Z) :=
      List.mem_iff_getElem.2 ⟨n, by rw [List.length_zip]; exact lt_min hn' hn, List.getElem_zip⟩
    let w := (leg top ((places Z)[n].app (1 / 2, 1 / 2)).2 0,
      ((1 : ℝ) * outward (ends Z)[n].2) • deriv (leg top ((places Z)[n].app (1 / 2, 1 / 2)).2) 0,
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • deriv (leg top ((places Z)[n].app (1 / 2, 1 / 2)).2) 0, (ends Z)[n].1)
    exact hp.1 w ((le_trans (le_iSup₂ (f := fun z (_ : z ∈ (places Z).zip (ends Z)) =>
      legFigure top z.1 z.2) _ hm) hle).1
        ⟨0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩)
  rcases ha with ha | ha
  · exact key false X ha (le_sup_left.trans le_sup_left)
  · exact key true Y ha (le_sup_right.trans le_sup_left)

/-- At a kept coupon of a pure figure every leg is visible. -/
theorem forall_visible_of_isKept {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y}
    (hp : IsPureSpace (RibbonDiagramB.coupon X Y f).figure)
    (hk : IsKept (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))) :
    (∀ a ∈ ends X, a.1.visible = true) ∧ ∀ a ∈ ends Y, a.1.visible = true := by
  have key : ∀ {a : Tagged C × Bool}, a.1.invisible = false → IsTag a.1 →
      a.1.visible = true := fun h t => by
    rw [IsTag, h] at t
    simpa using t.symm
  have hX := List.any_eq_false.1 ((invisible_rowProduct X).symm.trans hk.1)
  have hY := List.any_eq_false.1 ((invisible_rowProduct Y).symm.trans hk.2)
  exact ⟨fun a ha => key (by simpa using hX a ha) (isTag_of_mem_ends hp (Or.inl ha)),
    fun a ha => key (by simpa using hY a ha) (isTag_of_mem_ends hp (Or.inr ha))⟩

/-- At a coupon of a pure figure that is not kept every leg is invisible and the morphism is
canonical. -/
theorem forall_invisible_of_not_isKept {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y}
    (hp : IsPureSpace (RibbonDiagramB.coupon X Y f).figure)
    (hk : ¬ IsKept (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))) :
    (∀ a ∈ ends X, a.1.visible = false) ∧ (∀ a ∈ ends Y, a.1.visible = false) ∧ Respects f := by
  obtain ⟨hX, hY, hf⟩ := (hp.2 (unitSquare.domRestrict square, _)
    (Or.inr rfl)).resolve_left hk
  have hX' : ((ends X).any fun a => a.1.visible) = false := (visible_rowProduct X).symm.trans hX
  have hY' : ((ends Y).any fun a => a.1.visible) = false := (visible_rowProduct Y).symm.trans hY
  refine ⟨fun a ha => by simpa using List.any_eq_false.1 hX' a ha,
    fun a ha => by simpa using List.any_eq_false.1 hY' a ha, ?_⟩
  have e : f = (rowIso X).inv ≫ ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫ (rowIso Y).hom := by simp
  rw [e]
  exact (respects_rowIso X).inv.comp (Respects.comp hf (respects_rowIso Y) fun _ => hY)
    fun _ => hX

/-- A rebracketing of a row without entries draws nothing. -/
theorem figure_struct_of_ends_eq_nil {U U' : FreeMonoidalCategory (C × Bool)} (s : U ⟶ U')
    (h : ends U = []) : (RibbonDiagramB.struct s).figure = ⊥ := by
  simp only [RibbonDiagramB.figure, h, List.zip_nil_right, List.not_mem_nil, iSup_false, iSup_bot]

/-- The arrow of a kept coupon with the tags forgotten. -/
theorem arrow_coupon [BraidedCategory C] {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    (hX : ∀ a ∈ ends X, a.1.visible = true) (hY : ∀ a ∈ ends Y, a.1.visible = true)
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    Arrow.mk ((rowIso (eraseRow.obj X)).hom ≫ ((eraseIso X).inv ≫ toHom f ≫ (eraseIso Y).hom) ≫
        (rowIso (eraseRow.obj Y)).inv) =
      forget.mapArrow.obj (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) := by
  let R := isRecolouring_forget (C := C) (Iso.refl _)
  have hp : ∀ {Z}, (∀ a ∈ ends Z, a.1.visible = true) →
      tensorList (endObjs (eraseRow.obj Z)) = (tensorList (endObjs Z) : Tagged C).obj :=
    fun {Z} hZ => (congrArg (fun W => tensorList (endObjs W)) (eraseRow_obj_eq hZ)).trans
      (R.obj_rowProduct Z).symm
  have congrIso : ∀ {U U' : FreeMonoidalCategory (C × Bool)}, U = U' →
      (rowIso U).hom ≍ (rowIso U').hom := by
    rintro U _ rfl
    rfl
  have hr : ∀ {Z}, (∀ a ∈ ends Z, a.1.visible = true) →
      (rowIso (eraseRow.obj Z)).hom ≍ toHom (rowIso Z).hom := fun {Z} hZ =>
    (congrIso (eraseRow_obj_eq hZ)).trans (R.map_rowIso Z).symm
  refine LatticeConjectures.Skein.arrow_mk_eq_of_heq (hp hX) (hp hY) ?_
  change _ ≍ toHom (rowIso X).hom ≫ toHom f ≫ toHom (rowIso Y).inv
  refine heq_comp (hp hX) (obj_eraseRow hX) (hp hY) (hr hX) ?_
  refine heq_comp (obj_eraseRow hX) (obj_eraseRow hY) (hp hY) ?_
    (LatticeConjectures.Skein.inv_heq _ (forget.mapIso (rowIso Y)) (hp hY) (obj_eraseRow hY)
      (hr hY))
  refine (heq_comp (obj_eraseRow hX) rfl (obj_eraseRow hY)
    (LatticeConjectures.Skein.inv_heq (eraseIso X) (Iso.refl _) rfl (obj_eraseRow hX)
      (eraseIso_heq hX))
    (heq_comp rfl rfl (obj_eraseRow hY) HEq.rfl (eraseIso_heq hY))).trans ?_
  exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- **The figure of an erased pure expression is the erased figure.** -/
theorem figure_eraseExpression [BraidedCategory C] {X Y : FreeMonoidalCategory (Tagged C × Bool)}
    (E : RibbonDiagramB (Tagged C) X Y) (hp : IsPureSpace E.figure) :
    (eraseExpression E).figure = eraseSpace E.figure := by
  induction E with
  | id X => exact cylinder_keptPoints (pts_boundary_eraseRow X)
  | comp f g hf hg =>
    simp only [eraseExpression, RibbonDiagramB.figure, eraseSpace_sup, eraseSpace_map]
    rw [hf (hp.mono le_sup_left).of_map, hg (hp.mono le_sup_right).of_map]
  | tensor f g hf hg =>
    change (eraseExpression f).figure.map _ ⊔ (eraseExpression g).figure.map _ =
      eraseSpace (_ ⊔ _)
    rw [eraseSpace_sup, eraseSpace_map, eraseSpace_map, hf (hp.mono le_sup_left).of_map,
      hg (hp.mono le_sup_right).of_map]
  | @struct X Y s =>
    simp only [eraseExpression, RibbonDiagramB.figure, eraseSpace_iSup]
    rw [zip_places_eraseRow (ends_eq_of_hom s), iSup_mem_filterMap]
    refine iSup_congr fun z => iSup_congr fun _ => ?_
    obtain ⟨m, ⟨W, v, i, e⟩, b⟩ := z
    change _ = eraseSpace
      ((boundary (.of ((⟨W, v, i, e⟩ : Tagged C), b))).tubeFigure (Block.slide m.1 m.2))
    rw [← tubeFigure_keptPoints (pts_boundary_eraseRow (.of (⟨W, v, i, e⟩, b)))]
    cases v
    · exact (tubeFigure_empty _).symm
    · rfl
  | crossing X Y =>
    simp only [eraseExpression, RibbonDiagramB.figure, Boundary.braidFigure, eraseSpace_sup,
      tubeFigure_keptPoints (pts_boundary_eraseRow X),
      tubeFigure_keptPoints (pts_boundary_eraseRow Y)]
  | crossingInv X Y =>
    simp only [eraseExpression, RibbonDiagramB.figure, eraseSpace_sup,
      tubeFigure_keptPoints (pts_boundary_eraseRow X),
      tubeFigure_keptPoints (pts_boundary_eraseRow Y)]
  | twist X => exact tubeFigure_keptPoints (pts_boundary_eraseRow X) _
  | twistInv X => exact tubeFigure_keptPoints (pts_boundary_eraseRow X) _
  | cup W =>
    obtain ⟨W, _ | _, i, e⟩ := W
    · refine Eq.trans ?_ (eraseSpace_eq_bot (T := (point ((⟨W, false, i, e⟩ : Tagged C), true)
        ).arcsFigure true 0) (fun z hz => by rw [(arcsFigure_point true 0 _).1 z hz])
        (arcsFigure_point true 0 _).2).symm
      exact figure_struct_of_ends_eq_nil _ rfl
    · refine Eq.trans ?_ (eraseSpace_eq_map (T := (point ((⟨W, true, i, e⟩ : Tagged C), true)
        ).arcsFigure true 0) (fun z hz => by rw [(arcsFigure_point true 0 _).1 z hz])
        (fun w hw => ((arcsFigure_point true 0 _).2.subset hw).elim)).symm
      exact LatticeConjectures.Skein.arcsFigure_of_pts forget
        (LatticeConjectures.Skein.pts_boundary_mapRow forget (.of ((⟨W, true, i, e⟩ : Tagged C),
          true))) true 0
  | cap W =>
    obtain ⟨W, _ | _, i, e⟩ := W
    · refine Eq.trans ?_ (eraseSpace_eq_bot (T := (point ((⟨W, false, i, e⟩ : Tagged C), true)
        ).arcsFigure false 0) (fun z hz => by rw [(arcsFigure_point false 0 _).1 z hz])
        (arcsFigure_point false 0 _).2).symm
      exact figure_struct_of_ends_eq_nil _ rfl
    · refine Eq.trans ?_ (eraseSpace_eq_map (T := (point ((⟨W, true, i, e⟩ : Tagged C), true)
        ).arcsFigure false 0) (fun z hz => by rw [(arcsFigure_point false 0 _).1 z hz])
        (fun w hw => ((arcsFigure_point false 0 _).2.subset hw).elim)).symm
      exact LatticeConjectures.Skein.arcsFigure_of_pts forget
        (LatticeConjectures.Skein.pts_boundary_mapRow forget (.of ((⟨W, true, i, e⟩ : Tagged C),
          true))) false 0
  | coupon X Y f =>
    by_cases hk : IsKept (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))
    · obtain ⟨hX, hY⟩ := forall_visible_of_isKept hp hk
      rw [eraseExpression, dif_neg fun h => h.2.2 hk]
      simp only [RibbonDiagramB.figure, eraseSpace_sup, eraseSpace_legs]
      refine congrArg _ (Prod.ext ?_ ?_)
      · exact (eq_empty_of_forall_notMem fun _ hz => by
          obtain ⟨z, ⟨hz, -⟩, -⟩ := hz
          exact hz).symm
      · refine Set.ext fun w => ⟨?_, ?_⟩
        · rintro rfl
          exact ⟨_, ⟨rfl, hk⟩, Prod.ext rfl (arrow_coupon hX hY f).symm⟩
        · rintro ⟨_, ⟨rfl, -⟩, rfl⟩
          exact Prod.ext rfl (arrow_coupon hX hY f).symm
    · obtain ⟨hX, hY, -⟩ := forall_invisible_of_not_isKept hp hk
      rw [eraseExpression, dif_pos ⟨ends_eraseRow_eq_nil.2 hX, ends_eraseRow_eq_nil.2 hY, hk⟩]
      rw [figure_struct_of_ends_eq_nil _ (ends_eraseRow_eq_nil.2 hX)]
      simp only [RibbonDiagramB.figure, eraseSpace_sup, eraseSpace_legs,
        ends_eraseRow_eq_nil.2 hX, ends_eraseRow_eq_nil.2 hY, List.zip_nil_right]
      have h0 : eraseSpace ((∅, {(unitSquare.domRestrict square,
          Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))}) : Figure (Tagged C)) = ⊥ :=
        Prod.ext (eq_empty_of_forall_notMem fun _ hz => by
            obtain ⟨z, ⟨hz, -⟩, -⟩ := hz
            exact hz)
          (eq_empty_of_forall_notMem fun _ hw => by
            obtain ⟨w, ⟨hw, hkw⟩, -⟩ := hw
            rw [mem_singleton_iff.1 hw] at hkw
            exact hk hkw)
      simp only [h0, List.not_mem_nil, iSup_false, iSup_bot, sup_bot_eq]

/-- **The value of an erased pure expression is the value of the expression.** -/
theorem eval_eraseExpression [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : FreeMonoidalCategory (Tagged C × Bool)} (E : RibbonDiagramB (Tagged C) X Y)
    (hp : IsPureSpace E.figure) :
    (eraseIso X).hom ≫ RibbonDiagramB.eval θ (eraseExpression E) =
      toHom (RibbonDiagramB.eval (twist θ) E) ≫ (eraseIso Y).hom := by
  induction E with
  | id X => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | comp f g hf hg =>
    change _ ≫ _ ≫ _ = (toHom _ ≫ toHom _) ≫ _
    rw [reassoc_of% (hf (hp.mono le_sup_left).of_map), hg (hp.mono le_sup_right).of_map,
      Category.assoc]
  | tensor f g hf hg =>
    exact (tensorHom_comm (hf (hp.mono le_sup_left).of_map).symm
      (hg (hp.mono le_sup_right).of_map).symm).symm
  | struct s => exact (eraseIso_natural s).symm
  | crossing X Y =>
    exact (BraidedCategory.braiding_naturality (eraseIso X).hom (eraseIso Y).hom)
  | crossingInv X Y =>
    change ((eraseIso Y).hom ⊗ₘ (eraseIso X).hom) ≫ (β_ _ _).inv =
      (β_ _ _).inv ≫ ((eraseIso X).hom ⊗ₘ (eraseIso Y).hom)
    rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality]
    exact (Iso.inv_hom_id_assoc _ _).symm
  | twist X => exact θ.hom.naturality (eraseIso X).hom
  | twistInv X => exact θ.inv.naturality (eraseIso X).hom
  | cup W =>
    obtain ⟨W, _ | _, i, e⟩ := W
    · change 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv =
        η_ W Wᘁ ≫ ((e rfl).hom ⊗ₘ (dualUnitIso (e rfl)).hom)
      rw [Category.id_comp, ← cancel_mono (λ_ (𝟙_ C)).hom, Iso.inv_hom_id, Category.assoc]
      exact (coevaluation_dualUnitIso (e rfl)).symm
    · exact (Category.id_comp _).trans ((congrArg _ (MonoidalCategory.id_tensorHom_id _ _)).trans
        (Category.comp_id _)).symm
  | cap W =>
    obtain ⟨W, _ | _, i, e⟩ := W
    · change ((dualUnitIso (e rfl)).hom ⊗ₘ (e rfl).hom) ≫ (λ_ (𝟙_ C)).hom =
        ε_ W Wᘁ ≫ 𝟙 (𝟙_ C)
      rw [Category.comp_id, ← evaluation_dualUnitIso (e rfl),
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id, Category.id_comp]
    · exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
        (Category.id_comp _)).trans (Category.comp_id _).symm
  | coupon X Y f =>
    by_cases hk : IsKept (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))
    · rw [eraseExpression, dif_neg fun h => h.2.2 hk]
      exact Iso.hom_inv_id_assoc (eraseIso X) _
    · obtain ⟨hX, hY, hf⟩ := forall_invisible_of_not_isKept hp hk
      have hX' := ends_eraseRow_eq_nil.2 hX
      have hY' := ends_eraseRow_eq_nil.2 hY
      rw [eraseExpression, dif_pos ⟨hX', hY', hk⟩]
      have vX : (RibbonDiagramB.obj X).visible = false := by
        rw [visible_obj]; simpa using hX
      have vY : (RibbonDiagramB.obj Y).visible = false := by
        rw [visible_obj]; simpa using hY
      change _ ≫ (FreeMonoidalCategory.project signedObj).map (_ ≫ inv _) = toHom f ≫ _
      rw [Functor.map_comp, Functor.map_inv]
      refine (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 ?_)
      exact (eraseIso_toUnit X vX hX').trans ((hf vX vY).symm.trans
        ((congrArg (toHom f ≫ ·) (eraseIso_toUnit Y vY hY').symm).trans
          (Category.assoc _ _ _).symm))

end FieldTheoryResults.RTDefect.Tagged

end
