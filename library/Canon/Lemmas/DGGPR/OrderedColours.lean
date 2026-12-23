/-
A surface that can be filled and cannot be cofilled.
-/
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.RibbonGraph.Diagrams
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Colours ordered by an integer degree

A coupon with one ribbon to a pole gives the ball as a filling of the sphere with one point.
The thin monoidal category of the integers, with one morphism `a ⟶ b` when `a ≤ b` and addition as
product, is rigid.  In it a coupon cannot lower the degree, so no graph absorbs a single positive
point of degree one: the sphere with this point has a filling and no cofilling.

## Main results

* `DGGPR.OrderedColours.exists_filling`: the sphere with the point bounds a ball.
* `DGGPR.OrderedColours.isEmpty_cofilling`: no cobordism leads from it to the empty surface.
* `DGGPR.OrderedColours.vector_fill`: in the lines of the surfaces with fillings every filling
  gives `1`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB BordismB Set CGP.UnitBall

noncomputable section

universe v u

namespace DGGPR

section PoleCoupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The square of the coupon: in the plane `y = 1/2`, under the point over the first pole. -/
def polePlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 16 + 1 / 8 * q.1, 1 / 2, 11 / 16 + 1 / 16 * q.2)

theorem hasFDerivAt_polePlaque (q : ℝ × ℝ) :
    HasFDerivAt polePlaque (((1 / 8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
  ((hasFDerivAt_fst.const_mul _).const_add _).prodMk
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_snd.const_mul _).const_add _))

theorem fderiv_polePlaque (q v : ℝ × ℝ) :
    fderiv ℝ polePlaque q v = (1 / 8 * v.1, 0, 1 / 16 * v.2) := by
  rw [(hasFDerivAt_polePlaque q).fderiv]
  simp

theorem polePlaque_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (polePlaque q).1 ∈ Ioo (1 / 8 : ℝ) (3 / 8) ∧ (polePlaque q).2.1 = 1 / 2 ∧
      (polePlaque q).2.2 ∈ Ioo (5 / 8 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩ <;> simp only [polePlaque] <;> linarith

/-- Points near the upright part over the first pole lie in the tube. -/
theorem mem_tubeNhd_of_upright {p : ℝ × ℝ × ℝ} (hx : p.1 ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hy : p.2.1 = 1 / 2) (hz : p.2.2 ∈ Ioo (5 / 8 : ℝ) 1) : p ∈ tubeNhd := by
  have h0 : (0 : ℝ) ≤ 2 * p.2.2 - 1 := by linarith [hz.1]
  have ht : Real.sqrt (2 * p.2.2 - 1) ^ 2 = 2 * p.2.2 - 1 := Real.sq_sqrt h0
  have hn := Real.sqrt_nonneg (2 * p.2.2 - 1)
  have hlo : 1 / 2 ≤ Real.sqrt (2 * p.2.2 - 1) := by nlinarith [hz.1]
  have hhi : Real.sqrt (2 * p.2.2 - 1) < 1 := by nlinarith [hz.2]
  refine ⟨(Real.sqrt (2 * p.2.2 - 1), 0, 1 / 4 - p.1),
    ⟨by rw [abs_of_nonneg hn]; exact hhi, by nlinarith [hx.1, hx.2]⟩, ?_⟩
  simp only [cubeTube]
  rw [bendSide_of_ge (by linarith), bendCap_of_le_abs (by rw [abs_of_nonneg hn]; linarith)]
  ext <;> simp [hy, ht]
  all_goals ring

/-- The ribbon graph of a coupon with one ribbon upwards out of its top base. -/
@[reducible] def poleGraph : RibbonGraphB where
  ribbons := 1
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [(0, false)] else []
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg _ _ _ _ h := by simp at h

theorem isFree_poleGraph_iff (b : Fin poleGraph.ribbons × Bool) :
    poleGraph.IsFree b ↔ b.2 = true := by
  constructor
  · intro h
    by_contra hb
    refine h.2 (0 : Fin 1) true ?_
    simp only [Bool.not_eq_true] at hb
    show b ∈ [((0 : Fin 1), false)]
    exact List.mem_singleton.2 (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) hb)
  · intro h
    refine ⟨rfl, fun c top hb => ?_⟩
    cases top
    · simp at hb
    · simp only [if_true, List.mem_singleton] at hb
      rw [hb] at h
      simp at h

/-- The place of the ribbon on the top face. -/
abbrev polePlace : ℝ × ℝ := (1 / 4, 1 / 2)

theorem polePlace_mem : polePlace ∈ openSquare := ⟨by norm_num, by norm_num⟩

/-- The top face: the one point of colour `X`. -/
abbrev poleBoundary (X : C) : Boundary C :=
  Boundary.single polePlace polePlace_mem (0, -1) (by simp) X true

/-- The drawing: the coupon `f` and its ribbon up to the top face. -/
def poleDrawing {X : C} (f : 𝟙_ C ⟶ X) :
    Diagram (Boundary.empty : Boundary C) (poleBoundary X) where
  graph := poleGraph
  colouring :=
    ⟨fun _ => X, fun c => eqToHom (by simp [baseColour, tensorList]) ≫ f ≫
      eqToHom (by simp [baseColour, tensorList, legColour, upward])⟩
  strand _ := vsegment polePlace (3 / 4) 1
  framing _ _ := (0, -1, 0)
  plaque _ := polePlaque
  boundary_covered top a ha := by
    cases top
    · exact ha.elim
    · obtain rfl : a = (polePlace, ((0, -1) : ℝ × ℝ), X, true) := ha
      exact ⟨(0, true), (isFree_poleGraph_iff _).2 rfl, by simp [vsegment, level]⟩
  plaque_upward _ q _ := by rw [fderiv_polePlaque]; norm_num
  strand_contDiff _ := contDiff_vsegment _ _ _
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := by unfold polePlaque; fun_prop
  framing_independent _ _ _ := by
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := ((0, -1) : ℝ × ℝ)) (by simp) (by norm_num)
  plaque_immersion _ q _ v w h := by
    rw [fderiv_polePlaque, fderiv_polePlaque] at h
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, true_and] at h
    exact Prod.ext (h.1.resolve_right (by norm_num)) (h.2.resolve_right (by norm_num))
  annular_periodic _ h := by simp at h
  strand_injective r r' s s' _ _ h :=
    ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) c c', ?_⟩
    simp only [polePlaque, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, true_and] at h
    exact Prod.ext (h.1.resolve_right (by norm_num)) (h.2.resolve_right (by norm_num))
  strand_plaque r c s q hs hq h := by
    simp only [vsegment, polePlaque, Prod.mk.injEq, true_and] at h
    refine ⟨false, true, ?_, ?_, ?_⟩
    · simp [Subsingleton.elim (α := Fin 1) r 0]
    · simp only [level]; norm_num; linarith [hs.1, hq.2.2]
    · simp only [level]; norm_num; linarith [hs.1, hq.2.2]
  legs_attached c top := by
    cases top
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, List.Forall₂.nil⟩
    · refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
        by norm_num, List.Forall₂.cons ⟨?_, ?_, ?_⟩ List.Forall₂.nil⟩
      · simp [vsegment, polePlaque, level]; norm_num
      · refine ⟨0, 4, by norm_num, ?_⟩
        rw [deriv_vsegment, fderiv_polePlaque, fderiv_polePlaque]
        norm_num [outward]
      · rw [fderiv_polePlaque, fderiv_polePlaque]
        norm_num [det3]
  strand_mem_openCube r s hs h := by
    have h1 : s ≠ 1 := h true ((isFree_poleGraph_iff _).2 rfl)
    have h2 := lt_of_le_of_ne hs.2 h1
    refine ⟨polePlace_mem, ?_, ?_⟩ <;> simp only [vsegment] <;> linarith [hs.1]
  plaque_mem_openCube _ q hq := by
    obtain ⟨hx, hy, hz⟩ := polePlaque_mem hq
    exact ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [hy]; norm_num, by rw [hy]; norm_num⟩,
      by linarith [hz.1], hz.2⟩
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain rfl : e = true := (isFree_poleGraph_iff _).1 hb
    refine ⟨true, (polePlace, ((0, -1) : ℝ × ℝ), X, true), rfl, rfl, rfl, ?_⟩
    exact isVerticalEnd_vsegment polePlace (0, -1) (3 / 4) 1 true true rfl

/-- The pole as a marked point of colour `X`. -/
def poleMark (X : C) : MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := (CGP.sphereRightMark 2).pt
  positive := true
  vec := -(CGP.sphereRightMark 2).vec
  vec_ne_zero := neg_ne_zero.2 (CGP.sphereRightMark 2).vec_ne_zero
  colour := X

/-- The sphere with the pole marked. -/
def poleSphere (X : C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := {poleMark X}
  finite_marks := finite_singleton _
  injOn_pt := injOn_singleton _ _

/-- The ball with a coupon `f` and a ribbon to the pole. -/
def poleBall (B : Model) {X : C} (f : 𝟙_ C ⟶ X) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (poleSphere X) where
  toBordismB := B.W
  graph :=
    { bottom := Boundary.empty
      top := poleBoundary X
      diagram := poleDrawing f
      nhd := tubeNhd
      chart := fun _ => B.chart
      isOpen_nhd := isOpen_tubeNhd
      support_subset_nhd := by
        rintro p ⟨(h | h), -, hp⟩
        · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 h
          simp only [poleDrawing, vsegment] at hp ⊢
          refine mem_tubeNhd_of_upright (by norm_num [polePlace]) rfl ⟨?_, hp.2⟩
          show (5 / 8 : ℝ) < 3 / 4 + (1 - 3 / 4) * s
          linarith [hs.1]
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
          obtain ⟨h1, h2, h3⟩ := polePlaque_mem hq
          exact mem_tubeNhd_of_upright h1 h2 h3
      contMDiffOn_chart := fun _ => B.contMDiffOn_chart
      injOn_chart := fun _ => B.injOn_chart
      preservesAt_chart := fun _ _ hp => B.preservesAt_chart hp
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => by
        obtain rfl : a = (polePlace, ((0, -1) : ℝ × ℝ), X, true) := ha
        obtain ⟨-, -, h⟩ := B.isProductEnd_right (r := 2)
        exact ⟨poleMark X, rfl, ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩, rfl, rfl, h⟩
      marks_top := fun p hp => by
        obtain rfl : p = poleMark X := hp
        obtain ⟨-, -, h⟩ := B.isProductEnd_right (r := 2)
        exact ⟨(polePlace, ((0, -1) : ℝ × ℝ), X, true), rfl,
          ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩, rfl, rfl, h⟩ }
  weight := 0

end PoleCoupon

/-- An integer degree, as a colour. -/
@[ext]
structure OrderedColours where
  /-- The degree. -/
  deg : ℤ

namespace OrderedColours

instance : Preorder OrderedColours := Preorder.lift deg

instance : MonoidalCategoryStruct OrderedColours where
  tensorObj a b := ⟨a.deg + b.deg⟩
  tensorUnit := ⟨0⟩
  whiskerLeft a {b c} f := homOfLE (show a.deg + b.deg ≤ a.deg + c.deg from add_le_add le_rfl f.le)
  whiskerRight {a b} f c := homOfLE (show a.deg + c.deg ≤ b.deg + c.deg from add_le_add f.le le_rfl)
  tensorHom {a b c d} f g := homOfLE (show a.deg + c.deg ≤ b.deg + d.deg from add_le_add f.le g.le)
  associator a b c := eqToIso (OrderedColours.ext (add_assoc a.deg b.deg c.deg))
  leftUnitor a := eqToIso (OrderedColours.ext (zero_add a.deg))
  rightUnitor a := eqToIso (OrderedColours.ext (add_zero a.deg))

instance : MonoidalCategory OrderedColours where
  tensorHom_def := by intros; subsingleton

instance : RightRigidCategory OrderedColours where
  rightDual a :=
    { rightDual := ⟨-a.deg⟩
      exact :=
        { coevaluation' := homOfLE (add_neg_cancel a.deg).ge
          evaluation' := homOfLE (neg_add_cancel a.deg).le
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The degree of a product of a list. -/
theorem deg_tensorList : ∀ L : List OrderedColours, (tensorList L).deg = (L.map deg).sum
  | [] => rfl
  | [_] => (List.sum_singleton).symm
  | X :: Y :: L => by
    rw [tensorList, List.map_cons, List.sum_cons, ← deg_tensorList (Y :: L)]
    rfl

variable {Γ : RibbonGraphB} (col : Fin Γ.ribbons → OrderedColours)

/-- The degree that a base of a ribbon carries out of it. -/
def baseDegree (b : Fin Γ.ribbons × Bool) : ℤ :=
  if b.2 = Γ.dir b.1 then (col b.1).deg else -(col b.1).deg

/-- The two bases of a ribbon carry opposite degrees. -/
theorem sum_baseDegree : ∑ b, baseDegree col b = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Fintype.sum_bool]
  cases h : Γ.dir r <;> simp [baseDegree, h]

/-- A leg below a coupon adds its degree, one above it takes it away. -/
theorem deg_legColour (below : Bool) (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour col below b).deg = if below then baseDegree col b else -baseDegree col b := by
  unfold legColour baseDegree upward
  cases below <;> cases b.2 <;> cases Γ.dir b.1 <;> simp <;> rfl

/-- A coupon cannot lower the degree: the degree carried into it is not positive. -/
theorem sum_legs_le (K : Γ.Colouring OrderedColours) (c : Fin Γ.coupons) :
    ∑ top, ∑ b ∈ (Γ.legs c top).toFinset, baseDegree K.ribbon b ≤ 0 := by
  have h : ∀ top, (Γ.baseColour K.ribbon c top).deg =
      if top then -∑ b ∈ (Γ.legs c top).toFinset, baseDegree K.ribbon b
      else ∑ b ∈ (Γ.legs c top).toFinset, baseDegree K.ribbon b := fun top => by
    rw [baseColour, deg_tensorList, List.map_map, List.sum_toFinset _ (Γ.legs_nodup c top)]
    cases top
    · simp [Function.comp_def, deg_legColour]
    · simp [Function.comp_def, deg_legColour, List.sum_neg, List.map_map]
  have := (K.coupon c).le
  rw [Fintype.sum_bool]
  change (Γ.baseColour K.ribbon c false).deg ≤ (Γ.baseColour K.ribbon c true).deg at this
  rw [h, h] at this
  simp only [Bool.false_eq_true, if_true, if_false] at this
  linarith

/-- No diagram has the degree leave all its free bases downwards. -/
theorem not_forall_free (K : Γ.Colouring OrderedColours)
    (h : ∀ b, Γ.IsFree b → baseDegree K.ribbon b = -1) (hne : ∃ b, Γ.IsFree b) : False := by
  classical
  let w := baseDegree K.ribbon
  let ann := Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true
  let free := Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.IsFree b
  let legs := Finset.univ.biUnion fun ct : Fin Γ.coupons × Bool => (Γ.legs ct.1 ct.2).toFinset
  have hann : ∑ b ∈ ann, w b = 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Fintype.sum_bool]
    cases hr : Γ.annular r
    · simp
    · cases hd : Γ.dir r <;> simp [w, baseDegree, hd]
  have hlegs : ∑ b ∈ legs, w b ≤ 0 := by
    rw [Finset.sum_biUnion]
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_nonpos fun c _ => sum_legs_le K c
    · intro x _ y _ hxy
      exact List.disjoint_toFinset_iff_disjoint.2 (Γ.legs_disjoint _ _ _ _ hxy)
  have hfree : ∑ b ∈ free, w b < 0 := by
    obtain ⟨b, hb⟩ := hne
    rw [Finset.sum_congr rfl fun b hb => h b (Finset.mem_filter.1 hb).2]
    simpa using Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
  have hsum := sum_baseDegree K.ribbon
  have hu : (Finset.univ : Finset (Fin Γ.ribbons × Bool)) = ann ∪ legs ∪ free := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    cases hb : Γ.annular b.1
    · by_cases hl : b ∈ legs
      · exact Or.inl (Or.inr hl)
      · refine Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, fun c top hm => hl ?_⟩)
        exact Finset.mem_biUnion.2 ⟨(c, top), Finset.mem_univ _, List.mem_toFinset.2 hm⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
  have hal : Disjoint ann legs := Finset.disjoint_left.2 fun b hb hl => by
    obtain ⟨ct, -, hm⟩ := Finset.mem_biUnion.1 hl
    exact Γ.annular_not_leg b.1 b.2 ct.1 ct.2 (Finset.mem_filter.1 hb).2 (List.mem_toFinset.1 hm)
  have hf : Disjoint (ann ∪ legs) free := Finset.disjoint_left.2 fun b hb hl => by
    have hF := (Finset.mem_filter.1 hl).2
    rcases Finset.mem_union.1 hb with hb | hb
    · exact Bool.false_ne_true (hF.1.symm.trans (Finset.mem_filter.1 hb).2)
    · obtain ⟨ct, -, hm⟩ := Finset.mem_biUnion.1 hb
      exact hF.2 ct.1 ct.2 (List.mem_toFinset.1 hm)
  rw [hu, Finset.sum_union hf, Finset.sum_union hal] at hsum
  linarith

/-- The sphere with a positive point of degree one. -/
abbrev pointedSphere : DecoratedSurface OrderedColours := poleSphere ⟨1⟩

/-- The sphere with the point bounds the ball with one coupon. -/
theorem exists_filling : Nonempty (DecoratedCobordism DecoratedSurface.empty pointedSphere) := by
  obtain ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ := exists_ballBordism
  exact ⟨poleBall ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ (homOfLE (show (0 : ℤ) ≤ 1 from zero_le_one))⟩

/-- The sphere with the point has no cofilling. -/
theorem isEmpty_cofilling :
    IsEmpty (DecoratedCobordism pointedSphere DecoratedSurface.empty) := by
  refine ⟨fun M => ?_⟩
  let D := M.graph.diagram
  have hpt : ∀ p ∈ pointedSphere.marks, p.colour = (⟨1⟩ : OrderedColours) ∧ p.positive = true := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  refine not_forall_free D.colouring (fun b hb => ?_) ?_
  · obtain ⟨top, a, ha, hc, hd, -⟩ := D.free_end b hb
    cases top
    · obtain ⟨p, hp, _, hac, had, -⟩ := M.graph.bottom_end a ha
      have hdeg : (D.colouring.ribbon b.1).deg = 1 := by rw [hc, hac, (hpt p hp).1]
      have hup : D.graph.upward b false = true := hd.symm.trans (had.trans (hpt p hp).2)
      have hne : b.2 ≠ D.graph.dir b.1 := fun e => by simp [upward, e] at hup
      simp [baseDegree, hne, hdeg]
    · obtain ⟨p, hp, -⟩ := M.graph.top_end a ha
      exact hp.elim
  · obtain ⟨a, ha, -⟩ := M.graph.marks_bottom _
      (rfl : poleMark (⟨1⟩ : OrderedColours) ∈ pointedSphere.marks)
    obtain ⟨b, hb, -⟩ := D.boundary_covered false a ha
    exact ⟨b, hb⟩

/-- A line for a surface with a filling and zero for the others. -/
def fillObj (S : DecoratedSurface OrderedColours) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (PLift (Nonempty (DecoratedCobordism DecoratedSurface.empty S)) → ℂ)

open Classical in
/-- A cobordism transports the value. -/
def fillMap {S T : DecoratedSurface OrderedColours} (_ : DecoratedCobordism S T) :
    fillObj S ⟶ fillObj T :=
  ModuleCat.ofHom
    { toFun := fun f _ =>
        if h : Nonempty (DecoratedCobordism DecoratedSurface.empty S) then f ⟨h⟩ else 0
      map_add' := fun f g => by funext _; dsimp; split_ifs <;> simp
      map_smul' := fun a f => by funext _; dsimp; split_ifs <;> simp }

/-- The line of the empty surface. -/
def fillUnit : 𝟙_ (ModuleCat.{0} ℂ) ≅ fillObj DecoratedSurface.empty :=
  LinearEquiv.toModuleIso
    { toFun := fun z _ => z
      invFun := fun f => f ⟨⟨DecoratedCobordism.ofIsEmpty _ _ 0⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Every filling gives `1`. -/
theorem vector_fill {S : DecoratedSurface OrderedColours}
    (H : DecoratedCobordism DecoratedSurface.empty S)
    (h : PLift (Nonempty (DecoratedCobordism DecoratedSurface.empty S))) :
    (fillUnit.hom ≫ fillMap H).hom (1 : ℂ) h = 1 :=
  dif_pos ⟨DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface OrderedColours)
    DecoratedSurface.empty 0⟩

end OrderedColours

end DGGPR
