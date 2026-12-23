/-
Ribbons that slide in the plane of the centres between two rows with the same word.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.Pushdown.DrawnRow

/-!
# Slides between rows

Two centred boundaries with the same word are joined by ribbons that slide in the plane of the
centres, each as a graph over the height; the value of this diagram is the identity of the word.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.places`: the places of the points of a boundary, in their order.
* `DefectTQFT.FrobeniusNetwork.slidePath`: the place of a sliding point at each height.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_slide`: the diagram and its value.
* `DefectTQFT.FrobeniusNetwork.map_squeeze_planarFigure`,
  `DefectTQFT.FrobeniusNetwork.planarFigure_union`: planar ribbons in stacks.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The second coordinate of the `i`-th point of a boundary. -/
def place (B : Boundary C) (i : Fin B.colWord.length) : ℝ :=
  (B.pointList.get (i.cast (by rw [Boundary.colWord, List.length_map]))).1.2

/-- The places of the points of a boundary, in their order. -/
def places (B : Boundary C) : List ℝ :=
  B.pointList.map fun a => a.1.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem length_places (B : Boundary C) : (places B).length = B.colWord.length := by
  simp [places, Boundary.colWord]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem places_getElem (B : Boundary C) (i : Fin B.colWord.length) :
    (places B)[i.1]'(by rw [length_places]; exact i.2) = place B i := by
  simp [places, place]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places lie in the open interval. -/
theorem place_mem (B : Boundary C) (i : Fin B.colWord.length) : place B i ∈ Ioo (0 : ℝ) 1 :=
  (B.mem_openSquare _ (B.mem_pointList.1 (List.get_mem _ _))).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a centred boundary increase. -/
theorem strictMono_place {B : Boundary C} (hB : B.IsCentred) : StrictMono (place B) :=
  fun _ _ hij => List.pairwise_iff_getElem.1 hB.pairwise_pointList _ _ _ _ hij

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a centred boundary, by their places and colours. -/
theorem pts_eq_range {B : Boundary C} (hB : B.IsCentred) :
    B.pts = range fun i : Fin B.colWord.length =>
      (((1 / 2 : ℝ), place B i), ((1 : ℝ), (0 : ℝ)), (B.colWord.get i).1, (B.colWord.get i).2) := by
  ext a
  rw [← B.mem_pointList]
  constructor
  · intro ha
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
    refine ⟨⟨n, by rw [Boundary.colWord, List.length_map]; exact hn⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hB _ (B.mem_pointList.1 ha)
    refine Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm ?_)
    simp [Boundary.colWord]
  · rintro ⟨i, rfl⟩
    have hm : B.pointList.get (i.cast (by rw [Boundary.colWord, List.length_map])) ∈ B.pointList :=
      List.get_mem _ _
    obtain ⟨h1, h2⟩ := hB _ (B.mem_pointList.1 hm)
    convert hm using 1
    refine Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm ?_)
    exact (List.getElem_map _).trans rfl

/-- The place at each height of a point that slides from `a` to `b`. -/
def slidePath (a b t : ℝ) : ℝ :=
  (1 - smoothStep (1 / 3) (2 / 3) t) * a + smoothStep (1 / 3) (2 / 3) t * b

theorem contDiff_slidePath (a b : ℝ) : ContDiff ℝ ∞ (slidePath a b) := by
  have h := contDiff_smoothStep (1 / 3 : ℝ) (2 / 3)
  exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The identity between boundaries with one word, between the objects of the words. -/
theorem evalObjIso_inv_eqToHom_hom {X Y : Boundary C} (h : X.colWord = Y.colWord)
    (e : X.evalObj = Y.evalObj) :
    X.evalObjIso.inv ≫ eqToHom e ≫ Y.evalObjIso.hom = (castIso signedObj h).hom := by
  have key : ∀ {L M : List C} {l l' : List (C × Bool)} (e₁ : L = l.map signedObj)
      (e₂ : M = l'.map signedObj) (e : tensorList L = tensorList M) (h : l = l'),
      (eqToIso (congrArg tensorList e₁) ≪≫ tensorListIso signedObj l).inv ≫ eqToHom e ≫
        (eqToIso (congrArg tensorList e₂) ≪≫ tensorListIso signedObj l').hom =
          (castIso signedObj h).hom := by
    intro L M l l' e₁ e₂ e h
    subst h e₁ e₂
    simp
  exact key X.map_ptObj_pointList Y.map_ptObj_pointList e h

/-- **Ribbons that slide between two rows with one word.** -/
theorem exists_slide (hθ : TensorCat.IsRibbon θ) {X Y : Boundary C} (hX : X.IsCentred)
    (hY : Y.IsCentred) (h : X.colWord = Y.colWord) :
    ∃ E : Diagram X Y, E.figure.2 = ∅ ∧
      (∀ z, z ∈ E.figure.1 ↔ ∃ i : Fin X.colWord.length, z ∈ (planarFigure (Icc 0 1)
        (slidePath (place X i) (place Y (i.cast (congrArg List.length h)))) (X.colWord.get i)).1) ∧
      planarValue hθ E hX hY = (castIso signedObj h).hom := by
  set b : Fin X.colWord.length → ℝ := fun i => place Y (i.cast (congrArg List.length h)) with hb
  let L := Lanes.slide (place X) b (place_mem X) (fun i => place_mem Y _)
    (strictMono_place hX).injective fun i j hij =>
      strictMono_place hY ((strictMono_place hX).lt_iff_lt.1 hij : i < j)
  let W := L.tracks (fun i => (X.colWord.get i).1) fun i => (X.colWord.get i).2
  have h0 : X.pts = (W.boundary 0).pts := by
    rw [pts_eq_range hX]
    refine congrArg range (funext fun i => ?_)
    show _ = (L.pos i 0, _)
    rw [Lanes.slide_pos_zero]
    rfl
  have h1 : Y.pts = (W.boundary 1).pts := by
    have e : ∀ i : Fin X.colWord.length,
        Y.colWord.get (i.cast (congrArg List.length h)) = X.colWord.get i := fun i => by
      simp [h]
    rw [pts_eq_range hY]
    refine ((Fin.castOrderIso (congrArg List.length h)).surjective.range_comp _).symm.trans
      (congrArg range (funext fun i => ?_))
    show (((1 / 2 : ℝ), b i), _, (Y.colWord.get (i.cast (congrArg List.length h))).1,
        (Y.colWord.get (i.cast (congrArg List.length h))).2) =
      (L.pos i 1, _)
    rw [Lanes.slide_pos_one, e]
    rfl
  obtain ⟨E, hE⟩ := W.exists_diagram X Y h0 h1
  have hfig : ∀ z, z ∈ E.figure.1 ↔ ∃ i, z ∈ (planarFigure (Icc 0 1)
      (slidePath (place X i) (b i)) (X.colWord.get i)).1 := by
    intro z
    have hd : ∀ i s, deriv (fun t : ℝ => ((1 / 2 : ℝ), slidePath (place X i) (b i) t, t)) s =
        W.velocity i s := fun i s => by
      rw [← W.deriv_curve]
      rfl
    rw [hE]
    constructor
    · rintro ⟨i, s, hs, a, ha, β, hβ, c, rfl⟩
      refine ⟨i, s, hs, a, ha, β, hβ, c, ?_⟩
      rw [hd]
      rfl
    · rintro ⟨i, s, hs, a, ha, β, hβ, c, rfl⟩
      refine ⟨i, s, hs, a, ha, β, hβ, c, ?_⟩
      rw [hd]
      rfl
  refine ⟨E, by rw [hE]; rfl, hfig, ?_⟩
  have hw : X.pointList.map Boundary.ptObj = Y.pointList.map Boundary.ptObj := by
    rw [X.map_ptObj_pointList, Y.map_ptObj_pointList, h]
  rw [planarValue, (isCentredEvaluation_presentedVal hθ).upright hX hY E (congrArg tensorList hw)
    hw (by rw [hE]; rfl) fun z hz => ?_]
  · exact evalObjIso_inv_eqToHom_hom h _
  · obtain ⟨i, s, -, a, ha, β, hβ, c, rfl⟩ := (hfig z).1 hz
    have hd : deriv (fun t : ℝ => ((1 / 2 : ℝ), slidePath (place X i) (b i) t, t)) s =
        ((0 : ℝ), deriv (slidePath (place X i) (b i)) s, (1 : ℝ)) :=
      ((hasDerivAt_const s _).prodMk (((contDiff_slidePath _ _).differentiable (by simp)
        s).hasDerivAt.prodMk (hasDerivAt_id s))).deriv
    refine ⟨rfl, ?_, ?_⟩
    · rw [hd]
      simpa using mul_ne_zero ha.ne' (outward_ne_zero _)
    · rw [hd]
      simpa using hβ

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A planar ribbon in one half of a stack. -/
theorem map_squeeze_planarFigure (top : Bool) {p q : ℝ} (hpq : p < q) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : ∀ h ∈ Icc p q, g ((level top + h) / 2) = f h) (a : C × Bool) :
    (planarFigure (Icc p q) f a).map (squeeze top) =
      planarFigure (Icc ((level top + p) / 2) ((level top + q) / 2)) g a := by
  have hs : squeeze top = planarMap (fun _ y => y) fun h => (level top + h) / 2 := by
    funext x
    simp [squeeze, planarMap]
  have hu : ∀ h : ℝ, 0 < deriv (fun h : ℝ => (level top + h) / 2) h := fun h => by
    have hd : HasDerivAt (fun h : ℝ => (level top + h) / 2) (1 / 2) h :=
      ((hasDerivAt_id h).const_add (level top)).div_const 2
    rw [hd.deriv]
    norm_num
  have hf' : Differentiable ℝ fun k : ℝ => f (2 * k - level top) := by fun_prop
  rw [hs, RowPicture.map_planarFigure (f' := fun k => f (2 * k - level top)) (by fun_prop)
    (by fun_prop) hu hf hf' (fun h => by congr 1; ring)]
  have hi : (fun h : ℝ => (level top + h) / 2) '' Icc p q =
      Icc ((level top + p) / 2) ((level top + q) / 2) := by
    ext k
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨h, hh, rfl⟩
      constructor <;> linarith [hh.1, hh.2]
    · intro hk
      exact ⟨2 * k - level top, ⟨by linarith [hk.1], by linarith [hk.2]⟩, by ring⟩
  rw [hi]
  refine curveFigureOn_congr (by linarith) (by fun_prop) (by fun_prop) (fun k hk => ?_)
    (fun _ _ => rfl) _ _
  have hk' : 2 * k - level top ∈ Icc p q := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have e' := e _ hk'
  rw [show (level top + (2 * k - level top)) / 2 = k by ring] at e'
  rw [e']

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A planar ribbon over two adjacent intervals. -/
theorem planarFigure_union {p q t : ℝ} (h₁ : p ≤ q) (h₂ : q ≤ t) (f : ℝ → ℝ) (a : C × Bool) :
    (planarFigure (Icc p t) f a).1 =
      (planarFigure (Icc p q) f a).1 ∪ (planarFigure (Icc q t) f a).1 := by
  rw [planarFigure, ← Icc_union_Icc_eq_Icc h₁ h₂, curveFigureOn_union]
  rfl

end DefectTQFT.FrobeniusNetwork

end
