import Canon.Bridge.Proofs.CGP.SlicedInverse
import Canon.Bridge.Proofs.Skein.Ribbon.FigureCores
import Canon.Lemmas.RibbonDiagram.FigureDiagram

/-!
# Rows of strands in figures

A figure without coupons may consist of graphs over the height, one for every end of a line. This
is so for vertical strands over a row and for the slides of a rebracketing, and it is kept by
stacking and by retracting into a half.

## Main definitions

* `RibbonSkein.OtherBridge.HasGraphs`: a figure consists of graphs over the height.
* `RibbonSkein.OtherBridge.nestBlock`, `rowPos`: the places of a nested row.
* `RibbonSkein.OtherBridge.rowSlide`: strands sliding between two lists of places.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

open RibbonDiagramB.OtherBridge (nest)

universe u v

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- The figure consists of the graphs over the height with the coordinates `X i` and `Y i`, with
the ends `e i`, framed along the first coordinate, and has no coupon. -/
structure HasGraphs (F : Figure C) (e : Fin n → C × Bool) (X Y : Fin n → ℝ → ℝ) : Prop where
  flatX : ∀ i, IsFlatPath (X i)
  flatY : ∀ i, IsFlatPath (Y i)
  cores : figureCores F =
    ⋃ i, arcCores (graphCurve (X i) (Y i)) (Icc 0 1) (outward (e i).2) (e i).1
  framed : IsFramedByFirst F
  coupons : F.2 = ∅

theorem gluePath_const (c : ℝ) : gluePath (fun _ => c) (fun _ => c) = fun _ => c := by
  funext t
  simp [gluePath]

/-- Stacking glues the graphs. -/
theorem HasGraphs.stack {F G : Figure C} {e : Fin n → C × Bool} {X Y X' Y' : Fin n → ℝ → ℝ}
    (hF : HasGraphs F e X Y) (hG : HasGraphs G e X' Y') (hX : ∀ i, X' i 0 = X i 1)
    (hY : ∀ i, Y' i 0 = Y i 1) :
    HasGraphs (F.map (squeeze false) ⊔ G.map (squeeze true)) e
      (fun i => gluePath (X i) (X' i)) fun i => gluePath (Y i) (Y' i) where
  flatX i := (hF.flatX i).glue (hG.flatX i)
  flatY i := (hF.flatY i).glue (hG.flatY i)
  cores := by
    have e0 : (· / 2) '' Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
      rw [show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from funext fun t => by ring,
        image_mul_left_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one]
      norm_num
    have e1 : (fun t => (1 + t) / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2) 1 := by
      rw [show (fun t : ℝ => (1 + t) / 2) = (fun t => t / 2) ∘ fun t => 1 + t from rfl, image_comp,
        image_const_add_Icc, show (fun t : ℝ => t / 2) = fun t => (1 / 2) * t from
          funext fun t => by ring,
        image_mul_left_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      norm_num
    rw [figureCores_sup, figureCores_map, figureCores_map, hF.cores, hG.cores, image_iUnion,
      image_iUnion, ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    rw [image_squeeze_false_graph (hF.flatX i) (hG.flatX i) (hF.flatY i) (hG.flatY i) (hX i) (hY i)
        (fun _ h => h.2), image_squeeze_true_graph (hF.flatX i) (hG.flatX i) (hF.flatY i)
        (hG.flatY i) (fun _ h => h.1), e0, e1, ← arcCores_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  framed := (hF.framed.squeeze false).sup (hG.framed.squeeze true)
  coupons := by
    show _ ∪ _ = ∅
    simp [Figure.map, hF.coupons, hG.coupons]

omit [Category.{v} C] in
/-- A retraction in the second coordinate carries graphs to graphs. -/
theorem image_tube_rect_graph {X Y : ℝ → ℝ} (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y)
    (b k : ℝ) (J : Set ℝ) (σ : ℝ) (V : C) :
    mapCore (Block.tube fun _ => Block.rect 0 1 b k) '' arcCores (graphCurve X Y) J σ V =
      arcCores (graphCurve X fun t => b + k * Y t) J σ V := by
  have ht : Differentiable ℝ (Block.tube fun _ => Block.rect 0 1 b k) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  rw [image_mapCore_arcCores ht fun t =>
    (hasDerivAt_graphCurve (hX t) (hY t)).differentiableAt]
  congr 1
  funext t
  simp [Block.tube, graphCurve, Block.app_rect]

/-- The differential of such a retraction. -/
theorem fderiv_tube_rect_first (b k : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (Block.tube fun _ => Block.rect 0 1 b k) p (1, 0, 0) = (1, 0, 0) := by
  rw [Block.fderiv_tube contDiff_const]
  simp [Block.lin_rect]

/-- Retracting into a half moves the graphs. -/
theorem HasGraphs.tube {F : Figure C} {e : Fin n → C × Bool} {X Y : Fin n → ℝ → ℝ}
    (hF : HasGraphs F e X Y) (b k : ℝ) :
    HasGraphs (F.map (Block.tube fun _ => Block.rect 0 1 b k)) e X fun i t => b + k * Y i t where
  flatX := hF.flatX
  flatY i := (hF.flatY i).comp_affine b k
  cores := by
    rw [figureCores_map, hF.cores, image_iUnion]
    exact iUnion_congr fun i => image_tube_rect_graph ((hF.flatX i).contDiff.differentiable
      (by simp)) ((hF.flatY i).contDiff.differentiable (by simp)) b k _ _ _
  framed := hF.framed.map fun p => ⟨1, one_pos, by rw [fderiv_tube_rect_first, one_smul]⟩
  coupons := by simp [Figure.map, hF.coupons]

/-- The tube of a point at the centre has one graph. -/
theorem hasGraphs_tube_point (a : C × Bool) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {X Y : ℝ → ℝ}
    (hX : IsFlatPath X) (hY : IsFlatPath Y) (hpos : ∀ t, (P t).app (1 / 2, 1 / 2) = (X t, Y t))
    (hlin : ∀ t, ∃ c > (0 : ℝ), (P t).lin (1, 0) = (c, 0)) :
    HasGraphs ((RibbonDiagramB.point a).tubeFigure P) (fun _ : Fin 1 => a) (fun _ => X)
      fun _ => Y where
  flatX _ := hX
  flatY _ := hY
  cores := by
    have hγ : (fun s => Block.tube P (1 / 2, 1 / 2, s)) = graphCurve X Y := by
      funext s
      show (((P s).app (1 / 2, 1 / 2)).1, ((P s).app (1 / 2, 1 / 2)).2, s) = _
      rw [hpos]
      rfl
    rw [iUnion_const]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, x, hx, y, hy, c, rfl⟩ := (Boundary.mem_tubeFigure_single rfl hP z).1 hz
      exact ⟨t, ht, x, hx, Prod.ext (congrFun hγ t) (Prod.ext (by rw [← hγ]) rfl)⟩
    · rintro ⟨t, ht, r, hr, rfl⟩
      refine ⟨_, (Boundary.mem_tubeFigure_single rfl hP _).2
        ⟨t, ht, r, hr, 1, one_pos, 0, rfl⟩, ?_⟩
      exact Prod.ext (congrFun hγ t) (Prod.ext (by rw [← hγ]) rfl)
  framed z hz := by
    obtain ⟨t, -, x, hx, y, hy, w, rfl⟩ := (Boundary.mem_tubeFigure_single rfl hP z).1 hz
    obtain ⟨c, hc, e⟩ := hlin t
    have hσ : x * outward a.2 ≠ 0 := mul_ne_zero hx.ne' (by cases a.2 <;> simp [outward])
    refine ⟨y * c, mul_pos hy hc, w / (x * outward a.2), ?_⟩
    show y • (((P t).lin (1, 0)).1, ((P t).lin (1, 0)).2, (0 : ℝ)) + _ = _
    rw [e, smul_smul, div_mul_cancel₀ _ hσ]
    congr 1
    simp
  coupons := Boundary.tubeFigure_snd _ _

/-- The straight path between two blocks moves a point straight. -/
theorem slide_app (m m' : Block) (p : ℝ × ℝ) (t : ℝ) :
    (Block.slide m m' t).app p =
      (1 - smoothStep (1 / 3) (2 / 3) t) • m.app p + smoothStep (1 / 3) (2 / 3) t • m'.app p := by
  ext <;> simp [Block.slide, Block.app] <;> ring

/-- The block of the place `k` of a nested row. -/
def nestBlock (k : ℕ) : Block := Block.rect 0 1 (1 - 1 / 2 ^ k) (1 / 2 ^ (k + 1))

/-- The second coordinate of the place `k` of a nested row. -/
def rowPos (k : ℕ) : ℝ := 1 - 3 / 2 ^ (k + 2)

theorem nestBlock_app_centre (k : ℕ) : (nestBlock k).app (1 / 2, 1 / 2) = (1 / 2, rowPos k) := by
  rw [nestBlock, Block.app_rect, rowPos]
  ext
  · norm_num
  · simp only
    rw [pow_succ, pow_succ, pow_succ]
    field_simp
    ring

theorem rHalf_comp_nestBlock (k : ℕ) : Block.rHalf.comp (nestBlock k) = nestBlock (k + 1) := by
  rw [Block.rHalf, nestBlock, Block.comp_rect, nestBlock]
  congr 1 <;> field_simp <;> ring

theorem lHalf_eq_nestBlock : Block.lHalf = nestBlock 0 := by
  simp [Block.lHalf, nestBlock]

/-- The blocks of the places `o, …, o + n - 1` of a nested row. -/
def nestBlocks (o n : ℕ) : List Block := (List.range n).map fun i => nestBlock (o + i)

theorem length_nestBlocks (o n : ℕ) : (nestBlocks o n).length = n := by simp [nestBlocks]

theorem nestBlocks_add (o a b : ℕ) :
    nestBlocks o (a + b) = nestBlocks o a ++ nestBlocks (o + a) b := by
  simp [nestBlocks, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

section Rows

variable [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem ends_nest : ∀ s : List (C × Bool), RibbonDiagramB.ends (nest s) = s
  | [] => rfl
  | a :: s => congrArg (a :: ·) (ends_nest s)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem places_nest : ∀ s : List (C × Bool),
    RibbonDiagramB.places (nest s) = nestBlocks 0 s.length
  | [] => rfl
  | a :: s => by
    show [Block.lHalf.comp Block.one] ++
      (RibbonDiagramB.places (nest s)).map Block.rHalf.comp = _
    rw [places_nest s, List.length_cons, add_comm, nestBlocks_add]
    congr 1
    · simp [nestBlocks, lHalf_eq_nestBlock]
    · simp [nestBlocks, List.map_map, Function.comp_def, rHalf_comp_nestBlock, add_comm]

/-- Strands sliding from the first places to the second, with the ends of the list. -/
def rowSlide (ms ms' : List Block) (s : List (C × Bool)) : Figure C :=
  ⨆ z ∈ (ms.zip ms').zip s, (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2)

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- Sliding rows side by side. -/
theorem rowSlide_append {ms ms' ns ns' : List Block} {s t : List (C × Bool)}
    (h : ms.length = ms'.length) (h' : ms.length = s.length) :
    rowSlide (ms ++ ns) (ms' ++ ns') (s ++ t) = rowSlide ms ms' s ⊔ rowSlide ns ns' t := by
  rw [rowSlide, List.zip_append h, List.zip_append (by rw [List.length_zip, ← h, min_self, h']),
    rowSlide, rowSlide]
  simp only [List.mem_append, iSup_or, iSup_sup_eq]

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- A rebracketing of lists of places in rows of the plane of the drawing slides the graphs. -/
theorem hasGraphs_rowSlide (f g : ℕ → Block) {c c' : Fin n → ℝ} (s : List (C × Bool))
    (hs : s.length = n)
    (hf : ∀ i : Fin n, (f i).app (1 / 2, 1 / 2) = (1 / 2, c i) ∧ (f i).lin (1, 0) = (1, 0))
    (hg : ∀ i : Fin n, (g i).app (1 / 2, 1 / 2) = (1 / 2, c' i) ∧ (g i).lin (1, 0) = (1, 0)) :
    HasGraphs (rowSlide ((List.range n).map f) ((List.range n).map g) s)
      (fun i => s.get (i.cast hs.symm)) (fun _ _ => 1 / 2) fun i => slidePath (c i) (c' i) := by
  have hmem : ∀ z, z ∈ (((List.range n).map f).zip ((List.range n).map g)).zip s ↔
      ∃ i : Fin n, z = ((f i, g i), s.get (i.cast hs.symm)) := fun z => by
    simp only [List.mem_iff_getElem, List.length_zip, List.length_map, List.length_range, hs,
      min_self, List.getElem_zip, List.getElem_map, List.getElem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h.symm⟩, fun ⟨i, h⟩ => ⟨i, i.2, h.symm⟩⟩
  have hone : ∀ i : Fin n, HasGraphs ((RibbonDiagramB.point (s.get (i.cast hs.symm))).tubeFigure
      (Block.slide (f i) (g i))) (fun _ : Fin 1 => s.get (i.cast hs.symm))
      (fun _ _ => 1 / 2) fun _ => slidePath (c i) (c' i) := fun i => by
    refine hasGraphs_tube_point _ (Block.contDiff_slide _ _) (isFlatPath_const _)
      (isFlatPath_slidePath _ _) (fun t => ?_) fun t => ⟨1, one_pos, ?_⟩
    · rw [slide_app, (hf i).1, (hg i).1, slidePath]
      ext <;> simp <;> ring
    · have h1 := (hf i).2
      have h2 := (hg i).2
      simp only [Block.lin, one_smul, zero_smul, add_zero] at h1 h2
      simp [Block.slide, Block.lin, h1, h2]
  have he : rowSlide ((List.range n).map f) ((List.range n).map g) s = ⨆ i : Fin n,
      (RibbonDiagramB.point (s.get (i.cast hs.symm))).tubeFigure (Block.slide (f i) (g i)) := by
    refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup_le fun i => ?_)
    · obtain ⟨i, rfl⟩ := (hmem z).1 hz
      exact le_iSup (fun i : Fin n => (RibbonDiagramB.point (s.get (i.cast hs.symm))).tubeFigure
        (Block.slide (f i) (g i))) i
    · exact le_iSup₂_of_le ((f i, g i), s.get (i.cast hs.symm)) ((hmem _).2 ⟨i, rfl⟩) le_rfl
  rw [he]
  refine ⟨fun _ => isFlatPath_const _, fun i => isFlatPath_slidePath _ _, ?_,
    .iSup fun i => (hone i).framed, ?_⟩
  · rw [figureCores_iSup]
    exact iUnion_congr fun i => (hone i).cores.trans (iUnion_const _)
  · rw [Prod.snd_iSup]
    exact iSup_eq_bot.2 fun i => (hone i).coupons

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- Vertical strands over a row in the plane of the drawing. -/
theorem hasGraphs_cylinder {A : Boundary C} (e : Fin n → C × Bool) (c : Fin n → ℝ)
    (h : A.pts = range fun i => ((1 / 2, c i), (1, 0), e i)) :
    HasGraphs A.cylinder e (fun _ _ => 1 / 2) fun i _ => c i where
  flatX _ := isFlatPath_const _
  flatY _ := isFlatPath_const _
  cores := by
    have hd : ∀ (i : Fin n) (t : ℝ),
        deriv (graphCurve (fun _ => 1 / 2) fun _ => c i) t = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
      fun i t => (hasDerivAt_graphCurve (differentiableAt_const (1 / 2 : ℝ))
        (differentiableAt_const (c i))).deriv.trans (by simp)
    ext w
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, z, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := h ▸ ha
      exact ⟨i, t, ht, x, hx, by rw [hd]; simp [graphCurve]⟩
    · rintro ⟨i, t, ht, x, hx, rfl⟩
      exact ⟨_, ⟨((1 / 2, c i), (1, 0), e i), h ▸ mem_range_self i, t, ht, x, hx, 1, one_pos, 0,
        rfl⟩, by rw [hd]; simp [graphCurve]⟩
  framed := by
    rintro _ ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩
    obtain ⟨i, rfl⟩ := h ▸ ha
    have hσ : x * outward (e i).2 ≠ 0 := mul_ne_zero hx.ne' (by cases (e i).2 <;> simp [outward])
    refine ⟨y, hy, w / (x * outward (e i).2), ?_⟩
    have : w / (x * outward (e i).2) * (x * outward (e i).2) = w := div_mul_cancel₀ _ hσ
    ext <;> simp [this]
  coupons := rfl

omit [Category.{v} C] [RightRigidCategory C] [MonoidalCategory C] in
/-- The points of a nested row. -/
theorem boundary_nest_pts : ∀ s : List (C × Bool), (RibbonDiagramB.boundary (nest s)).pts =
    range fun i : Fin s.length => ((1 / 2, rowPos i), (1, 0), s.get i)
  | [] => by
    show (Boundary.empty : Boundary C).pts = _
    simp [Boundary.empty]
  | a :: s => by
    show Boundary.movePt Block.lHalf '' (RibbonDiagramB.point a).pts ∪
      Boundary.movePt Block.rHalf '' (RibbonDiagramB.boundary (nest s)).pts = _
    rw [boundary_nest_pts s, ← range_comp, Fin.range_fin_succ, insert_eq]
    congr 1
    · rw [show (RibbonDiagramB.point a).pts = {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} from rfl,
        image_singleton]
      simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, rowPos]
      norm_num
    · refine congrArg range (funext fun i => ?_)
      simp [Fin.tail, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, rowPos,
          pow_succ]
      ring

end Rows

end RibbonSkein.OtherBridge
