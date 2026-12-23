import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.FigureRows
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Canon.Bridge.Proofs.Skein.Ribbon.StraightWord
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Figures shown in slabs

A figure shown in a slab depends only on what the graph shows there, two figures shown in
neighbouring slabs make their stack, and straight rows show rebracketings of equal rows.  A figure
of a diagram between rows meets the faces of its slab only at the places of its two rows, as limits
of its other points, and its coupons keep away from the faces.

## Main results

* `RibbonSkein.OtherBridge.ShowsFigure.stack`, `ShowsFigure.congr`.
* `RibbonSkein.OtherBridge.ShowsFigure.exists_place`, `mem_closure`, `coupon_inner`.
* `RibbonSkein.OtherBridge.IsNestRow.showsFigure`.
-/

noncomputable section

open Set Function CategoryTheory RibbonGraphB
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding coord columnBox IsFramedLeft)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonDiagramB.OtherBridge (nest)

universe u v w

/-! ### The chart of a slab -/

theorem slabChart_squeeze_false (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    slabChart a b (squeeze false p) = slabChart a ((a + b) / 2) p := by
  ext i
  fin_cases i <;> simp [slabChart, squeeze, level]
  all_goals ring

theorem slabChart_squeeze_true (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    slabChart a b (squeeze true p) = slabChart ((a + b) / 2) b p := by
  ext i
  fin_cases i <;> simp [slabChart, squeeze, level]
  all_goals ring

theorem slabLinear_squeezeL_false (a b : ℝ) (v : ℝ × ℝ × ℝ) :
    slabLinear a b (squeezeL v) = slabLinear a ((a + b) / 2) v := by
  ext i
  fin_cases i <;> simp [slabLinear_apply, squeezeL_apply]
  all_goals ring

theorem slabLinear_squeezeL_true (a b : ℝ) (v : ℝ × ℝ × ℝ) :
    slabLinear a b (squeezeL v) = slabLinear ((a + b) / 2) b v := by
  ext i
  fin_cases i <;> simp [slabLinear_apply, squeezeL_apply]
  all_goals ring

/-- The column between two heights is the union of the columns up to and from a height between. -/
theorem columnBox_union {a m b : ℝ} (h : a ≤ m) (h' : m ≤ b) :
    columnBox a b = columnBox a m ∪ columnBox m b := by
  ext z
  simp only [columnBox, mem_ofPred_eq, mem_union, ← Icc_union_Icc_eq_Icc h h']
  tauto

/-! ### What a graph shows in a slab -/

section Pictures

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {a b a' b' : ℝ} {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- Equal parts in a slab give equal parts in the slabs inside it. -/
theorem restrict_columnBox_eq (h : (spacePicture φ T').restrict (columnBox a b) =
      (spacePicture φ T).restrict (columnBox a b)) (ha : a ≤ a') (hb : b' ≤ b) :
    (spacePicture φ T').restrict (columnBox a' b') =
      (spacePicture φ T).restrict (columnBox a' b') := by
  have hs := Canon.Skein.columnBox_subset ha hb
  have e : ∀ P : SpacePicture κ Coupon,
      P.restrict (columnBox a' b') = (P.restrict (columnBox a b)).restrict (columnBox a' b') :=
    fun P => Prod.ext
      (Set.ext fun d => ⟨fun hd => ⟨⟨hd.1, hs hd.2⟩, hd.2⟩, fun hd => ⟨hd.1.1, hd.2⟩⟩)
      (Set.ext fun c => ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, hs hp⟩, p, hp⟩, fun hc => ⟨hc.1.1, hc.2⟩⟩)
  rw [e, h, ← e]

/-- A straight row depends only on the slab. -/
theorem IsNestRow.congr {s : List (TangleEnd κ)} (h : IsNestRow φ T s a b)
    (e : (spacePicture φ T').restrict (columnBox a b) =
      (spacePicture φ T).restrict (columnBox a b)) : IsNestRow φ T' s a b := by
  unfold IsNestRow slabPicture at h ⊢
  rwa [e]

/-- A straight slice depends only on the slab. -/
theorem IsStraightSlice.congr {x : Canon.SlicedTangle.Slice κ Coupon}
    (h : IsStraightSlice φ T x a b) (e : (spacePicture φ T').restrict (columnBox a b) =
      (spacePicture φ T).restrict (columnBox a b)) : IsStraightSlice φ T' x a b where
  slice := by rw [slabPicture, e]; exact h.slice
  inside := by rw [slabPicture, e]; exact h.inside
  straight := by
    obtain ⟨η, hη, hη', h1, h2⟩ := h.straight
    exact ⟨η, hη, hη', h1.congr (restrict_columnBox_eq e le_rfl (by linarith)),
      h2.congr (restrict_columnBox_eq e (by linarith) le_rfl)⟩

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {s : List (TangleEnd κ)}

omit [FiniteDimensional ℝ E] in
/-- Flattening keeps the points. -/
theorem ribbonSet_flatten (P : SpacePicture κ Coupon) : (flatten P).ribbonSet = P.ribbonSet := by
  simp only [RibbonPicture.ribbonSet, flatten, RibbonPicture.ribbons, image_image]
  rfl

/-- The points of a slab. -/
theorem ribbonSet_slabPicture_eq (hφ : IsPositiveEmbedding o φ) :
    (slabPicture φ T a b).ribbonSet = strandSet φ T ∩ columnBox a b := by
  rw [slabPicture, ribbonSet_flatten, restrict_ribbonSet, ribbonSet_spacePicture hφ]

/-- The points of a straight row at a height. -/
theorem IsNestRow.mem_strandSet (h : IsNestRow φ T s a b) (hφ : IsPositiveEmbedding o φ)
    (k : Fin s.length) {y : ℝ} (hy : y ∈ Icc a b) :
    !₂[nestPlace k, y, 0] ∈ strandSet φ T :=
  ((ribbonSet_slabPicture_eq hφ).subset (h.covered k y hy)).1

omit [FiniteDimensional ℝ E] in
/-- No coupon meets a straight row. -/
theorem IsNestRow.coupon_notMem (h : IsNestRow φ T s a b)
    {c : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel κ Coupon}
    (hc : c ∈ (spacePicture φ T).coupons) (p : Icc (0 : ℝ × ℝ) 1) : c.1 p ∉ columnBox a b :=
  fun hp => notMem_empty c (h.coupons.subset ⟨⟨hc, p, hp⟩, p, hp⟩)

/-- A point of a straight row is a limit of points of the row at inner heights. -/
theorem IsNestRow.mem_closure (h : IsNestRow φ T s a b) (hφ : IsPositiveEmbedding o φ)
    (hab : a < b) (k : Fin s.length) {y : ℝ} (hy : y ∈ Icc a b) :
    !₂[nestPlace k, y, 0] ∈ closure (strandSet φ T ∩ {z | z 1 ∈ Ioo a b}) := by
  refine map_mem_closure (f := fun t : ℝ => (!₂[nestPlace k, t, 0] : EuclideanSpace ℝ (Fin 3)))
      (by fun_prop)
    ((closure_Ioo hab.ne).symm ▸ hy) fun t ht => ?_
  exact ⟨h.mem_strandSet hφ k (Ioo_subset_Icc_self ht), by simpa using ht⟩

end Pictures

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ} {T T' : ClosedEmbeddedRibbonGraph V
      (CouponColour V) I M}
  {F G : Figure V}

/-- A shown figure depends only on the slab. -/
theorem ShowsFigure.congr (h : ShowsFigure φ a b T F)
    (e : (spacePicture φ T').restrict (columnBox a b) =
      (spacePicture φ T).restrict (columnBox a b)) : ShowsFigure φ a b T' F where
  coupon_subset := e ▸ h.coupon_subset
  coupon_covered := e ▸ h.coupon_covered
  ribbonSet_eq := e ▸ h.ribbonSet_eq
  agree d hd z hz he := by
    obtain ⟨d', ⟨-, hd'⟩, hd'z⟩ := h.ribbonSet_eq.symm.subset (mem_image_of_mem _ hz)
    have hm : d.framed.proj ∈ columnBox a b := by
      rw [he]
      exact hd'z ▸ hd'
    exact h.agree d ((congrArg RibbonPicture.ribbons e).subset ⟨hd, hm⟩).1 z hz he

/-- **Stacking.** Figures shown in two neighbouring slabs of equal heights make their stack. -/
theorem ShowsFigure.stack {m : ℝ} (hm : m = (a + b) / 2) (hab : a ≤ b)
    (hF : ShowsFigure φ a m T F) (hG : ShowsFigure φ m b T G) :
    ShowsFigure φ a b T (F.map (squeeze false) ⊔ G.map (squeeze true)) := by
  subst hm
  set m := (a + b) / 2
  have hbox := columnBox_union (show a ≤ m by simp only [m]; linarith)
    (show m ≤ b by simp only [m]; linarith)
  have hlow : columnBox a m ⊆ columnBox a b := hbox ▸ subset_union_left
  have hup : columnBox m b ⊆ columnBox a b := hbox ▸ subset_union_right
  refine ⟨fun c hc => ?_, fun w hw => ?_, ?_, fun d hd z hz he => ?_⟩
  · obtain ⟨hc, p, hp⟩ := hc
    rw [hbox] at hp
    rcases hp with hp | hp
    · obtain ⟨w, hw, hl, hs⟩ := hF.coupon_subset c ⟨hc, p, hp⟩
      refine ⟨(squeeze false ∘ w.1, w.2), Or.inl ⟨w, hw, rfl⟩, hl, ?_⟩
      simpa only [comp_apply, slabChart_squeeze_false] using hs
    · obtain ⟨w, hw, hl, hs⟩ := hG.coupon_subset c ⟨hc, p, hp⟩
      refine ⟨(squeeze true ∘ w.1, w.2), Or.inr ⟨w, hw, rfl⟩, hl, ?_⟩
      simpa only [comp_apply, slabChart_squeeze_true] using hs
  · rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨c, ⟨hc, p, hp⟩, hl, hs⟩ := hF.coupon_covered w hw
      refine ⟨c, ⟨hc, p, hlow hp⟩, hl, ?_⟩
      simpa only [comp_apply, slabChart_squeeze_false] using hs
    · obtain ⟨c, ⟨hc, p, hp⟩, hl, hs⟩ := hG.coupon_covered w hw
      refine ⟨c, ⟨hc, p, hup hp⟩, hl, ?_⟩
      simpa only [comp_apply, slabChart_squeeze_true] using hs
  · have hF' := hF.ribbonSet_eq
    have hG' := hG.ribbonSet_eq
    rw [restrict_ribbonSet] at hF' hG' ⊢
    rw [hbox, inter_union_distrib_left, hF', hG']
    show _ = _ '' (((fun z => _) '' F.1) ∪ ((fun z => _) '' G.1))
    rw [image_union, image_image, image_image]
    simp only [slabChart_squeeze_false, slabChart_squeeze_true]
    rfl
  · simp only [fderiv_slabChart]
    rw [Figure.map_squeeze, Figure.map_squeeze] at hz
    rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hF.agree d hd z hz (he.trans (slabChart_squeeze_false a b z.1))
      simp only [fderiv_slabChart] at h2 h3
      simp only [slabLinear_squeezeL_false]
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := hG.agree d hd z hz (he.trans (slabChart_squeeze_true a b z.1))
      simp only [fderiv_slabChart] at h2 h3
      simp only [slabLinear_squeezeL_true]
      exact ⟨h1, h2, h3⟩

/-! ### Faces of figures of expressions -/

variable {X Y : FreeMonoidalCategory (V × Bool)}

/-- A point of the figure of a diagram between rows on a face is a point of the row of the face. -/
theorem exists_mem_boundary_of_level
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1)
    (hl : z.1.2.2 = level top) :
    ∃ p ∈ (RibbonDiagramB.boundary (if top then Y else X)).pts,
      z.1 = (p.1.1, p.1.2, level top) := by
  obtain ⟨r, s, hs, x, -, y, -, c, rfl⟩ := hz
  by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
  · have := (D.strand_mem_openCube r s hs h).2
    rw [hl] at this
    cases top <;> simp [level] at this
  push Not at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨top', p, hp, -, -, hv⟩ := D.free_end (r, e) he
  have ht : top' = top := by
    rw [hv.1] at hl
    cases top' <;> cases top <;> simp_all [level]
  subst ht
  exact ⟨p, by cases top' <;> exact hp, hv.1⟩

/-- Every point of the figure of a diagram is a limit of its points at inner heights. -/
theorem mem_closure_inner
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1) :
    z.1 ∈ closure ((fun z => z.1) '' D.figure.1 ∩ {p | p.2.2 ∈ Ioo (0 : ℝ) 1}) := by
  obtain ⟨r, s, hs, x, -, y, -, c, rfl⟩ := hz
  show D.strand r s ∈ closure _
  refine map_mem_closure (f := D.strand r) (D.strand_contDiff r).continuous
    ((closure_Ioo (zero_ne_one' ℝ)).symm ▸ hs) fun t ht => ⟨?_, (D.strand_mem_openCube r t
      (Ioo_subset_Icc_self ht) fun e _ => by cases e <;> simp [level, ht.1.ne', ht.2.ne]).2⟩
  exact ⟨_, ⟨r, t, Ioo_subset_Icc_self ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The coupons of the figure of a diagram lie at inner heights. -/
theorem coupon_height_mem
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow V}
    (hw : w ∈ D.figure.2) (q : unitSquare) : (w.1 q).2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨c, rfl⟩ := hw
  exact (D.plaque_mem_openCube c q q.2).2

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {s t : List (TangleEnd V)}
  {D : Diagram (RibbonDiagramB.boundary (nest s)) (RibbonDiagramB.boundary (nest t))}

/-- On the faces of a slab the shown figure of a diagram between rows has points only at the places
of its rows. -/
theorem ShowsFigure.exists_place (h : ShowsFigure φ a b T D.figure) (hφ : IsPositiveEmbedding o φ)
    (hab : a < b) (top : Bool) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ strandSet φ T)
        (hqb : q ∈ columnBox a b)
    (hl : q 1 = if top then b else a) :
    ∃ k : Fin (if top then t else s).length, q = !₂[nestPlace k, q 1, 0] := by
  have hm : q ∈ (spacePicture φ T).ribbonSet ∩ columnBox a b :=
    ⟨(ribbonSet_spacePicture hφ).symm.subset hq, hqb⟩
  rw [← restrict_ribbonSet, h.ribbonSet_eq] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  rw [slabChart_height] at hl
  have hz1 : z.1.2.2 = level top := mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (by
    cases top
    · simpa [level] using hl
    · have hl' : a + z.1.2.2 * (b - a) = b := hl
      simp only [level, if_true, one_mul]
      linarith)
  obtain ⟨p, hp, hzp⟩ := exists_mem_boundary_of_level D top hz hz1
  rw [show (if top then nest t else nest s) = nest (if top then t else s) by
    cases top <;> rfl, boundary_nest_pts] at hp
  obtain ⟨k, rfl⟩ := hp
  refine ⟨k, ?_⟩
  show slabChart a b z.1 = !₂[nestPlace k, slabChart a b z.1 1, 0]
  rw [slabChart_height, hzp]
  ext i
  fin_cases i
  · simp [slabChart, rowPos, nestPlace, pow_succ]; ring
  · simp [slabChart]
  · simp [slabChart]

/-- A point of the shown figure of an expression is a limit of points of the graph at inner heights
of the slab. -/
theorem ShowsFigure.mem_closure
    {D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (h : ShowsFigure φ a b T D.figure) (hφ : IsPositiveEmbedding o φ)
    (hab : a < b) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ strandSet φ T)
        (hqb : q ∈ columnBox a b) :
    q ∈ closure (strandSet φ T ∩ {z | z 1 ∈ Ioo a b}) := by
  have hm : q ∈ (spacePicture φ T).ribbonSet ∩ columnBox a b :=
    ⟨(ribbonSet_spacePicture hφ).symm.subset hq, hqb⟩
  rw [← restrict_ribbonSet, h.ribbonSet_eq] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  refine map_mem_closure (contDiff_slabChart.continuous) (mem_closure_inner D hz) ?_
  rintro _ ⟨⟨z', hz', rfl⟩, hz1⟩
  obtain ⟨d, ⟨hd, -⟩, hdz⟩ := h.ribbonSet_eq.symm.subset (mem_image_of_mem _ hz')
  refine ⟨(ribbonSet_spacePicture hφ).subset ⟨d, hd, hdz⟩, ?_⟩
  rw [mem_ofPred_eq, slabChart_height]
  obtain ⟨h0, h1⟩ := hz1
  constructor <;> nlinarith

omit [FiniteDimensional ℝ E] in
/-- A coupon that meets a slab with the figure of a diagram lies at its inner heights. -/
theorem ShowsFigure.coupon_inner
    {D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (h : ShowsFigure φ a b T D.figure) (hab : a < b)
    {c : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (CouponColour V)}
    (hc : c ∈ ((spacePicture φ T).restrict (columnBox a b)).coupons) (p : Icc (0 : ℝ × ℝ) 1) :
    c.1 p 1 ∈ Ioo a b := by
  obtain ⟨w, hw, -, ρ, hρ, -⟩ := h.coupon_subset c hc
  obtain ⟨⟨x, y⟩, hx, hy⟩ := p
  have := hρ (⟨(x, y), ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩⟩ : unitSquare)
  rw [show c.1 ⟨(x, y), hx, hy⟩ = slabChart a b (w.1 (ρ ⟨(x, y),
      ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩⟩)) from this,
    slabChart_height]
  obtain ⟨h0, h1⟩ := coupon_height_mem D hw (ρ ⟨(x, y), ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩⟩)
  constructor <;> nlinarith

/-! ### Straight rows -/

/-- **A straight row shows a rebracketing of its row to itself.** -/
theorem IsNestRow.showsFigure (h : IsNestRow φ T s a b) (hφ : IsPositiveEmbedding o φ)
    (hab : a < b) (f : nest s ⟶ nest s) :
    ShowsFigure φ a b T (RibbonDiagramB.struct f : RibbonDiagramB V _ _).figure := by
  have hg : HasGraphs (RibbonDiagramB.struct f : RibbonDiagramB V (nest s) (nest s)).figure
      (fun i : Fin s.length => s.get i) (fun _ _ => 1 / 2)
      fun i => slidePath (rowPos i) (rowPos i) := by
    have := hasGraphs_rowSlide (n := s.length) nestBlock nestBlock
      (c := fun i => rowPos i) (c' := fun i => rowPos i) s rfl
      (fun i => ⟨nestBlock_app_centre i, by simp [nestBlock, Block.lin_rect]⟩)
      (fun i => ⟨nestBlock_app_centre i, by simp [nestBlock, Block.lin_rect]⟩)
    have e : (RibbonDiagramB.struct f : RibbonDiagramB V (nest s) (nest s)).figure =
        rowSlide ((List.range s.length).map nestBlock) ((List.range s.length).map nestBlock) s := by
      show rowSlide (RibbonDiagramB.places (nest s)) (RibbonDiagramB.places (nest s))
        (RibbonDiagramB.ends (nest s)) = _
      simp [places_nest, ends_nest, nestBlocks]
    rw [e]
    simpa using this
  have hcore : ∀ z ∈ (RibbonDiagramB.struct f : RibbonDiagramB V (nest s) (nest s)).figure.1,
      ∃ i : Fin s.length, ∃ y ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        z.1 = (1 / 2, rowPos i, y) ∧ z.2.1 = (0, 0, r * outward (s.get i).2) ∧
        z.2.2.2 = (s.get i).1 := by
    intro z hz
    obtain ⟨i, y, hy, r, hr, e⟩ := mem_iUnion.1 (hg.cores.subset (mem_image_of_mem _ hz))
    have hc : graphCurve (fun _ => (1 : ℝ) / 2) (slidePath (rowPos i) (rowPos i)) =
        fun u => (1 / 2, rowPos i, u) := funext fun u => by simp [graphCurve, slidePath_self]
    have hd : deriv (fun u : ℝ => ((1 : ℝ) / 2, rowPos i, u)) y = (0, 0, 1) :=
      ((hasDerivAt_const y _).prodMk ((hasDerivAt_const y _).prodMk (hasDerivAt_id y))).deriv
    simp only [hc, hd, Prod.mk.injEq] at e
    exact ⟨i, y, hy, r, hr, e.1, by simp [e.2.1], e.2.2⟩
  have hplace : ∀ (i : Fin s.length) (y : ℝ),
      slabChart a b (1 / 2, rowPos i, y) = !₂[nestPlace i, a + y * (b - a), 0] := fun i y => by
    ext j
    fin_cases j
    · simp [slabChart, rowPos, nestPlace, pow_succ]; ring
    · simp [slabChart]
    · simp [slabChart]
  refine ⟨fun c ⟨hc, p, hp⟩ => absurd hp (h.coupon_notMem hc p),
    fun w hw => absurd (hg.coupons.subset hw) (notMem_empty w), ?_, fun d hd z hz he => ?_⟩
  · rw [restrict_ribbonSet, ribbonSet_spacePicture hφ, ← ribbonSet_slabPicture_eq hφ]
    refine Subset.antisymm (fun q hq => ?_) ?_
    · have hq' := ((ribbonSet_slabPicture_eq hφ).subset hq).2
      obtain ⟨i, hi⟩ := h.exists_place hq hq'
      obtain ⟨h0, h1⟩ := hq'.2.2
      have hy : (q 1 - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have hmem : ((1 : ℝ) / 2, rowPos i, (q 1 - a) / (b - a)) ∈
          (fun z => z.1) '' figureCores
            (RibbonDiagramB.struct f : RibbonDiagramB V (nest s) (nest s)).figure := by
        rw [hg.cores, image_iUnion, mem_iUnion]
        exact ⟨i, _, ⟨_, hy, 1, one_pos, rfl⟩, by simp [graphCurve, slidePath_self]⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hmem
      refine ⟨z, hz, ?_⟩
      show slabChart a b z.1 = q
      rw [show z.1 = _ from hz', hplace, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'),
        add_sub_cancel]
      exact hi.symm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, y, hy, r, hr, hz1, -⟩ := hcore z hz
      show slabChart a b z.1 ∈ _
      rw [hz1, hplace]
      exact h.covered i _ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · obtain ⟨i, y, hy, r, hr, hz1, hz2, hz3⟩ := hcore z hz
    rw [hz1, hplace] at he
    have hy' : a + y * (b - a) ∈ Icc a b := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have hd' : flattenPoint d ∈ (slabPicture φ T a b).ribbons :=
      ⟨d, ⟨hd, by rw [he]; exact h.mem_columnBox i hy'⟩, rfl⟩
    have hdp : (flattenPoint d).framed.proj ∈ columnBox a b := by
      show d.framed.proj ∈ _
      rw [he]; exact h.mem_columnBox i hy'
    obtain ⟨j, h0, -, hleft, hend, hd0, hd2⟩ := h.straight _ hd' hdp
    obtain rfl : i = j := h.strictMono.injective (by
      have : (flattenPoint d).framed.proj = d.framed.proj := rfl
      simpa [this, he] using h0)
    have hpd : 0 < planeDet d := isFramedLeft_flattenPoint.1 hleft
    obtain ⟨hcol, hsign⟩ := hend
    set v : EuclideanSpace ℝ (Fin 3) := d.direction.2
    have hD0 : v 0 = 0 := hd0
    have hD2 : v 2 = 0 := hd2
    have hv1 : 0 < outward (s.get i).2 * v 1 := by
      have hs' : bif (s.get i).2 then 0 < v 1 else v 1 < 0 := hsign
      generalize (s.get i).2 = ε at hs' ⊢
      cases ε
      · have : v 1 < 0 := hs'
        simp only [outward, Bool.false_eq_true, if_false]; linarith
      · have : 0 < v 1 := hs'
        simp only [outward, if_true]; linarith
    have hvne : v 1 ≠ 0 := fun h0 => by simp [h0] at hv1
    refine ⟨hcol.trans hz3.symm, ⟨(b - a) * (r * outward (s.get i).2) / v 1, ?_, ?_⟩, ?_⟩
    · have : (b - a) * (r * outward (s.get i).2) / v 1 =
          (b - a) * r * (outward (s.get i).2 * v 1) / (v 1 * v 1) := by
        field_simp
      rw [this]
      exact div_pos (mul_pos (mul_pos (sub_pos.2 hab) hr) hv1) (mul_self_pos.2 hvne)
    · rw [fderiv_slabChart, slabLinear_apply, hz2]
      have key : ∀ (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ), u 0 = 0 → u 2 = 0 → u 1 ≠ 0 →
          (!₂[2 * 0, c, 2 * 0] : EuclideanSpace ℝ (Fin 3)) = (c / u 1) • u := fun u c e0 e2 e1 => by
        ext j
        fin_cases j <;> simp [e0, e1, e2]
      exact key v _ hD0 hD2 hvne
    · obtain ⟨c, hc, w, hn⟩ := hg.framed z hz
      rw [fderiv_slabChart, slabLinear_apply, hn, hz2, Matrix.det_fin_three]
      set u : EuclideanSpace ℝ (Fin 3) := d.framed.2
      have hu : 0 < v 0 * u 1 - v 1 * u 0 := hpd
      rw [hD0] at hu
      have hu' : 0 < -(v 1 * u 0) := by linarith
      show 0 < _
      simp [hD0, hD2]
      nlinarith [mul_pos hc hu']

end RibbonSkein.OtherBridge
