import Canon.Bridge.Proofs.Skein.Ribbon.FigureRows

/-!
# The figure of a slice

The figure of the expression of a slice has three parts side by side: the strands on the left,
the elementary tangle and the strands on the right. Each slides from its places in the nested row
at the bottom into a half or a quarter of the square and back to its places at the top.

## Main definitions and results

* `RibbonSkein.OtherBridge.placedFigure`: a figure so placed.
* `RibbonSkein.OtherBridge.paddedFigure`: any figure in the middle, with strands beside it.
* `RibbonSkein.OtherBridge.stack_padded_eq`, `RibbonSkein.OtherBridge.figure_sliceExpression`:
  the three parts.
* `RibbonSkein.OtherBridge.HasGraphs.placed`: graphs stay graphs.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

open RibbonDiagramB.OtherBridge (nest sliceExpression generatorExpression)

universe u v

section Rows

variable {C : Type u} [Category.{v} C] {n m : ℕ}

/-- The same graphs in another order. -/
theorem HasGraphs.reindex {F : Figure C} {e : Fin n → C × Bool} {X Y : Fin n → ℝ → ℝ}
    (h : HasGraphs F e X Y) (π : Fin m ≃ Fin n) : HasGraphs F (e ∘ π) (X ∘ π) (Y ∘ π) where
  flatX i := h.flatX (π i)
  flatY i := h.flatY (π i)
  cores := h.cores.trans
    (π.surjective.iUnion_comp fun i => arcCores (graphCurve (X i) (Y i)) (Icc 0 1)
      (outward (e i).2) (e i).1).symm
  framed := h.framed
  coupons := h.coupons

/-- A figure between slides from and to the places `o, o + 1, …` and `o', o' + 1, …` of nested
rows, retracted in between by the block with second coordinates `b + k * y`. -/
def placedFigure (b k : ℝ) (o o' : ℕ) (s t : List (C × Bool)) (G : Figure C) : Figure C :=
  (rowSlide (nestBlocks o s.length) ((nestBlocks 0 s.length).map (Block.rect 0 1 b k).comp) s).map
      (squeeze false) ⊔
    ((G.map (Block.tube fun _ => Block.rect 0 1 b k)).map (squeeze false) ⊔
      (rowSlide ((nestBlocks 0 t.length).map (Block.rect 0 1 b k).comp) (nestBlocks o' t.length)
        t).map (squeeze true)).map (squeeze true)

/-- The centre and the first direction of a block of a nested row. -/
theorem nestBlock_spec (j : ℕ) :
    (nestBlock j).app (1 / 2, 1 / 2) = (1 / 2, rowPos j) ∧ (nestBlock j).lin (1, 0) = (1, 0) :=
  ⟨nestBlock_app_centre j, by simp [nestBlock, Block.lin_rect]⟩

/-- The centre and the first direction of a placed block of a nested row. -/
theorem rect_comp_nestBlock_spec (b k : ℝ) (j : ℕ) :
    ((Block.rect 0 1 b k).comp (nestBlock j)).app (1 / 2, 1 / 2) = (1 / 2, b + k * rowPos j) ∧
      ((Block.rect 0 1 b k).comp (nestBlock j)).lin (1, 0) = (1, 0) := by
  rw [Block.app_comp, Block.lin_comp, (nestBlock_spec j).1, (nestBlock_spec j).2]
  exact ⟨by simp [Block.app_rect], by simp [Block.lin_rect]⟩

/-- The slide from a nested row into a placed one. -/
theorem hasGraphs_slide_in (b k : ℝ) (o : ℕ) (s : List (C × Bool)) :
    HasGraphs (rowSlide (nestBlocks o s.length)
        ((nestBlocks 0 s.length).map (Block.rect 0 1 b k).comp) s) s.get (fun _ _ => 1 / 2)
      fun i => slidePath (rowPos (o + i)) (b + k * rowPos i) := by
  have := hasGraphs_rowSlide (fun i => nestBlock (o + i))
    (fun i => (Block.rect 0 1 b k).comp (nestBlock i)) s rfl
    (fun i : Fin s.length => nestBlock_spec (o + i))
    fun i : Fin s.length => rect_comp_nestBlock_spec b k i
  simp only [nestBlocks, List.map_map, Function.comp_def, Nat.zero_add]
  exact this

/-- The slide from a placed row to a nested one. -/
theorem hasGraphs_slide_out (b k : ℝ) (o : ℕ) (s : List (C × Bool)) :
    HasGraphs (rowSlide ((nestBlocks 0 s.length).map (Block.rect 0 1 b k).comp)
        (nestBlocks o s.length) s) s.get (fun _ _ => 1 / 2)
      fun i => slidePath (b + k * rowPos i) (rowPos (o + i)) := by
  have := hasGraphs_rowSlide (fun i => (Block.rect 0 1 b k).comp (nestBlock i))
    (fun i => nestBlock (o + i)) s rfl (fun i : Fin s.length => rect_comp_nestBlock_spec b k i)
    fun i : Fin s.length => nestBlock_spec (o + i)
  simp only [nestBlocks, List.map_map, Function.comp_def, Nat.zero_add]
  exact this

/-- Graphs from a row to a row, in any order, give placed graphs. -/
theorem HasGraphs.placed {G : Figure C} {s t : List (C × Bool)} {X Y : Fin s.length → ℝ → ℝ}
    (hG : HasGraphs G s.get X Y) (π : Fin s.length ≃ Fin t.length)
    (hπ : ∀ i, t.get (π i) = s.get i) (hX : ∀ i, X i 0 = 1 / 2 ∧ X i 1 = 1 / 2)
    (hY : ∀ i, Y i 0 = rowPos i ∧ Y i 1 = rowPos (π i)) (b k : ℝ) (o o' : ℕ) :
    HasGraphs (placedFigure b k o o' s t G) s.get (fun i => wrapPath (1 / 2) (X i) (1 / 2))
      fun i => wrapPath (rowPos (o + i)) (fun u => b + k * Y i u) (rowPos (o' + π i)) := by
  have hout : HasGraphs (rowSlide ((nestBlocks 0 t.length).map (Block.rect 0 1 b k).comp)
      (nestBlocks o' t.length) t) s.get (fun _ _ => 1 / 2)
        fun i => slidePath (b + k * rowPos (π i)) (rowPos (o' + π i)) := by
    have h := (hasGraphs_slide_out b k o' t).reindex π
    rwa [show t.get ∘ π = s.get from funext hπ] at h
  have htop := (hG.tube b k).stack hout (fun i => (hX i).2.symm) fun i => by
    simp [slidePath_zero, (hY i).2]
  have hall := (hasGraphs_slide_in b k o s).stack htop
    (fun i => by rw [gluePath_zero (isFlatPath_const _) (hX i).2.symm]; exact (hX i).1)
    fun i => by
      rw [gluePath_zero (isFlatPath_slidePath _ _) (by simp [slidePath_zero, (hY i).2]),
        slidePath_one, (hY i).1]
  unfold placedFigure
  convert hall using 1
  · funext i
    simp only [wrapPath, (hX i).1, (hX i).2]
    congr 1
    · funext t; simp [slidePath_self]
    · congr 1
      funext t; simp [slidePath_self]
  · funext i
    simp only [wrapPath, (hY i).1, (hY i).2]

/-- The vertical strands over a nested row. -/
theorem hasGraphs_nest_cylinder [MonoidalCategory C] [RightRigidCategory C]
    (s : List (C × Bool)) :
    HasGraphs (RibbonDiagramB.id (nest s) : RibbonDiagramB C (nest s) (nest s)).figure s.get
      (fun _ _ => 1 / 2) fun i _ => rowPos i :=
  hasGraphs_cylinder s.get (fun i => rowPos i) (boundary_nest_pts s)

/-- The figure with `G` in the middle, strands over `l` to the left and strands over `r` to the
right, from nested rows to nested rows. -/
def paddedFigure [MonoidalCategory C] [RightRigidCategory C] (l gs gt r : List (C × Bool))
    (G : Figure C) : Figure C :=
  placedFigure 0 (1 / 2) 0 0 l l (RibbonDiagramB.id (nest l)).figure ⊔
    placedFigure (1 / 2) (1 / 4) l.length l.length gs gt G ⊔
    placedFigure (3 / 4) (1 / 4) (l.length + gs.length) (l.length + gt.length) r r
      (RibbonDiagramB.id (nest r)).figure

/-- **Slides into the middle, strands beside it, slides back.** -/
theorem stack_padded_eq [MonoidalCategory C] [RightRigidCategory C]
    (l gs gt r : List (C × Bool)) (G : Figure C) :
    (rowSlide (RibbonDiagramB.places (nest (l ++ (gs ++ r))))
        (RibbonDiagramB.places ((nest l).tensor ((nest gs).tensor (nest r))))
        (RibbonDiagramB.ends (nest (l ++ (gs ++ r))))).map (squeeze false) ⊔
      ((((RibbonDiagramB.id (nest l)).figure.map (Block.tube fun _ => Block.lHalf) ⊔
          (G.map (Block.tube fun _ => Block.lHalf) ⊔
            (RibbonDiagramB.id (nest r)).figure.map (Block.tube fun _ => Block.rHalf)).map
              (Block.tube fun _ => Block.rHalf))).map (squeeze false) ⊔
        (rowSlide (RibbonDiagramB.places ((nest l).tensor ((nest gt).tensor (nest r))))
          (RibbonDiagramB.places (nest (l ++ (gt ++ r))))
          (RibbonDiagramB.ends ((nest l).tensor ((nest gt).tensor (nest r))))).map
            (squeeze true)).map (squeeze true) =
      paddedFigure l gs gt r G := by
  have hL : Block.lHalf = Block.rect 0 1 0 (1 / 2) := rfl
  have hm : Block.rHalf.comp Block.lHalf = Block.rect 0 1 (1 / 2) (1 / 4) := by
    rw [Block.rHalf, Block.lHalf, Block.comp_rect]; norm_num
  have hr : Block.rHalf.comp Block.rHalf = Block.rect 0 1 (3 / 4) (1 / 4) := by
    rw [Block.rHalf, Block.comp_rect]; norm_num
  have hplaces : ∀ s : List (C × Bool),
      RibbonDiagramB.places ((nest l).tensor ((nest s).tensor (nest r))) =
        (nestBlocks 0 l.length).map (Block.rect 0 1 0 (1 / 2)).comp ++
          ((nestBlocks 0 s.length).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp ++
            (nestBlocks 0 r.length).map (Block.rect 0 1 (3 / 4) (1 / 4)).comp) := fun s => by
    simp only [RibbonDiagramB.places, places_nest, List.map_append, List.map_map, ← hL, ← hm, ← hr]
    congr 2 <;> exact List.map_congr_left fun j _ => (Block.comp_assoc _ _ _).symm
  have hends : ∀ s : List (C × Bool),
      RibbonDiagramB.ends ((nest l).tensor ((nest s).tensor (nest r))) = l ++ (s ++ r) :=
    fun s => by
    simp [RibbonDiagramB.ends, ends_nest]
  have hrow : ∀ s : List (C × Bool), RibbonDiagramB.places (nest (l ++ (s ++ r))) =
      nestBlocks 0 l.length ++ (nestBlocks l.length s.length ++
        nestBlocks (l.length + s.length) r.length) := fun s => by
    rw [places_nest, List.length_append, List.length_append, nestBlocks_add, nestBlocks_add,
      Nat.zero_add]
  simp only [hends, ends_nest, hplaces, hrow]
  rw [rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks])]
  simp only [paddedFigure, Figure.map_sup, Figure.map_tube_tube contDiff_const contDiff_const,
    hm, hr, placedFigure]
  simp only [← hL]
  generalize l.length + gs.length = o
  generalize l.length + gt.length = o'
  ac_rfl

end Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- **The figure of a slice**: strands, elementary tangle, strands. -/
theorem figure_sliceExpression (x : Canon.SlicedTangle.Slice C (Canon.CouponColour C)) :
    (sliceExpression x).figure =
      paddedFigure x.left x.gen.src x.gen.tgt x.right (generatorExpression x.gen).figure :=
  stack_padded_eq x.left x.gen.src x.gen.tgt x.right _

end RibbonSkein.OtherBridge
