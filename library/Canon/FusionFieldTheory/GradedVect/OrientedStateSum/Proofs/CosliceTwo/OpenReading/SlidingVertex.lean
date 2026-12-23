/-
The cells of surfaces along paths which slide the first vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.MovingVertex

/-!
# Paths which slide the first vertex

A path of families of length one with still second vertex moves the mark of the first vertex along
a loop.  A null homotopy of this loop relative to the ends, over the edge of the two vertices,
pins the paths of the points at the first vertex at all rectangles at once, so the path gives a
cell of the circle of that vertex and one of the side.  The cell of the two vertices at the start,
moved along the side, is the cell of the circle followed by the cell of the two vertices at the
end.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.SlidePins`: the null homotopies.
* `FusionFieldTheory.CosliceTwo.SquareValues.SlidePins.rowSlide`: the paths of points.
* `FusionFieldTheory.CosliceTwo.SquareValues.SlidePins.circleLoop`: **the cell of the circle.**
* `FusionFieldTheory.CosliceTwo.SquareValues.SlidePins.surfaceHomAt_slide`: **the cell of the two
  vertices slides to the cell of the circle.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y)

/-- All maps into two vertices lie above the first. -/
theorem isBelow_firstVertex {a : SimplexCategory} (f : a ⟶ ⦋1⦌) : IsBelow f firstVertex :=
  fun _ _ ↦ Fin.zero_le _

/-- **Pins of the sliding vertex**: a family over the edge of the two vertices of paths from the
values at the first to its mark, relative to the paths at the ends of the path of families. -/
structure SlidePins (P : RectanglePath F ⦋1⦌) where
  /-- The family of paths. -/
  square : Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌)
  square_start : pathSpace.incl Δ[1] 0 ≫ square =
    V.valuePath P firstVertex (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _)
  square_end : pathSpace.incl Δ[1] 1 ≫ square =
    SSet.const (degeneratePoint (op ⦋1⦌) (V.vertexMark (P.at_ 0) firstVertex firstVertex))
  square_side : ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ square =
    fst _ _ ≫ V.headPath (P.at_ j) firstVertex (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _)
  mark_eq : V.vertexMark (P.at_ 1) firstVertex firstVertex =
    V.vertexMark (P.at_ 0) firstVertex firstVertex

namespace SlidePins

variable {V} {P : RectanglePath F ⦋1⦌} (S : V.SlidePins P)
  (hfix : P.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))

/-- The families of paths at the vertices. -/
def pins {a : SimplexCategory} (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ ⦋1⦌)
    (h : IsBelow f i) : Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op a) :=
  if k = firstVertex ∧ i = firstVertex then S.square ≫ ((stepSpace Y) _⦋0⦌).map f.op
  else V.headPaths P k f i h

/-- The families of paths do not depend on how their rectangle is written. -/
theorem pins_congr {a : SimplexCategory} {k k' : ⦋0⦌ ⟶ ⦋1⦌} {f f' : a ⟶ ⦋1⦌}
    {i i' : ⦋0⦌ ⟶ ⦋1⦌} (hk : k = k') (hf : f = f') (hi : i = i') (h : IsBelow f i)
    (h' : IsBelow f' i') : S.pins k f i h = S.pins k' f' i' h' := by
  subst hk hf hi
  rfl

/-- At the sliding vertex at the start the families of paths are those of the pins. -/
theorem pins_first {a : SimplexCategory} (f : a ⟶ ⦋1⦌) :
    S.pins firstVertex f firstVertex (isBelow_firstVertex f) =
      S.square ≫ ((stepSpace Y) _⦋0⦌).map f.op :=
  if_pos ⟨rfl, rfl⟩

/-- Elsewhere the families of paths are those of the paths of values. -/
theorem pins_of_ne {a : SimplexCategory} (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) {i : ⦋0⦌ ⟶ ⦋1⦌}
    (h : IsBelow f i) (hi : i ≠ firstVertex) : S.pins k f i h = V.headPaths P k f i h :=
  if_neg fun e ↦ hi e.2

include hfix in
/-- At the second vertex the paths of values are constant. -/
theorem valuePath_second {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) (hf : f = SimplexCategory.const a ⦋0⦌ 0 ≫ secondVertex)
    (hg : g = SimplexCategory.const b ⦋0⦌ 0 ≫ secondVertex) :
    ∃ w, V.valuePath P c f g h = SSet.const w := by
  subst hf hg
  exact ⟨_, (congrArg (· ≫ _) ((P.map_path secondVertex secondVertex (isBelow_self _) _ _).symm
    |>.trans
    ((congrArg (· ≫ _) hfix).trans (SSet.const_comp _ _)))).trans (SSet.const_comp _ _)⟩

/-- A vertex other than the sliding one at the start is still. -/
theorem slides_or_still (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    (k = firstVertex ∧ i = firstVertex) ∨ k = secondVertex ∨ i = secondVertex := by
  obtain ⟨p, rfl⟩ : ∃ p, k = SimplexCategory.const ⦋0⦌ ⦋1⦌ p :=
    ⟨k.toOrderHom 0, SimplexCategory.eq_const_of_zero k⟩
  obtain ⟨q, rfl⟩ : ∃ q, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ q :=
    ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
  fin_cases p <;> fin_cases q
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)]

include hfix in
/-- At a still vertex the path of values is the mark. -/
theorem valuePath_still (k i : ⦋0⦌ ⟶ ⦋1⦌) (h : k = secondVertex ∨ i = secondVertex) :
    V.valuePath P k i i (isBelow_self i) = SSet.const (V.vertexMark (P.at_ 0) k i) := by
  obtain ⟨w, hw⟩ : ∃ w, V.valuePath P k i i (isBelow_self i) = SSet.const w := by
    rcases h with rfl | rfl
    · exact V.valuePath_last P i i (isBelow_self i)
    · exact valuePath_second hfix k _ _ _ (by decide) (by decide)
  exact V.valuePath_eq_const P hw

include S hfix in
/-- The two families have the same marks. -/
theorem vertexMark_eq_start (j : Fin 2) (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    V.vertexMark (P.at_ j) k i = V.vertexMark (P.at_ 0) k i := by
  rcases slides_or_still k i with ⟨rfl, rfl⟩ | h
  · revert j
    exact Fin.forall_fin_two.2 ⟨rfl, S.mark_eq⟩
  · exact (eq_of_const_eq ((SSet.comp_const _ _).symm.trans
      ((congrArg (intervalVertex j ≫ ·) (valuePath_still hfix k i h).symm).trans
        (V.intervalVertex_comp_valuePath P j k i i _)))).symm

/-- The families of paths start at the paths of values. -/
theorem pins_start {a : SimplexCategory} (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ ⦋1⦌)
    (h : IsBelow f i) : pathSpace.incl Δ[1] 0 ≫ S.pins k f i h = V.valuePath P k f i h := by
  unfold pins
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) S.square_start).trans ?_)
    exact (V.valuePath_map P _ _ _ _ f (𝟙 ⦋0⦌)).trans
      (V.valuePath_congr P (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) _ _)
  · exact V.incl_zero_headPaths P _ _ _ _

include hfix in
/-- The families of paths end at the marks. -/
theorem pins_end {a : SimplexCategory} (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ ⦋1⦌)
    (h : IsBelow f i) :
    pathSpace.incl Δ[1] 1 ≫ S.pins k f i h =
      SSet.const (degeneratePoint (op a) (V.vertexMark (P.at_ 0) k i)) := by
  unfold pins
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) S.square_end).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    refine (ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌))
      (((stepSpace Y) _⦋0⦌).map_comp _ f.op)) _).symm.trans ?_
    exact congrArg (fun u : a ⟶ ⦋0⦌ ↦ (((stepSpace Y) _⦋0⦌).map u.op).app (op ⦋0⦌)
      (V.vertexMark (P.at_ 0) firstVertex firstVertex)) (SimplexCategory.isTerminalZero.hom_ext _ _)
  · rename_i e
    exact V.incl_one_headPaths_of_eq _ _
      (valuePath_still hfix k i ((slides_or_still k i).resolve_left e))

/-- The sides of the families of paths are the paths at the ends. -/
theorem pins_side (j : Fin 2) {a : SimplexCategory} (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌)
    (i : ⦋0⦌ ⟶ ⦋1⦌) (h : IsBelow f i) :
    Δ[1] ◁ intervalVertex j ≫ S.pins k f i h = fst _ _ ≫ V.headPath (P.at_ j) k f i h := by
  unfold pins
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.square_side j)).trans
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)))
    exact (V.headPath_map _ f _ _ _ _).trans
      (V.headPath_congr _ rfl (Category.comp_id f) rfl _ _)
  · exact V.whiskerLeft_comp_headPaths P j k f i h

/-- The families of paths are natural along the maps of the first entry. -/
theorem pins_map {a' a : SimplexCategory} (s : a' ⟶ a) (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌)
    (i : ⦋0⦌ ⟶ ⦋1⦌) (h : IsBelow f i) :
    S.pins k f i h ≫ ((stepSpace Y) _⦋0⦌).map s.op =
      S.pins k (s ≫ f) i ((Category.id_comp i) ▸ h.precomp s (𝟙 ⦋0⦌)) := by
  unfold pins
  split
  · exact (Category.assoc _ _ _).trans (congrArg (S.square ≫ ·)
      (((stepSpace Y) _⦋0⦌).map_comp f.op s.op).symm)
  · exact V.headPaths_map s k f i h

/-- **The path of points at a rectangle.** -/
def rowSlide {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) : Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op b)).obj (op a) :=
  pinFamily (y := V.valuePath P c f g h)
    { mark := fun v ↦ V.vertexMark (P.at_ 0) (SimplexCategory.const ⦋0⦌ b v ≫ c)
        (SimplexCategory.const ⦋0⦌ b v ≫ g)
      path := fun v ↦ S.pins (SimplexCategory.const ⦋0⦌ b v ≫ c) f
        (SimplexCategory.const ⦋0⦌ b v ≫ g) (isBelow_vertex h v)
      path_start := fun v ↦ (S.pins_start _ _ _ _).trans
        ((V.valuePath_congr P rfl (Category.id_comp f).symm rfl _ _).trans
          (V.valuePath_map P c f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ b v)).symm)
      path_end := fun _ ↦ S.pins_end hfix _ _ _ _ }

/-- The paths of points do not depend on how the rectangle is written. -/
theorem rowSlide_congr {a b : SimplexCategory} {c c' : b ⟶ ⦋1⦌} {f f' : a ⟶ ⦋1⦌}
    {g g' : b ⟶ ⦋1⦌} (hc : c = c') (hf : f = f') (hg : g = g') (h : IsBelow f g)
    (h' : IsBelow f' g') : S.rowSlide hfix c f g h = S.rowSlide hfix c' f' g' h' := by
  subst hc hf hg
  rfl

/-- The path joins the points of the two families. -/
theorem intervalVertex_comp_rowSlide (j : Fin 2) {a b : SimplexCategory} (c : b ⟶ ⦋1⦌)
    (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    intervalVertex j ≫ S.rowSlide hfix c f g h = SSet.const (V.rowPoint (P.at_ j) c f g h) :=
  const_comp_pinFamily _ _ (V.vertexPaths (P.at_ j) c f g h)
    (V.intervalVertex_comp_valuePath P j c f g h)
    (funext fun _ ↦ (S.vertexMark_eq_start hfix j _ _).symm) fun _ ↦ S.pins_side j _ _ _ _

/-- An end of the path. -/
theorem pathEnd_rowSlide (j : Fin 2) {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌)
    (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    pathEnd (S.rowSlide hfix c f g h) j = V.rowPoint (P.at_ j) c f g h :=
  (congrArg SSet.yonedaEquiv (S.intervalVertex_comp_rowSlide hfix j c f g h)).trans
    (SSet.yonedaEquiv_const _)

/-- The operators of the first direction act on the chain and the second map. -/
theorem rowSlide_levelMap {a b' b : SimplexCategory} (θ : b' ⟶ b) (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌)
    (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    S.rowSlide hfix c f g h ≫ ((pinned (stepSpace Y)).map θ.op).app (op a) =
      S.rowSlide hfix (θ ≫ c) f (θ ≫ g) ((Category.id_comp f) ▸ h.precomp (𝟙 a) θ) := by
  have hv : ∀ v, SimplexCategory.const ⦋0⦌ b (θ.toOrderHom v) =
      SimplexCategory.const ⦋0⦌ b' v ≫ θ := fun v ↦
    (SimplexCategory.const_comp _ _ _).symm
  refine pinFamily_levelMap θ.op _ _ ((V.valuePath_map P c f g h (𝟙 a) θ).trans
    (V.valuePath_congr P rfl (Category.id_comp f) rfl _ _)) (fun v ↦ ?_) fun v ↦ ?_
  · exact V.rectValue_congr _ ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _
  · exact S.pins_congr ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _)) rfl
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _

/-- The operators of the second direction act on the first map. -/
theorem rowSlide_rowMap {a' a b : SimplexCategory} (s : a' ⟶ a) (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌)
    (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    S.rowSlide hfix c f g h ≫ ((pinned (stepSpace Y)).obj (op b)).map s.op =
      S.rowSlide hfix c (s ≫ f) g ((Category.id_comp g) ▸ h.precomp s (𝟙 b)) :=
  pinFamily_rowMap s.op _ _ ((V.valuePath_map P c f g h s (𝟙 b)).trans
    (V.valuePath_congr P (Category.id_comp c) rfl (Category.id_comp g) _ _)) rfl
    fun _ ↦ S.pins_map s _ f _ _

/-- Along the chain at the last vertex the path is constant. -/
theorem rowSlide_last {a b : SimplexCategory} {c : b ⟶ ⦋1⦌}
    (hc : c = SimplexCategory.const b ⦋1⦌ 1) (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    S.rowSlide hfix c f g h = SSet.const (V.rowPoint (P.at_ 0) c f g h) := by
  subst hc
  obtain ⟨w, hw⟩ := V.valuePath_last P f g h
  refine pinFamily_eq_const _ (V.vertexPaths (P.at_ 0) _ f g h) (V.valuePath_eq_const P hw) rfl
    fun v ↦ ?_
  dsimp only [vertexPaths]
  unfold pins
  rw [if_neg (fun t ↦ absurd ((const_vertex_last v).symm.trans t.1) (by decide))]
  exact V.headPaths_eq_of_const P _ _ _ _
    ((const_vertex_last v).symm ▸ V.valuePath_last P _ _ (isBelow_consVertex _ _ _))

/-- At the second vertex the path is constant. -/
theorem rowSlide_second {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) {f : a ⟶ ⦋1⦌} {g : b ⟶ ⦋1⦌}
    (h : IsBelow f g) (hf : f = SimplexCategory.const a ⦋0⦌ 0 ≫ secondVertex)
    (hg : g = SimplexCategory.const b ⦋0⦌ 0 ≫ secondVertex) :
    S.rowSlide hfix c f g h = SSet.const (V.rowPoint (P.at_ 0) c f g h) := by
  obtain ⟨w, hw⟩ := valuePath_second (V := V) hfix c f g h hf hg
  refine pinFamily_eq_const _ (V.vertexPaths (P.at_ 0) c f g h) (V.valuePath_eq_const P hw) rfl
    fun v ↦ ?_
  have hi : SimplexCategory.const ⦋0⦌ b v ≫ g = secondVertex :=
    (congrArg (SimplexCategory.const ⦋0⦌ b v ≫ ·) hg).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ secondVertex) (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
        (Category.id_comp _)))
  dsimp only [vertexPaths]
  unfold pins
  rw [if_neg (fun t ↦ absurd (hi.symm.trans t.2) (by decide))]
  refine V.headPaths_eq_of_const P _ _ _ _ (valuePath_second hfix _ _ _ _ ?_
    (hi.trans (Category.id_comp _).symm))
  subst hf hg
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  induction x using Fin.cases <;> rfl

section Cells

variable {hW : IsMarked (pinnedMark (stepSpace Y))}

include S hfix in
/-- The families at the ends have the same objects. -/
theorem circleObj_slide (i : Fin 2) :
    (V.circleObj (P.at_ 1) i : MarkedBicat hW) = V.circleObj (P.at_ 0) i :=
  congrArg MarkedBicat.mk (S.vertexMark_eq_start hfix 1 _ _)

/-- The edge of a vertex of the second family between the objects of the first. -/
def circleArrSlide (f i : Fin 2) (hi : i ≤ f) :
    MarkedArr hW (V.circleObj (P.at_ 0) i) (V.lastObj (P.at_ 0)) where
  edge := (V.circleArr (hW := hW) (P.at_ 1) f i hi).edge
  start_eq := (V.circleArr (hW := hW) (P.at_ 1) f i hi).start_eq.trans
    (congrArg MarkedBicat.mark (S.circleObj_slide hfix i))
  end_eq := (V.circleArr (hW := hW) (P.at_ 1) f i hi).end_eq.trans
    (congrArg MarkedBicat.mark (V.lastObj_end P))

/-- The side of the second family between the objects of the first. -/
def sideArrSlide : MarkedArr hW (V.circleObj (P.at_ 0) 0) (V.circleObj (P.at_ 0) 1) where
  edge := (V.sideArr (hW := hW) (P.at_ 1) 1 0 1 (by decide) le_rfl).edge
  start_eq := (V.sideArr (hW := hW) (P.at_ 1) 1 0 1 (by decide) le_rfl).start_eq.trans
    (congrArg MarkedBicat.mark (S.circleObj_slide hfix 0))
  end_eq := (V.sideArr (hW := hW) (P.at_ 1) 1 0 1 (by decide) le_rfl).end_eq.trans
    (congrArg MarkedBicat.mark (S.circleObj_slide hfix 1))

/-- The cell of the side. -/
def sideSlide : (V.sideArr (hW := hW) (P.at_ 0) 1 0 1 (by decide) le_rfl).point ⟶
    (S.sideArrSlide (hW := hW) hfix).point :=
  HoPoint.pathCell (S.rowSlide hfix (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
      (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)))
    (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _)

/-- The cell of the circle of a vertex, read at a later one. -/
def circleSlide (f i : Fin 2) (hi : i ≤ f) :
    (V.circleArr (hW := hW) (P.at_ 0) f i hi).point ⟶
      (S.circleArrSlide (hW := hW) hfix f i hi).point :=
  HoPoint.pathCell (S.rowSlide hfix (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ f)
      (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) (isBelow_vertexLe fun _ ↦ hi))
    (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _)

include S hfix in
/-- The circle of the second vertex does not move. -/
theorem edge_circleArr_second :
    (V.circleArr (hW := hW) (P.at_ 1) 1 1 le_rfl).edge =
      (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).edge :=
  eq_of_const_eq (((S.intervalVertex_comp_rowSlide hfix 1 _ _ _ _).symm.trans
    (congrArg (intervalVertex 1 ≫ ·) (S.rowSlide_second hfix _ (isBelow_vertexLe fun _ ↦ le_rfl)
      (SimplexCategory.const_comp _ _ _).symm (SimplexCategory.const_comp _ _ _).symm))).trans
        (SSet.comp_const _ _))

/-- The cell of the circle of the second vertex is an identification. -/
theorem circleSlide_second :
    S.circleSlide (hW := hW) hfix 1 1 le_rfl =
      eqToHom (congrArg HoPoint.mk (S.edge_circleArr_second (hW := hW) hfix).symm) :=
  HoPoint.pathCell_eq_eqToHom (S.rowSlide_second hfix _ _
    (SimplexCategory.const_comp _ _ _).symm (SimplexCategory.const_comp _ _ _).symm) _ _ _

/-- The move of the first circle commutes with its cells. -/
theorem moveCircle_slide :
    V.moveCircle (hW := hW) (P.at_ 0) 0 1 0 (by decide) le_rfl ≫
        S.circleSlide hfix 1 0 (by decide) =
      S.circleSlide hfix 0 0 le_rfl ≫
        V.moveCircle (hW := hW) (P.at_ 1) 0 1 0 (by decide) le_rfl := by
  have h : IsBelow (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
      (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) := fun _ _ ↦ Nat.zero_le _
  refine HoPoint.edgeHom_comp_pathCell
    (S.rowSlide hfix (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
      (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) h)
    (S.intervalVertex_comp_rowSlide hfix 0 _ _ _ h)
    (S.intervalVertex_comp_rowSlide hfix 1 _ _ _ h)
    ?_ ?_ _ _ _ _ _ _ _ _ <;>
  exact (S.rowSlide_rowMap hfix _ _ _ _ h).trans
    (S.rowSlide_congr hfix rfl (SimplexCategory.const_comp _ _ _) rfl _ _)

/-- The cells of the paths over the column of the second vertex. -/
def columnSlides {g₀ : ⦋1⦌ ⟶ ⦋1⦌} (hg : ∀ x, g₀.toOrderHom x ≤ (1 : Fin 2)) :
    SimplexFamily.CellFamily hW (V.vertexFamily (P.at_ 0) 1 hg)
      (V.vertexFamily (P.at_ 1) 1 hg) where
  cell _ e := HoPoint.pathCell (p := ⟨_⟩) (q := ⟨_⟩) (S.rowSlide hfix (chainEnd e)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (chainRow e ≫ g₀)
      (isBelow_precompSnd (isBelow_vertexLe hg) (chainRow e)))
    (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _)
  face_cell θ e := Bridge.face_pathCell hW.isPinned θ _ _
    ((S.rowSlide_levelMap hfix θ _ _ _ _).trans
      (S.rowSlide_congr hfix rfl rfl (Category.assoc θ (chainRow e) g₀).symm _ _)) _ _ _ _

/-- A cell over the column on an edge is the cell of its rectangle. -/
theorem columnSlides_at {g₀ : ⦋1⦌ ⟶ ⦋1⦌} (hg : ∀ x, g₀.toOrderHom x ≤ (1 : Fin 2))
    {p q : Fin 2 × Fin 2} (hpq : p ≤ q) {c g : ⦋1⦌ ⟶ ⦋1⦌}
    (hc : chainEnd (SimplexFamily.twoChain hpq) = c)
    (hg' : chainRow (SimplexFamily.twoChain hpq) ≫ g₀ = g)
    (h' : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) g)
    {x y : HoPoint (hW.isPinned.segal 1)}
    (hx : pathEnd (S.rowSlide hfix c (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) g h') 0 = x.point)
    (hy : pathEnd (S.rowSlide hfix c (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) g h') 1 = y.point)
    (d₀ : HoPoint.mk ((V.vertexFamily (P.at_ 0) 1 hg).edge hpq) = x)
    (d₁ : HoPoint.mk ((V.vertexFamily (P.at_ 1) 1 hg).edge hpq) = y) :
    (eqToIso d₀).hom ≫ HoPoint.pathCell _ hx hy =
      (S.columnSlides (hW := hW) hfix hg).at_ hpq ≫ (eqToIso d₁).hom :=
  HoPoint.eqToHom_comp_pathCell (S.rowSlide_congr hfix hc rfl hg' _ _) d₀ d₁
    (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _) hx hy

/-- The square of the two vertices slides. -/
theorem columnSquare_slide :
    V.columnSquare (hW := hW) (P.at_ 0) 1 (g₀ := SimplexCategory.mkOfLe 0 1 (by decide))
        (mkOfLe_le (by decide) le_rfl) (k := 0) (k' := 1) (by decide) rfl rfl (by decide) le_rfl ≫
      horCell (S.sideSlide hfix) (S.circleSlide hfix 1 1 le_rfl) =
    S.circleSlide hfix 1 0 (by decide) ≫
      V.columnSquare (P.at_ 1) 1 (g₀ := SimplexCategory.mkOfLe 0 1 (by decide))
          (mkOfLe_le (by decide) le_rfl) (k := 0) (k' := 1) (by decide) rfl rfl (by decide)
          le_rfl ≫
        eqToHom (point_compArr_congr (f' := S.sideArrSlide hfix)
          (g' := S.circleArrSlide hfix 1 1 le_rfl) (S.circleObj_slide hfix 0)
          (S.circleObj_slide hfix 1)
          (V.lastObj_end P) rfl rfl) := by
  let hg := mkOfLe_le (i := (0 : Fin 2)) (j := 1) (f := 1) (by decide) le_rfl
  let τ : (⟨(V.vertexFamily (P.at_ 1) 1 hg).edge (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1))
      (by decide)⟩ : HoPoint (hW.isPinned.segal 1)) ≅ (idArr (V.lastObj (P.at_ 0))).point :=
    V.sideCell (P.at_ 1) hW _ (SimplexCategory.mkOfLe 0 1 (by decide)) (isBelow_vertexLe hg) _ ≪≫
      eqToIso (congrArg (fun o : MarkedBicat hW ↦ (idArr o).point) (V.lastObj_end P))
  let G := V.vertexFamily (P.at_ 1) 1 hg
  have hsq := squareCell_transport (h := hW) (rfl : G = G)
    (f := V.circleArr (P.at_ 1) 1 0 (by decide))
    (t := V.sideArr (P.at_ 1) 1 0 1 (by decide) le_rfl) (g := V.circleArr (P.at_ 1) 1 1 le_rfl)
    (f' := S.circleArrSlide hfix 1 0 (by decide)) (t' := S.sideArrSlide hfix)
    (g' := S.circleArrSlide hfix 1 1 le_rfl)
    (S.circleObj_slide hfix 0) (S.circleObj_slide hfix 1) (V.lastObj_end P) rfl rfl rfl
    (p := ((0 : Fin 2), (0 : Fin 2))) (q := (1, 0)) (p' := (0, 1)) (q' := (1, 1))
    (by decide) (by decide) (by decide) (by decide)
    (α := V.crossIso (P.at_ 1) 1 hg _ rfl _) (α' := V.crossIso (P.at_ 1) 1 hg _ rfl _)
    (τ := V.sideCell (P.at_ 1) hW _ _ _ _) (τ' := τ)
    (θ := V.startIso (P.at_ 1) 1 hg _ rfl rfl (by decide) le_rfl)
    (θ' := V.startIso (P.at_ 1) 1 hg _ rfl rfl (by decide) le_rfl)
    (β := V.crossIso (P.at_ 1) 1 hg _ rfl le_rfl) (β' := V.crossIso (P.at_ 1) 1 hg _ rfl le_rfl)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hsq.trans (Category.id_comp _)).symm)
  unfold columnSquare
  refine (S.columnSlides hfix hg).squareCell_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · unfold crossIso circleSlide
    exact S.columnSlides_at hfix hg _ (by decide) (by decide) _ _ _ _ _
  · have hm := HoPoint.pathCell_eq_eqToHom (hZ := hW.isPinned.segal 1)
      (p := ⟨_⟩) (q := ⟨_⟩)
      (S.rowSlide_last hfix (c := chainEnd (SimplexFamily.twoChain
        (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1)) (by decide))) (by decide)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _ _)
      (congrArg HoPoint.mk ((V.edge_right (P.at_ 0) _ _ (isBelow_vertexLe hg) _).trans
        ((congrArg (fun t ↦ edgeOf _ t 0 0) (V.lastPoint_end P).symm).trans
          (V.edge_right (P.at_ 1) _ _ (isBelow_vertexLe hg) _).symm)))
      (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ τ.hom) hm).symm
    simp only [τ, SquareValues.sideCell, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
    rw [eqToHom_comp_unitCell (V.lastPoint_end P) 0
      (V.lastObj_end P) rfl rfl, eqToHom_trans_assoc, eqToHom_trans_assoc]
  · unfold startIso sideSlide
    exact S.columnSlides_at hfix hg _ (by decide) (by decide) _ _ _ _ _
  · unfold crossIso circleSlide
    exact S.columnSlides_at hfix hg _ (by decide) (by decide) _ _ _ _ _

variable {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}

/-- **The cell of the circle** of the sliding vertex. -/
def circleLoop (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge) : fi ⟶ fi :=
  HoPoint.pathCell (p := fi.point) (q := fi.point)
    (S.rowSlide hfix (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (isBelow_vertexLe fun _ ↦ le_rfl))
    ((S.pathEnd_rowSlide hfix 0 _ _ _ _).trans hi.symm)
    ((S.pathEnd_rowSlide hfix 1 _ _ _ _).trans hi'.symm)

/-- The cell of the side between given objects. -/
def sideHomSlide (ha : V.circleObj (P.at_ 0) 0 = a) (hb : V.circleObj (P.at_ 0) 1 = b)
    (ha' : V.circleObj (P.at_ 1) 0 = a) (hb' : V.circleObj (P.at_ 1) 1 = b) :
    V.sideHomAt (P.at_ 0) 0 1 (by decide) ha hb ⟶ V.sideHomAt (P.at_ 1) 0 1 (by decide) ha' hb' :=
  S.sideSlide (hW := hW) hfix

/-- **The cell of the two vertices slides to the cell of the circle.** -/
theorem surfaceHomAt_slide (ha : V.circleObj (P.at_ 0) 0 = a) (hb : V.circleObj (P.at_ 0) 1 = b)
    (ha' : V.circleObj (P.at_ 1) 0 = a) (hb' : V.circleObj (P.at_ 1) 1 = b)
    (ho : V.lastObj (P.at_ 0) = o) (ho' : V.lastObj (P.at_ 1) = o)
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) (P.at_ 1) 1 1 le_rfl).edge) :
    V.surfaceHomAt (P.at_ 0) 0 1 (by decide) ha hb ho hi hj ≫
        Bicategory.whiskerRight (S.sideHomSlide hfix ha hb ha' hb') fj =
      S.circleLoop hfix hi hi' ≫ V.surfaceHomAt (P.at_ 1) 0 1 (by decide) ha' hb' ho' hi' hj' := by
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  have hg : S.circleArrSlide (hW := hW) hfix 1 1 le_rfl = V.circleArr (P.at_ 0) 1 1 le_rfl :=
    MarkedArr.ext' (S.edge_circleArr_second hfix)
  have glue : ∀ {g : MarkedArr hW (V.circleObj (P.at_ 0) 1) (V.lastObj (P.at_ 0))}
      (e : S.circleArrSlide (hW := hW) hfix 1 1 le_rfl = g)
      (κ : (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).point ⟶
        (S.circleArrSlide (hW := hW) hfix 1 1 le_rfl).point),
      horCell (S.sideSlide hfix)
          (κ ≫ eqToHom (congrArg MarkedArr.point e)) =
        horCell (S.sideSlide hfix) κ ≫ eqToHom (congrArg
          (fun t ↦ (compArr (S.sideArrSlide (hW := hW) hfix) t).point) e) := by
    intro g e κ
    subst e
    simp
  have h1 : (𝟙 (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).point) =
      S.circleSlide hfix 1 1 le_rfl ≫ eqToHom (congrArg MarkedArr.point hg) := by
    rw [circleSlide_second]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm
  have move : ∀ {a b c d x y z : HoPoint (hW.isPinned.segal 1)} {m : a ⟶ b} {κ : b ⟶ c}
      {κ' : a ⟶ d} {m' : d ⟶ c} (_ : m ≫ κ = κ' ≫ m') (S : c ⟶ x) (e₁ : x = y) (e₂ : y = z)
      (e : x = z), m ≫ (κ ≫ S ≫ eqToHom e₁) ≫ eqToHom e₂ = κ' ≫ (m' ≫ S) ≫ eqToHom e := by
    intro a b c d x y z m κ κ' m' hm S e₁ e₂ e
    subst e₁ e₂
    simp [reassoc_of% hm]
  have hloop : CategoryStruct.comp
      (X := (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).point)
      (Y := (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).point)
      (S.circleLoop (hW := hW) hfix hi hi') (eqToHom (congrArg HoPoint.mk hi')) =
      S.circleSlide (hW := hW) hfix 0 0 le_rfl :=
    ((HoPoint.eqToHom_comp_pathCell rfl rfl (congrArg HoPoint.mk hi') _ _ _ _).symm).trans
      (Category.id_comp _)
  change (eqToHom _ ≫ V.surfaceCell (hW := hW) (P.at_ 0) 0 1 _ ≫ eqToHom _) ≫
      horCell (S.sideSlide hfix) (𝟙 (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).point) =
    CategoryStruct.comp
      (X := (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).point)
      (Y := (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).point)
      (S.circleLoop (hW := hW) hfix hi hi') (eqToHom (congrArg HoPoint.mk hi') ≫
      V.surfaceCell (hW := hW) (P.at_ 1) 0 1 _ ≫ eqToHom _)
  refine (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hloop)).symm)
  rw [h1, glue hg]
  unfold surfaceCell
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (S.columnSquare_slide (hW := hW) hfix)))).trans ?_)
  exact move (S.moveCircle_slide (hW := hW) hfix) _ _ _ _

end Cells

end SlidePins

end SquareValues

end FusionFieldTheory.CosliceTwo
