/-
Slides of the first vertex against paths with constant vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SlidingVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedRows
import Canon.Lemmas.HigherCat.OpenBox

/-!
# Slides against fixed paths

Values over the square of two parameters fill in, between the values of a path which slides the
first vertex and constant ones, two paths with constant vertices from the ends of the slide to one
family.  In a Kan complex they pin the sliding vertex, and then the cell of the side of the slide
followed by that of the second fixed path is that of the first.  So the cell of the two vertices
moved along the first fixed path is the cell of the circle followed by the one moved along the
second.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_slideFamily`: pins over the square.
* `FusionFieldTheory.CosliceTwo.SquareValues.slidePins`, `slideVertices`: the pins of the slide
  and of the sides over the square.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_slidePins`: **the cell moved along a fixed
  path is the cell of the circle followed by the cell moved along the other.**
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

/-- An edge of the square at which the first parameter is still. -/
abbrev firstEdge (j : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 _)

/-- An edge of the square at which the second parameter is still. -/
abbrev secondEdge (j : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j))

/-- Two edges of the square meet at their ends. -/
theorem intervalVertex_comp_firstEdge (i j : Fin 2) :
    intervalVertex i ≫ firstEdge j = intervalVertex j ≫ secondEdge i := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [intervalVertex, SSet.comp_const]

/-- Second edges of the cylinder on the square meet the first edges. -/
theorem secondEdge_comp_whiskerLeft (j k : Fin 2) :
    secondEdge j ≫ (Δ[1] : SSet.{0}) ◁ secondEdge k = secondEdge k ≫ Δ[1] ◁ firstEdge j := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [secondEdge]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [secondEdge, firstEdge, SSet.comp_const]

section Values

variable {W W' : SSet.{0}} {n a : SimplexCategory}
  {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ firstLine.op ⋙ Y}

/-- The paths from values at a vertex along a map of parameters. -/
theorem whiskerLeft_comp_vertexPaths (R : RectangleMaps Y W n) {R' : RectangleMaps Y W' n}
    (e : W' ⟶ W) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i)
    (he : e ≫ R.map (consVertex i f h) i (isBelow_consVertex i f h) =
      R'.map (consVertex i f h) i (isBelow_consVertex i f h)) :
    Δ[1] ◁ e ≫ vertexPaths H R f i h = vertexPaths H R' f i h := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H.app (op a)) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [← he]

/-- The paths from values at a vertex end at the values at the vertex, made degenerate. -/
theorem incl_one_vertexPaths_eq (hH : IsHead H) (R : RectangleMaps Y W n) (f : a ⟶ n)
    (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl W 1 ≫ vertexPaths H R f i h = R.map i i (isBelow_self i) ≫
      ((stepSpace Y) _⦋0⦌).map (SimplexCategory.const a ⦋0⦌ 0).op := by
  let r := R.map (consVertex i f h) i (isBelow_consVertex i f h)
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pathSpace.incl W 1 ≫ lift (snd Δ[1] W ≫ r) (fst Δ[1] W) =
      r ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, SSet.comp_const]
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (hH.finish (op a))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (?_ : _ = R.map i i (isBelow_self i))))))
  refine (R.map_map _ i (isBelow_consVertex i f h)
    (SimplexCategory.const ⦋0⦌ (shiftUp.obj a) 0) (𝟙 ⦋0⦌)).trans
      (R.map_congr ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    congrArg i.toOrderHom (Subsingleton.elim (α := Fin 1) 0 x)))

/-- The paths from values at a vertex are natural along the maps of the first entry. -/
theorem vertexPaths_map {a' : SimplexCategory} (R : RectangleMaps Y W n) (s : a' ⟶ a) (f : a ⟶ n)
    (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    vertexPaths H R f i h ≫ ((stepSpace Y) _⦋0⦌).map s.op =
      vertexPaths H R (s ≫ f) i ((Category.id_comp i) ▸ h.precomp s (𝟙 ⦋0⦌)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (H.naturality s.op).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (CartesianMonoidalCategory.lift_fst _ _).symm)
    refine (R.map_map _ _ _ (shiftUp.map s) (𝟙 ⦋0⦌)).trans (R.map_congr
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_)))
      (Category.id_comp _) _ _)
    induction x using Fin.cases <;> rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

end Values

namespace SquareValues

variable (V : SquareValues F Y) {P : RectanglePath F ⦋1⦌} {D' : RectangleData F ⦋1⦌}
  {R₂ : RectangleMaps Y ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⦋1⦌} {R : Fin 2 → RectangleMaps Y Δ[1] ⦋1⦌}
  {μ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0} (hR : ∀ j, (R j).HasVertices μ)
  (hP : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    secondEdge 0 ≫ R₂.map f g h = V.valuePath P (SimplexCategory.const b ⦋1⦌ 0) f g h)
  (hD : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    secondEdge 1 ≫ R₂.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b ⦋1⦌ 0) f g h))
  (hends : ∀ (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    firstEdge j ≫ R₂.map f g h = (R j).map f g h)

include hP hends in
/-- The fixed paths start at the families of the slide. -/
theorem fixed_start (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) :
    intervalVertex 0 ≫ (R j).map f g h =
      SSet.const (V.rectValue (P.at_ j) (SimplexCategory.const b ⦋1⦌ 0) f g h) := by
  rw [← hends j f g h, reassoc_of% (intervalVertex_comp_firstEdge 0 j), hP]
  exact V.intervalVertex_comp_valuePath P j _ f g h

include hD hends in
/-- The fixed paths end at the family they share. -/
theorem fixed_end (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) :
    intervalVertex 1 ≫ (R j).map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b ⦋1⦌ 0) f g h) := by
  rw [← hends j f g h, reassoc_of% (intervalVertex_comp_firstEdge 1 j), hD]
  exact SSet.comp_const _ _

include hR hP hends in
/-- The marks of the families of the slide. -/
theorem vertexMark_fixed (j : Fin 2) (i : ⦋0⦌ ⟶ ⦋1⦌) :
    V.vertexMark (P.at_ j) firstVertex i = μ i :=
  eq_of_const_eq ((V.fixed_start hP hends j i i (isBelow_self i)).symm.trans
    ((congrArg (intervalVertex 0 ≫ ·) (hR j i)).trans (SSet.comp_const _ _)))

include hR hD hends in
/-- The marks of the shared family. -/
theorem vertexMark_shared (i : ⦋0⦌ ⟶ ⦋1⦌) : V.vertexMark D' firstVertex i = μ i :=
  eq_of_const_eq ((V.fixed_end hD hends 0 i i (isBelow_self i)).symm.trans
    ((congrArg (intervalVertex 1 ≫ ·) (hR 0 i)).trans (SSet.comp_const _ _)))

include hR hD hends in
/-- **Pins over the square.** -/
theorem exists_slideFamily [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))] :
    ∃ T : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌),
      pathSpace.incl (Δ[1] ⊗ Δ[1]) 0 ≫ T =
          R₂.map (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _) ∧
        pathSpace.incl (Δ[1] ⊗ Δ[1]) 1 ≫ T =
          SSet.const (degeneratePoint (op ⦋1⦌) (μ firstVertex)) ∧
        (∀ j, Δ[1] ◁ firstEdge j ≫ T =
          CosliceTwo.vertexPaths V.head (R j) (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _)) ∧
        Δ[1] ◁ secondEdge 1 ≫ T =
          fst _ _ ≫ V.headPath D' firstVertex (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _) := by
  have hH : IsHead V.head := ⟨V.head_start, V.head_end⟩
  let G := CosliceTwo.vertexPaths V.head R₂ (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _)
  have hincl : ∀ k : Fin 2, pathSpace.incl (Δ[1] : SSet.{0}) k ≫ Δ[1] ◁ secondEdge 1 =
      secondEdge 1 ≫ pathSpace.incl (Δ[1] ⊗ Δ[1]) k := fun k ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, secondEdge, SSet.comp_const]
  have hbottom : Δ[1] ◁ secondEdge 1 ≫ G =
      fst _ _ ≫ V.headPath D' firstVertex (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _) := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ V.head.app (op ⦋1⦌)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      refine (congrArg (_ ≫ ·) (hD _ _ _)).trans ((SSet.comp_const _ _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))).symm
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm
  obtain ⟨T, h₀, h₁, hf, hQ⟩ := exists_cube_of_box (K := ((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))
    (R₂.map (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _))
    (degeneratePoint (op ⦋1⦌) (μ firstVertex))
    (fun j ↦ CosliceTwo.vertexPaths V.head (R j) (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _))
    (Δ[1] ◁ secondEdge 1 ≫ G)
    (fun j ↦ (incl_zero_vertexPaths hH (R j) _ _ _).trans (hends j _ _ _).symm)
    (fun j ↦ (incl_one_vertexPaths_eq hH (R j) _ _ _).trans
      ((congrArg (· ≫ _) (hR j _)).trans (SSet.const_comp _ _)))
    (by rw [reassoc_of% (hincl 0), incl_zero_vertexPaths hH])
    (by
      rw [reassoc_of% (hincl 1), incl_one_vertexPaths_eq hH]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((hD _ _ _).trans (congrArg SSet.const ?_))).trans (SSet.const_comp _ _))
      exact V.vertexMark_shared hR hD hends firstVertex)
    (fun j ↦ by
      rw [← Category.assoc, secondEdge_comp_whiskerLeft, Category.assoc,
        whiskerLeft_comp_vertexPaths R₂ (R' := R j) _ _ _ _ (hends j _ _ _)])
  exact ⟨T, h₀, h₁, hf, hQ.trans hbottom⟩

section Square

variable {T : Δ[1] ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌)}
  (hT₀ : pathSpace.incl (Δ[1] ⊗ Δ[1]) 0 ≫ T =
    R₂.map (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _))
  (hT₁ : pathSpace.incl (Δ[1] ⊗ Δ[1]) 1 ≫ T =
    SSet.const (degeneratePoint (op ⦋1⦌) (μ firstVertex)))
  (hTf : ∀ j, Δ[1] ◁ firstEdge j ≫ T =
    CosliceTwo.vertexPaths V.head (R j) (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _))
  (hsecond : R₂.map secondVertex secondVertex (isBelow_self _) = SSet.const (μ secondVertex))

include hR hP hends hT₀ hT₁ hTf in
/-- The pins of the slide given by those over the square. -/
def slidePins : V.SlidePins P where
  square := Δ[1] ◁ secondEdge 0 ≫ T
  square_start := by
    have e : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ Δ[1] ◁ secondEdge 0 =
        secondEdge 0 ≫ pathSpace.incl (Δ[1] ⊗ Δ[1]) 0 := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [pathSpace.incl, secondEdge, SSet.comp_const]
    rw [reassoc_of% e, hT₀]
    exact (hP _ _ _).trans (V.valuePath_congr P (by decide) rfl rfl _ _)
  square_end := by
    have e : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ Δ[1] ◁ secondEdge 0 =
        secondEdge 0 ≫ pathSpace.incl (Δ[1] ⊗ Δ[1]) 1 := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [pathSpace.incl, secondEdge, SSet.comp_const]
    rw [reassoc_of% e, hT₁, SSet.comp_const, V.vertexMark_fixed hR hP hends 0]
  square_side j := by
    have e : (Δ[1] : SSet.{0}) ◁ intervalVertex j ≫ Δ[1] ◁ secondEdge 0 =
        Δ[1] ◁ intervalVertex 0 ≫ Δ[1] ◁ firstEdge j := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        intervalVertex_comp_firstEdge]
    rw [reassoc_of% e, hTf j]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ V.head.app (op ⦋1⦌)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      refine (congrArg (_ ≫ ·) (V.fixed_start hP hends j _ _ _)).trans
        ((SSet.comp_const _ _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))).symm
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm
  mark_eq := (V.vertexMark_fixed hR hP hends 1 _).trans (V.vertexMark_fixed hR hP hends 0 _).symm

/-- The pins of the sides over the square. -/
def slideVertices : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
    (R₂.map secondVertex (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
      (isBelow_secondVertex _)) where
  mark v := μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
  path := ![T ≫ ((stepSpace Y) _⦋0⦌).map secondVertex.op,
    CosliceTwo.vertexPaths V.head R₂ secondVertex secondVertex (isBelow_self _)]
  path_start := Fin.forall_fin_two.2 ⟨by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT₀).trans ?_)
    exact (R₂.map_map _ _ _ secondVertex (𝟙 ⦋0⦌)).trans ((R₂.map_congr
      (by decide) (by decide) _ _).trans (R₂.map_map _ _ (isBelow_secondVertex _) (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).symm), by
    refine (incl_zero_vertexPaths ⟨V.head_start, V.head_end⟩ R₂ _ _ _).trans ?_
    exact (R₂.map_congr (by decide) (by decide) _ _).trans
      (R₂.map_map _ _ (isBelow_secondVertex _) (𝟙 ⦋0⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).symm⟩
  path_end := Fin.forall_fin_two.2 ⟨by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    refine (ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌))
      (((stepSpace Y) _⦋0⦌).map_comp _ secondVertex.op)) _).symm.trans ?_
    exact congrArg₂ (fun (u : ⦋0⦌ ⟶ ⦋0⦌) x ↦
      (((stepSpace Y) _⦋0⦌).map u.op).app (op ⦋0⦌) x)
      (SimplexCategory.isTerminalZero.hom_ext _ _) (congrArg μ (by decide)), by
    refine (incl_one_vertexPaths_eq ⟨V.head_start, V.head_end⟩ R₂ _ _ _).trans
      ((congrArg (· ≫ _) hsecond).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (congrArg (degeneratePoint (op ⦋0⦌)) (congrArg μ (by decide))))))⟩

include hR hends hTf in
/-- At the ends of the slide the pinned sides are those of the fixed paths. -/
theorem firstEdge_comp_slideVertices (j : Fin 2) :
    firstEdge j ≫ pinFamily (V.slideVertices hT₀ hT₁ hsecond) =
      V.fixedRow (hR j) secondVertex (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (isBelow_secondVertex _) :=
  comp_pinFamily _ _ _ (hends j _ _ _) rfl (Fin.forall_fin_two.2 ⟨by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hTf j)).trans ?_)
    exact (vertexPaths_map _ _ _ _ _).trans
      (CosliceTwo.vertexPaths_congr (R j) (Category.comp_id _) (by decide) _ _), by
    exact (whiskerLeft_comp_vertexPaths R₂ _ _ _ _ (hends j _ _ _)).trans
      (CosliceTwo.vertexPaths_congr (R j) rfl (by decide) _ _)⟩)

include hP hends in
/-- Along the slide the pinned sides are those of the slide. -/
theorem secondEdge_zero_comp_slideVertices
    (hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _))) :
    secondEdge 0 ≫ pinFamily (V.slideVertices hT₀ hT₁ hsecond) =
      (V.slidePins hR hP hends hT₀ hT₁ hTf).rowSlide hfix (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
        secondVertex (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (isBelow_secondVertex _) := by
  refine comp_pinFamily _ _ _ (hP _ _ _) (funext fun v ↦ ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact (V.vertexMark_fixed hR hP hends 0 _).symm.trans (V.rectValue_congr _
      (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) v).symm
      rfl rfl _ _)
  · refine Eq.trans ?_ (((V.slidePins hR hP hends hT₀ hT₁ hTf).pins_congr
      (k := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (i := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
      (k' := firstVertex) (i' := firstVertex) (by decide) rfl (by decide)
      (isBelow_secondVertex _) _).trans
        ((V.slidePins hR hP hends hT₀ hT₁ hTf).pins_first secondVertex)).symm
    exact (Category.assoc _ _ _).symm
  · refine Eq.trans ?_ (((V.slidePins hR hP hends hT₀ hT₁ hTf).pins_congr
      (k := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (i := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
      (k' := firstVertex) (i' := secondVertex) (by decide) rfl (by decide)
      (isBelow_secondVertex _) (isBelow_self _)).trans
        ((V.slidePins hR hP hends hT₀ hT₁ hTf).pins_of_ne _ _ _ (by decide))).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.head.app (op ⦋0⦌)) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) ((hP _ _ _).trans
        (V.valuePath_congr P (by decide) rfl rfl _ _))
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]

include hR hD hends in
/-- At the shared family the pinned sides are constant. -/
theorem secondEdge_one_comp_slideVertices (hTs : Δ[1] ◁ secondEdge 1 ≫ T =
      fst _ _ ≫ V.headPath D' firstVertex (𝟙 ⦋1⦌) firstVertex (isBelow_firstVertex _)) :
    secondEdge 1 ≫ pinFamily (V.slideVertices hT₀ hT₁ hsecond) =
      SSet.const (V.rowPoint D' (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) secondVertex
        (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)) (isBelow_secondVertex _)) := by
  let g : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)
  let Q := V.slideVertices hT₀ hT₁ hsecond
  let y := R₂.map secondVertex g (isBelow_secondVertex g)
  let Q' : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
      (secondEdge 1 ≫ y) :=
    { mark := Q.mark
      path := fun v ↦ Δ[1] ◁ secondEdge 1 ≫ Q.path v
      path_start := fun v ↦ by
        have e : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ Δ[1] ◁ secondEdge 1 =
            secondEdge 1 ≫ pathSpace.incl ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 0 := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp [pathSpace.incl, secondEdge, SSet.comp_const]
        rw [reassoc_of% e, Q.path_start v]
        exact (Category.assoc _ _ _).symm
      path_end := fun v ↦ by
        have e : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ Δ[1] ◁ secondEdge 1 =
            secondEdge 1 ≫ pathSpace.incl ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 1 := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
            simp [pathSpace.incl, secondEdge, SSet.comp_const]
        rw [reassoc_of% e, Q.path_end v, SSet.comp_const] }
  refine (comp_pinFamily Q _ Q' rfl rfl fun _ ↦ rfl).trans
    (pinFamily_eq_const Q' (V.vertexPaths D' _ secondVertex g (isBelow_secondVertex g)) (hD _ _ _)
      (funext fun v ↦ (V.vertexMark_shared hR hD hends _).symm.trans (V.rectValue_congr _
        (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) v).symm
        rfl rfl _ _)) (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hTs).trans
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)))
    exact (V.headPath_map D' secondVertex _ _ _ _).trans
      (V.headPath_congr D' (SimplexCategory.const_comp ⦋0⦌
        (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) 0).symm (Category.comp_id _)
        (by decide : firstVertex = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ g) _ _)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ V.head.app (op ⦋0⦌)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      exact (congrArg (snd _ _ ≫ ·) ((hD _ _ _).trans (congrArg SSet.const (V.rectValue_congr D'
        (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) 1).symm
        (by decide : consVertex secondVertex secondVertex (isBelow_self _) =
          consVertex (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ g) secondVertex
            (isBelow_vertex (isBelow_secondVertex g) 1))
        (by decide : secondVertex = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ g) _ _)))).trans
          ((SSet.comp_const _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))).symm)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm

end Square

include hR hP hD hends in
/-- **Slides against fixed paths**: the cell of two vertices moved along the first fixed path is
the cell of the circle followed by the cell moved along the second. -/
theorem exists_slidePins [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))]
    (hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
    (hsecond : R₂.map secondVertex secondVertex (isBelow_self _) = SSet.const (μ secondVertex)) :
    ∃ S : V.SlidePins P,
      (∃ K : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌),
        SSet.ι₀ ≫ K = S.square ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op ∧
          pathSpace.incl Δ[1] 0 ▷ Δ[1] ≫ K = R₂.map firstVertex firstVertex (isBelow_self _) ∧
          pathSpace.incl Δ[1] 1 ▷ Δ[1] ≫ K =
            SSet.const (degeneratePoint (op ⦋0⦌) (μ firstVertex)) ∧
          (∀ j : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] ≫ K =
            CosliceTwo.vertexPaths V.head (R j) firstVertex firstVertex (isBelow_self _)) ∧
          SSet.ι₁ ≫ K =
            fst _ _ ≫ V.headPath D' firstVertex firstVertex firstVertex (isBelow_self _)) ∧
      ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW}
      {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj (P.at_ 0) 0 = a)
      (hb : V.circleObj (P.at_ 0) 1 = b) (ha' : V.circleObj (P.at_ 1) 0 = a)
      (hb' : V.circleObj (P.at_ 1) 1 = b) (hc : V.circleObj D' 0 = a) (hc' : V.circleObj D' 1 = b)
      (ho : V.lastObj (P.at_ 0) = o) (ho' : V.lastObj (P.at_ 1) = o)
      (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
      (hj : fj.edge = (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).edge)
      (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
      (hj' : fj.edge = (V.circleArr (hW := hW) (P.at_ 1) 1 1 le_rfl).edge),
      V.surfaceHomAt (P.at_ 0) 0 1 (by decide) ha hb ho hi hj ≫
          Bicategory.whiskerRight (V.fixedHomAt (hR 0) (V.fixed_start hP hends 0)
            (V.fixed_end hD hends 0) 0 1 (by decide) ha hb hc hc') fj =
        S.circleLoop hfix hi hi' ≫
          (V.surfaceHomAt (P.at_ 1) 0 1 (by decide) ha' hb' ho' hi' hj' ≫
            Bicategory.whiskerRight (V.fixedHomAt (hR 1) (V.fixed_start hP hends 1)
              (V.fixed_end hD hends 1) 0 1 (by decide) ha' hb' hc hc') fj) := by
  obtain ⟨T, hT₀, hT₁, hTf, hTs⟩ := V.exists_slideFamily hR hD hends
  let S := V.slidePins hR hP hends hT₀ hT₁ hTf
  have hα : ∀ (r : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1])),
      r ≫ T ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op =
        (r ≫ T) ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op := fun r ↦ (Category.assoc _ _ _).symm
  refine ⟨S, ⟨(MonoidalCategory.associator _ _ _).hom ≫ T ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op,
    ?_, ?_, ?_, fun j ↦ ?_, ?_⟩, ?_⟩
  · rw [reassoc_of% (show (SSet.ι₀ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ _) ≫
      (MonoidalCategory.associator _ _ _).hom =
      Δ[1] ◁ secondEdge 0 by ext n t <;> rfl)]
    exact (Category.assoc _ _ _).symm
  · rw [reassoc_of% (show pathSpace.incl (Δ[1] : SSet.{0}) 0 ▷ Δ[1] ≫
      (MonoidalCategory.associator _ _ _).hom =
      pathSpace.incl (Δ[1] ⊗ Δ[1]) 0 by ext n t <;> rfl), hα, hT₀]
    exact (R₂.map_map _ _ _ firstVertex (𝟙 ⦋0⦌)).trans
      (R₂.map_congr (Category.comp_id _) (Category.id_comp _) _ _)
  · rw [reassoc_of% (show pathSpace.incl (Δ[1] : SSet.{0}) 1 ▷ Δ[1] ≫
      (MonoidalCategory.associator _ _ _).hom =
      pathSpace.incl (Δ[1] ⊗ Δ[1]) 1 by ext n t <;> rfl), hα, hT₁, SSet.const_comp]
    refine congrArg SSet.const ((ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t
      (op ⦋0⦌)) (((stepSpace Y) _⦋0⦌).map_comp _ firstVertex.op)) _).symm.trans ?_)
    exact congrArg (fun u : ⦋0⦌ ⟶ ⦋0⦌ ↦ (((stepSpace Y) _⦋0⦌).map u.op).app (op ⦋0⦌)
      (μ firstVertex)) (SimplexCategory.isTerminalZero.hom_ext _ _)
  · rw [reassoc_of% (show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] ≫
      (MonoidalCategory.associator _ _ _).hom =
        Δ[1] ◁ firstEdge j by ext n t <;> rfl), hα, hTf]
    exact (vertexPaths_map _ _ _ _ _).trans
      (CosliceTwo.vertexPaths_congr (R j) (Category.comp_id _) rfl _ _)
  · rw [reassoc_of% (show (SSet.ι₁ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ _) ≫
      (MonoidalCategory.associator _ _ _).hom =
      Δ[1] ◁ secondEdge 1 by ext n t <;> rfl), hα, hTs, Category.assoc]
    exact congrArg (_ ≫ ·) ((V.headPath_map D' firstVertex _ _ _ _).trans
      (V.headPath_congr D' rfl (Category.comp_id _) rfl _ _))
  intro hW a b o fi fj ha hb ha' hb' hc hc' ho ho' hi hj hi' hj'
  have hbelow : IsBelow secondVertex (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)) :=
    isBelow_secondVertex _
  -- the square of cells
  have hsq := HoPoint.pathCell_comp_pathCell_of_square (hZ := hW.isPinned.segal 1)
    (pinFamily (V.slideVertices hT₀ hT₁ hsecond))
    (V.secondEdge_zero_comp_slideVertices hR hP hends hT₀ hT₁ hTf hsecond hfix)
    (V.firstEdge_comp_slideVertices hR hends hT₀ hT₁ hTf hsecond 1)
    (V.firstEdge_comp_slideVertices hR hends hT₀ hT₁ hTf hsecond 0)
    (V.secondEdge_one_comp_slideVertices hR hD hends hT₀ hT₁ hsecond hTs)
    (p := (V.sideArr (hW := hW) (P.at_ 0) 1 0 1 (by decide) le_rfl).point)
    (q := (V.sideArr (hW := hW) (P.at_ 1) 1 0 1 (by decide) le_rfl).point)
    (p' := (V.sideArr (hW := hW) D' 1 0 1 (by decide) le_rfl).point)
    (q' := (V.sideArr (hW := hW) D' 1 0 1 (by decide) le_rfl).point)
    (S.pathEnd_rowSlide hfix 0 _ _ _ _) (S.pathEnd_rowSlide hfix 1 _ _ _ _)
    (pathEnd_eq_of_comp_eq (V.comp_fixedRow (hR 1) _ _ (V.fixed_start hP hends 1) _ _ hbelow))
    (pathEnd_eq_of_comp_eq (V.comp_fixedRow (hR 1) _ _ (V.fixed_end hD hends 1) _ _ hbelow))
    (pathEnd_eq_of_comp_eq (V.comp_fixedRow (hR 0) _ _ (V.fixed_start hP hends 0) _ _ hbelow))
    (pathEnd_eq_of_comp_eq (V.comp_fixedRow (hR 0) _ _ (V.fixed_end hD hends 0) _ _ hbelow))
    (pathEnd_eq_of_comp_eq (SSet.comp_const _ _)) (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
  have hcell : S.sideHomSlide hfix ha hb ha' hb' ≫ V.fixedHomAt (hR 1)
        (V.fixed_start hP hends 1) (V.fixed_end hD hends 1) 0 1 (by decide) ha' hb' hc hc' =
      V.fixedHomAt (hR 0) (V.fixed_start hP hends 0) (V.fixed_end hD hends 0) 0 1 (by decide)
        ha hb hc hc' :=
    hsq.trans ((congrArg (_ ≫ ·) (HoPoint.pathCell_eq_eqToHom rfl rfl _ _)).trans
      (Category.comp_id _))
  rw [← hcell, Bicategory.comp_whiskerRight, ← Category.assoc,
    S.surfaceHomAt_slide hfix ha hb ha' hb' ho ho' hi hj hi' hj', Category.assoc]

end SquareValues

end FusionFieldTheory.CosliceTwo
