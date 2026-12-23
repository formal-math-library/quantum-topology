/-
Circles of slides read through fillers.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SlidingSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfacePaths
import Canon.Lemmas.HigherCat.CylinderFillers

/-!
# Circles read through fillers

Let surfaces of length zero be given over a space with a base point, their values at the first
chain joined, still at the base point, to the mark of the base.  A filler of this join by paths
to the mark reads every point of the space at the circle of its vertex.  A path which slides the
first vertex along a loop at the base, with pins bounding the same join, has as cell of its
circle the class of the image of the loop: the choice of the pins does not matter.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller`: the fillers.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_circleFiller`: **fillers exist.**
* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller.reading`: the reading.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller.isReadBy`: **the cell of the
  circle of a slide is the class of its loop read.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace HigherCat.Bridge

/-- Families of pinned points restricted along two maps agree when their points, marks and paths
do. -/
theorem comp_pinFamily_eq {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {N a : SimplexCategoryᵒᵖ} {K K' L : SSet.{0}} {y : K ⟶ (Y.obj N).obj a}
    {y' : K' ⟶ (Y.obj N).obj a} (P : VertexPathFamily y) (P' : VertexPathFamily y') (f : L ⟶ K)
    (f' : L ⟶ K') (hy : f ≫ y = f' ≫ y') (hm : P.mark = P'.mark)
    (hp : ∀ v, Δ[1] ◁ f ≫ P.path v = Δ[1] ◁ f' ≫ P'.path v) :
    f ≫ pinFamily P = f' ≫ pinFamily P' := by
  unfold pinFamily
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [hoPullback.mk_fst, hoPullback.mk_fst]
    exact hy
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [hoPullback.mk_snd, hoPullback.mk_snd]
    refine vertexPower.hom_ext fun v => ?_
    change f ≫ (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)) =
      f' ≫ (SSet.const (P'.mark v) : K' ⟶ discrete.obj (levelPoint Y 0))
    rw [SSet.comp_const, SSet.comp_const, hm]
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [hoPullback.mk_path, hoPullback.mk_path]
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry ?_).trans
      (MonoidalClosed.curry_natural_left _ _))
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)

/-- The values along the last chain are constant. -/
theorem valueMap_last {a b : SimplexCategory} :
    ∃ w, V.valueMap (q := op (pairIndex a b)) (SimplexCategory.const b ⦋1⦌ 1) = SSet.const w := by
  refine ⟨(Y.map (toZero (pairIndex a b)).op).app (op ⦋0⦌) V.base, ?_⟩
  refine (NatTrans.congr_app V.value_last (op (pairIndex a b))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SSet.comp_const _ _)).trans
    (SSet.const_comp _ _))

/-- The rectangle in front of a vertex at itself is degenerate. -/
theorem consVertex_self {n : SimplexCategory} (i : ⦋0⦌ ⟶ n) :
    consVertex i i (isBelow_self i) =
      SimplexCategory.const (shiftUp.obj ⦋0⦌) ⦋0⦌ 0 ≫ i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  induction x using Fin.cases with
  | zero => rfl
  | succ x => exact congrArg i.toOrderHom (Subsingleton.elim (α := Fin 1) x 0)

/-- The path of the head at a vertex depends on the mark of the vertex alone. -/
theorem headPath_vertex {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
    {n : SimplexCategory} (D : RectangleData F n) (k : ⦋0⦌ ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ n) :
    V.headPath D k i i (isBelow_self i) = lift (SSet.const ((Y.map (pairHom
      (SimplexCategory.const (shiftUp.obj ⦋0⦌) ⦋0⦌ 0) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌)
        (V.vertexMark D k i))) (𝟙 _) ≫ V.head.app (op ⦋0⦌) :=
  congrArg (fun t ↦ lift (SSet.const t) (𝟙 _) ≫ V.head.app (op ⦋0⦌))
    ((V.rectValue_congr D (Category.id_comp k).symm (consVertex_self i) (Category.id_comp i).symm
      _ _).trans (V.map_rectValue D k i i (isBelow_self i) _ (𝟙 ⦋0⦌)).symm)

/-- Paths from values with constant vertices are the path of the head at a vertex. -/
theorem vertexPaths_vertex {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
    {W : SSet.{0}} {n n' : SimplexCategory} {R : RectangleMaps Y W n}
    {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ) (D : RectangleData F n')
    (k : ⦋0⦌ ⟶ ⦋1⦌) {i : ⦋0⦌ ⟶ n} {i' : ⦋0⦌ ⟶ n'} (h : μ i = V.vertexMark D k i') :
    CosliceTwo.vertexPaths V.head R i i (isBelow_self i) =
      fst Δ[1] W ≫ V.headPath D k i' i' (isBelow_self i') := by
  rw [headPath_vertex]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ V.head.app (op ⦋0⦌)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)).trans
        (SSet.comp_const _ _))).symm)
    refine (congrArg (snd _ _ ≫ ·) ((R.map_congr (consVertex_self i) (Category.id_comp i).symm _
      ((isBelow_self i).precomp (SimplexCategory.const (shiftUp.obj ⦋0⦌) ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans
        ((R.map_map i i (isBelow_self i) _ _).symm.trans ((congrArg (· ≫ _) (hR i)).trans
          (SSet.const_comp _ _))))).trans ((SSet.comp_const _ _).trans ?_)
    rw [h]
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans
        (Category.comp_id _))).symm

/-- **A path reads the cell of the circle of a slide**, whatever the arrow of the circle. -/
def SlidePins.IsReadBy {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {V : SquareValues F Y}
    {P : RectanglePath F ⦋1⦌} (S : V.SlidePins P)
    (hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
    (π : Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) : Prop :=
  ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} {a o : MarkedBicat hW} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge),
    ∃ (h₀ : pathEnd π 0 = fi.point.point) (h₁ : pathEnd π 1 = fi.point.point),
      S.circleLoop hfix hi hi' =
        HoPoint.pathCell (p := fi.point) (q := fi.point) π h₀ h₁

variable {W : SSet.{0}} (γ : W ⟶ (surfaces Z m z).obj (op ⦋0⦌)) (w₀ : W _⦋0⦌)

/-- The family of the surface over the base point. -/
abbrev baseData : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋0⦌ :=
  surfaceData (γ.app (op ⦋0⦌) w₀)

/-- The values of the surfaces at the first chain. -/
def startValues : W ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌) :=
  γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ≫
    V.valueMap (q := op (pairIndex ⦋0⦌ ⦋0⦌)) firstVertex

/-- The loop of the head at the base point. -/
def baseLoop : Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌) :=
  V.headPath (baseData γ w₀) firstVertex (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)

/-- The degenerate mark of the base point. -/
def baseMark : (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌ :=
  degeneratePoint (op ⦋0⦌) (V.vertexMark (baseData γ w₀) firstVertex (𝟙 ⦋0⦌))

/-- **A filler of a join of values**: paths from the join to the mark, the loop of the head over
the base point and at the end. -/
structure IsCircleFiller (B : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)) : Prop where
  fill_start : pathSpace.incl W 0 ▷ Δ[1] ≫ G = B
  fill_mark : pathSpace.incl W 1 ▷ Δ[1] ≫ G = SSet.const (V.baseMark γ w₀)
  fill_base : lift (𝟙 Δ[1]) (SSet.const w₀) ▷ Δ[1] ≫ G = fst _ _ ≫ V.baseLoop γ w₀
  fill_end : SSet.ι₁ ≫ G = fst _ _ ≫ V.baseLoop γ w₀
  values_start : SSet.ι₀ ≫ B = V.startValues γ

/-- The values at the first chain at the base are the degenerate mark. -/
theorem baseMark_eq :
    V.baseMark γ w₀ = V.rectValue (baseData γ w₀) firstVertex (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) :=
  (congrArg (fun u : ⦋0⦌ ⟶ ⦋0⦌ ↦ (((stepSpace Y) _⦋0⦌).map u.op).app (op ⦋0⦌)
    (V.vertexMark (baseData γ w₀) firstVertex (𝟙 ⦋0⦌)))
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
    (ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌))
      (((stepSpace Y) _⦋0⦌).map_id (op ⦋0⦌))) _)

variable {B : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}

/-- **Fillers exist**, in a Kan complex, over joins to the mark still at the base point. -/
theorem exists_circleFiller [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (h₀ : SSet.ι₀ ≫ B = V.startValues γ) (h₁ : SSet.ι₁ ≫ B = SSet.const (V.baseMark γ w₀))
    (hw : lift (SSet.const w₀) (𝟙 Δ[1]) ≫ B = SSet.const (V.baseMark γ w₀)) :
    ∃ G, V.IsCircleFiller γ w₀ B G := by
  obtain ⟨G, g₀, g₁, g₂, g₃⟩ := exists_based_filler B w₀ (V.baseMark γ w₀) (V.baseLoop γ w₀)
    ((V.headPath_start _ _ _ _ _).trans (congrArg SSet.const (V.baseMark_eq γ w₀).symm))
    (V.headPath_end _ _ _ _ _) h₁ hw
  exact ⟨G, g₀, g₁, g₂, g₃, h₀⟩

namespace IsCircleFiller

variable {V γ w₀} {G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
  (C : V.IsCircleFiller γ w₀ B G)

/-- The marks and paths of the reading. -/
def vertices : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
    (γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (Codiagonal.isBelow_point _ _) ≫ V.valueMap (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌)) where
  mark v := V.vertexMark (baseData γ w₀) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)
  path := ![SSet.ι₀ ≫ G,
    fst _ _ ≫ V.headPath (baseData γ w₀) secondVertex (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)]
  path_start := by
    have hy : ∀ v : Fin 2, (γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (Codiagonal.isBelow_point _ _) ≫ V.valueMap (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌)) ≫
          Y.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op =
        γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ≫
          V.valueMap (q := op (pairIndex ⦋0⦌ ⦋0⦌)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) := fun v ↦ by
      refine (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (V.valueMap_map _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))))
      exact congrArg₂ (· ≫ V.valueMap (q := op (pairIndex ⦋0⦌ ⦋0⦌)) ·)
        ((surfaceRestrict_map Z m z _ _ _ _ _).trans
          (by congr 1; exact SimplexCategory.isTerminalZero.hom_ext _ _)) (Category.comp_id _)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ (hy 0).symm
      change pathSpace.incl W 0 ≫ SSet.ι₀ ≫ G = _
      rw [← SSet.ι₀_comp_assoc, C.fill_start]
      exact C.values_start
    · refine Eq.trans ?_ (hy 1).symm
      obtain ⟨w, hw⟩ := V.valueMap_last (a := ⦋0⦌) (b := ⦋0⦌)
      refine Eq.trans ?_ (((congrArg (fun t ↦ γ ≫ _ ≫ t) hw).trans
        ((congrArg (γ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).symm)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (show
        pathSpace.incl W 0 ≫ fst _ _ = SSet.stdSimplex.isTerminalObj₀.from W ≫ intervalVertex 0
          from (CartesianMonoidalCategory.lift_fst _ _).trans (SSet.comp_const _ _).symm)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.headPath_start _ _ _ _ _)).trans
          ((SSet.comp_const _ _).trans (congrArg SSet.const ?_)))))
      exact (V.valueMap_app _ _).symm.trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hw (op ⦋0⦌)) _).trans (const_app_vertex w _))
  path_end := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change pathSpace.incl W 1 ≫ SSet.ι₀ ≫ G = _
      rw [← SSet.ι₀_comp_assoc, C.fill_mark]
      exact SSet.comp_const _ _
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (show
        pathSpace.incl W 1 ≫ fst _ _ = SSet.stdSimplex.isTerminalObj₀.from W ≫ intervalVertex 1
          from (CartesianMonoidalCategory.lift_fst _ _).trans (SSet.comp_const _ _).symm)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.headPath_end _ _ _ _ _)).trans
          (SSet.comp_const _ _))))

/-- **The reading at the circle.** -/
def reading : W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinFamily C.vertices

section Slide

variable {P : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌} (S : V.SlidePins P)
  (hfix : P.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
  {δ : Δ[1] ⟶ W} (hδ : ∀ j, pathEnd δ j = w₀)
  (hP : ∀ {b : SimplexCategory} (g : b ⟶ ⦋0⦌) (h : IsBelow (𝟙 ⦋0⦌) g),
    P.path firstVertex (g ≫ firstVertex)
        ((Category.id_comp firstVertex) ▸ h.postcomp firstVertex) =
      δ ≫ γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) g h)

include hδ hP in
/-- The marks at the ends of the slide are those of the base. -/
theorem vertexMark_slide (j : Fin 2) (k : ⦋0⦌ ⟶ ⦋1⦌) :
    V.vertexMark (P.at_ j) k firstVertex = V.vertexMark (baseData γ w₀) k (𝟙 ⦋0⦌) := by
  refine congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) k) ?_
  refine eq_of_const_eq ((P.intervalVertex_comp_path j _ _ _).symm.trans ?_)
  rw [P.path_congr rfl (Category.id_comp firstVertex).symm _ ((Category.id_comp firstVertex) ▸
    (isBelow_self (𝟙 ⦋0⦌)).postcomp firstVertex), hP (𝟙 ⦋0⦌) (isBelow_self _),
    reassoc_of% (eq_const_yonedaEquiv (intervalVertex j ≫ δ)),
    show SSet.yonedaEquiv (intervalVertex j ≫ δ) = w₀ from hδ j]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans
    (SSet.const_comp _ _))

include hδ C in
/-- The pins at the first vertex are homotopic relative to their boundary to the filler along the
loop. -/
theorem exists_slideHomotopy [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (K : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (hK₀ : pathSpace.incl Δ[1] 0 ▷ Δ[1] ≫ K = δ ▷ Δ[1] ≫ B)
    (hK₁ : pathSpace.incl Δ[1] 1 ▷ Δ[1] ≫ K = SSet.const (V.baseMark γ w₀))
    (hKj : ∀ j : Fin 2,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] ≫ K =
        fst _ _ ≫ V.baseLoop γ w₀)
    (hKe : SSet.ι₁ ≫ K = fst _ _ ≫ V.baseLoop γ w₀) :
    ∃ H : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌),
      SSet.ι₀ ≫ H = SSet.ι₀ ≫ K ∧ SSet.ι₁ ≫ H = Δ[1] ◁ δ ≫ SSet.ι₀ ≫ G ∧
      (∀ v, pathSpace.incl Δ[1] v ▷ Δ[1] ≫ H =
        fst _ _ ≫ pathSpace.incl Δ[1] v ≫ SSet.ι₀ ≫ K) ∧
      ∀ v : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ▷ Δ[1] ≫ H =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ SSet.ι₀ ≫ K := by
  let G' := ((Δ[1] : SSet.{0}) ◁ δ) ▷ Δ[1] ≫ G
  have hG : ∀ v, pathSpace.incl Δ[1] v ▷ Δ[1] ≫ G' =
      δ ▷ Δ[1] ≫ pathSpace.incl W v ▷ Δ[1] ≫ G := fun v ↦ by
    simp only [G', ← Category.assoc]
    exact congrArg (· ≫ G) (by ext n t <;> rfl)
  obtain ⟨H, H₀, H₁, Hs, Ht⟩ := exists_homotopy_rel_square K G'
    (Fin.forall_fin_two.2 ⟨by rw [hG, C.fill_start, hK₀],
      by rw [hG, C.fill_mark, hK₁, SSet.comp_const]⟩)
    (fun v ↦ by
      rw [hKj, ← Category.assoc, ← comp_whiskerRight, show lift (𝟙 Δ[1]) (SSet.const
        (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ (Δ[1] : SSet.{0}) ◁ δ =
          lift (𝟙 Δ[1]) (SSet.const w₀) by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        simp only [← hδ v, CartesianMonoidalCategory.lift_snd, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd]
        exact (reassoc_of% (CartesianMonoidalCategory.lift_snd _ _)) _ |>.trans
          ((SSet.const_comp _ _).trans (congrArg SSet.const
            (pathEnd_eq_of_comp_eq (SSet.const_comp _ _)).symm)), C.fill_base])
    (by
      rw [hKe]
      change _ = SSet.ι₁ ≫ ((Δ[1] : SSet.{0}) ◁ δ) ▷ Δ[1] ≫ G
      rw [SSet.ι₁_comp_assoc, C.fill_end]
      simp)
  refine ⟨H, H₀, H₁.trans ?_, Hs, Ht⟩
  change SSet.ι₀ ≫ ((Δ[1] : SSet.{0}) ◁ δ) ▷ Δ[1] ≫ G = _
  rw [SSet.ι₀_comp_assoc]

/-- The first map of the circle of the first vertex. -/
abbrev circleRow : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0

/-- The circle of the first vertex lies below. -/
theorem isBelow_circleRow : IsBelow firstVertex circleRow :=
  isBelow_vertexLe fun _ ↦ le_rfl

/-- The vertices of the circle of the first vertex. -/
theorem const_comp_circleRow (v : Fin 2) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ circleRow = firstVertex :=
  SimplexCategory.const_comp _ _ _

/-- The paths over the two parameters of a slide and a homotopy of its pins. -/
def homotopyVertices (H : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶
      ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (Hs : ∀ v, pathSpace.incl Δ[1] v ▷ Δ[1] ≫ H = fst _ _ ≫ pathSpace.incl Δ[1] v ≫
      S.pins (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ 𝟙 _) firstVertex
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ circleRow) (isBelow_vertex isBelow_circleRow 0)) :
    VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
      (fst Δ[1] Δ[1] ≫ V.valuePath P (𝟙 ⦋1⦌) firstVertex circleRow isBelow_circleRow) where
  mark v := V.vertexMark (P.at_ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 _)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ circleRow)
  path := ![(α_ _ _ _).inv ≫ H, Δ[1] ◁ fst Δ[1] Δ[1] ≫
    S.pins (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ 𝟙 _) firstVertex
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ circleRow) (isBelow_vertex isBelow_circleRow 1)]
  path_start := by
    have e : ∀ v, (fst Δ[1] Δ[1] ≫
          V.valuePath P (𝟙 ⦋1⦌) firstVertex circleRow isBelow_circleRow) ≫
          ((stepSpace Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        fst Δ[1] Δ[1] ≫ V.valuePath P (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 _) firstVertex
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ circleRow) (isBelow_vertex isBelow_circleRow v) :=
      fun v ↦ (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((V.valuePath_map P _ _ _ isBelow_circleRow (𝟙 ⦋0⦌) _).trans
          (V.valuePath_congr P rfl (Category.id_comp _) rfl _ _)))
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ (e 0).symm
      change pathSpace.incl _ 0 ≫ (α_ _ _ _).inv ≫ H = _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show pathSpace.incl
        ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 0 ≫ (α_ _ _ _).inv = pathSpace.incl Δ[1] 0 ▷ Δ[1] by
          ext n t <;> rfl)).trans ((Hs 0).trans ?_))
      rw [S.pins_start]
      rfl
    · refine Eq.trans ?_ (e 1).symm
      change pathSpace.incl _ 0 ≫ Δ[1] ◁ fst Δ[1] Δ[1] ≫ _ = _
      rw [reassoc_of% (show pathSpace.incl ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 0 ≫
        Δ[1] ◁ fst Δ[1] Δ[1] = fst _ _ ≫ pathSpace.incl Δ[1] 0 by ext n t <;> rfl),
        S.pins_start]
      rfl
  path_end := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ (SSet.comp_const (fst (Δ[1] : SSet.{0}) Δ[1]) _)
      change pathSpace.incl _ 1 ≫ (α_ _ _ _).inv ≫ H = _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show pathSpace.incl
        ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 1 ≫ (α_ _ _ _).inv = pathSpace.incl Δ[1] 1 ▷ Δ[1] by
          ext n t <;> rfl)).trans ((Hs 1).trans ?_))
      rw [S.pins_end hfix]
    · refine Eq.trans ?_ (SSet.comp_const (fst (Δ[1] : SSet.{0}) Δ[1]) _)
      change pathSpace.incl _ 1 ≫ Δ[1] ◁ fst Δ[1] Δ[1] ≫ _ = _
      rw [reassoc_of% (show pathSpace.incl ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 1 ≫
        Δ[1] ◁ fst Δ[1] Δ[1] = fst _ _ ≫ pathSpace.incl Δ[1] 1 by ext n t <;> rfl),
        S.pins_end hfix]

/-- At the second vertex the pins are the path of the head at the base. -/
theorem pins_last_eq :
    S.pins secondVertex firstVertex firstVertex (isBelow_self _) =
      fst _ _ ≫ V.headPath (baseData γ w₀) secondVertex (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) := by
  obtain ⟨w, hw⟩ := V.valueMap_last (a := shiftUp.obj ⦋0⦌) (b := ⦋0⦌)
  rw [SlidePins.pins, if_neg fun t ↦ absurd t.1 (by decide)]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ V.head.app (op ⦋0⦌)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_fst _ _))).symm)
    refine ((congrArg (fun t ↦ snd _ _ ≫ _ ≫ t) hw).trans ((congrArg (snd _ _ ≫ ·)
      (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).trans
        (Eq.trans (congrArg SSet.const ?_) (SSet.comp_const _ _).symm)
    exact ((V.valueMap_app _ _).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app hw (op ⦋0⦌)) _).trans (const_app_vertex w _))).symm
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans
        (Category.comp_id _))).symm

include hδ hP C in
/-- **The cell of the circle of a slide is the class of its loop read**, when at the first vertex
the pins extend over the interval to paths which agree with the filler along the loop on the
boundary and at the end. -/
theorem isReadBy [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (K : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (hK : SSet.ι₀ ≫ K = S.square ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op)
    (hK₀ : pathSpace.incl Δ[1] 0 ▷ Δ[1] ≫ K = δ ▷ Δ[1] ≫ B)
    (hK₁ : pathSpace.incl Δ[1] 1 ▷ Δ[1] ≫ K = SSet.const (V.baseMark γ w₀))
    (hKj : ∀ j : Fin 2,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] ≫ K =
        fst _ _ ≫ V.baseLoop γ w₀)
    (hKe : SSet.ι₁ ≫ K = fst _ _ ≫ V.baseLoop γ w₀) :
    S.IsReadBy hfix (δ ≫ C.reading) := by
  intro hW a o fi hi hi'
  obtain ⟨H, H₀, H₁, Hs, Ht⟩ := C.exists_slideHomotopy hδ K hK₀ hK₁ hKj hKe
  let S₀ := S.pins (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ 𝟙 _) firstVertex
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ circleRow) (isBelow_vertex isBelow_circleRow 0)
  have e₀ : SSet.ι₀ ≫ K = S₀ := hK.trans ((S.pins_congr (Category.comp_id _) rfl
    (const_comp_circleRow 0) _ _).trans (S.pins_first _)).symm
  rw [e₀] at H₀
  simp only [e₀] at Hs Ht
  let F := homotopyVertices S hfix H Hs
  let R := S.rowSlide hfix (𝟙 ⦋1⦌) firstVertex circleRow isBelow_circleRow
  have hsec : ∀ j : Fin 2, secondEdge j ≫ fst Δ[1] Δ[1] = 𝟙 _ := fun j ↦ by simp [secondEdge]
  have hb : secondEdge 0 ≫ pinFamily F = 𝟙 _ ≫ R := by
    refine comp_pinFamily_eq F _ _ _ ((reassoc_of% hsec 0) _ |>.trans (Category.id_comp _).symm) rfl
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change Δ[1] ◁ secondEdge 0 ≫ (α_ _ _ _).inv ≫ H = _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show
        (Δ[1] : SSet.{0}) ◁ secondEdge 0 ≫ (α_ _ _ _).inv = SSet.ι₀ by ext n t <;> rfl)).trans
          (H₀.trans ?_))
      simp [S₀]
    · change Δ[1] ◁ secondEdge 0 ≫ Δ[1] ◁ fst Δ[1] Δ[1] ≫ _ = _
      rw [← whiskerLeft_comp_assoc, hsec]
  have hl : ∀ j : Fin 2, firstEdge j ≫ pinFamily F =
      SSet.const (V.rowPoint (P.at_ j) (𝟙 ⦋1⦌) firstVertex circleRow isBelow_circleRow) := by
    intro j
    let c : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)
    have hc : c ≫ R = SSet.const (V.rowPoint (P.at_ j) (𝟙 ⦋1⦌) firstVertex circleRow
        isBelow_circleRow) := by
      rw [show c = SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex j from
        (SSet.comp_const _ _).symm, Category.assoc, S.intervalVertex_comp_rowSlide hfix j,
        SSet.comp_const]
    refine Eq.trans (comp_pinFamily_eq F _ (firstEdge j) c ?_ rfl
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) hc
    · exact (reassoc_of% (CartesianMonoidalCategory.lift_fst (SSet.const
        (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{0})))) _
    · change Δ[1] ◁ firstEdge j ≫ (α_ _ _ _).inv ≫ H = _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show
        (Δ[1] : SSet.{0}) ◁ firstEdge j ≫ (α_ _ _ _).inv =
          lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] by
            ext n t <;> rfl)).trans ((Ht j).trans ((Category.assoc _ _ _).symm.trans ?_)))
      exact congrArg (· ≫ S₀) (by ext n t <;> rfl)
    · change Δ[1] ◁ firstEdge j ≫ Δ[1] ◁ fst Δ[1] Δ[1] ≫ _ = _
      rw [← whiskerLeft_comp_assoc, CartesianMonoidalCategory.lift_fst]
  have ht : secondEdge 1 ≫ pinFamily F = δ ≫ C.reading := by
    refine comp_pinFamily_eq F C.vertices _ _ ?_ (funext fun v ↦ ?_)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine ((reassoc_of% hsec 1) _).trans ?_
      refine Eq.trans ?_ ((congrArg (· ≫ V.valueMap (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌))
        (hP (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (Codiagonal.isBelow_point _ _))).trans
          (by simp only [Category.assoc]; rfl))
      exact congrArg (· ≫ _) (P.path_congr rfl
        (SimplexCategory.const_comp ⦋1⦌ firstVertex 0).symm _ _)
    · exact (congrArg₂ (V.vertexMark (P.at_ 0)) (Category.comp_id _)
        (const_comp_circleRow v)).trans (vertexMark_slide hδ hP 0 _)
    · change Δ[1] ◁ secondEdge 1 ≫ (α_ _ _ _).inv ≫ H = Δ[1] ◁ δ ≫ SSet.ι₀ ≫ G
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show
        (Δ[1] : SSet.{0}) ◁ secondEdge 1 ≫ (α_ _ _ _).inv = SSet.ι₁ by ext n t <;> rfl)).trans H₁)
    · change Δ[1] ◁ secondEdge 1 ≫ Δ[1] ◁ fst Δ[1] Δ[1] ≫ _ = Δ[1] ◁ δ ≫ fst _ _ ≫ _
      rw [← whiskerLeft_comp_assoc, hsec, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        S.pins_congr (Category.comp_id _) rfl (const_comp_circleRow 1) _
          (isBelow_self _)]
      exact pins_last_eq S
  rw [Category.id_comp] at hb
  have hend : ∀ j, pathEnd (δ ≫ C.reading) j =
      V.rowPoint (P.at_ j) (𝟙 ⦋1⦌) firstVertex circleRow isBelow_circleRow := fun j ↦ by
    refine pathEnd_eq_of_comp_eq ?_
    rw [← ht, ← reassoc_of% (intervalVertex_comp_firstEdge 1 j), hl j, SSet.comp_const]
  refine ⟨(hend 0).trans hi.symm, (hend 1).trans hi'.symm, ?_⟩
  have hsq := HoPoint.pathCell_comp_pathCell_of_square (hZ := hW.isPinned.segal 1) (pinFamily F)
    hb (hl 1) (hl 0) ht (p := fi.point) (q := fi.point) (p' := fi.point) (q' := fi.point)
    ((S.pathEnd_rowSlide hfix 0 _ _ _ _).trans hi.symm)
    ((S.pathEnd_rowSlide hfix 1 _ _ _ _).trans hi'.symm)
    ((pathEnd_eq_of_comp_eq (SSet.comp_const _ _)).trans hi'.symm)
    ((pathEnd_eq_of_comp_eq (SSet.comp_const _ _)).trans hi'.symm)
    ((pathEnd_eq_of_comp_eq (SSet.comp_const _ _)).trans hi.symm)
    ((pathEnd_eq_of_comp_eq (SSet.comp_const _ _)).trans hi.symm)
    ((hend 0).trans hi.symm) ((hend 1).trans hi'.symm)
  rw [HoPoint.pathCell_eq_eqToHom rfl rfl, HoPoint.pathCell_eq_eqToHom rfl rfl] at hsq
  exact (Category.comp_id _).symm.trans (hsq.trans (Category.id_comp _))

end Slide

end IsCircleFiller

end FusionFieldTheory.CosliceTwo.SquareValues
