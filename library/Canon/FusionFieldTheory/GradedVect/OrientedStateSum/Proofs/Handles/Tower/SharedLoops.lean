/-
One loop for the slides of two surfaces cut at a slab with one slice at the start of it.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutLoops
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Shared loops

The circle of a slide is the class of its loop at its first vertex, read through any filler.  So
two slides with one loop there have one circle, and this is the case for two surfaces cut at a
slab which have one slice at the start of the slab: the slide sees only this slice.  So the
middle parts of both rows of a step take their loops from one family.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.circleLoop_eq_of_readings`: **one circle.**
* `FusionFieldTheory.Handles.Tower.IsSlideFrom.cellLines_eq`: **one loop.**
* `FusionFieldTheory.Handles.Tower.firstSlice_eq_of_parts`: one slice for one pair of outer parts.
* `FusionFieldTheory.Handles.Tower.LevelChains.circleLoop_eq_of_isSlideFrom`: **the shared loop.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial Limits HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Manifold CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {L L' : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {g : L ⟶ surfaces Z m z} {φ : L ⟶ L} {g' : L' ⟶ L}
  {q : L ⟶ Canon.pathDiagram (values Y)}

/-- **Slides with one loop at the first vertex have one circle.**  The loop lies over one point
without colours and starts at a point without colours. -/
theorem circleLoop_eq_of_readings [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = (φ ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hqι : g' ≫ q = (g' ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    {x₀ : Δ[1] ⟶ L.obj (op ⦋0⦌)} (hends : pathEnd x₀ 1 = pathEnd x₀ 0)
    {η₀ : (L'.obj (op ⦋0⦌)) _⦋0⦌} (hη : pathEnd x₀ 0 = (g'.app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    {v : (L.obj (op ⦋0⦌)) _⦋0⦌} (hv : x₀ ≫ φ.app (op ⦋0⦌) = SSet.const v)
    {P P' : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
    {hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _))}
    {hfix' : P'.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P'.at_ 0).point secondVertex secondVertex (isBelow_self _))}
    {S : V.SlidePins P} {S' : V.SlidePins P'}
    (hS : ∀ {W : SSet.{0}} (u : W ⟶ L.obj (op ⦋0⦌)) {w₀ : W _⦋0⦌} {δ : Δ[1] ⟶ W},
      δ ≫ u = x₀ → (∀ j, pathEnd δ j = w₀) →
      ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
        [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
        (C : V.IsCircleFiller (u ≫ g.app (op ⦋0⦌)) w₀
          (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫ vertexJoin q) K),
        S.IsReadBy hfix (δ ≫ C.reading))
    (hS' : ∀ {W : SSet.{0}} (u : W ⟶ L.obj (op ⦋0⦌)) {w₀ : W _⦋0⦌} {δ : Δ[1] ⟶ W},
      δ ≫ u = x₀ → (∀ j, pathEnd δ j = w₀) →
      ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
        [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
        (C : V.IsCircleFiller (u ≫ g.app (op ⦋0⦌)) w₀
          (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫ vertexJoin q) K),
        S'.IsReadBy hfix' (δ ≫ C.reading))
    {hW : IsMarked (pinnedMark (stepSpace Y))} {a o : MarkedBicat hW} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : fi.edge = (V.circleArr (hW := hW) (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : fi.edge = (V.circleArr (hW := hW) (P'.at_ 1) 0 0 le_rfl).edge) :
    S.circleLoop hfix hi hi' = S'.circleLoop hfix' hj hj' := by
  let pt : Δ[0] ⟶ L.obj (op ⦋0⦌) := SSet.const v
  let u : pullback (φ.app (op ⦋0⦌)) pt ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _
  let δ : Δ[1] ⟶ pullback (φ.app (op ⦋0⦌)) pt :=
    pullback.lift x₀ (SSet.stdSimplex.isTerminalObj₀.from _) (hv.trans (SSet.comp_const _ _).symm)
  have hδ : δ ≫ u = x₀ := pullback.lift_fst _ _ _
  have hloop : intervalVertex 1 ≫ δ = intervalVertex 0 ≫ δ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, δ, pullback.lift_fst]
    exact SSet.yonedaEquiv.injective hends
  have hl : ∀ j, pathEnd δ j = pathEnd δ 0 :=
    Fin.forall_fin_two.2 ⟨rfl, congrArg SSet.yonedaEquiv hloop⟩
  have hw : u.app (op ⦋0⦌) (pathEnd δ 0) = pathEnd x₀ 0 := by rw [← hδ]; rfl
  have hu : u ≫ φ.app (op ⦋0⦌) =
      SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (u.app (op ⦋0⦌) (pathEnd δ 0))) := by
    refine pullback.condition.trans ((SSet.comp_const _ _).trans (congrArg SSet.const ?_))
    rw [hw]
    exact ((congrArg (fun t => pathEnd t 0) hv).trans
      (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))).symm
  obtain ⟨K, C⟩ := V.exists_sliceFiller hq₀ hq₁ hqι u (hw.trans hη) hu
  obtain ⟨a₀, a₁, e⟩ := hS u hδ hl C hi hi'
  obtain ⟨b₀, b₁, e'⟩ := hS' u hδ hl C hj hj'
  rw [e, e']

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo Stabilise

variable {g : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B] {b₀ : B} {a : ℝ} {i : Fin g} {p m : Path b₀ b₀}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {α : colouredPlanar E B ⟶ A}

/-- **Two slides from one slice give one loop of lines.** -/
theorem IsSlideFrom.cellLines_eq {R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌}
    {γ γ' : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌} (h : IsSlideFrom a i p m R γ)
    (h' : IsSlideFrom a i p m R γ')
    (hγ : HasUnitFaceFamily 1 (n := 1) A (lineLevel ⦋0⦌) (γ ≫ (α.app (1 : ℕ)).app _))
    (hγ' : HasUnitFaceFamily 1 (n := 1) A (lineLevel ⦋0⦌) (γ' ≫ (α.app (1 : ℕ)).app _)) :
    cellLines (γ ≫ (α.app (1 : ℕ)).app _) hγ = cellLines (γ' ≫ (α.app (1 : ℕ)).app _) hγ' := by
  obtain rfl := h.unique h'
  rfl

omit [TopologicalSpace B] in
/-- Cut surfaces with the same parts off the slab have the same slice at its start. -/
theorem firstSlice_eq_of_parts {q q' : (lengthCells (planar E) ⦋3⦌) _⦋0⦌}
    (h : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
      d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
      (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q =
        (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q') :
    firstSlice q = firstSlice q' := by
  have e : ∀ t, firstSlice t = (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
      (lineHom (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1))).op).app (op ⦋0⦌) t := fun t => by
    refine (congrArg (fun k => k.app (op ⦋0⦌) t) ((((planar E).obj (1 : ℕ)).map_comp _ _).symm.trans
      (congrArg ((planar E).obj (1 : ℕ)).map ?_)))
    rw [← op_comp]
    congr 1
    funext k
    fin_cases k <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => rfl))
  rw [e, e]
  exact h _ (Or.inl le_rfl)

namespace LevelChains

variable {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : A ⟶ A'} {s : A' ⟶ A}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {G : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- **The shared loop.**  The slides of two surfaces cut at a slab, with one slice at the start of
the slab, have one circle.  The hypotheses on each slide are those which `exists_cutLoops`
gives. -/
theorem circleLoop_eq_of_isSlideFrom [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hw₀ : w ≫ Canon.pathDiagram.eval _ 0 = G ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hw₁ : w ≫ Canon.pathDiagram.eval _ 1 =
      (gammaLines (F ≫ s) ≫ G) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hws : gammaLines s ≫ w =
      (gammaLines s ≫ G ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    {x x' : Δ[1] ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋1⦌)}
    {R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌}
    (hx : ∃ γ₁ hγ₁, IsSlideFrom a i p m R γ₁ ∧
      x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op =
        cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁)
    (hx' : ∃ γ₁ hγ₁, IsSlideFrom a i p m R γ₁ ∧
      x' ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op =
        cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁)
    (hends : ((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌)
        (pathEnd x 1) =
      ((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌) (pathEnd x 0))
    (hη : ∃ η₀, pathEnd (x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op) 0 =
      ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    (hv : ∃ v, x ≫ (gammaLines (F ≫ s)).app (op ⦋1⦌) = SSet.const v)
    {P P' : RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌}
    {hfix : P.path SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _) =
      SSet.const ((P.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _))}
    {hfix' : P'.path SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _) =
      SSet.const ((P'.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _))}
    {S : V.SlidePins P} {S' : V.SlidePins P'}
    (hS : ∀ {W : SSet.{0}} (u : W ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋0⦌)) {w₀ : W _⦋0⦌}
      {δ : Δ[1] ⟶ W}, δ ≫ u = x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op →
      (∀ j, pathEnd δ j = w₀) →
      ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
        [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
        (C : V.IsCircleFiller (u ≫ G.app (op ⦋0⦌)) w₀
          (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫ SquareValues.vertexJoin w) K),
        S.IsReadBy hfix (δ ≫ C.reading))
    (hS' : ∀ {W : SSet.{0}} (u : W ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋0⦌)) {w₀ : W _⦋0⦌}
      {δ : Δ[1] ⟶ W}, δ ≫ u = x' ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op →
      (∀ j, pathEnd δ j = w₀) →
      ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
        [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
        (C : V.IsCircleFiller (u ≫ G.app (op ⦋0⦌)) w₀
          (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫ SquareValues.vertexJoin w) K),
        S'.IsReadBy hfix' (δ ≫ C.reading))
    {hW : IsMarked (pinnedMark (stepSpace Y))} {a₁ o : MarkedBicat hW} {fi : a₁ ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : fi.edge = (V.circleArr (hW := hW) (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : fi.edge = (V.circleArr (hW := hW) (P'.at_ 1) 0 0 le_rfl).edge) :
    S.circleLoop hfix hi hi' = S'.circleLoop hfix' hj hj' := by
  obtain ⟨γ, hγ, hγR, ex⟩ := hx
  obtain ⟨γ', hγ', hγR', ex'⟩ := hx'
  obtain ⟨η₀, hη⟩ := hη
  obtain ⟨v, hv⟩ := hv
  have e := ex'.trans ((hγR'.cellLines_eq hγR hγ' hγ).trans ex.symm)
  have hv₀ : (x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op) ≫
      (gammaLines (F ≫ s)).app (op ⦋0⦌) = SSet.const
        (((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌) v) := by
    rw [Category.assoc, (gammaLines (F ≫ s)).naturality, ← Category.assoc, hv, SSet.const_comp]
  exact V.circleLoop_eq_of_readings hw₀ hw₁ hws hends hη hv₀ hS
    (fun u => fun h => hS' u (h.trans e.symm)) hi hi' hj hj'

end LevelChains

end FusionFieldTheory.Handles.Tower
