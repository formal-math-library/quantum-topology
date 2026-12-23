/-
The values along which the cut levels with any colour are moved to one family.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.KillLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LongParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovingVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SurfaceParts

/-!
# Moves of the cut levels with any colour

The slices at the two ends of a cut level are empty, so its colour does not matter there, and the
values over the interval of the lines of these levels are still at the outer two of their four
vertices.  At the middle two the slices see the colour and the values move.  So the surfaces of
all colours move along values still at the outer vertices to the one family without colours, and
the part of such a surface on its long edge, moved, is the cell of the closed level followed by
its chain.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_movingLong_eq_closed`: **long parts.**
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_killMoves`: **the moves.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open FusionFieldTheory.Handles (memberPath)
open Surface.StandardModel (centre radius)
open scoped Manifold CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)

/-- Where the vertex of a member has a face at which the paths are constant, the values of the
member are still at the mark of the family at their end. -/
theorem map_eq_const_vertexMark {A A' : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {G : A ⟶ surfaces Z m z}
    {w : A ⟶ Canon.pathDiagram (values Y)} {ι : A' ⟶ A}
    (hι : ι ≫ w = (ι ≫ G ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    {N : ℕ} {D' : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋N⦌}
    {ξ : (A.obj (op ⦋N⦌)) _⦋0⦌}
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w ξ).map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (v : ⦋0⦌ ⟶ ⦋N⦌) {η : (A'.obj (op ⦋0⦌)) _⦋0⦌}
    (hη : (A.map v.op).app (op ⦋0⦌) ξ = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) η) :
    (pathMaps w ξ).map v v (isBelow_self v) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) v) := by
  have hf : ∀ u : ⦋0⦌ ⟶ ⦋0⦌, ∃ η', (A.map u.op).app (op ⦋0⦌) ((A.map v.op).app (op ⦋0⦌) ξ) =
      (ι.app (op ⦋0⦌)).app (op ⦋0⦌) η' := fun u => by
    refine ⟨η, ?_⟩
    obtain rfl : u = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [op_id, A.map_id]
    exact hη
  have h := (pathMaps w ξ).map_congr (Category.id_comp v).symm (Category.id_comp v).symm
    (isBelow_self v) ((isBelow_self _).postcomp v)
  have hx := h.trans ((pathMaps_face w v ξ (𝟙 _) (𝟙 _) (isBelow_self _)).trans
    (hasVertices_pathMaps hι _ hf (𝟙 ⦋0⦌)))
  refine hx.trans (congrArg SSet.const (eq_of_const_eq ?_))
  exact ((SSet.comp_const (intervalVertex 1) _).symm.trans
    (congrArg (intervalVertex 1 ≫ ·) hx.symm)).trans (h₁ v v (isBelow_self v))

/-- **The long part of a surface moved with its middle vertices is the cell of the closed cell
followed by the cell of its chain.** -/
theorem surfaceHomAt_movingLong_eq_closed {hW : IsMarked (pinnedMark (stepSpace Y))}
    {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌} {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z)}
    (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
    {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {G : A ⟶ surfaces Z m z}
    {q : A ⟶ Canon.pathDiagram (values Y)} {W W₀ : SSet.{0}}
    {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
    (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
    {G' U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : U ⟶ G'}
    {c : endsDomain Z m (totalPoint Z m z) ⟶ G'} {p₀ : W ⟶ W₀} {S₀ : RectangleMaps G' W₀ ⦋1⦌}
    (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c p₀ S₀)
    (hp : K.path = (atChain 0 _ ≫ V.value) ≫ constPaths Y)
    {d : W _⦋0⦌} {y : (A.obj (op ⦋1⦌)) _⦋0⦌}
    (hy : j.app (op ⦋0⦌) d = (G.app (op ⦋1⦌)).app (op ⦋0⦌) y)
    (hK : ∀ hR₁ : (pathMaps q y).HasVertices fun _ ↦ V.pointMark p,
      memberPath (K.joinHomotopy ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx)) d =
        pinnedSide ⟨V.head_start, V.head_end⟩ hR₁)
    {ξ : (A.obj (op ⦋3⦌)) _⦋0⦌}
    (hξ : (A.map (longEdge 3).op).app (op ⦋0⦌) ξ = y)
    {D' : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋3⦌}
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps q ξ).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps q ξ).map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {mv : Fin 4 → Bool}
    (hs : ∀ v : ⦋0⦌ ⟶ ⦋3⦌, mv (v.toOrderHom 0) = false →
      (pathMaps q ξ).map v v (isBelow_self v) =
        SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) v))
    (h0 : mv 0 = false) (hl : mv (Fin.last 3) = false)
    (ea : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) 0 = V.pointObj (hW := hW) p)
    (eb : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) (Fin.last 3) =
      V.pointObj (hW := hW) p)
    (ea' : V.circleObj D' 0 = V.pointObj (hW := hW) p)
    (eb' : V.circleObj D' (Fin.last 3) = V.pointObj (hW := hW) p)
    (ho : V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) = V.pointEnd (hW := hW) p)
    (ha : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) 0 0 le_rfl).edge)
    (hb : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) (Fin.last 3) (Fin.last 3) le_rfl).edge) :
    ∃ h : V.sideHomAt D' 0 (Fin.last 3) (Fin.le_last _) ea' eb' =
        V.closedRowsSide hx K (p₀.app (op ⦋0⦌) d),
      (V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)) 0 (Fin.last 3)
            (Fin.le_last _) ea eb ho ha hb ≫
          V.movingLong k₀ k₁ hs h0 hl ea eb ea' eb' ▷ V.pointCircle p) ≫
          eqToHom (congrArg (· ≫ V.pointCircle p) h) =
        V.closedHom hj d ≫ V.closedChain hx hj K d ▷ V.pointCircle p := by
  let φ := longEdge 3
  let D := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ)
  let D₁ := surfaceData ((G.app (op ⦋1⦌)).app (op ⦋0⦌) y)
  have hD : D.comap φ = D₁ :=
    (surfaceData_map φ _).symm.trans (congrArg surfaceData
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality φ.op) (op ⦋0⦌)) ξ).symm.trans
        (congrArg ((G.app (op ⦋1⦌)).app (op ⦋0⦌)) hξ)))
  have he : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      (pathMaps q ξ).map (f ≫ φ) (g ≫ φ) (h.postcomp φ) = (pathMaps q y).map f g h :=
    fun f g h ↦ (pathMaps_face q φ ξ f g h).trans
      (congrArg (fun t ↦ (pathMaps q t).map f g h) hξ)
  have hR₁ : (pathMaps q y).HasVertices fun l ↦
      V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (l ≫ φ) := fun l ↦
    (he l l (isBelow_self l)).symm.trans (V.hasVertices_longEdge hs h0 hl l)
  have l₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps q y).map f g h =
        SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f g h) := fun {a' b'} f g h ↦
    ((congrArg (intervalVertex 0 ≫ ·) (he f g h)).symm.trans (k₀ _ _ (h.postcomp φ))).trans
      (congrArg (fun t ↦ SSet.const (V.rectValue t (SimplexCategory.const b' ⦋1⦌ 0) f g h)) hD)
  have l₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps q y).map f g h =
        SSet.const (V.rectValue (D'.comap φ) (SimplexCategory.const b' ⦋1⦌ 0) f g h) :=
    fun f g h ↦ (congrArg (intervalVertex 1 ≫ ·) (he f g h)).symm.trans (k₁ _ _ (h.postcomp φ))
  have ec : V.circleObj D₁ 0 = V.pointObj (hW := hW) p :=
    (congrArg (fun t ↦ V.circleObj t 0) hD.symm).trans ((V.circleObj_comap D φ 0).trans ea)
  have ed : V.circleObj D₁ 1 = V.pointObj (hW := hW) p :=
    (congrArg (fun t ↦ V.circleObj t 1) hD.symm).trans ((V.circleObj_comap D φ 1).trans eb)
  have eo : V.lastObj D₁ = V.pointEnd (hW := hW) p := (V.lastObj_congr _ _).trans ho
  have ha₁ : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge :=
    ha.trans ((V.edge_circleArr_comap (hW := hW) D φ 0 0 le_rfl).symm.trans
      (congrArg (fun r ↦ (V.circleArr (hW := hW) r 0 0 le_rfl).edge) hD))
  have hb₁ : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge :=
    hb.trans ((V.edge_circleArr_comap (hW := hW) D φ 1 1 le_rfl).symm.trans
      (congrArg (fun r ↦ (V.circleArr (hW := hW) r 1 1 le_rfl).edge) hD))
  have ec' : V.circleObj (D'.comap φ) 0 = V.pointObj (hW := hW) p :=
    (V.circleObj_comap D' φ 0).trans ea'
  have ed' : V.circleObj (D'.comap φ) 1 = V.pointObj (hW := hW) p :=
    (V.circleObj_comap D' φ 1).trans eb'
  have hid : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  have hy₁ : (A.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)).op).app (op ⦋0⦌) y = y := by
    rw [hid, op_id, A.map_id]
    rfl
  obtain ⟨h₁, hmove⟩ := V.surfaceHomAt_movingLong_comap k₀ k₁ hs h0 hl hR₁ l₀ l₁ hD rfl he ea eb
    ea' eb' ho ha hb ec ed ec' ed' eo ha₁ hb₁
  obtain ⟨h₂, hlong⟩ := V.surfaceHomAt_fixedHomAt_eq_closed hx hj K hp hy hK (a := (0 : Fin 2))
    (b := 1) (by decide) hy₁ hR₁ l₀ l₁ ec ed ec' ed' eo ha₁ hb₁
  refine ⟨h₁.symm.trans h₂, ?_⟩
  rw [← hmove, ← hlong, Category.assoc, eqToHom_trans]

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo Stabilise

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {M : SlabMargins σ lam c η}
  {B : Type} [TopologicalSpace B] {b₀ : B}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : A ⟶ A'} {s : A' ⟶ A}
  {G : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- The middle two of four vertices. -/
abbrev middleMoves : Fin 4 → Bool := ![false, true, true, false]

/-- **The moves of the cut levels with any colour.** The lines of the cut levels have values
over the interval which lead from their surfaces to one family and are still at the outer two
vertices, where moreover the lines of all colours have one face, a line of one colour. -/
theorem exists_killMoves (T : LevelChains φ φ' hΦ M) (l : Fin (g + 1)) (i : Fin g)
    (α : colouredPlanar E B ⟶ A) {β₀ : planar E ⟶ A'}
    (hF : α ≫ F = planarForget E B ≫ β₀)
    (hone : PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫ α = β₀ ≫ s)
    (hw₀ : w ≫ Canon.pathDiagram.eval _ 0 = G ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hw₁ : w ≫ Canon.pathDiagram.eval _ 1 =
      (gammaLines (F ≫ s) ≫ G) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hws : gammaLines s ≫ w =
      (gammaLines s ≫ G ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _) :
    ∃ (ξ : T.LevelColour B l → ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌)
      (D' : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌),
      (∀ C, ∃ h, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ C) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour (T.p l) C.1 C.2)) h) ∧
      (∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (C C' : T.LevelColour B l),
        (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 0),
          (planePoint y).re ∈ T.cutStrip i d → C.1 y = C'.1 y) →
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ C) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ C')) ∧
      (∀ v : ⦋0⦌ ⟶ ⦋3⦌, middleMoves (v.toOrderHom 0) = false → ∃ t, ∀ C,
        ((lineDiagram (gammaUnit A)).map v.op).app (op ⦋0⦌) (ξ C) =
          ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      (∀ C {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
        intervalVertex 0 ≫ (pathMaps w (ξ C)).map f f' h = SSet.const (V.rectValue
          (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C)))
            (SimplexCategory.const b' ⦋1⦌ 0) f f' h)) ∧
      (∀ C {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
        intervalVertex 1 ≫ (pathMaps w (ξ C)).map f f' h =
          SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f f' h)) ∧
      ∀ C (v : ⦋0⦌ ⟶ ⦋3⦌), middleMoves (v.toOrderHom 0) = false →
        (pathMaps w (ξ C)).map v v (isBelow_self v) =
          SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) v) := by
  obtain ⟨ξ, hlong, hforget, hconst, hparts⟩ := T.exists_colourLines α l i
  have hFs : α ≫ (F ≫ s) = planarForget E B ≫ (β₀ ≫ s) := by
    rw [← Category.assoc, hF, Category.assoc]
  let C₀ : T.LevelColour B l := ⟨fun _ => b₀, fun _ => continuousOn_const⟩
  have hends : ∀ v : ⦋0⦌ ⟶ ⦋3⦌, middleMoves (v.toOrderHom 0) = false → ∃ t, ∀ C,
      ((lineDiagram (gammaUnit A)).map v.op).app (op ⦋0⦌) (ξ C) =
        ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) t := fun v hv => by
    obtain ⟨t, ht⟩ := hconst b₀ hone v
    refine ⟨_, fun C => ((hparts v C C₀ fun y _ hy => ?_).trans ht).trans
      (congrArg (fun k : lineDiagram (gammaUnit (planar E)) ⟶ lineDiagram (gammaUnit A) =>
        (k.app (op ⦋0⦌)).app (op ⦋0⦌) t) (gammaLines_comp β₀ s))⟩
    -- the strips of the outer vertices are empty
    obtain ⟨-, -, h3, -, -, h0⟩ := hy
    revert hv h3 h0
    rw [show v.toOrderHom (Fin.last _) = v.toOrderHom 0 from
      congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)]
    generalize v.toOrderHom 0 = u
    intro hv h3 h0
    fin_cases u <;> simp at hv h3 h0
  have hD' : ∀ C, ((gammaLines (F ≫ s)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C) =
      ((gammaLines (F ≫ s)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C₀) := fun C =>
    hforget (F ≫ s) (β₀ ≫ s) hFs C C₀
  let D' := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
    (((gammaLines (F ≫ s)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ C₀)))
  have h₁ : ∀ C {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
      intervalVertex 1 ≫ (pathMaps w (ξ C)).map f f' h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f f' h) :=
    fun C {a' b'} f f' h => (comp_pathMaps_surfaceValues hw₁ _ f f' h).trans (congrArg SSet.const
      ((V.atChain_value_app_apply _).trans (congrArg (fun t => V.rectValue (surfaceData
        ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)) (SimplexCategory.const b' ⦋1⦌ 0) f f' h) (hD' C))))
  refine ⟨ξ, D', hlong, hparts, hends,
    fun C {a' b'} f f' h => (comp_pathMaps_surfaceValues hw₀ _ f f' h).trans
      (congrArg SSet.const (V.atChain_value_app_apply _)), h₁, fun C v hv => ?_⟩
  obtain ⟨t, ht⟩ := hends v hv
  exact V.map_eq_const_vertexMark hws (h₁ C) v (ht C)

end FusionFieldTheory.Handles.Tower.LevelChains
