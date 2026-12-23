/-
The loops of the slides of the cut levels along their slabs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SliceLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedParts

/-!
# The loops of the cut levels

The lines of a cut level with two loops on a slab have natural surfaces, joined to those of their
lines without colours by values natural in the length and constant on lines of one colour.  Over
the part along the slab the slide to the lines without loops gives one circle, for each pair of
loops: whatever the tuple of the colours, the cell of the part with the loops, moved along the
values over the interval of its lines, is that circle followed by the cell of the part without
loops, moved along those of its lines.

## Main results

* `FusionFieldTheory.Handles.Tower.IsSlabCut.exists_cutLoops`: **the loops.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open Surface.StandardModel (centre radius)
open scoped Manifold CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower.IsSlabCut

open CosliceTwo Stabilise
open LevelChains (middleEdge)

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
  {B : Type} [TopologicalSpace B] {b₀ : B} {a : ℝ}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : A ⟶ A'} {s : A' ⟶ A}
  {G : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- **The loops of the cut levels.**  The values over the interval of the lines of the cut levels
lead from their surfaces to one family with marks at the vertices independent of the colours.  For
each pair of loops one slide gives a circle: the part along the slab with the loops, moved, is
that circle followed by the part without loops, moved, for every tuple.  The circle is the class of
the loop of the slide at its first vertex, read through any filler, and this loop is the slide
from the slice at the start of the slab. -/
theorem exists_cutLoops {i : Fin g} {r : ℝ}
    {P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
    {q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} (hq : IsSlabCut i r P q) (ha : 0 < a)
    (har : a < radius g) (hε : a + r ≤ halfWidth g) (α : colouredPlanar E B ⟶ A) {β₀ : planar E ⟶ A'}
    (hF : α ≫ F = planarForget E B ≫ β₀)
    (hs : PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫ α = β₀ ≫ s)
    [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))]
    (hw₀ : w ≫ Canon.pathDiagram.eval _ 0 = G ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hw₁ : w ≫ Canon.pathDiagram.eval _ 1 =
      (gammaLines (F ≫ s) ≫ G) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hws : gammaLines s ≫ w =
      (gammaLines s ≫ G ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
 :
    ∃ (ξ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
          ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌)
      (D' : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌)
      (μ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0)
      (hR : ∀ L p m, (pathMaps w (ξ L p m)).HasVertices μ),
      (∀ L p m, ∃ hu, ξ L p m = lineCell A (((α.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
          (StableStrTuple.colour q (cutColour a L i p m) (hq.continuousOn_cut ha har L p m))) hu) ∧
      (∀ L p m, ∃ h, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ L p m) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour P (cutColour a L i p m)
            (hq.continuousOn_cutColour ha har L p m))) h) ∧
      (∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀) (p p' m m' : Path b₀ b₀),
        (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
          2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ L p m) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ L' p' m')) ∧
      (∀ L p m, D' = surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
        (((gammaLines (F ≫ s)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))) ∧
      ∃ (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 0 ≫ (pathMaps w (ξ L p m)).map f f' h =
            SSet.const (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
              (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
        (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 1 ≫ (pathMaps w (ξ L p m)).map f f' h =
            SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f f' h)),
      ∀ p m, ∃ (P : RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌)
        (hfix : P.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
          SSet.const ((P.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
            (isBelow_self _)))
        (S : V.SlidePins P),
        (∃ x : Δ[1] ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋1⦌),
          (∀ L, pathEnd x 0 = ((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌)
              (ξ L p m) ∧
            pathEnd x 1 = ((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌)
              (ξ L (Path.refl b₀) (Path.refl b₀))) ∧
          (∃ y, x ≫ (lineDiagram (gammaUnit A)).map SquareValues.secondVertex.op = SSet.const y) ∧
          (∃ v, x ≫ (gammaLines (F ≫ s)).app (op ⦋1⦌) = SSet.const v) ∧
          (∃ η₀, pathEnd (x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op) 0 =
            ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀) ∧
          (∃ γ₁ hγ₁, IsSlideFrom a i p m (firstSlice q) γ₁ ∧
            x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op =
              cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁) ∧
          ∀ {W : SSet.{0}} (u : W ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋0⦌)) {w₀ : W _⦋0⦌}
            {δ : Δ[1] ⟶ W},
            δ ≫ u = x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op →
            (∀ j, pathEnd δ j = w₀) →
            ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
              [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
              (C : V.IsCircleFiller (u ≫ G.app (op ⦋0⦌)) w₀
                (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫
                  SquareValues.vertexJoin w) K),
              S.IsReadBy hfix (δ ≫ C.reading)) ∧
        ∀ L,
          let D := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))
          let D₀ := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
            (ξ L (Path.refl b₀) (Path.refl b₀)))
          ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} {x₁ x₂ o : MarkedBicat hW}
          {f₁ : x₁ ⟶ o} {f₂ : x₂ ⟶ o} (e₁ : V.circleObj D 1 = x₁) (e₂ : V.circleObj D 2 = x₂)
          (ho : V.lastObj D = o) (k₁ : f₁.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge)
          (k₂ : f₂.edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
          (e₁' : V.circleObj D' 1 = x₁) (e₂' : V.circleObj D' 2 = x₂)
          (d₁ : V.circleObj D₀ 1 = x₁) (d₂ : V.circleObj D₀ 2 = x₂) (do' : V.lastObj D₀ = o)
          (n₁ : f₁.edge = (V.circleArr (hW := hW) D₀ 1 1 le_rfl).edge)
          (n₂ : f₂.edge = (V.circleArr (hW := hW) D₀ 2 2 le_rfl).edge),
          ∃ (hi : f₁.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
            (hi' : f₁.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge),
            V.surfaceHomAt D 1 2 (by decide) e₁ e₂ ho k₁ k₂ ≫
                Bicategory.whiskerRight (V.fixedHomAt (hR L p m) (h₀ L p m) (h₁ L p m) 1 2
                  (by decide) e₁ e₂ e₁' e₂') f₂ =
              S.circleLoop hfix hi hi' ≫
                (V.surfaceHomAt D₀ 1 2 (by decide) d₁ d₂ do' n₁ n₂ ≫
                  Bicategory.whiskerRight (V.fixedHomAt (hR L (Path.refl b₀) (Path.refl b₀))
                    (h₀ L (Path.refl b₀) (Path.refl b₀)) (h₁ L (Path.refl b₀) (Path.refl b₀)) 1 2
                    (by decide) d₁ d₂ e₁' e₂') f₂) := by
  obtain ⟨ξ, hdef, hlong, hslide, hslice, hcolourless, hparts⟩ :=
    hq.exists_cutLines (b₀ := b₀) ha har hε α
  have hFs : α ≫ (F ≫ s) = planarForget E B ≫ (β₀ ≫ s) := by
    rw [← Category.assoc, hF, Category.assoc]
  obtain ⟨v₃, hv₃⟩ := hcolourless (F ≫ s) (β₀ ≫ s) hFs
  let L₀ : Fin g → Path b₀ b₀ := fun _ => Path.refl b₀
  let ξ₀ := ξ L₀ (Path.refl b₀) (Path.refl b₀)
  let μ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0 := fun v =>
    V.vertexMark (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ₀)) SquareValues.firstVertex v
  have hι : ∀ L p m (v : ⦋0⦌ ⟶ ⦋3⦌), ∃ u,
      ((lineDiagram (gammaUnit A)).map v.op).app (op ⦋0⦌) (ξ L p m) =
        ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) u := fun L p m v => by
    obtain ⟨u, hu⟩ := hslice hs v L p m
    exact ⟨_, hu.trans (congrArg (fun t : lineDiagram (gammaUnit (planar E)) ⟶
      lineDiagram (gammaUnit A) => (t.app (op ⦋0⦌)).app (op ⦋0⦌) u) (gammaLines_comp β₀ s))⟩
  have hvert : ∀ L p m (v : ⦋0⦌ ⟶ ⦋3⦌),
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))).point v v (isBelow_self v) =
        (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) ξ₀)).point v v (isBelow_self v) := by
    intro L p m v
    have e : ∀ t, (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)).point v v (isBelow_self v) =
        (surfaceData ((G.app (op ⦋0⦌)).app (op ⦋0⦌)
          (((lineDiagram (gammaUnit A)).map v.op).app (op ⦋0⦌) t))).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
            (isBelow_self _) := fun t => by
      refine Eq.trans ?_ (congrArg (fun u => (surfaceData u).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality v.op) (op ⦋0⦌)) t)).symm
      exact ((surfaceData _).point_congr (Category.id_comp v).symm (Category.id_comp v).symm _
        ((isBelow_self _).postcomp v)).trans (surfaceData_map_point v _ _ _ _).symm
    rw [e, e, hparts v L L₀ p (Path.refl b₀) m (Path.refl b₀) (Or.inr (Or.inr (Or.inr fun u =>
      congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) u 0))))]
  have hR : ∀ L p m, (pathMaps w (ξ L p m)).HasVertices μ := fun L p m v =>
    (hasVertices_pathMaps hws _ (hι L p m) v).trans (congrArg SSet.const
      ((V.atChain_value_app_apply _).trans (congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) _)
        (hvert L p m v))))
  refine ⟨ξ, surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) v₃), μ, hR, hdef, hlong, hparts,
    fun L p m => congrArg (fun t => surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)) (hv₃ L p m).symm,
    fun L p m {a' b'} f f' h => ?_, fun L p m {a' b'} f f' h => ?_, fun p m => ?_⟩
  · exact (comp_pathMaps_surfaceValues hw₀ _ f f' h).trans
      (congrArg SSet.const (V.atChain_value_app_apply _))
  · refine (comp_pathMaps_surfaceValues hw₁ _ f f' h).trans (congrArg SSet.const
      ((V.atChain_value_app_apply _).trans (congrArg (fun t => V.rectValue (surfaceData
        ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)) (SimplexCategory.const b' ⦋1⦌ 0) f f' h)
          (hv₃ L p m))))
  -- the slide of the part along the slab
  obtain ⟨x, hx₀, hx₁, ⟨y, hy⟩, hfirst, hx⟩ := hslide L₀ p m
  obtain ⟨v, hv⟩ := hx (F ≫ s) (β₀ ≫ s) hFs
  let Lines := lineDiagram (gammaUnit A)
  have hmid : ∀ L p' m', (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L p' m') =
      (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L₀ p' m') := fun L p' m' =>
    hparts middleEdge L L₀ p' p' m' m' (Or.inr (Or.inl ⟨by decide, rfl, rfl⟩))
  have hp₀ : pathEnd x 0 = (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L₀ p m) :=
    pathEnd_eq_of_comp_eq hx₀
  have hp₁ : pathEnd x 1 =
      (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L₀ (Path.refl b₀) (Path.refl b₀)) :=
    pathEnd_eq_of_comp_eq hx₁
  have hface : ∀ (u : ⦋0⦌ ⟶ ⦋1⦌) t, (Lines.map u.op).app (op ⦋0⦌)
      ((Lines.map middleEdge.op).app (op ⦋0⦌) t) =
        (Lines.map (u ≫ middleEdge).op).app (op ⦋0⦌) t := fun u t =>
    (congrArg (fun k => k.app (op ⦋0⦌) t) (Lines.map_comp middleEdge.op u.op)).symm
  have hι₁ : ∀ u : ⦋0⦌ ⟶ ⦋1⦌, ∃ t, (Lines.map u.op).app (op ⦋0⦌) (pathEnd x 0) =
      ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) t := fun u => by
    obtain ⟨t, ht⟩ := hι L₀ p m (u ≫ middleEdge)
    exact ⟨t, by rw [hp₀, hface]; exact ht⟩
  have hends : ∀ u : ⦋0⦌ ⟶ ⦋1⦌, (Lines.map u.op).app (op ⦋0⦌) (pathEnd x 1) =
      (Lines.map u.op).app (op ⦋0⦌) (pathEnd x 0) := fun u => by
    rw [hp₀, hp₁, hface, hface]
    exact hparts _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr fun t =>
      congrArg (u ≫ middleEdge).toOrderHom (Subsingleton.elim (α := Fin 1) t 0))))
  obtain ⟨hfix, S, hC, hS⟩ := V.exists_sliceLoop hw₀ hw₁ hws hv hy hι₁ hends
  refine ⟨_, hfix, S, ⟨x, fun L => ⟨hp₀.trans (hmid L p m).symm,
    hp₁.trans (hmid L _ _).symm⟩, ⟨y, hy⟩, ⟨v, hv⟩,
    hι₁ SquareValues.firstVertex, hfirst, hC⟩, fun L => ?_⟩
  intro D D₀ hW x₁ x₂ o f₁ f₂ e₁ e₂ ho k₁ k₂ e₁' e₂' d₁ d₂ do' n₁ n₂
  let R₁ : Fin 2 → RectangleMaps Y Δ[1] ⦋1⦌ := fun j => pathMaps w (pathEnd x j)
  -- the parts on the slab are the ends of the slide
  have hend : ∀ j t, (Lines.map middleEdge.op).app (op ⦋0⦌) t = pathEnd x j →
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)).comap middleEdge =
        (surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j := by
    intro j t ht
    rw [← surfaceData_map, at_surfacePath]
    refine congrArg surfaceData ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality middleEdge.op) (op ⦋0⦌))
      t).symm.trans (congrArg ((G.app (op ⦋1⦌)).app (op ⦋0⦌)) ht)
  have hshared : (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) v₃)).comap middleEdge =
      surfaceData ((G.app (op ⦋1⦌)).app (op ⦋0⦌) v) := by
    rw [← surfaceData_map]
    refine congrArg surfaceData ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (G.naturality middleEdge.op) (op ⦋0⦌)) v₃).symm.trans
        (congrArg ((G.app (op ⦋1⦌)).app (op ⦋0⦌)) ?_))
    rw [← hv₃ L₀ p m]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((gammaLines (F ≫ s)).naturality
      middleEdge.op) (op ⦋0⦌)) (ξ L₀ p m)).symm.trans ?_
    exact (congrArg (((gammaLines (F ≫ s)).app (op ⦋1⦌)).app (op ⦋0⦌)) hp₀.symm).trans
      ((congrArg (fun t => pathEnd t 0) hv).trans (pathEnd_eq_of_comp_eq (SSet.comp_const _ _)))
  have hmaps : ∀ j L' p' m', (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L' p' m') = pathEnd x j →
      ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (f' : b' ⟶ ⦋1⦌) (h : IsBelow f f'),
        (pathMaps w (ξ L' p' m')).map (f ≫ middleEdge) (f' ≫ middleEdge) (h.postcomp _) =
          (R₁ j).map f f' h := fun j L' p' m' ht a' b' f f' h =>
    (pathMaps_face w middleEdge (ξ L' p' m') f f' h).trans
      (congrArg (fun t => (pathMaps w t).map f f' h) ht)
  have hmarks : ∀ j L' p' m', (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L' p' m') = pathEnd x j →
      ∀ u : ⦋0⦌ ⟶ ⦋1⦌, μ (u ≫ middleEdge) = V.vertexMark
        (surfaceData ((G.app (op ⦋1⦌)).app (op ⦋0⦌) (pathEnd x 0))) SquareValues.firstVertex u :=
    fun j L' p' m' ht u => by
      have h := ((hR L' p' m') (u ≫ middleEdge)).symm.trans
        ((hmaps j L' p' m' ht u u (isBelow_self u)).trans (V.hasVertices_slice hws hι₁ hends j u))
      exact eq_of_const_eq ((SSet.comp_const (intervalVertex 0) _).symm.trans
        ((congrArg (intervalVertex 0 ≫ ·) h).trans (SSet.comp_const _ _)))
  have ht₀ : (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L p m) = pathEnd x 0 :=
    (hmid L p m).trans hp₀.symm
  have ht₁ : (Lines.map middleEdge.op).app (op ⦋0⦌) (ξ L (Path.refl b₀) (Path.refl b₀)) =
      pathEnd x 1 :=
    (hmid L _ _).trans hp₁.symm
  -- the objects and circles at the ends of the slide
  have ea := hend 0 _ ht₀
  have eb := hend 1 _ ht₁
  have objc : ∀ (u : Fin 2) {xu : MarkedBicat hW},
      V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) v₃))
        (middleEdge.toOrderHom u) = xu →
      V.circleObj (surfaceData ((G.app (op ⦋1⦌)).app (op ⦋0⦌) v)) u = xu := fun u xu h =>
    ((congrArg (fun t => V.circleObj t u) hshared.symm).trans (V.circleObj_comap _ _ u)).trans h
  have obj : ∀ (j : Fin 2) {t} (_ : (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)).comap
      middleEdge = (surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j) (u : Fin 2) {xu : MarkedBicat hW},
      V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t))
        (middleEdge.toOrderHom u) = xu →
      V.circleObj ((surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j) u = xu := fun j t e u xu h =>
    ((congrArg (fun r => V.circleObj r u) e.symm).trans (V.circleObj_comap _ _ u)).trans h
  have arr : ∀ (j : Fin 2) {t} (_ : (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)).comap
      middleEdge = (surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j) (u : Fin 2),
      (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t))
        (middleEdge.toOrderHom u) (middleEdge.toOrderHom u) le_rfl).edge =
      (V.circleArr (hW := hW) ((surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j) u u le_rfl).edge :=
    fun j t e u => (V.edge_circleArr_comap _ middleEdge u u le_rfl).symm.trans
      (congrArg (fun r => (V.circleArr (hW := hW) r u u le_rfl).edge) e)
  have last : ∀ (j : Fin 2) {t}, V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) t)) = o →
      V.lastObj ((surfacePath (x ≫ G.app (op ⦋1⦌))).at_ j) = o := fun j t h =>
    (V.lastObj_congr _ _).trans h
  refine ⟨k₁.trans (arr 0 ea 0), n₁.trans (arr 1 eb 0), ?_⟩
  have key := hS (obj 0 ea 0 e₁) (obj 0 ea 1 e₂) (obj 1 eb 0 d₁) (obj 1 eb 1 d₂)
    (objc 0 e₁') (objc 1 e₂') (last 0 ho) (last 1 do') (k₁.trans (arr 0 ea 0))
    (k₂.trans (arr 0 ea 1)) (n₁.trans (arr 1 eb 0)) (n₂.trans (arr 1 eb 1))
  obtain ⟨q₀, hq₀⟩ := V.surfaceHomAt_fixedHomAt_comap (hR L p m)
    (V.hasVertices_slice hws hι₁ hends 0) _ _ (V.pathMaps_start hw₀ 0)
    (V.pathMaps_end hw₁ hv 0) (i := (1 : Fin 4)) (j := 2) (by decide) ea hshared
    (hmaps 0 _ _ _ ht₀) (hmarks 0 _ _ _ ht₀) e₁ e₂ e₁' e₂' ho k₁ k₂
    (obj 0 ea 0 e₁) (obj 0 ea 1 e₂) (objc 0 e₁') (objc 1 e₂') (last 0 ho)
    (k₁.trans (arr 0 ea 0)) (k₂.trans (arr 0 ea 1))
  obtain ⟨q₁, hq₁⟩ := V.surfaceHomAt_fixedHomAt_comap (hR L (Path.refl b₀) (Path.refl b₀))
    (V.hasVertices_slice hws hι₁ hends 1) _ _ (V.pathMaps_start hw₀ 1)
    (V.pathMaps_end hw₁ hv 1) (i := (1 : Fin 4)) (j := 2) (by decide) eb hshared
    (hmaps 1 _ _ _ ht₁) (hmarks 1 _ _ _ ht₁) d₁ d₂ e₁' e₂' do' n₁ n₂
    (obj 1 eb 0 d₁) (obj 1 eb 1 d₂) (objc 0 e₁') (objc 1 e₂') (last 1 do')
    (n₁.trans (arr 1 eb 0)) (n₂.trans (arr 1 eb 1))
  rw [← hq₀, ← hq₁, key]
  simp only [Category.assoc]

end FusionFieldTheory.Handles.Tower.IsSlabCut
