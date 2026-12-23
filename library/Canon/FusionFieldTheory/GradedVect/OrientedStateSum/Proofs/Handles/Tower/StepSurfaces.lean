/-
The surfaces of the two rows of a step: one loop for both and one pair of outer parts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SharedLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SharedParts

/-!
# The surfaces of a step

Two surfaces cut at a slab with the same parts off the slab, as the upper level of a step and its
hybrid level, give lines moved to two families.  Off the slab the lines and the families agree,
and along it one slide is the loop of both.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.LevelChains.IsSlideLoop`: the loop of the middle parts.
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_stepSurfaces`: **the surfaces of a step.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open Surface.StandardModel (centre radius)
open scoped Manifold CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo Stabilise

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B] {b₀ : B} {a : ℝ}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : A ⟶ A'} {s : A' ⟶ A}
  {G : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- **The loop of the middle parts.**  For the pair `p`, `m` of loops the moved middle part of
every member is the circle of the slide followed by that of the member without loops. -/
def IsSlideLoop {ξ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
      ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌}
    {D' : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌}
    {μ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0}
    (hR : ∀ L p m, (pathMaps w (ξ L p m)).HasVertices μ)
    (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
      (h : IsBelow f f'), intervalVertex 0 ≫ (pathMaps w (ξ L p m)).map f f' h =
        SSet.const (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
          (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
      (h : IsBelow f f'), intervalVertex 1 ≫ (pathMaps w (ξ L p m)).map f f' h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    (p m : Path b₀ b₀) {P : RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌}
    (hfix : P.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _)))
    (S : V.SlidePins P) : Prop :=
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
              (by decide) d₁ d₂ e₁' e₂') f₂)

/-- **The surfaces of a step.**  Two cuts with the same parts off the slab give lines and families
with the same faces there, and for each pair of loops one slide is the loop of both. -/
theorem exists_stepSurfaces {i : Fin g} {r : ℝ}
    {P₁ P₂ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
    {q₁ q₂ : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} (hq₁ : IsSlabCut i r P₁ q₁)
    (hq₂ : IsSlabCut i r P₂ q₂)
    (hout : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
      d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
      (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q₁ =
        (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q₂)
    (ha : 0 < a) (har : a < radius g) (hε : a + r ≤ halfWidth g)
    (α : colouredPlanar E B ⟶ A) {β₀ : planar E ⟶ A'}
    (hF : α ≫ F = planarForget E B ≫ β₀)
    (hs : PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫ α = β₀ ≫ s)
    [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))]
    (hw₀ : w ≫ Canon.pathDiagram.eval _ 0 = G ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hw₁ : w ≫ Canon.pathDiagram.eval _ 1 =
      (gammaLines (F ≫ s) ≫ G) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hws : gammaLines s ≫ w =
      (gammaLines s ≫ G ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))] :
    ∃ (ξ₁ ξ₂ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
          ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌)
      (D₁ D₂ : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌)
      (μ₁ μ₂ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0)
      (hR₁ : ∀ L p m, (pathMaps w (ξ₁ L p m)).HasVertices μ₁)
      (hR₂ : ∀ L p m, (pathMaps w (ξ₂ L p m)).HasVertices μ₂),
      (∀ L p m, ∃ hl, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ₁ L p m) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour P₁ (cutColour a L i p m)
            (hq₁.continuousOn_cutColour ha har L p m))) hl) ∧
      (∀ L p m, ∃ hl, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ₂ L p m) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour P₂ (cutColour a L i p m)
            (hq₂.continuousOn_cutColour ha har L p m))) hl) ∧
      (∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀)
          (p p' m m' : Path b₀ b₀),
        (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
          2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L p m) =
            ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L' p' m') ∧
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L p m) =
            ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L' p' m')) ∧
      (∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
        d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
        (∀ L p m, ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L p m) =
            ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L p m)) ∧
          D₁.comap d = D₂.comap d) ∧
      ∃ (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 0 ≫ (pathMaps w (ξ₁ L p m)).map f f' h =
            SSet.const (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m)))
              (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
        (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 1 ≫ (pathMaps w (ξ₁ L p m)).map f f' h =
            SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
        (k₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 0 ≫ (pathMaps w (ξ₂ L p m)).map f f' h =
            SSet.const (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m)))
              (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
        (k₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌)
          (h : IsBelow f f'), intervalVertex 1 ≫ (pathMaps w (ξ₂ L p m)).map f f' h =
            SSet.const (V.rectValue D₂ (SimplexCategory.const b' ⦋1⦌ 0) f f' h)),
      ∀ p m, ∃ (P : RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌)
        (hfix : P.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
          SSet.const ((P.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
            (isBelow_self _)))
        (S : V.SlidePins P),
        (∃ x : Δ[1] ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋1⦌),
          (∀ L, pathEnd x 0 = ((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌)
              (ξ₁ L p m) ∧
            pathEnd x 1 = ((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌)
              (ξ₁ L (Path.refl b₀) (Path.refl b₀))) ∧
          (∃ y, x ≫ (lineDiagram (gammaUnit A)).map SquareValues.secondVertex.op = SSet.const y) ∧
          (∃ v, x ≫ (gammaLines (F ≫ s)).app (op ⦋1⦌) = SSet.const v) ∧
          (∃ η₀, pathEnd (x ≫ (lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op) 0 =
            ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀) ∧
          (∃ γ₁ hγ₁, IsSlideFrom a i p m (firstSlice q₁) γ₁ ∧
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
        IsSlideLoop V hR₁ h₀ h₁ p m hfix S ∧
        ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} (L : Fin g → Path b₀ b₀)
          {x₁ x₂ o : MarkedBicat hW} {f₁ : x₁ ⟶ o} {f₂ : x₂ ⟶ o},
          let D := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m))
          let D₀ := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
            (ξ₂ L (Path.refl b₀) (Path.refl b₀)))
          ∀ (e₁ : V.circleObj D 1 = x₁) (e₂ : V.circleObj D 2 = x₂) (ho : V.lastObj D = o)
          (l₁ : f₁.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge)
          (l₂ : f₂.edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
          (e₁' : V.circleObj D₂ 1 = x₁) (e₂' : V.circleObj D₂ 2 = x₂)
          (d₁ : V.circleObj D₀ 1 = x₁) (d₂ : V.circleObj D₀ 2 = x₂) (do' : V.lastObj D₀ = o)
          (n₁ : f₁.edge = (V.circleArr (hW := hW) D₀ 1 1 le_rfl).edge)
          (n₂ : f₂.edge = (V.circleArr (hW := hW) D₀ 2 2 le_rfl).edge),
          ∃ (hi : f₁.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
            (hi' : f₁.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge),
            V.surfaceHomAt D 1 2 (by decide) e₁ e₂ ho l₁ l₂ ≫
                Bicategory.whiskerRight (V.fixedHomAt (hR₂ L p m) (k₀ L p m) (k₁ L p m) 1 2
                  (by decide) e₁ e₂ e₁' e₂') f₂ =
              S.circleLoop hfix hi hi' ≫
                (V.surfaceHomAt D₀ 1 2 (by decide) d₁ d₂ do' n₁ n₂ ≫
                  Bicategory.whiskerRight (V.fixedHomAt (hR₂ L (Path.refl b₀) (Path.refl b₀))
                    (k₀ L (Path.refl b₀) (Path.refl b₀)) (k₁ L (Path.refl b₀) (Path.refl b₀)) 1 2
                    (by decide) d₁ d₂ e₁' e₂') f₂) := by
  obtain ⟨ξ₁, D₁, μ₁, hR₁, hdef₁, hlong₁, hparts₁, hD₁, h₀, h₁, hloop₁⟩ :=
    hq₁.exists_cutLoops V ha har hε α hF hs hw₀ hw₁ hws
  obtain ⟨ξ₂, D₂, μ₂, hR₂, hdef₂, hlong₂, hparts₂, hD₂, k₀, k₁, hloop₂⟩ :=
    hq₂.exists_cutLoops V ha har hε α hF hs hw₀ hw₁ hws
  have hfaces : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
      d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
      ∀ L p m, ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L p m) =
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L p m) := fun d hd L p m => by
    obtain ⟨hu₁, e₁⟩ := hdef₁ L p m
    obtain ⟨hu₂, e₂⟩ := hdef₂ L p m
    rw [e₁, e₂]
    exact map_lineCell_colour_eq α d (hout d hd) _ _ _ hu₁ hu₂
  refine ⟨ξ₁, ξ₂, D₁, D₂, μ₁, μ₂, hR₁, hR₂, hlong₁, hlong₂,
    fun d L L' p p' m m' hd => ⟨hparts₁ d L L' p p' m m' hd, hparts₂ d L L' p p' m m' hd⟩,
    fun d hd => ⟨hfaces d hd, ?_⟩, h₀, h₁, k₀, k₁, fun p m => ?_⟩
  · rw [hD₁ (fun _ => Path.refl b₀) (Path.refl b₀) (Path.refl b₀),
      hD₂ (fun _ => Path.refl b₀) (Path.refl b₀) (Path.refl b₀)]
    exact SquareValues.comap_surfaceData_face (G := gammaLines (F ≫ s) ≫ G) d
      (hfaces d hd _ _ _)
  obtain ⟨P, hfix, S, ⟨x, hends, hy, hv, hη, hfirst, hread⟩, hS⟩ := hloop₁ p m
  obtain ⟨P', hfix', S', ⟨x', hends', hy', hv', hη', ⟨γ', hγ', hR', ex'⟩, hread'⟩, hS'⟩ :=
    hloop₂ p m
  refine ⟨P, hfix, S, ⟨x, hends, hy, hv, hη, hfirst, hread⟩, hS, ?_⟩
  intro hW L x₁ x₂ o f₁ f₂ D D₀ e₁ e₂ ho l₁ l₂ e₁' e₂' d₁ d₂ do' n₁ n₂
  obtain ⟨hj, hj', eq⟩ := hS' L e₁ e₂ ho l₁ l₂ e₁' e₂' d₁ d₂ do' n₁ n₂
  -- the slide of the first cut starts and ends at one slice
  have hx : ((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌)
        (pathEnd x 1) =
      ((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌)
        (pathEnd x 0) := by
    rw [(hends L).1, (hends L).2]
    have hc : ∀ t, ((lineDiagram (gammaUnit A)).map SquareValues.firstVertex.op).app (op ⦋0⦌)
        (((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌) t) =
        ((lineDiagram (gammaUnit A)).map (SquareValues.firstVertex ≫ middleEdge).op).app (op ⦋0⦌)
          t := fun t => (congrArg (fun k => k.app (op ⦋0⦌) t)
            ((lineDiagram (gammaUnit A)).map_comp middleEdge.op SquareValues.firstVertex.op)).symm
    rw [hc, hc]
    exact hparts₁ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr fun v => congrArg
      (SquareValues.firstVertex ≫ middleEdge).toOrderHom (Subsingleton.elim (α := Fin 1) v 0))))
  -- the circle of the first slide at the circle of the first vertex of the slab
  have hface : ((lineDiagram (gammaUnit A)).map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op).app (op ⦋0⦌)
      (ξ₁ L p m) = ((lineDiagram (gammaUnit A)).map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op).app
        (op ⦋0⦌) (ξ₂ L p m) := hfaces _ (Or.inl le_rfl) L p m
  have hface' : ((lineDiagram (gammaUnit A)).map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op).app
      (op ⦋0⦌) (ξ₁ L p m) = ((lineDiagram (gammaUnit A)).map
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op).app (op ⦋0⦌) (ξ₂ L p m) :=
    hfaces _ (Or.inr le_rfl) L p m
  obtain ⟨b₁, c₁, bo⟩ := V.circle_congr_face (hW := hW) (G := G) (i := (1 : Fin 4)) hface
  obtain ⟨b₂, c₂, -⟩ := V.circle_congr_face (hW := hW) (G := G) (i := (2 : Fin 4)) hface'
  obtain ⟨a₁, g₁, ao⟩ := V.circle_congr_face (hW := hW) (G := G) (i := (1 : Fin 4))
    (hfaces (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (Or.inl le_rfl) L (Path.refl b₀) (Path.refl b₀))
  obtain ⟨a₂, g₂, -⟩ := V.circle_congr_face (hW := hW) (G := G) (i := (2 : Fin 4))
    (hfaces (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (Or.inr le_rfl) L (Path.refl b₀) (Path.refl b₀))
  obtain ⟨hi, hi', -⟩ := hS L (b₁.trans e₁) (b₂.trans e₂) (bo.trans ho) (l₁.trans c₁.symm)
    (l₂.trans c₂.symm)
    ((V.circleObj_eq_of_fixed (hR₁ L p m) (h₀ L p m) (h₁ L p m) 1).trans (b₁.trans e₁))
    ((V.circleObj_eq_of_fixed (hR₁ L p m) (h₀ L p m) (h₁ L p m) 2).trans (b₂.trans e₂))
    (a₁.trans d₁) (a₂.trans d₂) (ao.trans do') (n₁.trans g₁.symm) (n₂.trans g₂.symm)
  refine ⟨hi, hi', eq.trans ?_⟩
  rw [circleLoop_eq_of_isSlideFrom V hw₀ hw₁ hws hfirst
    ⟨γ', hγ', firstSlice_eq_of_parts hout ▸ hR', ex'⟩ hx hη hv hread hread' hi hi' hj hj']

end FusionFieldTheory.Handles.Tower.LevelChains
