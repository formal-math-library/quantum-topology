/-
The vectors and parts of the surfaces of the two rows of a step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepSurfaces

/-!
# The parts of a step

The lines over the colours of two cuts with one pair of outer parts, moved to the families of
the two rows of a step, have one vector at each colour, and the long side of each row cuts it
into three parts: a part before the slab and one after it, depending on the outer colours alone
and the same for both rows, and on the slab the loop of the pair followed by one part of the row.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_stepParts`: **the parts of a step.**
-/

open CategoryTheory Opposite Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo Stabilise

variable {g : ℕ} {B : Type} [TopologicalSpace B] {b₀ : B}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {G : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- **The parts of a step.**  `ξ₁`, `ξ₂` are the lines of the two cuts, moved to `D₁`, `D₂`, with
`S` the slides of the pairs.  The objects and circles are those of one line. -/
theorem exists_stepParts
    {ξ₁ ξ₂ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
      ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌}
    {D₁ D₂ : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌}
    {μ₁ μ₂ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0}
    (hparts : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀)
        (p p' m m' : Path b₀ b₀),
      (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
        2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
      ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L p m) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L' p' m') ∧
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L p m) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L' p' m'))
    (hout : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
      d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
      (∀ L p m, ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₁ L p m) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ₂ L p m)) ∧ D₁.comap d = D₂.comap d)
    (hR₁ : ∀ L p m, (pathMaps w (ξ₁ L p m)).HasVertices μ₁)
    (hR₂ : ∀ L p m, (pathMaps w (ξ₂ L p m)).HasVertices μ₂)
    (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
      intervalVertex 0 ≫ (pathMaps w (ξ₁ L p m)).map f f' h = SSet.const
        (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m)))
            (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
      intervalVertex 1 ≫ (pathMaps w (ξ₁ L p m)).map f f' h =
        SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    (k₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
      intervalVertex 0 ≫ (pathMaps w (ξ₂ L p m)).map f f' h = SSet.const
        (V.rectValue (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m)))
            (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    (k₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (f' : b' ⟶ ⦋3⦌) (h : IsBelow f f'),
      intervalVertex 1 ≫ (pathMaps w (ξ₂ L p m)).map f f' h =
        SSet.const (V.rectValue D₂ (SimplexCategory.const b' ⦋1⦌ 0) f f' h))
    {P : Path b₀ b₀ → Path b₀ b₀ → RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌}
    {hfix : ∀ p m,
      (P p m).path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
        SSet.const (((P p m).at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
          (isBelow_self _))}
    {S : ∀ p m, V.SlidePins (P p m)}
    (hS₁ : ∀ p m, IsSlideLoop V hR₁ h₀ h₁ p m (hfix p m) (S p m))
    (hS₂ : ∀ p m, IsSlideLoop V hR₂ k₀ k₁ p m (hfix p m) (S p m))
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m)))
      2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m)))
      1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m)))
      2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m)))
      1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
    [IsIso (V.moveSide (hW := hW) D₁ 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [IsIso (V.moveSide (hW := hW) D₁ 1 (Fin.last 3) 0 1 (Fin.le_last _) (Fin.zero_le _) le_rfl)]
    [IsIso (V.moveSide (hW := hW) D₂ 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [IsIso (V.moveSide (hW := hW) D₂ 1 (Fin.last 3) 0 1 (Fin.le_last _) (Fin.zero_le _) le_rfl)]
    (L₀ : Fin g → Path b₀ b₀) {a x₁ x₂ o : MarkedBicat hW} {c : a ⟶ o} {f₁ : x₁ ⟶ o}
    {f₂ : x₂ ⟶ o} (hc : CobordismLow.DimensionTwo.DualPart.IsInvertible c)
    (e₀ : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀ (Path.refl b₀)
        (Path.refl b₀)))) 0 = a)
    (e₁ : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀ (Path.refl b₀)
        (Path.refl b₀)))) 1 = x₁)
    (e₂ : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀ (Path.refl b₀)
        (Path.refl b₀)))) 2 = x₂)
    (e₃ : V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀ (Path.refl b₀)
        (Path.refl b₀)))) (Fin.last 3) = a)
    (ho : V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀ (Path.refl b₀)
        (Path.refl b₀)))) = o)
    (c₀ : c.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀
        (Path.refl b₀) (Path.refl b₀))))
      0 0 le_rfl).edge)
    (c₁ : f₁.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀
        (Path.refl b₀) (Path.refl b₀))))
      1 1 le_rfl).edge)
    (c₂ : f₂.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀
        (Path.refl b₀) (Path.refl b₀))))
      2 2 le_rfl).edge)
    (c₃ : c.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L₀
        (Path.refl b₀) (Path.refl b₀))))
      (Fin.last 3) (Fin.last 3) le_rfl).edge) :
    ∃ (d₀ : V.circleObj D₁ 0 = a) (d₁ : V.circleObj D₁ 1 = x₁) (d₂ : V.circleObj D₁ 2 = x₂)
      (d₃ : V.circleObj D₁ (Fin.last 3) = a) (d₀' : V.circleObj D₂ 0 = a)
      (d₁' : V.circleObj D₂ 1 = x₁) (d₂' : V.circleObj D₂ 2 = x₂)
      (d₃' : V.circleObj D₂ (Fin.last 3) = a)
      (hfirst : V.sideHomAt D₁ 0 1 (Fin.zero_le _) d₀ d₁ =
        V.sideHomAt D₂ 0 1 (Fin.zero_le _) d₀' d₁')
      (hlast : V.sideHomAt D₁ 2 (Fin.last 3) (Fin.le_last _) d₂ d₃ =
        V.sideHomAt D₂ 2 (Fin.last 3) (Fin.le_last _) d₂' d₃')
      (ls : Path b₀ b₀ → Path b₀ b₀ → (f₁ ⟶ f₁))
      (η₁ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
        (𝟙 a ⟶ V.sideHomAt D₁ 0 (Fin.last 3) (Fin.le_last _) d₀ d₃))
      (η₂ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
        (𝟙 a ⟶ V.sideHomAt D₂ 0 (Fin.last 3) (Fin.le_last _) d₀' d₃'))
      (pt : (Fin g → Path b₀ b₀) → (c ⟶ V.sideHomAt D₁ 0 1 (Fin.zero_le _) d₀ d₁ ≫ f₁))
      (gt : (Fin g → Path b₀ b₀) →
        (f₂ ⟶ V.sideHomAt D₁ 2 (Fin.last 3) (Fin.le_last _) d₂ d₃ ≫ c))
      (mid₁ : f₁ ⟶ V.sideHomAt D₁ 1 2 (by decide) d₁ d₂ ≫ f₂)
      (mid₂ : f₁ ⟶ V.sideHomAt D₂ 1 2 (by decide) d₁' d₂' ≫ f₂),
      (∀ p m, ∃ hi hi', ls p m = (S p m).circleLoop (hfix p m) hi hi') ∧
      (∀ L p m, ∃ q₀ q₃ qo j₀ j₃, (λ_ c).symm.hom ≫ η₁ L p m ▷ c =
        V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m))) 0 (Fin.last 3)
            (Fin.le_last _) q₀ q₃ qo j₀ j₃ ≫
          V.fixedHomAt (hR₁ L p m) (h₀ L p m) (h₁ L p m) 0 (Fin.last 3) (Fin.le_last _)
            q₀ q₃ d₀ d₃ ▷ c) ∧
      (∀ L p m, ∃ q₀ q₃ qo j₀ j₃, (λ_ c).symm.hom ≫ η₂ L p m ▷ c =
        V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m))) 0 (Fin.last 3)
            (Fin.le_last _) q₀ q₃ qo j₀ j₃ ≫
          V.fixedHomAt (hR₂ L p m) (k₀ L p m) (k₁ L p m) 0 (Fin.last 3) (Fin.le_last _)
            q₀ q₃ d₀' d₃' ▷ c) ∧
      (∀ L p m, ((λ_ c).symm.hom ≫ η₁ L p m ▷ c) ≫
          ((SimplexFamily.ofPoint (V.lastRow D₁)).cutEndIso c (Fin.zero_le (1 : Fin 4))
            (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
            (V.rowLastIso D₁ 0 d₀ d₃) (V.rowEdgeIso D₁ 0 1 (Fin.zero_le _) d₀ d₁)
            (V.rowEdgeIso D₁ 1 2 _ d₁ d₂) (V.rowLastIso D₁ 2 d₂ d₃)).hom =
        pt L ≫ V.sideHomAt D₁ 0 1 (Fin.zero_le _) d₀ d₁ ◁
          ((ls p m ≫ mid₁) ≫ V.sideHomAt D₁ 1 2 (by decide) d₁ d₂ ◁ gt L)) ∧
      ∀ L p m, ((λ_ c).symm.hom ≫ η₂ L p m ▷ c) ≫
          ((SimplexFamily.ofPoint (V.lastRow D₂)).cutEndIso c (Fin.zero_le (1 : Fin 4))
            (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
            (V.rowLastIso D₂ 0 d₀' d₃') (V.rowEdgeIso D₂ 0 1 (Fin.zero_le _) d₀' d₁')
            (V.rowEdgeIso D₂ 1 2 _ d₁' d₂') (V.rowLastIso D₂ 2 d₂' d₃')).hom =
        (pt L ≫ eqToHom (congrArg (· ≫ f₁) hfirst)) ≫
          V.sideHomAt D₂ 0 1 (Fin.zero_le _) d₀' d₁' ◁ ((ls p m ≫ mid₂) ≫
            V.sideHomAt D₂ 1 2 (by decide) d₁' d₂' ◁
              (gt L ≫ eqToHom (congrArg (· ≫ c) hlast))) := by
  have hparts₁ := fun {e} (d : e ⟶ ⦋3⦌) L L' p p' m m' hd => (hparts d L L' p p' m m' hd).1
  have hparts₂ := fun {e} (d : e ⟶ ⦋3⦌) L L' p p' m m' hd => (hparts d L L' p p' m m' hd).2
  let r := Path.refl b₀
  have C₁ := fun i L p m => V.circles_of_parts (hW := hW) (G := G) hparts₁ hR₁ h₀ h₁ L₀ r r i L p m
  have C₂ := fun i L p m => V.circles_of_parts (hW := hW) (G := G) hparts₂ hR₂ k₀ k₁ L₀ r r i L p m
  have K := fun i : Fin 4 => V.circle_congr_face (hW := hW) (G := G) (i := i)
    ((hout (SimplexCategory.const ⦋0⦌ ⦋3⦌ i)
      (show i ≤ 1 ∨ 2 ≤ i by decide +revert)).1 L₀ r r)
  -- the objects and circles of the two families of lines
  have o₁ : ∀ {i : Fin 4} {xi : MarkedBicat hW}, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app
      (op ⦋0⦌) (ξ₁ L₀ r r))) i = xi →
      ∀ L p m, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m))) i =
          xi := fun h L p m => (C₁ _ L p m).1.trans h
  have o₂ : ∀ {i : Fin 4} {xi : MarkedBicat hW}, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app
      (op ⦋0⦌) (ξ₁ L₀ r r))) i = xi →
      ∀ L p m, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m))) i =
          xi := fun h L p m =>
    ((C₂ _ L p m).1.trans (K _).1.symm).trans h
  have l₁ : ∀ L p m, V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₁ L p m))) =
      o := fun L p m =>
    (C₁ 0 L p m).2.2.1.trans ho
  have l₂ : ∀ L p m, V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L p m))) =
      o := fun L p m =>
    ((C₂ 0 L p m).2.2.1.trans (K 0).2.2.symm).trans ho
  have a₁ : ∀ {i : Fin 4} {xi yi : MarkedBicat hW} {f : xi ⟶ yi},
      f.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
          (ξ₁ L₀ r r))) i i le_rfl).edge →
      ∀ L p m, f.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
          (ξ₁ L p m))) i i le_rfl).edge :=
    fun h L p m => h.trans (C₁ _ L p m).2.1.symm
  have a₂ : ∀ {i : Fin 4} {xi yi : MarkedBicat hW} {f : xi ⟶ yi},
      f.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
          (ξ₁ L₀ r r))) i i le_rfl).edge →
      ∀ L p m, f.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌)
          (ξ₂ L p m))) i i le_rfl).edge :=
    fun h L p m => (h.trans (K _).2.1).trans (C₂ _ L p m).2.1.symm
  have d : ∀ {i : Fin 4} {xi : MarkedBicat hW}, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app
      (op ⦋0⦌) (ξ₁ L₀ r r))) i = xi →
      V.circleObj D₁ i = xi ∧ V.circleObj D₂ i = xi := fun h =>
    ⟨(C₁ _ L₀ r r).2.2.2.trans h, ((C₂ _ L₀ r r).2.2.2.trans (K _).1.symm).trans h⟩
  -- one loop for both
  have hl₁ := fun p m => hS₁ p m L₀ (o₁ e₁ L₀ p m) (o₁ e₂ L₀ p m) (l₁ L₀ p m)
    (a₁ c₁ L₀ p m) (a₁ c₂ L₀ p m) (d e₁).1 (d e₂).1 (o₁ e₁ L₀ r r) (o₁ e₂ L₀ r r) (l₁ L₀ r r)
    (a₁ c₁ L₀ r r) (a₁ c₂ L₀ r r)
  have hl₂ := fun p m => hS₂ p m L₀ (o₂ e₁ L₀ p m) (o₂ e₂ L₀ p m) (l₂ L₀ p m)
    (a₂ c₁ L₀ p m) (a₂ c₂ L₀ p m) (d e₁).2 (d e₂).2 (o₂ e₁ L₀ r r) (o₂ e₂ L₀ r r) (l₂ L₀ r r)
    (a₂ c₁ L₀ r r) (a₂ c₂ L₀ r r)
  let ls : Path b₀ b₀ → Path b₀ b₀ → (f₁ ⟶ f₁) := fun p m =>
    (S p m).circleLoop (hfix p m) (hl₁ p m).1 (hl₁ p m).2.1
  obtain ⟨η₁, hη₁, hz₁⟩ := V.exists_surfaceParts (hW := hW) hparts₁ hR₁ h₀ h₁ hc (o₁ e₀) (o₁ e₁)
    (o₁ e₂) (o₁ e₃) l₁ (a₁ c₀) (a₁ c₁) (a₁ c₂) (a₁ c₃) (d e₀).1 (d e₁).1 (d e₂).1 (d e₃).1
    L₀ r r ls fun p m => (hl₁ p m).2.2
  obtain ⟨η₂, hη₂, hz₂⟩ := V.exists_surfaceParts (hW := hW) hparts₂ hR₂ k₀ k₁ hc (o₂ e₀) (o₂ e₁)
    (o₂ e₂) (o₂ e₃) l₂ (a₂ c₀) (a₂ c₁) (a₂ c₂) (a₂ c₃) (d e₀).2 (d e₁).2 (d e₂).2 (d e₃).2
    L₀ r r ls fun p m => (hl₂ p m).2.2
  -- one part before the slab and one after it
  have hbefore := hout (SimplexCategory.mkOfLe (0 : Fin 4) 1 (Fin.zero_le _))
    (Or.inl (le_refl (1 : Fin 4)))
  have hafter := hout (SimplexCategory.mkOfLe (2 : Fin 4) (Fin.last 3) (Fin.le_last _))
    (Or.inr (le_refl (2 : Fin 4)))
  have hpt := fun L => V.exists_surfaceHomAt_fixedHomAt_eq (hR₁ L r r) (hR₂ L r r) (h₀ L r r)
    (h₁ L r r) (k₀ L r r) (k₁ L r r) (i := 0) (j := 1) (Fin.zero_le _)
    (hbefore.1 L r r) hbefore.2
    (o₁ e₀ L r r) (o₁ e₁ L r r) (d e₀).1 (d e₁).1 (l₁ L r r) (a₁ c₀ L r r) (a₁ c₁ L r r)
    (o₂ e₀ L r r) (o₂ e₁ L r r) (d e₀).2 (d e₁).2 (l₂ L r r) (a₂ c₀ L r r) (a₂ c₁ L r r)
  have hgt := fun L => V.exists_surfaceHomAt_fixedHomAt_eq (hR₁ L r r) (hR₂ L r r) (h₀ L r r)
    (h₁ L r r) (k₀ L r r) (k₁ L r r) (i := 2) (j := Fin.last 3) (Fin.le_last _)
    (hafter.1 L r r) hafter.2
    (o₁ e₂ L r r) (o₁ e₃ L r r) (d e₂).1 (d e₃).1 (l₁ L r r) (a₁ c₂ L r r) (a₁ c₃ L r r)
    (o₂ e₂ L r r) (o₂ e₃ L r r) (d e₂).2 (d e₃).2 (l₂ L r r) (a₂ c₂ L r r) (a₂ c₃ L r r)
  refine ⟨(d e₀).1, (d e₁).1, (d e₂).1, (d e₃).1, (d e₀).2, (d e₁).2, (d e₂).2, (d e₃).2,
    (hpt L₀).1, (hgt L₀).1, ls, η₁, η₂, _, _, _,
    V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ₂ L₀ r r))) 1 2 (by decide)
        (o₂ e₁ L₀ r r) (o₂ e₂ L₀ r r) (l₂ L₀ r r)
        (a₂ c₁ L₀ r r) (a₂ c₂ L₀ r r) ≫
      V.fixedHomAt (hR₂ L₀ r r) (k₀ L₀ r r) (k₁ L₀ r r) 1 2 (by decide) (o₂ e₁ L₀ r r)
        (o₂ e₂ L₀ r r) (d e₁).2 (d e₂).2 ▷ f₂,
    fun p m => ⟨_, _, rfl⟩,
    fun L p m => ⟨_, _, _, _, _, hη₁ L p m⟩, fun L p m => ⟨_, _, _, _, _, hη₂ L p m⟩,
    hz₁, fun L p m => ?_⟩
  refine (hz₂ L p m).trans ?_
  obtain ⟨h, hq⟩ := hpt L
  obtain ⟨h', hq'⟩ := hgt L
  rw [← hq, ← hq']

end FusionFieldTheory.Handles.Tower.LevelChains
