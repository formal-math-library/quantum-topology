import Canon.CobordismGeneral.Values.Proofs.StepPath.Corner
import Canon.CobordismProgram.Host.Proofs.StepPath.SaddleModel

/-!
# Corners given by saddles of the plane of times, in a host

In `j + 3` directions a function on the plane of the two times before the last, with intervals on
the corner of a cancelling pair times the cube, gives members on all faces of the corner: the cut of
the corner is taken only over the upper level, where the function has no critical value along it.
When its critical points are saddles which the label frames, these are saddle models of the corner,
so that moving such data gives paths of corners in the bordisms of index at most `c + 1`. This is
shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Opens (fieldBord)

open CobordismLow.Local (pairIndex pairCorner vertexMap insertParam)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c m : ℕ} {P : Type} [TopologicalSpace P]

variable (D : MovingGrid P fun r ↦ (pairIndex r).len) (X A : MovingGrid P fun _ : Fin 1 ↦ 1)

variable {D X A} {q : Coord 2 × P → ℝ} {w : C(P, Coord 2)}

namespace IsSaddleCorner

variable (h : IsSaddleCorner D X A q w) {B : C(P, FramingSpace (c + 2) (j + 3))}

section Face

variable {d : Local.Index (j + 3)} (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
  (hz : Local.face z ∈ cubeCorner (j + 1)) (hl : (0 : Fin 1) ∈ (Local.face z).2)

end Face

end IsSaddleCorner

variable (B : C(P, FramingSpace (c + 2) (j + 3))) (w) (hc : c ≤ j + 1) (μ : C(P, ℝ))

variable {B w}

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The map of a saddle corner with parameters.** -/
def IsSaddleCorner.map (h : IsSaddleCorner D X A q w)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
    (hBl : IsLevelFraming B) :
    (Local.part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 2)).toDiagram :=
  IsSaddleModel.map (h.isSaddleModel hc) (cornerLabel w B hc μ) (cornerLabel_apply hc μ) hB hBl
    (hBl.isLevelLabel_cornerLabel hc μ) Rd

/-- **Equal data at two parameters give one corner.** -/
theorem IsSaddleCorner.map_congr (h : IsSaddleCorner D X A q w)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0) {P' : Type}
    [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' fun r ↦ (pairIndex r).len}
    {X' A' : MovingGrid P' fun _ : Fin 1 ↦ 1} {q' : Coord 2 × P' → ℝ} {w' : C(P', Coord 2)}
    {B' : C(P', FramingSpace (c + 2) (j + 3))} (μ' : C(P', ℝ))
    (h' : IsSaddleCorner D' X' A' q' w')
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0)
    {hBl : IsLevelFraming B} {hBl' : IsLevelFraming B'} {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {s : S _⦋0⦌} {s' : S' _⦋0⦌} {p : P} {p' : P'}
    (hs : ∀ x, Rd.read s x = p) (hs' : ∀ x, Rd'.read s' x = p')
    (hD : ∀ r x, D.lo r x p = D'.lo r x p' ∧ D.hi r x p = D'.hi r x p')
    (hX : ∀ r x, X.lo r x p = X'.lo r x p' ∧ X.hi r x p = X'.hi r x p')
    (hA : ∀ r x, A.lo r x p = A'.lo r x p' ∧ A.hi r x p = A'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hw : w p = w' p') (hμ : μ p = μ' p')
    (hBp : B p = B' p') :
    insertParam _ s ≫ IsSaddleCorner.map hc μ Rd h hB hBl =
      insertParam _ s' ≫ IsSaddleCorner.map hc μ' Rd' h' hB' hBl' :=
  IsSaddleModel.map_congr (h.isSaddleModel hc) _ (cornerLabel_apply hc μ) hB hBl
    (hBl.isLevelLabel_cornerLabel hc μ) Rd (h'.isSaddleModel hc) _
    (cornerLabel_apply hc μ') hB' Rd' hs hs' (saddleGrid_congr hD hX hA) hq hBp
    fun u ↦ by simp [cornerLabel, Generation.saddleLabel, hBp, hw, hμ]

end CobordismProgram.Host
