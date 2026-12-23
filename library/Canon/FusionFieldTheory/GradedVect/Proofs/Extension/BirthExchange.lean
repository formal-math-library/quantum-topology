/-
Two different arrows across the two boxes of either birth of oriented bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SidesExchange
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BirthPins
import Canon.FusionFieldTheory.Proofs.Extension.IdlePins
import Canon.FusionFieldTheory.Proofs.Extension.SlabValues

/-!
# The exchange at a birth

A configuration of oriented squares whose values are a pair over a unit corner has two boxes. If
its regular boxes are joined to degenerate ones, the idle rows of pinned squares over the two
boxes have invertible values, and the symmetry of units with two cyclic permutations holds at
their boundaries, then two different arrows are the same at the two boxes.

## Main results

* `FusionFieldTheory.Extension.haveSameTwoCells_boxes`: **the exchange at a birth.**
* `FusionFieldTheory.Extension.hasSquareTwoCells_lowerMember_iff_upperMember_of_saddle`: the
  exchange of the two sides from that of the saddles.
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part pairRegion model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open Canon (mapSpace)
open FusionFieldTheory.CircleValue (cellMap)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e : LabelBicat hZ oneLabel}

/-- **The exchange at a birth.** A pair over a unit corner with idle sides whose regular boxes are
joined to degenerate ones has two different arrows the same at its two boxes, when the symmetry of
units with two cyclic permutations holds for its middle pairs at boundaries with marks in the
components of values of the theory at members. -/
theorem haveSameTwoCells_boxes (hue : markOf (pinnedMark _) u = e.mark)
    (y : (mapSpace (part pairRegion).toDiagram (fieldBord (structureClassType 2 (Signs 2)))) _⦋0⦌)
    (hy : IsUnitPair hZ ((mapSpace.postcomp _ G).app (op ⦋0⦌) y)) (hb : HasRegularBoxes y)
    (hi : HasIdleSides y)
    (hc : ∀ {a b : LabelBicat hZ oneLabel} (Fa : e ⟶ a) (Fb : e ⟶ b) (g₀ : b ⟶ b) (f₁ : a ⟶ a),
      (∃ d, SSet.π₀.mk a.mark =
        SSet.π₀.mk ((G.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      (∃ d, SSet.π₀.mk b.mark =
        SSet.π₀.mk ((G.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      HasCyclicArrows (hA := hA) hs ht Fa Fb
        (IsMiddlePair ((mapSpace.postcomp _ G).app (op ⦋0⦌) y) hZ g₀ f₁)) :
    HaveSameTwoCells (hA := hA) h hW hu hF hs ht (cornerBox (oldCorner (oldPart y)))
      (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) e := by
  let D := orientedMembers h 1
  obtain ⟨zu, a, f₀, f₁, hzu, hf₀, hf₁, ⟨i₀⟩, hVu⟩ := exists_cornerPins hZ hF h hW hu hi hue
  obtain ⟨zK, b, g₀, g₁, hzK, hg₀, hg₁, ⟨j₁⟩, hVK⟩ := exists_upperLeftPins hZ hF h hW hu hi hue
  have edge : ∀ (j : Fin 2) (z : (D.Pins 1 1) _⦋0⦌),
      (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.squareRow j).app (op ⦋0⦌) z) =
        rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
          ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) := fun j z ↦
    (D.fst_pinMap_app _ _ z).trans (congrArg (rowAt _) (faceAt_id _))
  obtain ⟨Fa, vU, hU⟩ := D.exists_isReadSquare_lower hW hu hF hue zu
    ((edge 0 zu).trans hf₀) ((edge 1 zu).trans hf₁) i₀ fun V ↦ hVu
  obtain ⟨Fb, vK, hK⟩ := D.exists_isReadSquare_upper hW hu hF hue zK
    ((edge 0 zK).trans hg₀) ((edge 1 zK).trans hg₁) j₁ fun V ↦ hVK
  have hv := D.hasPastedValues_of_readSquares hW hu hF ((mapSpace.postcomp _ G).app (op ⦋0⦌) y) y
    rfl hb.left hb.right hb.long Fa Fb i₀ j₁ zu zK rfl hzu rfl hzK hU hK
  have key := fun (z : (D.Pins 1 1) _⦋0⦌) ↦
    congrArg (fun k ↦ k.app (op ⦋0⦌) z) (pullback.condition :
      (pullback.fst _ _ : D.Pins 1 1 ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)
  exact ⟨zu, zK, congrArg _ hzu, congrArg _ hzK,
    (D.hasSquareTwoCells_iff_of_readSquare hW hu hF hs ht hf₀ hf₁ hU).trans
      ((hasTwoCells_boxes_iff hs ht hF _ hy.left hy.right hy.long hy.adjointable hy.unit Fa Fb
        (hc Fa Fb g₀ f₁ (D.exists_π₀_mk_mark_eq f₀ _ ((edge 0 zu).trans hf₀))
          (D.exists_π₀_mk_mark_eq g₀ _ ((edge 0 zK).trans hg₀)))
        hf₀ hf₁ hg₀ hg₁ i₀ j₁ ((key zu).trans (congrArg _ hzu))
        ((key zK).trans (congrArg _ hzK)) vU vK hv).trans
        (D.hasSquareTwoCells_iff_of_readSquare hW hu hF hs ht hg₀ hg₁ hK).symm)⟩

section Births

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  (hd : HasDuals C) {G₀ : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C} {ψ : model C ⟶ Z}
  (hG : G = G₀ ≫ ψ)

include hC hd hG in
/-- **The exchange of the two sides, from the saddles.** In a theory with values in a target with
duals, read in any diagram, two different arrows are the same at all pinned squares over the lower
and the upper side, when they are the same at the two saddles and the symmetry of units with two
cyclic permutations holds for the middle pairs of the two births at boundaries with marks in the
components of values. -/
theorem hasSquareTwoCells_lowerMember_iff_upperMember_of_saddle
    (hue : markOf (pinnedMark _) u = e.mark)
    (hc : ∀ s ∈ ({firstBirth, secondBirth} : Set _), ∀ {a b : LabelBicat hZ oneLabel} (Fa : e ⟶ a)
      (Fb : e ⟶ b) (g₀ : b ⟶ b) (f₁ : a ⟶ a),
      (∃ d, SSet.π₀.mk a.mark =
        SSet.π₀.mk ((G.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      (∃ d, SSet.π₀.mk b.mark =
        SSet.π₀.mk ((G.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)) →
      HasCyclicArrows (hA := hA) hs ht Fa Fb
        (IsMiddlePair ((mapSpace.postcomp _ G).app (op ⦋0⦌) s) hZ g₀ f₁))
    (hsaddle : HaveSameTwoCells (hA := hA) h hW hu hF hs ht
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 0))
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 1)) e)
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
    (hz' : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' =
      upperMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  have hmin := haveSameTwoCells_boxes (hA := hA) h hW hu hF hs ht hue firstBirth
    (hG ▸ unitCorner_firstBirth hC hd G₀ ψ hZ) hasRegularBoxes_firstBirth hasIdleSides_firstBirth
    (hc _ (Or.inl rfl))
  have hmax := haveSameTwoCells_boxes (hA := hA) h hW hu hF hs ht hue secondBirth
    (hG ▸ unitCorner_secondBirth hC hd G₀ ψ hZ) hasRegularBoxes_secondBirth
    hasIdleSides_secondBirth (hc _ (Or.inr rfl))
  rw [cornerBox_firstBirth, cellValue_firstBirth] at hmin
  rw [cornerBox_secondBirth, cellValue_secondBirth] at hmax
  exact hasSquareTwoCells_lowerMember_iff_upperMember h hW hu hF hs ht hue hmin hsaddle hmax hz hz'

end Births

end FusionFieldTheory.Extension
