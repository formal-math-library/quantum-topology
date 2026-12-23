/-
Lifts of cells along a map of bisimplicial spaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.TargetLifts
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# Lifts of cells in the homotopy bicategories of pinned spaces

A map of bisimplicial Segal spaces whose squares at the target end of the cells are homotopy
pullbacks, over edges and over objects, gives a pseudofunctor along which cells with a given
target lift and which reflects isomorphisms.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_pinnedMap_δ_zero`: pinning keeps the squares.
* `FusionFieldTheory.CosliceTwo.exists_cell_lift_of_target`: **lifts of cells.**
* `FusionFieldTheory.CosliceTwo.isIso_of_isIso_pinnedMap`: **isomorphisms are reflected.**
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace FusionFieldTheory.CosliceTwo

variable {Y Y₁ : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (h₁ : IsHomotopyPullback ((Y _⦋1⦌).δ (n := 0) 0) ((φ.app (op ⦋1⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((Y _⦋0⦌).δ (n := 0) 0) ((φ.app (op ⦋0⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))

include hr hr₁ h₁ h₀ in
/-- Pinning keeps the squares at the target end of the cells. -/
theorem isHomotopyPullback_pinnedMap_δ_zero :
    IsHomotopyPullback (((pinned Y).obj (op ⦋1⦌)).δ (n := 0) 0)
      (((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋1⦌)) (((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌))
      (((pinned Y₁).obj (op ⦋1⦌)).δ (n := 0) 0) := by
  have kY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b) := fun a b => (hr a).kanComplex_obj b
  have kY₁ : ∀ a b, SSet.KanComplex ((Y₁.obj a).obj b) := fun a b => (hr₁ a).kanComplex_obj b
  have : ∀ b, SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj b) := fun b =>
    kanComplex_vertexPower (op ⦋1⦌) ((Y _⦋0⦌).obj b)
  have : ∀ b, SSet.KanComplex (((vertexRows (Y₁ _⦋0⦌)).obj (op ⦋1⦌)).obj b) := fun b =>
    kanComplex_vertexPower (op ⦋1⦌) ((Y₁ _⦋0⦌).obj b)
  have : ∀ b, SSet.KanComplex
      (((vertexRows (discreteSpace (levelPoint Y 0))).obj (op ⦋1⦌)).obj b) := fun _ =>
    kanComplex_vertexPower (op ⦋1⦌) (discrete.obj (levelPoint Y 0))
  have : ∀ b, SSet.KanComplex
      (((vertexRows (discreteSpace (levelPoint Y₁ 0))).obj (op ⦋1⦌)).obj b) := fun _ =>
    kanComplex_vertexPower (op ⦋1⦌) (discrete.obj (levelPoint Y₁ 0))
  have : ∀ a b, SSet.KanComplex (((pinned Y).obj a).obj b) := fun a b =>
    (isSegalSpace_pinned_row hr a).kanComplex_obj b
  have : ∀ a b, SSet.KanComplex (((pinned Y₁).obj a).obj b) := fun a b =>
    (isSegalSpace_pinned_row hr₁ a).kanComplex_obj b
  let m : discrete.obj (levelPoint Y 0) ⟶ discrete.obj (levelPoint Y₁ 0) :=
    discrete.map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌))
  have hM : IsWeakEquivalence (hoPullback.lift (show 𝟙 _ ≫ m = m ≫ 𝟙 _ by simp)) :=
    isWeakEquivalence_hoPullback_lift_id m
  have wM : (vertexPower.obj (op ⦋1⦌)).map (𝟙 _) ≫ (vertexPower.obj (op ⦋1⦌)).map m =
      (vertexPower.obj (op ⦋1⦌)).map m ≫ (vertexPower.obj (op ⦋1⦌)).map (𝟙 _) := by simp
  have w₀ : (vertexPower.obj (op ⦋1⦌)).map ((Y _⦋0⦌).δ (n := 0) 0) ≫
      (vertexPower.obj (op ⦋1⦌)).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) =
      (vertexPower.obj (op ⦋1⦌)).map ((φ.app (op ⦋0⦌)).app (op ⦋1⦌)) ≫
        (vertexPower.obj (op ⦋1⦌)).map ((Y₁ _⦋0⦌).δ (n := 0) 0) := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₀.w]
  let d : op (⦋1⦌ : SimplexCategory) ⟶ op ⦋0⦌ := (SimplexCategory.δ (n := 0) 0).op
  have hv : ∀ b, ((vertexLeg Y).app (op ⦋1⦌)).app b ≫
      ((vertexRowsMap (φ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b =
        (φ.app (op ⦋1⦌)).app b ≫ ((vertexLeg Y₁).app (op ⦋1⦌)).app b := fun b =>
    congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality φ)
  have hm : ∀ b, ((markLeg Y).app (op ⦋1⦌)).app b ≫
      ((vertexRowsMap (φ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b =
        ((vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌)))).app (op ⦋1⦌)).app b ≫
          ((markLeg Y₁).app (op ⦋1⦌)).app b := fun b =>
    congrArg (fun t => (t.app (op ⦋1⦌)).app b) (markLeg_naturality φ)
  exact IsHomotopyPullback.of_isWeakEquivalence_lift
    (((pinnedMap φ).app (op ⦋1⦌)).naturality (SimplexCategory.δ (n := 0) 0).op)
    (isWeakEquivalence_lift_hoPullback_map
      (((vertexLeg Y).app (op ⦋1⦌)).naturality d).symm
      (((markLeg Y).app (op ⦋1⦌)).naturality d).symm (hv (op ⦋1⦌)) (hm (op ⦋1⦌))
      (hv (op ⦋0⦌)) (hm (op ⦋0⦌))
      (((vertexLeg Y₁).app (op ⦋1⦌)).naturality d).symm
      (((markLeg Y₁).app (op ⦋1⦌)).naturality d).symm h₁.isWeakEquivalence_lift
      (isWeakEquivalence_lift_vertexPower_map (op ⦋1⦌) hM wM)
      (isWeakEquivalence_lift_vertexPower_map (op ⦋1⦌) h₀.isWeakEquivalence_lift w₀) _)

include h₁ h₀ in
/-- **Lifts of cells with a given target.** -/
theorem exists_cell_lift_of_target {x y : MarkedBicat (isMarked_pinned hr hc)} (f : x ⟶ y)
    {F : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.obj x ⟶
      (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.obj y}
    (θ : F ⟶ (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map f) :
    ∃ (f' : x ⟶ y) (v : f' ⟶ f) (i : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map f' ≅ F),
      (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ v = i.hom ≫ θ := by
  let h := isMarked_pinned hr hc
  let h' := isMarked_pinned hr₁ hc₁
  obtain ⟨e, v, i, hi⟩ := exists_lift_of_target (h.isPinned.segal 1) (h'.isPinned.segal 1)
    (isHomotopyPullback_pinnedMap_δ_zero φ hr hr₁ h₁ h₀) (MarkedArr.point f)
    (x := MarkedArr.point F) θ
  obtain ⟨e₀, e₁⟩ := markOf_eq_of_cell (h := h) v
  let f' : x ⟶ y := ⟨e.point, e₀.trans f.start_eq, e₁.trans f.end_eq⟩
  exact ⟨f', v, isoOfCell i, hi⟩

include h₁ h₀ in
/-- **Isomorphisms are reflected.** -/
theorem isIso_of_isIso_pinnedMap {x y : MarkedBicat (isMarked_pinned hr hc)} {f g : x ⟶ y}
    (v : f ⟶ g) (hv : IsIso ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ v)) :
    IsIso v := by
  let h := isMarked_pinned hr hc
  let h' := isMarked_pinned hr₁ hc₁
  obtain ⟨w, hw, hw'⟩ := hv
  have : IsIso (C := HoPoint (h.isPinned.segal 1)) (X := MarkedArr.point f)
      (Y := MarkedArr.point g) v := by
    refine isIso_of_isIso_map (h.isPinned.segal 1) (h'.isPinned.segal 1)
      (isHomotopyPullback_pinnedMap_δ_zero φ hr hr₁ h₁ h₀) _ ⟨w, hw, hw'⟩
  obtain ⟨w', hw₁, hw₂⟩ := this
  exact ⟨w', hw₁, hw₂⟩

end FusionFieldTheory.CosliceTwo
