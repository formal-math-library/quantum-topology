import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelValueTurned
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CommonSurroundings

/-!
# Values are linear in a cube

Closed graphs in space that agree off the cube, show diagrams there and go straight on below and
above it have values that depend linearly on the evaluations of the diagrams: they are drawings
with common surroundings, and evaluation is linear in a middle.

## Main results

* `Canon.RibbonValue.sum_mul_diagramValue_eq_zero_of_middle`
* `Canon.RibbonValue.sum_mul_value_eq_zero_of_substitution`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.RibbonLevel SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- If closed diagrams agree outside middles `d i` and a combination of the evaluations of the
middles vanishes, so does that of their values. -/
theorem sum_mul_diagramValue_eq_zero_of_middle {α : Type*} [Fintype α]
    {l r s t : List (TangleEnd C)} {b a : List (Slice C (CouponColour C))}
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (t ++ r)) a [])
    (d : α → SlicedTangle C (CouponColour C) s t) (D : α → ClosedRibbonGraphDiagram C)
    (hD : ∀ i, (D i).slices = b ++ ((d i).slices.map (Slice.whisker · l r) ++ a)) {c : α → k}
    (h : ∑ i, c i • (d i).eval _root_.id (fun _ _ f => f) = 0) :
    ∑ i, c i * diagramValue k (D i) = 0 := by
  let G : ∀ ⦃s t : List (TangleEnd C)⦄, CouponColour C s t →
      (endsObject _root_.id s ⟶ endsObject _root_.id t) := fun _ _ f => f
  let pad := RenormalizedInvariant.padEndsLinear (k := k) (F := (_root_.id : C → C)) l r
    (s := s) (t := t)
  let M := Linear.leftComp k _ (evalPath _root_.id G _ hb) ∘ₗ
    Linear.rightComp k _ (evalPath _root_.id G _ ha) ∘ₗ pad
  have key : ∀ i, (D i).eval _root_.id G = M ((d i).eval _root_.id G) := fun i => by
    have hw := (d i).isPath.whisker l r
    show evalPath _root_.id G (D i).slices (D i).isPath = _
    refine (evalPath_heq_eq _root_.id G (hD i).symm (hb.append (hw.append ha))).trans ?_
    rw [evalPath_append _root_.id G hb (hw.append ha), evalPath_append _root_.id G hw ha,
      evalPath_whisker _root_.id G l r (d i).isPath hw]
    rfl
  have h0 : ∑ i, c i • (D i).eval _root_.id G = 0 := by
    simp only [key, ← map_smul, ← map_sum]
    exact (congrArg M h).trans (map_zero M)
  let S : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k :=
    { toFun := endScalar k, map_add' := endScalar_add, map_smul' := fun a f => endScalar_smul a f }
  let g : α → (𝟙_ C ⟶ 𝟙_ C) := fun i => (D i).eval _root_.id G
  have h1 : S (∑ i, c i • g i) = ∑ i, c i * S (g i) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  exact (h1.symm.trans ((congrArg S h0).trans (map_zero S)) :)

/-- **Substitution in a cube.** If graphs agree off the cube, show drawings of the diagrams `d i`
in it and go straight on below and above it, then a vanishing combination of the evaluations of
the diagrams gives one of the values. -/
theorem sum_mul_value_eq_zero_of_substitution {α : Type*} [Fintype α] (T : α → ClosedGraph C)
    (c : α → k) {s t : List (TangleEnd C)} (d : α → SlicedTangle C (CouponColour C) s t)
    (hout : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict {z | ∀ n, |z n| ≤ 1}ᶜ =
      (RibbonPicture.ofGraph (T j).1).restrict {z | ∀ n, |z n| ≤ 1}ᶜ)
    (hin : ∀ i, IsDrawing ((RibbonPicture.ofGraph (T i).1).restrict {z | ∀ n, |z n| ≤ 1}) (d i))
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (T i).1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (T i).1) t x' 1 (1 + δ))
    (h : ∑ i, c i • (d i).eval _root_.id (fun _ _ f => f) = 0) :
    ∑ i, c i * value k (T i) = 0 := by
  rcases isEmpty_or_nonempty α with hn | hn
  · exact Finset.sum_eq_zero fun i _ => hn.elim i
  obtain ⟨b, a, hb, ha, hD⟩ := exists_common_surroundings T d hout hin hδ hrow
  choose S D hiso hdraw hslices using hD
  simp only [fun i => value_eq_of_isDrawing (k := k) (hiso i) (hdraw i)]
  exact sum_mul_diagramValue_eq_zero_of_middle (l := []) (r := turnEnds s) hb ha d D hslices h

end Canon.RibbonValue

end
