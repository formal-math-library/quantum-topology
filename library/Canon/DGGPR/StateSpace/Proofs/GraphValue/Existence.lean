import Canon.DGGPR.StateSpace.Proofs.GraphValue.FamilyValue
import Canon.DGGPR.StateSpace.Proofs.GraphValue.FamilyWord

/-!
# Closed bichrome graphs have values

A closed bichrome graph with a projective blue edge has a value in space, at this edge.

## Main results

* `DGGPR.IsBichrome.exists_isGraphValueAt`.
-/

open CategoryTheory MonoidalCategory Limits RibbonGraphB Set Supplements
open LatticeConjectures.Skein (mapPt)

noncomputable section

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [Nontrivial C] [MonoidalCategory C] [RigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [BraidedCategory C]

/-- **A closed bichrome graph with a projective blue edge has a value at this edge.** -/
theorem IsBichrome.exists_isGraphValueAt (k : Type w) [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : IsBichrome i G) {r : Fin G.graph.ribbons} {V : C} (hV : isProjective C V)
    (hr : G.colouring.ribbon r = BichromeColour.blue V) :
    ∃ x, IsGraphValueAt k θ hF Λ t G V x := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  obtain ⟨n, Z, hZ⟩ := exists_areCycles G
  obtain ⟨l, hl, hlZ⟩ := hZ.exists_label
  have hA : ∃ x : (Fin n → C) → C, (Boundary.empty : Boundary (LabelColour (Fin n) C)).pts =
      mapPt (relabel x) '' (Boundary.empty : Boundary (BichromeColour C)).pts :=
    ⟨fun _ => 𝟙_ C, (image_empty _).symm⟩
  obtain ⟨W, hW, hP⟩ := exists_familyWord hG hZ hl hlZ (hA := hA) (hB := hA) hr
  obtain ⟨f, hf⟩ := exists_bottomLegs_comp_cycleWord θ (fun _ => rfl) hF V W hW
  refine ⟨_, isGraphValueAt_of_families ht hI hG hZ (s := fun Y _ => Y)
    (Bichrome.figure_eq_of_lift hG hl hA hA fun p hp Y => ?_) (r := fun x => x) (fun x =>
      hG.isLabelled_of_lift hl hA hA hZ (fun j p hp => congrFun (hlZ j p hp) x) rfl) hV
    (X := LabelColour.red C) (fun _ => rfl) (fun _ _ => rfl) hP (figure_filledWord i W) hf⟩
  obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
  exact congrFun (hlZ j p (hj ▸ mem_connectedComponentIn hp)) _

end DGGPR

end
