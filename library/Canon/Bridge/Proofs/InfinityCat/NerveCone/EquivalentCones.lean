import Canon.Lemmas.InfinityCat.KanExtension.Decompose
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible

/-!
# Equivalent maps into a fibre carry the same colimit cones

An invertible homotopy in a fibre of an inner fibration over the nerve of a category has
coCartesian components, so it carries colimit cones over the fibration to colimit cones.

## Main results

* `InfinityCat.NerveCone.IsColimitOver.congr_areEquivalentMaps`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K]

/-- Equivalent maps into a fibre carry the same colimit cones. -/
theorem IsColimitOver.congr_areEquivalentMaps {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} [InnerFibration p] {s : (nerve D) _⦋0⦌}
    {f g : nerve (Join K (Fin 1)) ⟶ (fibre p s : SSet.{u})} (e : AreEquivalentMaps f g)
    (h : IsColimitOver p (f ≫ (fibre p s).ι)) : IsColimitOver p (g ≫ (fibre p s).ι) := by
  have := quasicategory_fibre p s
  obtain ⟨H, hH⟩ := e.exists_homotopy
  have := IsColimitOver.comp_transformation (p := p) (H.h ≫ (fibre p s).ι) (a := 𝟙 _)
    (fun k ↦ isCoCartesianEdge_of_invStruct p ?_)
    (by rwa [Category.id_comp, H.h₀_assoc])
  · rwa [Category.id_comp, H.h₁_assoc] at this
  · exact isEquivalenceEdge_of_edge_eq (e := (H.track k).map (fibre p s).ι)
      (congrArg (fun e ↦ (fibre p s).ι.app (op ⦋1⦌) (H.h.app (op ⦋1⦌) e))
      (Prod.ext (congrArg (fun e : ⦋1⦌ ⟶ ⦋0⦌ ↦ (nerve (Join K (Fin 1))).map e.op k)
        (Subsingleton.elim _ _)) (by ext i : 1; fin_cases i <;> rfl))) ((hH k).map fun I ↦ I.map _)

end InfinityCat.NerveCone
