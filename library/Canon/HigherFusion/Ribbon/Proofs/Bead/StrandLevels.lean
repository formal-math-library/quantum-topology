import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandValues
import Canon.Lemmas.HigherFusion.Ribbon.EvalArrow

/-!
# The levels as values of configurations coloured by chains of zones

A level `(k₀, k₁, k₂)` of a connected triple Segal space is the space of coherent transformations
out of the configurations with the `k₀ * k₁` gaps as colours: evaluation at a vertex that is at
each pair of edges in the component of the standard strand of that colour is a weak equivalence.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_evalAt_of_colourEdge`: evaluation at such a vertex.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace HigherFusion.Bead

variable {Y : NUpleSimplicialSpace.{0} 3} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

include hY hc

/-- **A level is the space of values at a vertex made of standard strands.** -/
theorem isWeakEquivalence_evalAt_of_colourEdge (k : Fin (2 + 1) → SimplexCategory)
    (x : ((chainColoured (Fin (k 0).len × Fin (k 1).len) (k 2).len).obj (op k)) _⦋0⦌)
    (hx : ∀ s, SSet.π₀.mk (((chainColoured _ (k 2).len).map (colourEdge k s).op).app _ x) =
      SSet.π₀.mk (strandPoint _ (k 2).len s)) :
    IsWeakEquivalence (coherentNat.evalAt (G := Y) (op k) x) := by
  let D := chainColoured (Fin (k 0).len × Fin (k 1).len) (k 2).len
  let f := fun s : Fin (k 0).len × Fin (k 1).len ↦
    coherentNat.evalAt (F := D) (G := Y) (op (colourIndex ⦋(k 2).len⦌)) (strandPoint _ _ s)
  let g := fun s : Fin (k 0).len × Fin (k 1).len ↦
    coherentNat.evalAt (F := D) (G := Y) (op k) x ≫ Y.map (colourEdge k s).op
  have hg : ∀ s, HomotopyClass.mk (f s) = HomotopyClass.mk (g s) := fun s ↦
    (coherentNat.homotopyClass_evalAt_congr _ (hx s)).symm.trans
      (coherentNat.homotopyClass_evalAt_comp_map (colourEdge k s).op x).symm
  have e : ∀ φ : ∀ _ : Fin (k 0).len × Fin (k 1).len,
      coherentNat D Y ⟶ Y.obj (op (colourIndex ⦋(k 2).len⦌)),
      Pi.lift φ = Pi.lift (fun _ ↦ 𝟙 _) ≫ Limits.Pi.map φ := fun φ ↦
    Pi.hom_ext _ _ fun s ↦ by simp
  have h := (isWeakEquivalence_pi_lift_evalAt_strandPoint _ (k 2).len hY hc).of_homotopyClass_eq
    (f' := Pi.lift g) ((congrArg HomotopyClass.mk (e f)).trans
      ((HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_pi_map_congr hg)).trans
        (congrArg HomotopyClass.mk (e g)).symm))
  refine (isWeakEquivalence_toColourLevels hY hc k).of_comp_right
    ((congrArg IsWeakEquivalence ?_).mp h)
  exact Pi.hom_ext _ _ fun s ↦ by simp [g, toColourLevels]

end HigherFusion.Bead
