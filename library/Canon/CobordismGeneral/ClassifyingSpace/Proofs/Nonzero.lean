import Canon.CobordismGeneral.ClassifyingSpace.Proofs.BordismLoop
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeEquivalence
import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The fundamental group of the classifying space of framed bordisms is not trivial

The exchange of two points gives a loop of the edge groupoid with a nonzero sign. The edge
groupoid sits faithfully in the fundamental groupoid of the realisation, so the loop is not
trivial there, and a path to the empty manifold carries it to the base point.

## Main results

* `CobordismGeneral.exists_ne_one`: a nontrivial loop at the empty manifold.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismGeneral

/-- Some loop of the classifying space of framed bordisms at the empty manifold is not trivial. -/
theorem exists_ne_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : FundamentalGroup
      (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))))
      (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n)), g ≠ 1 := by
  obtain ⟨v, g, D, hv, hg⟩ := exists_edge_loop_sign n hn
  let X : SSet.{0} := classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))
  let v' : X _⦋0⦌ := v
  let g' : edgeVertex v' ⟶ edgeVertex v' := g
  have hg' : g' ≠ 𝟙 _ := fun h => hg ((congrArg (fun p => loopSign D p) h).trans (loopSign_id D _))
  obtain ⟨γ⟩ := (SSet.joined_toTopVertex_iff (X := X) (emptyFramedObject n) v').2 hv.symm
  let c : FundamentalGroupoid.mk (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ))
      (emptyFramedObject n)) ⟶ FundamentalGroupoid.mk (X.toTopVertex v') :=
    Path.Homotopic.Quotient.mk γ
  let l := eqToHom (edgePaths_obj_edgeVertex v').symm ≫ (edgePaths X).map g' ≫
    eqToHom (edgePaths_obj_edgeVertex v')
  refine ⟨c ≫ l ≫ inv c, fun h => hg' ?_⟩
  have := faithful_edgePaths X
  refine (edgePaths X).map_injective ?_
  have hl : l = 𝟙 _ := by
    have h' : c ≫ l ≫ inv c = 𝟙 _ := h
    rw [← Category.assoc, IsIso.comp_inv_eq, Category.id_comp] at h'
    rwa [← cancel_epi c, Category.comp_id]
  rw [CategoryTheory.Functor.map_id]
  exact (cancel_mono (eqToHom (edgePaths_obj_edgeVertex v'))).1
    ((cancel_epi (eqToHom (edgePaths_obj_edgeVertex v').symm)).1 (hl.trans (by simp)))

end CobordismGeneral
