/-
Every connected closed oriented surface is a surface with one boundary circle closed by a disc.
-/
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Surface.BordismModel

/-!
# A closed surface as a surface with one boundary circle and a disc

A connected closed oriented surface `T` is, up to an orientation-preserving diffeomorphism, the
closed surface with `γ` handles, where `γ` is the genus of `T`: the disc, followed by `γ` handles
and by the reversed disc.  So `T` is a gluing of a connected surface `W` with one boundary circle,
of genus `γ`, and of the reversed disc `BordismB.cap`.

## Main results

* `BordismB.exists_isGluing_cap`: a connected closed oriented surface is a gluing of a connected
  surface with one boundary circle, of the same genus, and the reversed disc.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- **A closed surface is a surface with one boundary circle closed by a disc.**  A connected
closed oriented surface `T` is a gluing, along the circle, of a connected surface `W` from the
empty manifold to the circle and of the reversed disc.  The genus of `W` is the genus of `T`. -/
theorem exists_isGluing_cap
    (T : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace T.carrier] :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle) (j₁ : W.carrier → T.carrier)
      (j₂ : cap.carrier → T.carrier),
      ConnectedSpace W.carrier ∧ (∀ c c', genus W c = genus T c') ∧ IsGluing W cap T j₁ j₂ := by
  obtain ⟨x⟩ : Nonempty T.carrier := inferInstance
  have hT : ∀ c', genus T c' = genus T (ConnectedComponents.mk x) := fun c' => by
    rw [Subsingleton.elim c' (ConnectedComponents.mk x)]
  -- a surface with one boundary circle and as many handles as `T`
  obtain ⟨W, hW⟩ := Hom.exists_rep ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
    handlePow (genus T (ConnectedComponents.mk x)))
  have hWc : Fintype.card (ConnectedComponents W.carrier) = 1 := by
    rw [← Hom.compCount_mk, hW]
    exact compCount_mk_disc_comp_handlePow _
  have hWconn : ConnectedSpace W.carrier := connectedSpace_of_card_connectedComponents_eq_one W hWc
  have hWg : ∀ c, genus W c = genus T (ConnectedComponents.mk x) := fun c => by
    have h := Hom.genusSum_mk W
    rw [hW, genusSum_mk_disc_comp_handlePow] at h
    rw [h]
    exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm
  -- closed by the reversed disc it is the closed surface with these handles
  have hcl : Hom.mk (glue W cap) = closedSurface (genus T (ConnectedComponents.mk x)) := by
    rw [← Hom.mk_comp_mk W cap, hW]
    rfl
  have hc : Fintype.card (ConnectedComponents (glue W cap).carrier) = 1 := by
    rw [← Hom.compCount_mk, hcl]
    exact compCount_closedSurface _
  have hconn : ConnectedSpace (glue W cap).carrier :=
    connectedSpace_of_card_connectedComponents_eq_one _ hc
  have hg : ∀ c, genus (glue W cap) c = genus T (ConnectedComponents.mk x) := fun c => by
    have h := Hom.genusSum_mk (glue W cap)
    rw [hcl, genusSum_closedSurface] at h
    rw [h]
    exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm
  -- so it is equivalent to `T`, and `T` is a gluing of the two pieces
  have he : (glue W cap).Equiv T := equiv_of_genus_eq _ _ fun c c' => by rw [hg c, hT c']
  obtain ⟨j₁, j₂, h⟩ := Hom.mk_comp_mk_eq_mk_iff.1
    ((Hom.mk_comp_mk W cap).trans (Hom.mk_eq_mk_iff.2 he))
  exact ⟨W, j₁, j₂, hWconn, fun c c' => by rw [hWg c, hT c'], h⟩

end BordismB
