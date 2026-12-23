import Canon.Bridge.Proofs.KhovanovRozansky.DressedMatching
import Canon.Bridge.Proofs.KhovanovRozansky.MadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedMorse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MorseTransport

/-!
# Births, deaths and saddles through relabellings

The unit, the trace and the map of a saddle are given by their values on elements with at most two
rows.  Here these are the values of a map that is seen through relabellings before and after.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.dressMap_baseChain`,
  `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.dressMap_addArc`,
  `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.dressMap_addArc_addArc`.
* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.HasExchangedArcs.dress`: arcs that exchange
  their heads.
-/

noncomputable section

open MvPolynomial

namespace Canon

open LinkHomology.KhovanovRozansky
open LinkHomology.KhovanovRozansky.LinkMarking (renameChains renameChains_baseChain
  renameChains_addArc renameChains_smul)

variable {D D' S T : LinkDiagram}

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable (pre : D.Relabelling S) (post : T.Relabelling D') (L : DiagramMatching S T)
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- The dressed map on the element in no row. -/
theorem dressMap_baseChain :
    dressMap pre post L f (DiagramMatching.dress pre post L).marking.baseChain =
      renameChains (postRelabelling post L) (f L.marking.baseChain) :=
  (congrArg (dressMap pre post L f) (renameChains_baseChain (preRelabelling pre L)).symm).trans
    (dressMap_apply pre post L f _)

/-- The dressed map on one row over the element in no row. -/
theorem dressMap_addArc (j : Fin L.marking.arcs.length) :
    dressMap pre post L f ((DiagramMatching.dress pre post L).marking.addArc
        ((preRelabelling pre L).arc j) (DiagramMatching.dress pre post L).marking.baseChain) =
      renameChains (postRelabelling post L) (f (L.marking.addArc j L.marking.baseChain)) :=
  (congrArg (dressMap pre post L f) (by
    rw [renameChains_addArc, renameChains_baseChain]; rfl)).trans (dressMap_apply pre post L f _)

/-- The dressed map on two rows over the element in no row. -/
theorem dressMap_addArc_addArc (j j' : Fin L.marking.arcs.length) :
    dressMap pre post L f ((DiagramMatching.dress pre post L).marking.addArc
        ((preRelabelling pre L).arc j') ((DiagramMatching.dress pre post L).marking.addArc
          ((preRelabelling pre L).arc j) (DiagramMatching.dress pre post L).marking.baseChain)) =
      renameChains (postRelabelling post L)
        (f (L.marking.addArc j' (L.marking.addArc j L.marking.baseChain))) :=
  (congrArg (dressMap pre post L f) (by
    rw [renameChains_addArc, renameChains_addArc, renameChains_baseChain]; rfl)).trans
    (dressMap_apply pre post L f _)

/-- Two arcs that exchange their heads do so after relabellings. -/
theorem HasExchangedArcs.dress (h : L.HasExchangedArcs) :
    (DiagramMatching.dress pre post L).HasExchangedArcs := by
  obtain ⟨j₁, j₂, j₁', j₂', x, y, hx, hj₁, hj₂, hj₁', hj₂', hxy, g₁, g₂, g₁', g₂'⟩ := h
  have hget : ∀ {E E' : LinkDiagram} {μ : LinkMarking E} {μ' : LinkMarking E'}
      (R : Marking.Relabelling μ μ') {j : Fin μ.arcs.length} {u u' : μ.InternalMark},
      μ.arcs.get j = (X u, X u') → μ'.arcs.get (R.arc j) = (X (R.mark u), X (R.mark u')) :=
    fun {_ _ _ _} R {j u u'} e => by rw [R.get_arc, e, Prod.map_apply, rename_X, rename_X]
  exact ⟨_, _, _, _, (preRelabelling pre L).mark ∘ x, (postRelabelling post L).mark ∘ y,
    (preRelabelling pre L).mark.injective.comp hx, (dress_arcs_eq_none pre post L _).2 hj₁,
    (dress_arcs_eq_none pre post L _).2 hj₂, (dress_arcs_symm_eq_none pre post L _).2 hj₁',
    (dress_arcs_symm_eq_none pre post L _).2 hj₂',
    fun i => (mem_marks_dress pre post L _ _).2 (hxy i), hget _ g₁, hget _ g₂, hget _ g₁',
    hget _ g₂'⟩

end LinkHomology.KhovanovRozansky.DiagramMatching

end Canon
