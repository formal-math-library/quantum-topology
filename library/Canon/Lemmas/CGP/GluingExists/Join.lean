/-
Decorated cobordisms can be glued along a common decorated surface.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.CGP.GluingExists.Class
import Canon.Lemmas.CGP.GluingExists.Graph
import Canon.Lemmas.CGP.GluingExists.Meridian

/-!
# Decorated cobordisms can be glued

Every two decorated cobordisms with a common decorated surface have a gluing: their bordisms are
glued, the graphs joined across the seam, and the class and weight follow.

## Main results

* `CGP.GluingExists.exists_isJoined`: the joined graph.
* `CGP.DecoratedCobordism.exists_isGluing`: a gluing exists.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {R S T : DecoratedSurface r}

/-- **The joined graph.** -/
theorem GluingExists.exists_isJoined {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {X : BordismB R.surface T.surface} {j₁ : M.toBordismB.carrier → X.carrier}
    {j₂ : N.toBordismB.carrier → X.carrier}
    (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂) :
    ∃ G, GluingExists.IsJoined M N j₁ j₂ G := by
  obtain ⟨A⟩ := GluingExists.exists_seams hg M.graph N.graph
  exact ⟨A.graph hg, A.support_graph hg, A.figure_graph_fst hg, A.figure_graph_snd hg,
    fun ρ => A.exists_meridian ρ⟩

/-- **Every two composable decorated cobordisms have a gluing.** -/
theorem DecoratedCobordism.exists_isGluing (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) : ∃ X, M.IsGluing N X := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.toBordismB N.toBordismB
  obtain ⟨G, hG⟩ := GluingExists.exists_isJoined hg
  exact hG.exists_isGluing hg

end CGP
