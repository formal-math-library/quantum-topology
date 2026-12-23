/-
Gluing along a seam which carries the first homology of one piece.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# Seams which carry the first homology

If the seam induces an isomorphism onto the first homology of one piece of a glued manifold, then
the other piece induces an isomorphism onto that of the whole.

## Main results

* `FiniteTypeFoundations.IsSeamGluing.bijective_left`, `bijective_right`.
-/

open Set Topology TopManifold CategoryTheory AlgebraicTopology SingularHomology Function

noncomputable section

namespace FiniteTypeFoundations.IsSeamGluing

variable {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] {α : C(F, A)} {β : C(F, B)} {jA : C(A, P)} {jB : C(B, P)}
  [PathConnectedSpace F]

/-- If the seam is an isomorphism in the second piece, the first piece is one in the union. -/
theorem bijective_left (h : IsSeamGluing α β jA jB) (hβ : Bijective (integralH1.map β)) :
    Bijective (integralH1.map jA) := by
  obtain ⟨Q₁, hQ₁, hαQ, hd₁⟩ := h.left.exists_deformsInto
  obtain ⟨Q₂, hQ₂, hβQ, hd₂⟩ := h.right.exists_deformsInto
  exact (homology_of_pieces (ModuleCat.of ℤ (ULift.{0} ℤ)) h.isClosedEmbedding_left
    h.isClosedEmbedding_right h.range_union h.left.isEmbedding h.glue
    (fun u v e => (h.meet u v e).imp fun _ hx => ⟨hx.1.symm, hx.2.symm⟩)
    hQ₁ hQ₂ hαQ hβQ hd₁ hd₂).2.1 hβ

/-- If the seam is an isomorphism in the first piece, the second piece is one in the union. -/
theorem bijective_right (h : IsSeamGluing α β jA jB) (hα : Bijective (integralH1.map α)) :
    Bijective (integralH1.map jB) :=
  h.symm.bijective_left hα

/-- **Stacking pieces whose two ends induce the same isomorphism gives such a piece**: if the
seam and the outer surface `a` induce the same bijection in the first piece, and the seam and the
outer surface `b` the same bijection in the second, then `a` and `b` do so in the union. -/
theorem bijective_ends (h : IsSeamGluing α β jA jB) (a : C(F, A)) (b : C(F, B))
    (hα : Bijective (integralH1.map α)) (hβ : Bijective (integralH1.map β))
    (ha : integralH1.map a = integralH1.map α) (hb : integralH1.map b = integralH1.map β) :
    Bijective (integralH1.map (jA.comp a)) ∧ Bijective (integralH1.map (jB.comp b)) ∧
      integralH1.map (jA.comp a) = integralH1.map (jB.comp b) := by
  rw [integralH1.map_comp, integralH1.map_comp, ha, hb]
  exact ⟨(h.bijective_left hβ).comp hα, (h.bijective_right hα).comp hβ, h.map_glue⟩

end FiniteTypeFoundations.IsSeamGluing
