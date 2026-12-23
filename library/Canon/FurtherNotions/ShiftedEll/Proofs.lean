/-
The embedded and the abstract form of Wehrli's category with quantum gradings: proof.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DegreeRecord
import Canon.FurtherNotions.ShiftedEll.Statements
import Canon.FurtherNotions.WehrliEmbedded.Proofs

/-!
# Embedded and abstract decorated cobordisms of degree zero: proof

The functor that forgets the embedding keeps the quantum degree, so it has a restriction to the
morphisms of degree zero.  As the abstract category is the direct sum of its homogeneous parts, the
restriction is an equivalence.

* `ComparisonTheorems.WehrliEmbedded.exists_isRestriction_isEquivalence_proved`: the statement.
-/

open CategoryTheory KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

/-- **Over the disc the embedding can be forgotten, with quantum gradings**: proof of
`ComparisonTheorems.WehrliEmbedded.exists_isRestriction_isEquivalence`.

Route: the source has no proof.  The functor that forgets the embedding is full and faithful by
`exists_forgetsEmbedding_proved`.  It keeps the quantum degree, since the Euler characteristic of an
embedded surface is the sum over its components (`ForgetsEmbedding.keepsDegree`).  The abstract
morphisms are the direct sum of those of the various degrees, so the restriction of the functor to
degree zero is full (`KeepsDegree.exists_isRestriction`). -/
theorem exists_isRestriction_isEquivalence_proved {k : ℕ} (θ : Fin k → ℝ) (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ (F : EmbeddedCobEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ CobEll k)
      (G : EmbeddedShiftedEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ ShiftedEll k),
      ForgetsEmbedding (fun i => Complex.exp (θ i * Complex.I)) F ∧ F.Additive ∧
        F.Linear (ZMod 2) ∧ F.Full ∧ F.Faithful ∧
        IsRestriction F G ∧ G.Additive ∧ G.IsEquivalence := by
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, hA, hL, hE⟩ := exists_forgetsEmbedding_proved θ hθ hθ'
  obtain ⟨G, hG, hGA, hGE⟩ := (hF.keepsDegree hinj).exists_isRestriction hF hp hinj hside
  exact ⟨F, G, hF, hA, hL, inferInstance, inferInstance, hG, hGA, hGE⟩

end ComparisonTheorems.WehrliEmbedded
