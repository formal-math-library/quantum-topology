/-
Johnson's generators act with infinite order, from the translation of decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.Assembly
import Canon.Bridge.Proofs.CGP.State.Johnson.PairOperator
import Canon.Bridge.Proofs.CGP.State.Johnson.PairTorelli
import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# Johnson's generators act with infinite order, over the images of decorated cobordisms

The bounding pair map lies in the Torelli group, each of its powers has an operator, and no
operator of a positive power is a scalar.

## Main results

* `CGP.DecoratedSurface.infinite_order_of_toOther`
-/

noncomputable section

open scoped Manifold ContDiff
open BordismB CategoryTheory

namespace CGP.DecoratedSurface

/-- **Johnson's generators act with infinite order.** -/
theorem infinite_order_of_toOther {r : ℕ} [NeZero r] [r.AtLeastTwo] (hr : 3 ≤ r) (h4 : ¬ 4 ∣ r)
    {g : ℕ} (hg : 3 ≤ g) (S : DecoratedSurface r)
    (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (hcol : ∀ p ∈ S.marks, Nontrivial p.colour.obj.V) (hω : S.IsIrrational)
    (a b : Set S.surface.carrier)
    (hab : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    (φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks))
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb) :
    φa * φb⁻¹ ∈ Surface.torelli S.surface.orientation (MarkedPoint.pt '' S.marks) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf : f.toHomeomorph ∈
            Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
          QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n ∧
            ∃ L, IsDiffeomorphismOperator S f L) ∧
        ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf : f.toHomeomorph ∈
            Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
          QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n →
            ∀ L : GradedStateSpace S ⟶ GradedStateSpace S, IsDiffeomorphismOperator S f L →
              ∀ c : ℂ, c ≠ 0 →
                ¬ ∀ (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))), (L m).hom x = c • x := by
  have : ConnectedSpace S.surface.carrier := hS.isSurfaceOfType.connectedSpace
  refine ⟨hab.mul_inv_mem_torelli (S.finite_marks.image _) ha hb,
    fun n hn ↦ ⟨S.exists_isDiffeomorphismOperator_pow hab ha hb n,
      fun f hf hfc L hL c _ ↦ ?_⟩⟩
  exact S.not_forall_eq_smul_of_translation hr h4 hg hS hcol hω hab ha hb
    (isMonoidalTranslation_toOther h4) isDiffeomorphic_toOther_relabel
    isDiffeomorphic_toOther_degreeCylinder hn hfc hL c

end CGP.DecoratedSurface
