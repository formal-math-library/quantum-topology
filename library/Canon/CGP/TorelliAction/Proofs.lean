/-
Proof that Johnson's generators of the Torelli group act with infinite order in the graded theory
of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.InfiniteOrder
import Canon.CGP.TorelliAction.Statements

/-!
# The action of Johnson's generators of the Torelli group

The proof compares the operators with twist models in handlebodies.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory

namespace CGP

/-- **Johnson's generators of the Torelli group act with infinite order** (Blanchet, Costantino,
Geer, Patureau-Mirand, Theorem 1.2).

Route: the proof of Theorem 1.2 through Theorem 6.9. The generator is in the Torelli group by
`Surface.IsGenusOneBoundingPair.mul_inv_mem_torelli` and its powers have operators by
`CGP.DecoratedSurface.exists_isDiffeomorphismOperator_pow`. A spine of a handlebody in which the two
curves are meridians of two edges (Proposition 6.5) comes from
`Canon.JohnsonModel.exists_layout_transfer`. The twists multiply its edges by scalars whose ratio
has infinite order, as the degree is irrational (`Canon.JohnsonModel.twistScalar_ratio_pow_ne_one`,
`Canon.JohnsonModel.exists_eigenTwistModels`, `Canon.IsStatePairing.eventually_exists_turnPairs`).
Departures: the basis of the state space (Proposition 6.7) is not used, two pairs of a test and a
state on which the power acts by different factors show that it is no scalar
(`CGP.DecoratedSurface.not_forall_eq_smul_of_translation`), so that the Maslov index of the anomaly
plays no part; every representative of the class is allowed, its full turns at the marked points
being removed by `CGP.exists_turns_degreeShift_isMappingCylinder` and coupons that are eigenvectors
of the twists; and cobordisms and their values are read in the parallel presentation of decorated
cobordisms by `CGP.isMonoidalTranslation_toOther`.
-/
theorem johnson_generator_infinite_order_proved {r : ℕ} [NeZero r] (hr : 3 ≤ r)
    (h4 : ¬ 4 ∣ r) {g : ℕ} (hg : 3 ≤ g) (S : DecoratedSurface r)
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
  have : r.AtLeastTwo := ⟨by omega⟩
  exact DecoratedSurface.infinite_order_of_toOther hr h4 hg S hS hcol hω a b hab φa φb ha hb

end CGP
