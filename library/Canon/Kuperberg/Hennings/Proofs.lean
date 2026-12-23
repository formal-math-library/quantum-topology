/-
Kuperberg's framed invariant and the Hennings invariant of the Drinfeld double: proof.
-/
import Canon.Kuperberg.Hennings.Statements
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.Matching

/-!
# Kuperberg's invariant of `H` and the Hennings invariant of the double of `H`: proof

A closed connected oriented 3-manifold is surgery on the closure of a pure braid whose strands are
framed zero.  So it is an open book whose page is a disc with holes, and two pages form a Heegaard
surface of it.  The open book has a framing, built from quaternions and turned along the monodromy,
and a Heegaard diagram which presents this framing.  The circles of the diagram run through the
crossings of a diagram of the surgery link, the lower ones through the overpasses of the components
and the upper ones through their underpasses.  The two invariants are then compared factor by
factor.
-/

open scoped Manifold ContDiff TensorProduct
open FurtherProofs.KuperbergHennings

universe u w x

namespace Kuperberg

/-- **Kuperberg's invariant and the Hennings invariant of the double** (Chang and Cui).

Route: the argument of Chang and Cui.  A framed Heegaard diagram of the manifold is read off a
surgery link, and its contraction for `H` is the bead sum of the link for the double, up to a power
of `τ` (`exists_bracket_eq_zpow_mul_framedContraction`).  What this needs:
* every closed connected oriented 3-manifold is surgery on a link (Lickorish, Wallace), here on the
  closure of a pure braid framed zero (`exists_zeroFramed_pure_presented`);
* the Hennings number is the same for all surgery links (Hennings; Kauffman and Radford):
  `isValue_iff_eq`;
* the double is factorizable: `Hopf.DrinfeldDouble.isFactorizable_rMatrix`;
* the balancing elements of the double are products `β ⊗ b`, and `τ ^ 4` is the inverse of
  Kuperberg's scalar `q` (Kauffman and Radford):
  `Hopf.DrinfeldDouble.exists_balancingElement_eq_inl_mul_inr` and
  `pow_four_mul_dualPhase_phaseElement`;
* `H` has an integral on it and one in it, paired to `1` (Larson and Sweedler):
  `nonempty_integralPair`; the two give an integral on the double (Radford):
  `isRightIntegralOn_doubleIntegral`.

Departures: the diagram and the framing which it presents are not drawn.  The manifold is the open
book of the braid (`exists_isSurgery_and_forall_isOrientedBook`), and they are given by formulas for
the trivial braid (`nonempty_trivialBookDiagram`) and then changed along the braid
(`TrivialBookDiagram.exists_hasArcDiagram`).  The power of `τ` stays in the claim, where the source
takes it into a 2-framing.  That Kuperberg's number is an invariant is not used. -/
theorem exists_isFramedValue_and_isValue_drinfeldDouble_proved :
    ∃ rev : Bool, ∀ (k : Type u) [Field k] (H : Type u) [Ring H] [HopfAlgebra k H]
      [Module.Finite k H],
      Hopf.IsFactorizable k (Hopf.DrinfeldDouble.rMatrix k H) ∧
        Nonempty (Integrals (Hopf.fgObject k H).X) ∧
        ∀ v : Hopf.DrinfeldDouble k H,
          Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H) v →
          ∃ (G : (Hopf.DrinfeldDouble k H)ˣ) (β : Hopf.Dual k H) (b : H),
            (G : Hopf.DrinfeldDouble k H) =
                Hopf.balancingElement k (Hopf.DrinfeldDouble.rMatrix k H) v ∧
              IsGroupLikeElem k β ∧ IsGroupLikeElem k b ∧
              (G : Hopf.DrinfeldDouble k H) = β ⊗ₜ[k] b ∧
            ((∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
                Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1) →
              ∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
                Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1 ∧
                ∀ (ι : Type w) [Fintype ι] (s t : ι → Hopf.DrinfeldDouble k H),
                  Hopf.DrinfeldDouble.rMatrix k H = ∑ j, s j ⊗ₜ[k] t j →
                ∀ (M : Type x) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
                  (o o' : Manifold.Orientation (𝓡∂ 3) M),
                  (bif rev then o.Reverses o' id else o.Preserves o' id) →
                  ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p,
                    Manifold.IsFraming o F ∧
                      ∃ (z : k) (m : ℤ),
                        (∀ Q : Integrals (Hopf.fgObject k H).X, Q.IsFramedValue k o F z) ∧
                        ∀ z' : k, Hennings.IsValue lam G s t v M o' z' ↔ z' = β b ^ m * z) :=
  ⟨false, exists_isFramedValue_and_isValue_of_hasMatchingDiagrams false
    fun M _ _ _ _ _ _ _ _ o o' ho => by
      obtain rfl := Manifold.Orientation.eq_of_preserves_id ho
      exact hasMatchingDiagrams o⟩

end Kuperberg
