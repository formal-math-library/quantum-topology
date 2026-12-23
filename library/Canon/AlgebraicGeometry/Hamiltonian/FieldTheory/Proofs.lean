/-
The Moore–Tachikawa field theory of `SL₂`.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Statements
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Theory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral

/-!
# Moore–Tachikawa field theories: proofs

The proof of `HamiltonianAlgebra.exists_fieldTheory_specialLinear_two`.
-/

noncomputable section

open CategoryTheory GarsideBaxter.MooreTachikawa

namespace HamiltonianAlgebra

/-- For `SL₂` there is a field theory of reduced Hamiltonian varieties with `T*G` as the cylinder
and `G` times the slice as the disc.

Route: the three-holed sphere goes to `ℂ² ⊗ ℂ² ⊗ ℂ²` (`exists_trinion_specialLinear`, its tameness
being `MooreTachikawa.isTame_pants`) and the disc to `G` times the slice (`SlTwo.exists_cap`).
Capping the trinion gives `T*G` (`SlTwo.pants_cap`).  Departure: in place of the ADHM description of
two glued trinions and the triality of `SO(8)`, the symmetry of their four legs is `pantsPair_swap`,
from the first fundamental theorem `mem_adjoin_pairMinor`.  Departure: the source cites the sewing
theorem for two-dimensional theories, by which capping, commutativity and associativity suffice;
here surfaces of every genus are built algebraically.  Chains of trinions with pairs of legs
contracted form a gluing family (`Trinion.family`), by reduction in stages (`IsContraction.stages`).
A surface goes to the product over its components and gluing contracts one circle at a time
(`GluingFamily.exists_isReducedFieldTheory_values`), each contraction of a product being a composite
through the reduced zero locus (`isReducedComposite_of_isContraction`).  The involution of the
trinion is trivial, so that duality is respected; `exists_isNormalizedIntegral_specialLinearGroup`
gives the averaging. -/
theorem exists_fieldTheory_specialLinear_two_proved :
    ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          ComplexAlgebraicGroup.specialLinear 2,
      HamiltonianAlgebra.IsReducedFieldTheory Z ∧
      (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier ∧ IsReduced (Z W).carrier) ∧
      ∃ S, HamiltonianAlgebra.IsSliceBundle
          (Set.range fun t : ℂ ↦ ComplexAlgebraicGroup.traceDual !![0, 1; t, 0]) S ∧
        ∃ (M : BordismB.ClosedOrientedManifold 1) (V : BordismB M BordismB.circle)
          (c : Unit ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents BordismB.circle.carrier),
          IsEmpty M.carrier ∧
            Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
            S.IsIsomorphicAlong (Z (BordismB.Hom.mk V)) c := by
  have := _root_.SlTwo.smooth_functions
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  obtain ⟨D, hθ, hD⟩ := exists_trinion_specialLinear
  obtain ⟨Z, hZ, hfin, -, -, -, hdisc⟩ :=
    (D.family hμ).exists_isReducedFieldTheory_values hμ (D.family_value_cotangent hμ)
  refine ⟨Z, hZ.of_imp fun _ ↦ hθ, hfin, D.cap, hD, _, BordismB.disc, _,
    inferInstanceAs (IsEmpty Empty),
    nonempty_homeomorph_disc.map fun e ↦ e.trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by simp),
    isomorphic_trans ?_ hdisc⟩
  refine isomorphic_trans (isomorphic_symm (D.family_value_cap hμ)) (isomorphic_symm ?_)
  show (twist D.involution _ _).Isomorphic _
  rw [hθ]
  exact twist_refl _ _

end HamiltonianAlgebra
