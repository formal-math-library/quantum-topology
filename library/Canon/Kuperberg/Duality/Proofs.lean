/-
Kuperberg's invariant and duality of Hopf algebras: proof.
-/
import Canon.Kuperberg.Duality.Statements
import Canon.Lemmas.Kuperberg.DualValue

/-!
# Proof that Kuperberg's invariant does not see duality

A Heegaard code read with the two handlebodies exchanged is a code of the same oriented
manifold, and Kuperberg's rule for the dual Hopf algebra on it gives the same scalar.

## Main results

* `Kuperberg.isValue_dual_iff_proved`
-/

open scoped Manifold ContDiff

namespace Kuperberg

/-- **Kuperberg's invariant is invariant under duality** of the Hopf algebra, for a closed
oriented 3-manifold.

Proves: `Kuperberg.isValue_dual_iff`.
Route: Müger quotes the equality from Kuperberg, whose argument is followed: the diagram turned
upside down, with the same signs at the crossings (`Manifold3.IsHeegaardCode.symm`), exchanges
products and coproducts (`Kuperberg.codeValue_dual`) and the integrals in and on the algebra
(`Hopf.Dual.isLeftIntegral_toConv_iff`, `Hopf.Dual.isLeftIntegralOn_eval_iff`), assembled in
`Kuperberg.isValue_dual_iff_of_isInvolutory`.  Müger's own explanation, by the theorem of Barrett
and Westbury that the number is the state sum of the module category, his Theorem 7.1 and the
Morita equivalence of the two module categories (Corollary 6.16), is not used; nor are the
closedness of the manifold and the algebraic closedness of the field. -/
theorem isValue_dual_iff_proved (F A : Type*) [Field F] [IsAlgClosed F] [Ring A] [HopfAlgebra F A]
    [FiniteDimensional F A] (hS : Hopf.IsInvolutory F A) (hdim : (Module.finrank F A : F) ≠ 0)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    Hopf.IsInvolutory F (Hopf.dualHopfAlgebra F A) ∧
      Module.finrank F (Hopf.dualHopfAlgebra F A) = Module.finrank F A ∧
      ∀ z : F, IsValue F (Hopf.dualHopfAlgebra F A) o z ↔ IsValue F A o z :=
  ⟨Hopf.Dual.isInvolutory hS, finrank_dual, fun z => isValue_dual_iff_of_isInvolutory hS hdim o z⟩

end Kuperberg
