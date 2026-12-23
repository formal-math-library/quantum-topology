/-
Kuperberg's invariant from a Heegaard diagram on a collared surface: proof.
-/
import Canon.Bridge.Proofs.Export.Invariant.KuperbergCodeValue
import Canon.Export.Invariant.KuperbergOfNode.Statements
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Kuperberg's invariant from a Heegaard diagram: proof

The trace vector of a basis is the character integral and the trace of left multiplication is the
regular trace.  Dividing the latter by `dim H` gives a normalised pair of left integrals, so the
one value of the manifold is the bracket of the code divided by `(dim H) ^ g`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff TensorProduct

namespace Export

/-- The trace vector in any basis is the character integral. -/
private theorem traceVector_eq_characterIntegral {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] {ι : Type*} [Fintype ι] (bH : Basis ι k H) :
    kuperbergBracket.traceVector bH = Canon.InvolutoryHopf.characterIntegral k H := by
  classical
  refine (Module.evalEquiv k H).injective (LinearMap.ext fun φ => ?_)
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply,
    Canon.InvolutoryHopf.apply_characterIntegral, kuperbergBracket.traceVector, map_sum,
    LinearMap.sum_apply, LinearMap.trace_eq_matrix_trace k bH, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change φ _ = bH.repr (TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul (bH i)))) i
  generalize Coalgebra.comul (R := k) (bH i) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq]

-- The line is charted by itself, as in the statement, not as an object of `TopCat`.
attribute [local instance 2000] chartedSpaceSelf

/-- A scalar is Kuperberg's invariant exactly when it is the bracket of the diagram of a node
divided by `(dim H) ^ g`.

Route: the code of the bracket, read with the character integral and the regular trace divided by
`dim H`, determines the value of every manifold diffeomorphic to the given one by the uniqueness
of Kuperberg's invariant in the other part of the library (`Kuperberg.isValue_iff_eq_of_code`); the scalars
come out once for each circle (`Kuperberg.codeValue_smul_smul`).
The collar and the
placement of the curves are not needed beyond the code. -/
theorem isKuperbergInvariant_of_node_proved (k : Type*) [Field k] (H : Type*) [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] (hS : Hopf.IsInvolutory k H)
    (hdim : (Module.finrank k H : k) ≠ 0) {ι : Type*} [Fintype ι] (bH : Module.Basis ι k H)
    (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (g : ℕ) (Sg : Surface.ClosedOriented S g) (α β : Fin g → Circle → S)
    (_hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (_hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i))
    (M : BordismB.ClosedOrientedManifold 3) (U V : Set M.carrier)
    (_hsplit : Manifold3.IsSmoothHeegaardSplitting g U V)
    (C : S × ℝ → M.carrier)
    (_hcollar : IsSplittingSurfaceCollar Sg.orientation M.orientation U V C)
    (a b : Fin g → Circle → M.carrier)
    (_ha : ∀ i, Set.range (a i) = (fun p => C (p, 0)) '' Set.range (α i))
    (_hb : ∀ i, Set.range (b i) = (fun p => C (p, 0)) '' Set.range (β i))
    (z : k) (hz : IsKuperbergBracket bH M.orientation U V a b z)
    (M' : BordismB.ClosedOrientedManifold 3) (Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hΦ : M.orientation.Preserves M'.orientation Φ)
    (w : k) :
    Kuperberg.IsValue k H M'.orientation w ↔ w = ((Module.finrank k H : k) ^ g)⁻¹ * z := by
  obtain ⟨n, lower, upper, ε, hcode, rfl⟩ := hz
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : SecondCountableTopology M'.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M'.carrier
  have : ConnectedSpace M.carrier := hcode.1.isHeegaardSplitting.connectedSpace
  have : Canon.IsInvolutoryHopf k H := ⟨hS⟩
  have : NeZero (finrank k H : k) := ⟨hdim⟩
  have hμ₀ : LinearMap.trace k H ∘ₗ LinearMap.mul k H = Canon.regularTrace k H :=
    rfl
  have hΛ : Hopf.IsLeftIntegral k (kuperbergBracket.traceVector bH) := by
    rw [traceVector_eq_characterIntegral bH]
    exact fun x => Canon.InvolutoryHopf.mul_characterIntegral x
  have h1 : ((finrank k H : k)⁻¹ • Canon.regularTrace k H)
      (kuperbergBracket.traceVector bH) = 1 := by
    rw [traceVector_eq_characterIntegral bH, LinearMap.smul_apply,
      Canon.Kuperberg.regularTrace_characterIntegral, smul_eq_mul, inv_mul_cancel₀ hdim]
  rw [Kuperberg.isValue_iff_eq_of_code hS hdim hcode hΛ
    (Kuperberg.isLeftIntegralOn_regularTrace.smul _) h1 bH Φ hΦ w]
  refine Eq.congr_right ?_
  conv_lhs => rw [← one_smul k (kuperbergBracket.traceVector bH)]
  rw [Kuperberg.codeValue_smul_smul, one_pow, one_mul, inv_pow, kuperbergBracket, hμ₀]

end Export
