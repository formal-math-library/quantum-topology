import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Classification
import Canon.Bridge.Proofs.Subfactor.FiniteDepth.HyperfiniteTransfer

/-!
# A subfactor of index below `4` of a hyperfinite factor is hyperfinite

No theorem of Connes is used: the model in the other part of the library has a hyperfinite subfactor by
Popa's construction at finite depth, and hyperfiniteness is carried back along the model.

## Main result

* `Subfactor.isHyperfiniteB_of_jonesIndex_lt_four`
-/

universe u

namespace Subfactor

/-- A subfactor of type II₁ of index below `4` of a hyperfinite factor of type II₁ is
hyperfinite. -/
theorem isHyperfiniteB_of_jonesIndex_lt_four {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hind : VonNeumannAlgebra.jonesIndex N M < 4) : N.IsHyperfiniteB := by
  obtain ⟨τ, M', _, _, _, θ, P, -, -, -, hτ, hθ, hP, -, -, -, -, hidx⟩ :=
    exists_model_tower hN hM hNM (ne_top_of_lt hind)
  exact VonNeumannAlgebra.isHyperfiniteB_of_isHyperfinite_subfactor hNM hτ θ hθ P hP
    (Canon.Subfactor.isHyperfinite_of_index_lt_four P
      (VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv hτ hyp θ hθ)
      (Canon.Subfactor.isExtremal_of_index_lt_four (hidx ▸ hind)) (hidx ▸ hind))

end Subfactor
