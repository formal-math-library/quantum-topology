import Canon.Lemmas.FiniteTypeFoundations.QTangle.Reversed
import Canon.Lemmas.Tangle.FramedReverse

/-!
# Diagrams of reversed tangles

The diagram of a tangle with circles run backwards presents the reversed tangle.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.exists_isReversalOf`: circles run backwards.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB

variable {a c : ℕ}

/-- Reversing the same components keeps a numbered change of parametrisation. -/
theorem IsNumberedReparam.reverse {T T' : FramedTangleB a c} (h : IsNumberedReparam T T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    IsNumberedReparam (T.reverse s r) (T'.reverse s r) := by
  obtain ⟨φ, ψ, hv, hA, hC⟩ := h
  refine ⟨_, _, hv.reverse s r, fun i t ht => ?_, fun j t => ?_⟩
  · show T'.arcFrame i (revParam (s i) t) =
      T.arcFrame i (revParam (s i) (revParam (s i) (φ i (revParam (s i) t))))
    rw [revParam_revParam]
    exact hA i _ (revParam_mem_Icc (s i) ht)
  · show T'.circleFrame j (negParam (r j) t) =
      T.circleFrame j (negParam (r j) (negParam (r j) (ψ j (negParam (r j) t))))
    rw [negParam_negParam]
    exact hC j _

namespace QTangleDecomposition

variable {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c} {S : FramedTangleB a c}

/-- **A diagram of a tangle with circles run backwards**, from a diagram of the tangle. -/
theorem Presents.exists_isReversalOf (hD : D.Presents e S) (r : X → Bool)
    (hr : ∀ x, r x = true → D.closed x = true) :
    ∃ D' : QTangleDecomposition X, D'.IsReversalOf D r ∧
      D'.Presents e (S.reverse (fun _ => false) fun k => r (e.symm (Sum.inr k))) := by
  obtain ⟨T, T₁, hb, hT, hR, F, hF, h0, h1⟩ := hD
  obtain ⟨D', hrev, hT'⟩ := exists_isReversalOf_draws D e hT r hr
  exact ⟨D', hrev, T.reverse _ _, T₁.reverse _ _, hb.reverse _ _, hT', hR.reverse _ _,
    fun u => (F u).reverse _ _, hF.reverse _ _, h0.reverse _ _, h1.reverse _ _⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
