import Canon.CobordismProgram.Excision.Proofs.RealisedSub
import Canon.CobordismProgram.Realisation.Proofs.Gamma

/-!
# Segal maps of realised diagrams

If the Segal maps of a diagram on `Γ × (Δᵒᵖ)ⁿ` are weak equivalences at every multi-index, so are
those of its realisation, a diagram on `Γ`.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_segal_realise`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram.Excision

variable {n : ℕ}

/-- The Segal maps of the realisation of a diagram are weak equivalences when those of the diagram
are weak equivalences at every multi-index. -/
theorem isWeakEquivalence_segal_realise {F : Local.Diagram n}
    (h : ∀ (m : ℕ) (k : Fin n → SimplexCategory), HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => F.map
        ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)))
    (m : ℕ) (k : Fin 0 → SimplexCategory) :
    HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m => ((realise n).obj F).map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) :=
  isWeakEquivalence_pi_lift_realisation
    (fun β : Fin m => (Functor.curry.obj F).map (SegalGamma.segalMorphism m β))
    fun k => h m k.unop

end CobordismProgram.Excision
