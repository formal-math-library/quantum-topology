/-
Closed one-forms on the irreducible locus of the moduli space are exact.
-/
import Canon.Lemmas.Checks.HitchinSingular.LocalFrames
import Canon.Lemmas.FurtherTheory.Faithful.Relator.ClosedForm
import Canon.Lemmas.FurtherNotions.HitchinFormula.SecondCountable

/-!
# Closed one-forms on the irreducible locus

## Main result

* `HitchinSingular.exists_primitive`: closed one-forms on the irreducible locus of the moduli space
  of flat connections in `SU(n)`, with or without reducible classes, are exact.
-/

open FurtherTheory.Faithful Manifold QuantumRep.SUn
open scoped Manifold ContDiff

noncomputable section

namespace HitchinSingular

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **Closed one-forms on the irreducible locus are exact**, for every smooth structure, unless the
genus and `n` are two. -/
theorem exists_primitive {g n : ℕ} {d : ZMod n} (hg : 2 ≤ g) (hn : 0 < n) (hgn : ¬(g = 2 ∧ n = 2))
    [ChartedSpace H (irreducibleModuli g n d)] [IsManifold I ∞ (irreducibleModuli g n d)]
    {γ : (x : irreducibleModuli g n d) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : IsSmoothForm I γ) (hγ' : Manifold.extDeriv I γ = 0) :
    ∃ f : irreducibleModuli g n d → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w] := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := FurtherNotions.HitchinFormula.paracompactSpace_irreducibleModuli (g := g) (n := n) (d := d)
  exact (isFlatAcyclic_irreducible hg hn hgn).exists_primitive hγ hγ'

end HitchinSingular

end
