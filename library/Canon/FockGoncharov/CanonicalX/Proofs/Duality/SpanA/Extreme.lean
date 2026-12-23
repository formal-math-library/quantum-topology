import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Exists
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Final
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Grow
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Rotations

/-!
# Extreme monomials on the `A`-space

A good function of non-negative hole degree has a frame in some chart. Among all frames take a
longest list of classes that is positive on the support. Its face contains a common zero of the
other classes, with zero entries below their nodes, so the point of the frame has a single
monomial of largest weight with strict states.

## Main results

* `SpanA.isPeelable`: every non-zero good function of non-negative degree is peelable.
-/

namespace ConjectureProofs.FGDuality.SpanA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Cut Stable

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **Extreme monomials**: every non-zero good function of non-negative degree has, in some chart,
a single monomial of largest weight with strict states. -/
theorem isPeelable {D : Γ.Hole → ℤ} (hD : ∀ p, 0 ≤ D p)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (aAtlas Γ))
    (hhom : IsHomogeneous Γ D f) (hne : f ≠ 0) : IsPeelable Γ f := by
  obtain ⟨w₀, L₀, T₀, hF₀⟩ := exists_isFrame hD hhom
  obtain ⟨w, L, T, A, hst, hmax⟩ := exists_maximal_state hF₀
  obtain ⟨P, hP⟩ := exists_evalLP_aAtlas Γ hf w
  refine hst.frame.isPeelable hf hhom hP hst.sub (hst.pos P hP)
    (fun x hx hxA => hst.outside_nonpos hmax hP hx hxA)
    (hst.exists_zero hf hmax hP hasRotations hne) fun q a b tA tB hs hd m hm hzero => ?_
  obtain ⟨ha, hb, -, hB⟩ := hst.node_entries hf hmax hP hasRotations hs hd hm hzero
  rw [← Branch.pairing_vec, hB, ha, hb]
  exact ⟨le_rfl, le_rfl⟩

end ConjectureProofs.FGDuality.SpanA
