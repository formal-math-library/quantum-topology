/-
Positive frames of the tensor product algebras of an orientation of a graph of finite type.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.FrameTransport
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.KLR.Positivity.TensorFrame
import Canon.Lemmas.KacMoody.Canonical.Gamma.Rank

/-!
# Positive frames of the algebras on which the 2-category of a finite type graph acts

For an orientation of a graph of finite type and a field of characteristic zero every algebra
`Canon.TensorProductAlgebra` of the orientation has a positive frame
(`KLR.TensorProductAlgebra.hasPositiveFrame_degreePiece_oriented`).
-/

universe u v

namespace KLR.TensorProductAlgebra

open KLRAlgebra (orientedDatum graphForm graphCartanDatum)

/-- **The tensor product algebras of an orientation of a graph of finite type have positive
frames** over every field of characteristic zero. -/
theorem hasPositiveFrame_degreePiece_oriented {I : Type u} [Fintype I] [DecidableEq I]
    (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type v) [Field k]
    [CharZero k] {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ) :
    Submodule.HasPositiveFrame (Canon.TensorProductAlgebra.degreePiece
      (KLRAlgebra.isParameterPolynomials_orientedDatum (k := k) D).toOther lam μ) := by
  classical
  have hp : (graphCartanDatum D.toSimpleGraphInclusive).pairing =
      graphForm D.toSimpleGraphInclusive := by
    funext i j
    simp [QuantumGroup.CartanDatum.pairing, graphCartanDatum]
  obtain ⟨r, hr⟩ := KLRAlgebra.exists_rank_of_isFiniteType (D := D) hfin
  refine hasPositiveFrame_degreePiece _ rfl (fun _ => rfl) ?_
  rw [hp]
  refine hasPositiveFrame_orientedDatum _ r (fun i j hij hne => hr i j hij ?_) _
    (fun i => by simp [graphForm]) (fun i j hij => KLRAlgebra.graphForm_oriented D hD.out hij)
    k lam _
  change Nat.card (PLift (D.Adj i j)) ≠ 0 at hne
  obtain ⟨⟨e⟩, -⟩ := Nat.card_ne_zero.1 hne
  exact e.down

end KLR.TensorProductAlgebra
