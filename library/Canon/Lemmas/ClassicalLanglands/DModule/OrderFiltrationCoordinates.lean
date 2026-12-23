import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# The order filtration in local coordinates

On a smooth scheme over a field of characteristic zero the operators of order at most `p` are
those which on every affine open with coordinates `x₁, …, xₙ` are sums of operators `a ∂^α` with
functions `a` and `|α| ≤ p`.

## Main results

* `ClassicalLanglands.mem_orderFiltration_iff_operator`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- **The order filtration in local coordinates.** A differential operator on `U` has order at most
`p` if and only if on every affine open with coordinates it is a sum of operators `a ∂^α` with
`|α| ≤ p`. -/
theorem mem_orderFiltration_iff_operator {p : ℕ} {P : differentialOperatorsOn X U} :
    P ∈ orderFiltration X U p ↔ ∀ V : {V : X.left.Opens // V ≤ U}, IsAffineOpen V.1 →
      ∀ (n : ℕ) (c : CoordinateSystem k Γ(X.left, V.1) (Fin n)),
        ∃ s : MvPolynomial (Fin n) Γ(X.left, V.1), s.totalDegree ≤ p ∧ c.operator s = P.1 V := by
  refine ⟨fun hP V _ n c => c.isDifferentialOperatorLE_iff.1 (hP V), fun h V => ?_⟩
  refine isDifferentialOperatorLE_of_basis X P.2.1
    (fun W => IsAffineOpen W ∧ ∃ n, Nonempty (CoordinateSystem k Γ(X.left, W) (Fin n)))
    (fun W _ x hx => ?_) (fun W hW => ?_) V
  · obtain ⟨n, T, hTW, hxT, hT, hc⟩ := exists_coordinateChart hx
    exact ⟨T, hTW.trans inf_le_left, hxT, hT, n, hc⟩
  · obtain ⟨hW, n, ⟨c⟩⟩ := hW
    exact c.isDifferentialOperatorLE_iff.2 (h W hW n c)

end ClassicalLanglands

end
