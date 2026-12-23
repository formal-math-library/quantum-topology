import Canon.FoamCategories.Webster.Cups
import Canon.FoamCategories.Webster.Diagram

/-!
# The functor of a diagram of a tangle

Along a diagram of a coloured framed tangle, cut into slices, the functors of the crossings, the
cups and the caps are composed. The label of an end is its colour where the strand runs upward
and the dual weight where it runs downward.

## Main definitions

* `FoamCat.Webster.labels`: the sequence of dominant weights of a row of ends.
* `FoamCat.Webster.IsDiagramFunctor`: a functor is the composite along a diagram.
-/

universe u v

open CategoryTheory

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The sequence of dominant weights of a row of ends with coloured strands: the colour where
the strand runs upward and, where it runs downward, the dual weight `-w₀λ`, computed along the
fixed reduced word `w` of the longest element.

See more: webster-knot-invariants-higher-rep p.83
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.71
Convention: w is the fixed reduced expression of w₀ of p.71, so the dual weight is exactly λ* = -w₀λ, nothing truncated (natCast_dualWeight), for every such w alike (labels_eq_of_isLongestWord); any other list gets a default outside the source's domain; colours: coroot values; true = upward. -/
def labels (w : List I) {n : ℕ} (r : Fin n → (I → ℕ) × Bool) : Fin n → I → ℕ := fun p =>
  if (r p).2 then (r p).1 else dualWeight C w (r p).1

variable (D : ℕ) [NeZero D] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I)

/-- A functor `Φ : 𝒱^λ ⥤ 𝒱^μ` is that of a diagram from a row with the labels `λ` to a row with
the labels `μ`: it is isomorphic to the composite, from the bottom slice to the top one, of
functors of the crossings, cups and caps of its slices.

The orientation of a cup or cap of the colour `c` decides which of its two ends has the label `c`
and which the label `c*`. If it is clockwise, the left end runs upward and has the label `c`:
`IsCup` is the coevaluation for `c` and `IsCap` the quantum trace for `c`. If it is
counterclockwise, the left end has the label `c*`: `IsCup` is the quantum cotrace for `c` and
`IsCap` the evaluation for `c`, which have the formulas of the coevaluation and of the quantum
trace for `c*`.

See more: webster-knot-invariants-higher-rep p.83
See more: webster-knot-invariants-higher-rep p.71
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.76
See more: webster-knot-invariants-higher-rep p.72
Convention: w: fixed reduced word of w₀ (p.71), other lists a default outside the domain; orientation enters a crossing only by labels; positive: derived tensor with its bimodule, negative: right adjoint; cups, caps: those of the left label, λ* = -w₀λ if downward: then cotrace, evaluation of λ (7.4, 7.13). -/
inductive IsDiagramFunctor : {n m : ℕ} → {r : Fin n → (I → ℕ) × Bool} →
    {s : Fin m → (I → ℕ) × Bool} → Diagram r s →
    (Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)) → Prop
  /-- The diagram without slices gives the identity. -/
  | nil {n : ℕ} (r : Fin n → (I → ℕ) × Bool)
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r)) (e : Φ ≅ 𝟭 _) :
      IsDiagramFunctor (.nil r) Φ
  /-- A positive crossing, then the rest. -/
  | positive {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
      (i : Fin (n - 1)) (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s)
      (Φ₁ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹))
      (Φ₂ : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ⥤ Cat C Q D (labels C w s))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s))
      (h₁ : IsPositiveCrossing C D Q (labels C w r) i Φ₁) (h₂ : IsDiagramFunctor T Φ₂)
      (e : Φ ≅ Φ₁ ⋙ Φ₂) : IsDiagramFunctor (.positive r i T) Φ
  /-- A negative crossing, then the rest. -/
  | negative {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
      (i : Fin (n - 1)) (T : Diagram r s)
      (Φ₁ : Cat C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D (labels C w r))
      (Φ₂ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s))
      (Φ : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ⥤ Cat C Q D (labels C w s))
      (h₁ : IsNegativeCrossing C D Q (labels C w r) i Φ₁) (h₂ : IsDiagramFunctor T Φ₂)
      (e : Φ ≅ Φ₁ ⋙ Φ₂) : IsDiagramFunctor (.negative r i T) Φ
  /-- A cup, then the rest. -/
  | cup {n m : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
      (j : Fin (n + 1)) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (T : Diagram r s)
      (Φ₁ : Cat C Q D (labels C w r ∘ gapSkip j) ⥤ Cat C Q D (labels C w r))
      (Φ₂ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s))
      (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w s))
      (h₁ : IsCup C D Q w (labels C w r) j Φ₁) (h₂ : IsDiagramFunctor T Φ₂)
      (e : Φ ≅ Φ₁ ⋙ Φ₂) : IsDiagramFunctor (.cup r j h T) Φ
  /-- A cap, then the rest. -/
  | cap {n m : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
      (j : Fin (n + 1)) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
      (T : Diagram (r ∘ gapSkip j) s)
      (Φ₁ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r ∘ gapSkip j))
      (Φ₂ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w s))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s))
      (h₁ : IsCap C D Q w (labels C w r) j Φ₁) (h₂ : IsDiagramFunctor T Φ₂)
      (e : Φ ≅ Φ₁ ⋙ Φ₂) : IsDiagramFunctor (.cap r j h T) Φ

end FoamCat.Webster
