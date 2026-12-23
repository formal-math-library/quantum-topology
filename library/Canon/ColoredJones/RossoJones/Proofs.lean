/-
The formula of Rosso and Jones: proofs.
-/
import Canon.ColoredJones.RossoJones.Statements
import Canon.Lemmas.QuantumInvariant.TorusKnot.FramingNumber
import Canon.Lemmas.QuantumInvariant.TorusKnot.Values

/-!
# The Rosso–Jones formula: proofs

Both statements are read off `QuantumInvariant.exists_torusKnot_values`, and the framing number of
the torus is `Braid.exists_parallel_torus_pair`.  The framed closure of a
torus braid is computed as the trace of the braid on the tensor power of the module, which splits
over the singular vectors; there the full twist is a scalar, so the torus braid is a scalar times
an operator of finite order, whose trace is the coefficient of the Adams operation by the limit
at `X = 1`.

## Main results

* `QuantumInvariant.isLinkValue_torusKnot_proved`
* `QuantumInvariant.isLinkValue_torusKnot_framing_proved`
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- Proof of `QuantumInvariant.isLinkValue_torusKnot_framing`.

Route: the rule of the source that a kink multiplies the framed invariant by the twist scalar is
`QuantumInvariant.IsLinkValue.of_framing`, used in
`QuantumInvariant.isLinkValue_torusBraid_closure_iff` and
`QuantumInvariant.isKnotValue_torusBraid_closure_iff` with the writhe `(m - 1) n` of the braid; the
value at the writhe is that of `QuantumInvariant.trace_torusBraid_eq`, the formula of Rosso and
Jones. It is proved by their argument: the tensor power of the module is completely reducible
(`QuantumGroup.trace_K_neg_twoRho_mul_eq_finsum`), the full twist is a scalar on each isotypic
summand (`QuantumInvariant.wordOp_torusBraid_self_mulVec`), and the coefficients of the Adams
operation are found at `q = 1` (`QuantumInvariant.exists_adams_trace_torusBraid`); Weyl's formula
for the quantum dimension is `QuantumGroup.weylQuantumDim_eq_eval_quantumDimension`. The departures
are those listed at `QuantumInvariant.isLinkValue_torusKnot_proved`. That the framing by the torus
has framing number `m * n` is `Braid.exists_parallel_torus_pair`. -/
theorem isLinkValue_torusKnot_framing_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (wt : I → ℤ) (hwt : C.IsDominant wt) (m : ℕ) (n : ℤ)
    (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    ∃ c : (I → ℤ) →₀ ℤ, C.IsAdamsExpansion m wt c ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosure (Braid.torusBraid m n) L₀ →
      (∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, Knot.IsTorusParallelPair m n P ∧
        (P.component 0).IsotopicB L₀ ∧ P.linkingNumber 0 1 = m * n) ∧
      let X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let S : RatFunc ℚ := c.sum fun μ a => (a : RatFunc ℚ) *
        ((C.twistScalar X μ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
          (C.quantumDimension μ)
      (∀ (f : ℤ) (L : Knot.IntFramedLink (𝓡 3)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
          L.toLink.IsotopicB L₀.toSphere → L.framing 0 = f →
          ∀ x : RatFunc ℚ, IsLinkValue C (X ^ m) L (fun _ => wt) x ↔
            x = ((C.twistScalar (X ^ m) wt ^ (f - m * n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * S) ∧
        ∀ x : RatFunc ℚ, IsKnotValue C (X ^ m) wt L₀ x ↔
          x = ((C.twistScalar (X ^ m) wt ^ (-(m * n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * S := by
  obtain ⟨c, ⟨hc, hψ⟩, h⟩ := exists_torusKnot_values C hC wt hwt m n hm hmn
  exact ⟨c, ⟨hC.1, hwt, hc, hψ⟩, fun L₀ hL₀ =>
    ⟨Braid.exists_parallel_torus_pair hm hmn hL₀, h L₀ hL₀⟩⟩

/-- Proof of `QuantumInvariant.isLinkValue_torusKnot`.

Route: the classical proof of Rosso and Jones. The closure is a trace,
`QuantumInvariant.isLinkValue_torusBraid_closure_iff`; complete reducibility of the tensor power and
the character of its summands enter as `QuantumGroup.trace_K_neg_twoRho_mul_eq_finsum`; that the
full twist is the scalar of the ribbon element on each isotypic summand is
`QuantumInvariant.wordOp_torusBraid_self_mulVec`; the coefficients are found by the limit `q = 1`,
where the braid is a cyclic permutation of the factors, in
`QuantumInvariant.exists_adams_trace_torusBraid`; Weyl's formula for the quantum dimension is
`QuantumGroup.weylQuantumDim_eq_eval_quantumDimension`. Departures: the full twist is computed on
singular vectors only, and the trace of an operator of finite order is shown to be an integer by
integral closedness (`RatFunc.exists_intCast_trace_zpow_of_pow_eq_smul`) instead of by diagonalising
it. That the framing by the torus has framing number `m * n`, which the sources use without proof,
is `Braid.exists_parallel_torus_pair`. -/
theorem isLinkValue_torusKnot_proved {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (wt : I → ℤ) (hwt : C.IsDominant wt) (m : ℕ) (n : ℤ) (hm : 0 < m)
    (hmn : Int.gcd m n = 1) :
    ∃ c : (I → ℤ) →₀ ℤ, C.IsAdamsExpansion m wt c ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosure (Braid.torusBraid m n) L₀ →
      (∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, Knot.IsTorusParallelPair m n P ∧
        (P.component 0).IsotopicB L₀ ∧ P.linkingNumber 0 1 = m * n) ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        L.toLink.IsotopicB L₀.toSphere → L.framing 0 = m * n →
      ∀ x : RatFunc ℚ,
        IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ m) L (fun _ => wt) x ↔
          x = c.sum fun μ a => (a : RatFunc ℚ) *
            ((C.twistScalar (Units.mk0 RatFunc.X RatFunc.X_ne_zero) μ ^ n : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) *
            RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
              (C.quantumDimension μ) := by
  obtain ⟨c, ⟨hc, hψ⟩, h⟩ := exists_torusKnot_values C hC wt hwt m n hm hmn
  refine ⟨c, ⟨hC.1, hwt, hc, hψ⟩, fun L₀ hL₀ =>
    ⟨Braid.exists_parallel_torus_pair hm hmn hL₀, fun L hL hf x => ?_⟩⟩
  rw [(h L₀ hL₀).1 _ L hL hf x, sub_self, zpow_zero, Units.val_one, one_mul]
  rfl

end QuantumInvariant
