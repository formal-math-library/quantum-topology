/-
Principal bundles with a discrete group: local trivialisations against quotient coverings.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.CoveringBridge
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Locally trivial bundles and quotient coverings for a discrete group

The library has two descriptions of the principal bundles of finite gauge theory: the
structure `PrincipalBundle`, whose projection has equivariant local trivialisations, and
`FiniteGauge.PrincipalBundleB`, whose projection is the quotient map of a free and properly
discontinuous action.  For a discrete group they have the same objects and the same morphisms.
This file proves it and compares the two partition functions.

## Main result

* `DijkgraafWitten.partitionFunction_eq_ofReal_finiteGauge`: when there are finitely many
  classes of bundles, each with finitely many automorphisms, the partition function with values
  in `ℝ≥0∞` is the rational one of `FiniteGauge.partitionFunction`.

The passages `PrincipalBundle.toCovering`, `PrincipalBundle.ofCovering` and the comparison of the
morphisms are in `Canon.Lemmas.FiniteGauge.CoveringBridge`.
-/

universe u

open CategoryTheory MulOpposite
open scoped ENNReal

namespace DijkgraafWitten

open PrincipalBundle

variable (F : Type u) [Group F] [TopologicalSpace F] [DiscreteTopology F]
  (X : Type u) [TopologicalSpace X]

/-- When the principal bundles over `X` form finitely many isomorphism classes and each has
finitely many automorphisms, the partition function computed with bundles given by local
trivialisations, a number in `ℝ≥0∞`, is the rational partition function computed with quotient
coverings. -/
theorem partitionFunction_eq_ofReal_finiteGauge
    [Finite (Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F X)))]
    (haut : ∀ Q : FiniteGauge.PrincipalBundleB F X, Finite (Aut Q)) :
    partitionFunction F X = ENNReal.ofReal ((FiniteGauge.partitionFunction F X : ℚ) : ℝ) := by
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F X)))
  let m : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F X)) → ℚ :=
    Quotient.lift FiniteGauge.PrincipalBundleB.mass
      (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
        congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv))
  have hZ : FiniteGauge.partitionFunction F X = ∑ d, m d := finsum_eq_sum_of_fintype m
  have hm : ∀ d, 0 ≤ ((m d : ℚ) : ℝ) := by
    intro d
    induction d using Quotient.inductionOn with | h Q =>
    change 0 ≤ ((FiniteGauge.PrincipalBundleB.mass Q : ℚ) : ℝ)
    rw [FiniteGauge.PrincipalBundleB.mass]
    positivity
  have hterm : ∀ c : Quotient (isIsomorphicSetoid (Bun F X)),
      ((ENat.card (c.out ⟶ c.out) : ℕ∞) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((m (isoClassEquivCovering F X c) : ℚ) : ℝ) := by
    intro c
    have hc : isoClassEquivCovering F X c = Quotient.mk _ (toCovering c.out.of) := by
      conv_lhs => rw [← Quotient.out_eq c]
      rfl
    have hfin := haut (toCovering c.out.of)
    have hpos : 0 < Nat.card (Aut (toCovering c.out.of)) := Nat.card_pos
    rw [hc]
    change _ = ENNReal.ofReal ((FiniteGauge.PrincipalBundleB.mass (toCovering c.out.of) : ℚ) : ℝ)
    rw [FiniteGauge.PrincipalBundleB.mass,
      ENat.card_congr (autEquivCovering c.out), ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast]
  rw [partitionFunction, Groupoid.card, hZ, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg fun d _ => hm d]
  exact (tsum_congr hterm).trans
    (((isoClassEquivCovering F X).tsum_eq fun d => ENNReal.ofReal ((m d : ℚ) : ℝ)).trans
      (tsum_fintype _))

end DijkgraafWitten
