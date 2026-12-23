/-
Changes of data and residual fields in BF and split Chern–Simons theory.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.NoComponents
import Canon.FieldTheoryResults.BVBFV.Proofs.ExactChange
import Canon.FieldTheoryResults.BVBFV.Proofs.NoComponents

/-!
# Changes of data in BF and split Chern–Simons theory

The constants up to which the states of two data on one manifold are equivalent start with one.
They are one in BF theory, and on manifolds with boundary, where constants are changes of data in
split Chern–Simons theory.

## Main definitions

* `StatementNotions.BVBFV.changeConstants`: the constants that occur.

## Main results

* `StatementNotions.BVBFV.areEquivalentUpTo_of_changeConstants`: constants as changes of data.
-/

open scoped Manifold ContDiff Topology Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Constants

variable {ι : Type} {C : Set (LaurentSeries ℂ)}

/-- **The constants of changes of data**: those of the model that start with one, without components
the number one alone. -/
def changeConstants (ι : Type) (C : Set (LaurentSeries ℂ)) : Set (LaurentSeries ℂ) :=
  {z ∈ C | z.coeff 0 = 1 ∧ (IsEmpty ι → z = 1)}

variable {n : ℕ} {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)}

/-- The constants of a model are the signs or the framing constants. -/
theorem constants_eq (h : IsBFOrSplitChernSimons V S C) :
    C = signConstants ∨ C = framingConstants := by
  cases h
  exacts [Or.inl rfl, Or.inr rfl]

/-- A sign that starts with one is one. -/
theorem eq_one_of_mem_signConstants {z : LaurentSeries ℂ} (hz : z ∈ signConstants)
    (hz₁ : z.coeff 0 = 1) : z = 1 := by
  rcases hz with rfl | rfl
  · rfl
  · norm_num at hz₁

/-- One is a constant of the model. -/
theorem one_mem_constants (h : IsBFOrSplitChernSimons V S C) : 1 ∈ C ∩ {z | z.coeff 0 = 1} := by
  refine ⟨?_, by simp⟩
  rcases constants_eq h with rfl | rfl
  exacts [Or.inl rfl, one_mem_framingConstants]

/-- One is a constant of changes of data. -/
theorem one_mem_changeConstants (h : IsBFOrSplitChernSimons V S C) : 1 ∈ changeConstants ι C :=
  ⟨(one_mem_constants h).1, (one_mem_constants h).2, fun _ => rfl⟩

variable [Fintype ι] {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}

/-- **Without components the constant is one**, so constants of the model that start with one are
constants of changes of data. -/
theorem areEquivalentUpTo_changeConstants (h : IsBFOrSplitChernSimons V S C)
    {M : Bool → W'.Res → W.Res → ℝ} (hφ : IsPushforwardState (V P) W W' M φ)
    (hψ : IsNormalisedState (V P) W' ψ)
    (hA : AreEquivalentUpTo (V P) W.propagator W' (C ∩ {z | z.coeff 0 = 1}) φ ψ) :
    AreEquivalentUpTo (V P) W.propagator W' (changeConstants ι C) φ ψ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hempty : IsEmpty (V P).Monomial := by
      cases h with
      | bf hn b htr => exact isEmpty_monomial_bf b
      | splitChernSimons B e hB he htr => exact isEmpty_monomial_splitChernSimons B e
    obtain rfl := eq_of_isPushforwardState_of_isEmpty hφ hψ
    obtain ⟨z, -, hz⟩ := hA
    exact (isStateChange_self_of_isEmpty (ne_zero_of_isBFOrSplitChernSimons h)
      hz).areEquivalentUpTo.mono (Set.singleton_subset_iff.2 (one_mem_changeConstants h))
  · exact hA.mono fun z hz => ⟨hz.1, hz.2, fun h => (h.false hι.some).elim⟩

omit [Fintype ι] in
/-- **The constants of changes of data are one** if every vertex has more `A` than `B`, as in BF
theory.  In split Chern–Simons theory with components one vertex has three `B`. -/
theorem eq_one_of_hasMoreA (h : IsBFOrSplitChernSimons V S C) (hV : HasMoreA (V P).field)
    {z : LaurentSeries ℂ} (hz : z ∈ changeConstants ι C) : z = 1 := by
  cases h with
  | bf hn b htr => exact eq_one_of_mem_signConstants hz.1 hz.2.1
  | splitChernSimons B e hB he htr =>
    refine hz.2.2 ⟨fun i => ?_⟩
    have h : vertexExcess ![Sum.inr i, Sum.inr i, Sum.inr i] = -3 :=
      (Fin.sum_univ_three (M := ℤ) _).trans rfl
    exact absurd ((hV (Sum.inr i, Sum.inr i, Sum.inr i)).trans_eq h) (by norm_num)

/-- **Constants are one on manifolds with boundary**: in split Chern–Simons theory they are changes
of data there. -/
theorem areEquivalentUpTo_of_changeConstants (h : IsBFOrSplitChernSimons V S C) {η : P.PairForm n}
    {Z : Set (LaurentSeries ℂ)}
    (hZ : ∀ z ∈ changeConstants ι C, (Nonempty P.N → z = 1) → z ∈ Z)
    (hA : AreEquivalentUpTo (V P) η W' (changeConstants ι C) φ ψ) :
    AreEquivalentUpTo (V P) η W' Z φ ψ := by
  by_cases hV : HasMoreA (V P).field
  · exact hA.mono fun z hz => hZ z hz fun _ => eq_one_of_hasMoreA h hV hz
  by_cases hN : Nonempty P.N
  · refine hA.constantTerm hV (ne_zero_of_isBFOrSplitChernSimons h)
      (three_le_arity_of_isBFOrSplitChernSimons h P)
      (hasBoundedWords_of_isBFOrSplitChernSimons h P _) fun z hz => ?_
    rw [hz.1.2.1, map_one]
    exact hZ 1 (one_mem_changeConstants h) fun _ => rfl
  · exact hA.mono fun z hz => hZ z hz fun h => (hN h).elim

end Constants

end StatementNotions.BVBFV
