import Canon.AlgebraicGeometry.Adic.StablyUniform
import Canon.AlgebraicGeometry.Adic.StructurePresheaf.Sanity
import Canon.Lemmas.HuberRing.RationalCompletion
import Canon.Lemmas.HuberRing.DualNumberField
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.DualNumber

/-!
# Tests for stably uniform Huber pairs

Every complete nonarchimedean field gives stably uniform pairs, the dual numbers over one give
pairs that are not, and a stably uniform pair has a uniform ring.
-/

namespace HuberPair.StablyUniformSanity

universe u

/-- A complete nonarchimedean field with any ring of integral elements is stably uniform: every
completed rational localisation is the field again or the zero ring. -/
theorem isStablyUniform_field (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAnalyticHuberRing K] (P : HuberPair K) : P.IsStablyUniform := by
  intro p
  refine Spa.isUniformHuberRing_rationalCompletion NonarchimedeanField.isUniformHuberRing
    NonarchimedeanField.isPowerBounded_or_exists_isTopologicallyNilpotent p.T ?_
  by_cases hs : p.s = 0
  · exact Or.inr (hs ▸ IsNilpotent.zero)
  · exact Or.inl (isUnit_iff_ne_zero.2 hs)

/-- The pair `(ℚ₂, ℤ₂)` is stably uniform. -/
theorem isStablyUniform_padic :
    letI : IsAnalyticHuberRing ℚ_[2] :=
      IsTateRing.isAnalyticHuberRing NonarchimedeanField.isTateRing
    (NonarchimedeanField.huberPair (K := ℚ_[2])).IsStablyUniform :=
  letI : IsAnalyticHuberRing ℚ_[2] :=
      IsTateRing.isAnalyticHuberRing NonarchimedeanField.isTateRing
  isStablyUniform_field ℚ_[2] _

/-- Stable uniformity of `(ℚ₂, ℤ₂)` is not the triviality of discrete rings: the uniform ring of
sections over one of its rational subsets, the whole space, is not discrete. -/
theorem isStablyUniform_padic_and_exists_not_discrete :
    letI : IsAnalyticHuberRing ℚ_[2] :=
      IsTateRing.isAnalyticHuberRing NonarchimedeanField.isTateRing
    (NonarchimedeanField.huberPair (K := ℚ_[2])).IsStablyUniform ∧
      ∃ p : Spa.RationalPresentation ℚ_[2],
        IsUniformHuberRing p.CompletedRing ∧ ¬ DiscreteTopology p.CompletedRing := by
  let : IsAnalyticHuberRing ℚ_[2] :=
    IsTateRing.isAnalyticHuberRing NonarchimedeanField.isTateRing
  have h := isStablyUniform_padic
  have : NonarchimedeanRing ℚ_[2] :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  obtain ⟨e, he, he', -⟩ := Spa.RationalPresentation.exists_ringEquiv_completedRing_one ℚ_[2]
  refine ⟨h, Spa.RationalPresentation.one ℚ_[2], h _, fun hd => ?_⟩
  have : DiscreteTopology ℚ_[2] := DiscreteTopology.of_continuous_injective he' e.symm.injective
  exact not_isOpen_singleton (0 : ℚ_[2]) (isOpen_discrete _)

/-- The ring of a stably uniform pair is uniform: it is the ring of sections over the rational
subset `U(1/1)`, the whole space. -/
theorem isUniformHuberRing_of_isStablyUniform {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]
    [IsAnalyticHuberRing A] (P : HuberPair A) (h : P.IsStablyUniform) :
    IsUniformHuberRing A := by
  obtain ⟨e, he, he', -⟩ := Spa.RationalPresentation.exists_ringEquiv_completedRing_one A
  exact e.isUniformHuberRing he he' (h _)

/-- The complete analytic pair of the dual numbers over a complete nonarchimedean field is not
stably uniform: already the ring of the whole space has an unbounded set of power-bounded
elements, the multiples of `ε`. -/
theorem not_isStablyUniform_dualNumber (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAnalyticHuberRing (DualNumber K)]
    (P : HuberPair (DualNumber K)) : ¬ P.IsStablyUniform := by
  intro h
  have : NonarchimedeanRing (DualNumber K) :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨G, hG, hGU⟩ := DualNumberField.isHuberRing.exists_addSubgroup_subset hU
        exact ⟨⟨G, hG⟩, hGU⟩ }
  exact DualNumberField.not_isUniformHuberRing (isUniformHuberRing_of_isStablyUniform P h)

/-- The pair `(ℚ₂[ε], ℚ₂[ε]°)` is not stably uniform. -/
theorem not_isStablyUniform_dualNumber_padic :
    letI : IsAnalyticHuberRing (DualNumber ℚ_[2]) :=
      IsTateRing.isAnalyticHuberRing DualNumberField.isTateRing
    ¬ (DualNumberField.huberPair (K := ℚ_[2])).IsStablyUniform :=
  letI : IsAnalyticHuberRing (DualNumber ℚ_[2]) :=
      IsTateRing.isAnalyticHuberRing DualNumberField.isTateRing
  not_isStablyUniform_dualNumber ℚ_[2] _

end HuberPair.StablyUniformSanity
