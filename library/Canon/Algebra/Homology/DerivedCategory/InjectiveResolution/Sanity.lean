import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.Algebra.Homology.DerivedCategory.InjectiveResolution

universe v u

open CategoryTheory Limits HomologicalComplex ZeroObject

namespace InjectiveResolutionSanity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Reading of the field `isStrictlyGE`: the resolving complex vanishes in low degrees. -/
theorem exists_isZero_X {K : CochainComplex C ℤ} (R : CochainComplex.InjectiveResolution K) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → IsZero (R.I.X i) := by
  obtain ⟨a, ha⟩ := R.isStrictlyGE
  exact ⟨a, fun i hi => R.I.isZero_of_isStrictlyGE a i hi⟩

/-- Reading of the field `source_isGE`: the resolved complex is exact in low degrees. -/
theorem exists_exactAt_source {K : CochainComplex C ℤ}
    (R : CochainComplex.InjectiveResolution K) : ∃ a : ℤ, ∀ i : ℤ, i < a → K.ExactAt i := by
  obtain ⟨a, ha⟩ := R.source_isGE
  exact ⟨a, fun i hi => K.exactAt_of_isGE a i hi⟩

/-- AUTOMATIC CLAUSE, recorded: read cohomologically, a bound on the resolving complex follows
from the bound on `K` through the quasi-isomorphism. This is why the field on `I` is the
componentwise bound. -/
theorem exists_exactAt_resolution {K : CochainComplex C ℤ}
    (R : CochainComplex.InjectiveResolution K) : ∃ a : ℤ, ∀ i : ℤ, i < a → R.I.ExactAt i := by
  obtain ⟨a, ha⟩ := R.source_isGE
  exact ⟨a, fun i hi => (exactAt_iff_of_quasiIsoAt R.ι i).1
    (K.exactAt_of_isGE a i hi)⟩

theorem exists_isGE_of_bounded (K : CochainComplex C ℤ) (h : CochainComplex.bounded C K) :
    ∃ a : ℤ, K.IsGE a := by
  obtain ⟨a, b, ha, hb⟩ := h
  exact ⟨a, inferInstance⟩

/-- Joint check: a resolution of a bounded complex has both of its complexes vanishing, or
exact, below one common degree. -/
theorem exists_common_bound {K : CochainComplex C ℤ} (h : CochainComplex.bounded C K)
    (R : CochainComplex.InjectiveResolution K) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → IsZero (K.X i) ∧ IsZero (R.I.X i) := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, hc⟩ := R.isStrictlyGE
  refine ⟨min a c, fun i hi => ⟨K.isZero_of_isStrictlyGE a i (lt_of_lt_of_le hi (min_le_left a c)),
    R.I.isZero_of_isStrictlyGE c i (lt_of_lt_of_le hi (min_le_right a c))⟩⟩

/-- Degenerate: the zero complex is resolved by itself. -/
noncomputable def zeroResolution : CochainComplex.InjectiveResolution (0 : CochainComplex C ℤ) where
  I := 0
  ι := 0
  quasiIso := by
    have h : (0 : (0 : CochainComplex C ℤ) ⟶ 0) = 𝟙 0 := (isZero_zero _).eq_of_src _ _
    rw [h]
    infer_instance
  injective n := by
    have hz : IsZero ((0 : CochainComplex C ℤ).X n) :=
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)
    exact Injective.of_iso hz.isoZero.symm Injective.zero_injective
  source_isGE := ⟨0, by
    rw [CochainComplex.isGE_iff]
    intro i _
    exact ShortComplex.exact_of_isZero_X₂ _
      ((HomologicalComplex.eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _))⟩
  isStrictlyGE := ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i _
    exact (HomologicalComplex.eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)⟩

end InjectiveResolutionSanity

#print axioms InjectiveResolutionSanity.exists_isZero_X
#print axioms InjectiveResolutionSanity.exists_exactAt_source
#print axioms InjectiveResolutionSanity.exists_exactAt_resolution
#print axioms InjectiveResolutionSanity.exists_isGE_of_bounded
#print axioms InjectiveResolutionSanity.exists_common_bound
#print axioms InjectiveResolutionSanity.zeroResolution
