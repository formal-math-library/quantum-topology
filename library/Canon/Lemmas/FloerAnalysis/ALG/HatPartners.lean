/-
Equivalence of two hat complexes with partners for every choice of levels.
-/
import Canon.FloerAnalysis.HatComplex

/-!
# Partners for every choice of levels

The proofs of invariance give more than the equivalence of the filtered complexes for some
levels: the unfiltered complexes are equivalent and, if either set of points filters, then so
does the other and every choice of levels on one side has a partner on the other.  This form
composes without shifts of levels, so the proofs carry it; it gives the equivalences of
`FloerAnalysis.AreEquivalentForGenericPaths` without points and, where a set filters, with them.

## Main results

* `FloerAnalysis.AreHatEquivalent.areEquivalent`, `.areEquivalent_empty`: both equivalences.
* `FloerAnalysis.AreHatEquivalentForGenericPaths.invariance`: the same for generic paths.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- If `z` filters the hat complex of `D`, then so does `z'` that of `D'`, levels exist, and each
of them has a partner among the levels of `z'` on `D'` for which the two filtered hat complexes are
equivalent. -/
def HasFilteredPartners (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (D' : PointedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) : Prop :=
  D.VanishesOnPeriodic z →
    D'.VanishesOnPeriodic z' ∧ (∃ A : D.Generator → ℤ, D.IsLevel z A) ∧
      ∀ A : D.Generator → ℤ, D.IsLevel z A →
        ∃ A' : D'.Generator → ℤ, D'.IsLevel z' A' ∧
          AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference A
            (D'.hatDifferential J') D'.HasDegreeDifference A'

/-- The unfiltered hat complexes are equivalent, and each choice of levels on either side has a
partner on the other whenever the points there filter. -/
def AreHatEquivalent (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface) (D' : PointedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) : Prop :=
  AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference (fun _ => (0 : ℤ))
      (D'.hatDifferential J') D'.HasDegreeDifference (fun _ => (0 : ℤ)) ∧
    HasFilteredPartners D J z D' J' z' ∧ HasFilteredPartners D' J' z' D J z

/-- Paths of a generic set on each side give complexes equivalent with partners for all levels. -/
def AreHatEquivalentForGenericPaths {D D' : PointedDiagram} (data : AnalyticData D)
    (z : Finset D.Surface) (data' : AnalyticData D') (z' : Finset D'.Surface) : Prop :=
  ∃ (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (P' : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop),
    data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → AreHatEquivalent D J z D' J' z'

variable {D D' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface}

/-- Without points the two complexes are equivalent. -/
theorem AreHatEquivalent.areEquivalent_empty (h : AreHatEquivalent D J z D' J' z') :
    AreEquivalent D J ∅ D' J' ∅ :=
  ⟨fun _ _ => Finset.sum_empty, fun _ _ => Finset.sum_empty, fun _ => 0, fun _ => 0,
    fun _ _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp, h.1⟩

/-- If either set filters, the filtered complexes are equivalent. -/
theorem AreHatEquivalent.areEquivalent (h : AreHatEquivalent D J z D' J' z')
    (hz : D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z') :
    AreEquivalent D J z D' J' z' := by
  have hv : D.VanishesOnPeriodic z := hz.elim id fun hz' => (h.2.2 hz').1
  obtain ⟨hv', ⟨A, hA⟩, hall⟩ := h.2.1 hv
  obtain ⟨A', hA', he⟩ := hall A hA
  exact ⟨hv, hv', A, A', hA, hA', he⟩

/-- For generic paths the complexes are equivalent without points and, if either set filters,
with them. -/
theorem AreHatEquivalentForGenericPaths.invariance {data : AnalyticData D}
    {data' : AnalyticData D'} (h : AreHatEquivalentForGenericPaths data z data' z') :
    AreEquivalentForGenericPaths data ∅ data' ∅ ∧
      (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
        AreEquivalentForGenericPaths data z data' z') := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  exact ⟨⟨P, P', hP, hP', fun J J' hJ hJ' => (he J J' hJ hJ').areEquivalent_empty⟩,
    fun hz => ⟨P, P', hP, hP', fun J J' hJ hJ' => (he J J' hJ hJ').areEquivalent hz⟩⟩

end FloerAnalysis
