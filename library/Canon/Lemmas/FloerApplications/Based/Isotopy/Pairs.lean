/-
Partners of hat groups from single pairs of paths.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups

/-!
# Partners from pairs of paths

A diagram that has the same hat groups as itself lets each system be carried to any data with a
generic choice of path.  So two such diagrams have partners as soon as, for one choice of data,
each system of the second has one of the first, chosen before the paths, such that every two
generic sets of paths contain a pair with isomorphic groups.

## Main results

* `FarFloer.Based.hasHatPartners_of_pairs`: partners from pairs.
* `FarFloer.Based.hasHatPartners_of_mapPairs`: from pairs with a chain map bijective in homology.
* `FarFloer.Based.hasSameHatGroups_of_mapPairs`: both directions from one family of maps.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Based

variable {P Q : BasedDiagram} (hP : HasSameHatGroups P P) (hQ : HasSameHatGroups Q Q)

include hP hQ in
/-- **Partners from pairs.**  Each system of the second diagram for fixed data has one of the
first, chosen before the paths, with isomorphic groups at some pair of paths in any two generic
sets; then there are partners for all data. -/
theorem hasHatPartners_of_pairs (A : AnalyticData P) (A' : AnalyticData Q)
    (h : ∀ o' : Systems A', ∃ o : Systems A, ∀ Good Good', A.HoldsForGenericPath Good →
      A'.HoldsForGenericPath Good' →
        ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroup o' J' ≃+ hatGroup o J)) :
    HasHatPartners P Q := fun B B' u' => by
  obtain ⟨o', hu'⟩ := hQ.1 A' B' u'
  obtain ⟨o, ho⟩ := h o'
  obtain ⟨u, hu⟩ := hP.1 B A o
  refine ⟨u, NearlySymmetricData.HoldsForGenericPath.mono hu' fun K' hK' => ?_⟩
  obtain ⟨J, J', hJ, ⟨e'⟩, ⟨f⟩⟩ := ho _ _ hu hK'
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ fun K ⟨e⟩ => ⟨(e'.trans f).trans e⟩

/-- Some system of `P` for each of `Q`, chosen before the paths, has for some pair of paths in
any two generic sets a chain map from the complex of the second that is bijective in homology. -/
def HasMapPairs (A : AnalyticData P) (A' : AnalyticData Q) (o : Systems A) (o' : Systems A') :
    Prop :=
  ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
    ∃ J J', Good J ∧ Good' J' ∧
      ∃ F : (↥(univ : Set Q.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set P.Generator) →₀ ℤ),
        F ∘ₗ hatSigned o' J' = hatSigned o J ∘ₗ F ∧
        (∀ a, hatSigned o' J' a = 0 → F a ∈ LinearMap.range (hatSigned o J) →
          a ∈ LinearMap.range (hatSigned o' J')) ∧
        ∀ b, hatSigned o J b = 0 → ∃ a, hatSigned o' J' a = 0 ∧
          b - F a ∈ LinearMap.range (hatSigned o J)

/-- The two groups at a pair with a chain map bijective in homology are isomorphic. -/
theorem HasMapPairs.exists_iso {A : AnalyticData P} {A' : AnalyticData Q} {o : Systems A}
    {o' : Systems A'} (h : HasMapPairs A A' o o') {Good Good'}
    (hG : A.HoldsForGenericPath Good) (hG' : A'.HoldsForGenericPath Good') :
    ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroup o' J' ≃+ hatGroup o J) := by
  obtain ⟨J, J', hJ, hJ', F, hF, hi, hs⟩ := h Good Good' hG hG'
  exact ⟨J, J', hJ, hJ',
    ⟨(Signs.nonempty_linearEquiv_of_bijective_homology hF hi hs).some.toAddEquiv⟩⟩

include hP hQ in
/-- **Partners from maps at pairs.** -/
theorem hasHatPartners_of_mapPairs (A : AnalyticData P) (A' : AnalyticData Q)
    (h : ∀ o' : Systems A', ∃ o : Systems A, HasMapPairs A A' o o') : HasHatPartners P Q :=
  hasHatPartners_of_pairs hP hQ A A' fun o' =>
    let ⟨o, ho⟩ := h o'
    ⟨o, fun _ _ hG hG' => ho.exists_iso hG hG'⟩

include hP hQ in
/-- **Both directions**, when the systems of either diagram have ones of the other. -/
theorem hasSameHatGroups_of_mapPairs (A : AnalyticData P) (A' : AnalyticData Q)
    (h : ∀ o' : Systems A', ∃ o : Systems A, HasMapPairs A A' o o')
    (h' : ∀ o : Systems A, ∃ o' : Systems A', HasMapPairs A A' o o') : HasSameHatGroups P Q :=
  ⟨hasHatPartners_of_mapPairs hP hQ A A' h, hasHatPartners_of_pairs hQ hP A' A fun o =>
    let ⟨o', ho⟩ := h' o
    ⟨o', fun _ _ hG' hG =>
      let ⟨J, J', hJ, hJ', ⟨e⟩⟩ := ho.exists_iso hG hG'
      ⟨J', J, hJ', hJ, ⟨e.symm⟩⟩⟩⟩

end FarFloer.Based

end
