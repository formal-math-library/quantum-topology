import Canon.ClarkMorrisonWalker.MovieClass
import Canon.Lemmas.ClarkMorrisonWalker.HomologyGrading

/-!
# The quantum grading on classes up to homotopy

A class with a homogeneous chain map moves the parts of the homology by the degree of that map.

## Main results

* `ClarkMorrisonWalker.IsHomogeneousClass.map_homologyPart_le`: the parts are moved by the degree.
-/

noncomputable section

open CategoryTheory

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
  {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ}

/-- A homogeneous class moves the parts by its degree. -/
theorem IsHomogeneousClass.map_homologyPart_le
    {Φ : (HomotopyCategory.quotient _ _).obj C ⟶ (HomotopyCategory.quotient _ _).obj C'}
    {n : ℤ} (hΦ : IsHomogeneousClass Φ s s' n) (r j : ℤ) :
    (homologyPart C s r j).map ((khHomologyFunctor R ω r).map Φ).hom ≤
      homologyPart C' s' r (j + n) := by
  obtain ⟨φ, rfl, hφ⟩ := hΦ
  exact hφ.map_homologyPart_le r j

end ClarkMorrisonWalker

end
