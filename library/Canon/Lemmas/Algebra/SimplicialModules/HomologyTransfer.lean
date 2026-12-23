import Canon.Lemmas.Algebra.SimplicialModules.Cone

/-!
# Bijectivity on homology in commutative squares

In a commutative square with bijective columns one row is bijective on homology when the other is.

## Main results

* `SimplicialDifferential.IsHomologyEquiv.of_square`.
-/

universe u

namespace SimplicialDifferential

variable {U V U' V' : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup U']
  [AddCommGroup V'] {DU : U →+ U} {DV : V →+ V} {DU' : U' →+ U'} {DV' : V' →+ V'}
  {F : U →+ U'} {F' : V →+ V'} {G : U →+ V} {G' : U' →+ V'}

/-- **Transfer along a square with bijective columns.** -/
theorem IsHomologyEquiv.of_square (hF : Function.Bijective F) (hF' : Function.Bijective F')
    (hFD : ∀ x, F (DU x) = DU' (F x)) (hFD' : ∀ x, F' (DV x) = DV' (F' x))
    (hsq : ∀ x, G' (F x) = F' (G x)) (h : IsHomologyEquiv DU DV G) :
    IsHomologyEquiv DU' DV' G' := by
  refine ⟨fun y' hy' => ?_, fun x' hx' ⟨z', hz'⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := hF'.2 y'
    obtain ⟨x, hx, z, hz⟩ := h.1 y (hF'.1 (by rw [hFD', hy', map_zero]))
    refine ⟨F x, by rw [← hFD, hx, map_zero], F' z, ?_⟩
    rw [← hFD', hz, map_sub, hsq]
  · obtain ⟨x, rfl⟩ := hF.2 x'
    obtain ⟨z, rfl⟩ := hF'.2 z'
    obtain ⟨w, hw⟩ := h.2 x (hF.1 (by rw [hFD, hx', map_zero]))
      ⟨z, hF'.1 (by rw [hFD', hz', hsq])⟩
    exact ⟨F w, by rw [← hFD, hw]⟩

end SimplicialDifferential
