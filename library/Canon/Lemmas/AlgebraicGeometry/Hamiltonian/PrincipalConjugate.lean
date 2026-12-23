/-
The slices of the principal triples of a connected group are conjugate.
-/
import Canon.Lemmas.StatementNotions.RegularSlice.Conjugate

/-!
# The slices of two principal triples

The principal `sl₂`-triples in the Lie algebra of a connected semisimple group are conjugate, so the
adjoint action carries the Slodowy slice of one to that of another, and the coadjoint action does so
with the Kostant slices.

## Main results

* `ComplexAlgebraicGroup.exists_adjoint_image_slodowySlice`: the Slodowy slices.
* `ComplexAlgebraicGroup.exists_coadjoint_image_kostantSlice`: the Kostant slices.
-/

open HopfAlgebra LieAlgebra WithConv

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f e' h' f' : G.LieAlg}

/-- **The Slodowy slices of two principal triples are conjugate.** -/
theorem exists_adjoint_image_slodowySlice (t : IsPrincipalSl2Triple e h f)
    (t' : IsPrincipalSl2Triple e' h' f') : ∃ g : G.Point,
      PointDerivation.adjoint g '' slodowySlice t.1 = slodowySlice t'.1 := by
  obtain ⟨g, rfl, -, rfl⟩ := StatementNotions.exists_adjoint_eq_of_isPrincipalSl2Triple t t'
  let A := lieAdjointRepresentation ℂ G.functions
  have hA := A.apply_bijective (toConv g)
  have hmem (x) : A (toConv g) x ∈ slodowySlice t'.1 ↔ x ∈ slodowySlice t.1 := by
    show ⁅PointDerivation.adjoint g f, A (toConv g) x - A (toConv g) e⁆ = 0 ↔ ⁅f, x - e⁆ = 0
    rw [← map_sub]
    exact (Eq.congr_left (PointDerivation.adjoint_bracket g f (x - e)).symm).trans
      (map_eq_zero_iff (A (toConv g)) hA.1)
  refine ⟨g, Set.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hA.2 y
  exact (hA.1.mem_set_image (s := slodowySlice t.1)).trans (hmem x).symm

/-- **The Kostant slices of two principal triples are conjugate.** -/
theorem exists_coadjoint_image_kostantSlice (t : IsPrincipalSl2Triple e h f)
    (t' : IsPrincipalSl2Triple e' h' f') : ∃ a : G.Point,
      (fun ν ↦ ν ∘ₗ PointDerivation.adjoint a) '' kostantSlice t = kostantSlice t' :=
  (StatementNotions.exists_eq_coadjointImage ⟨inferInstance, e, h, f, t, rfl⟩
    ⟨inferInstance, e', h', f', t', rfl⟩).imp fun _ ↦ Eq.symm

end ComplexAlgebraicGroup
