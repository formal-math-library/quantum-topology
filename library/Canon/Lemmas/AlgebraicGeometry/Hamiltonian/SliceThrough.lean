/-
The Kostant slices through a principal nilpotent element.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.InvariantForm
import Canon.Lemmas.StatementNotions.RegularSlice.Conjugate

/-!
# Kostant slices through a given element

The Slodowy slice of a principal `𝔰𝔩₂`-triple `(e, h, f)` contains no principal nilpotent element
but `e`.  So the Kostant slices that contain a given principal nilpotent element are the Slodowy
slices at this element, whichever invariant form identifies `𝔤` with `𝔤*`.

## Main results

* `ComplexAlgebraicGroup.IsPrincipalSl2Triple.eq_of_mem_slodowySlice`: the only such element.
* `ComplexAlgebraicGroup.isKostantSlice_and_mem_iff`: the slices through a given element.
-/

open HopfAlgebra Module WithConv

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup} [LieAlgebra.IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f e' h' f' : G.LieAlg}

/-- **A Slodowy slice contains one principal nilpotent element alone**, that of its triple. -/
theorem IsPrincipalSl2Triple.eq_of_mem_slodowySlice (t : IsPrincipalSl2Triple e h f)
    (t' : IsPrincipalSl2Triple e' h' f') (he : e' ∈ slodowySlice t.1) : e' = e := by
  obtain ⟨a, ha, -⟩ := StatementNotions.exists_adjoint_eq_of_isPrincipalSl2Triple t t'
  have h1 := FurtherTheory.KostantSection.eq_of_adjoint_eq t.1 t.2 (s := 0) (s' := e' - e)
    (lie_zero f) ((mem_slodowySlice t.1).1 he) (g := toConv a) (by
      rw [add_zero, add_sub_cancel]
      exact ha)
  exact (sub_eq_zero.1 h1.symm)

/-- **The Kostant slices through a principal nilpotent element** `e` are the Slodowy slices
`e + 𝔤^f` at this element, read in `𝔤*` by any nondegenerate invariant form. -/
theorem isKostantSlice_and_mem_iff {β : G.LieAlg →ₗ[ℂ] Dual ℂ G.LieAlg}
    (hβ : Function.Injective β) (hinv : ∀ x y z, β ⁅x, y⁆ z = β x ⁅y, z⁆)
    (t : IsPrincipalSl2Triple e h f) {S : Set (Dual ℂ G.LieAlg)} :
    IsKostantSlice S ∧ β e ∈ S ↔ ∃ (h' f' : G.LieAlg) (t' : IsPrincipalSl2Triple e h' f'),
      S = β '' slodowySlice t'.1 := by
  rw [isKostantSlice_iff_exists_image hβ hinv]
  constructor
  · rintro ⟨⟨e', h', f', t', rfl⟩, hS⟩
    obtain rfl := t'.eq_of_mem_slodowySlice t ((hβ.mem_set_image).1 hS)
    exact ⟨h', f', t', rfl⟩
  · rintro ⟨h', f', t', rfl⟩
    exact ⟨⟨e, h', f', t', rfl⟩, Set.mem_image_of_mem _ ((mem_slodowySlice _).2 (by simp))⟩

end ComplexAlgebraicGroup
