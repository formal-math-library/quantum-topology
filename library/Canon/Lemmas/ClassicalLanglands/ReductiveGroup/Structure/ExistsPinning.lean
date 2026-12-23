/-
Every connected reductive group has a pinning.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic

/-!
# Every connected reductive group has a pinning

A maximal torus is its own centraliser on Lie algebras, so it has a root decomposition; any base
of the root datum gives a pinning.

## Main results

* `HopfAlgebra.IsReductive.exists_pinning`: the pinning.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A connected reductive group over an algebraically closed field of characteristic zero has a
pinning. -/
theorem IsReductive.exists_pinning (hH : IsReductive k H) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X),
      Nonempty (Pinning k H X) := by
  have := hH.1
  obtain ⟨X, hX, hfree, hfin, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  obtain ⟨b, -⟩ := RootPairing.exists_base_isPos_of_closed (P := R) (S := ∅) (by simp) (by simp)
  exact ⟨X, hX, hfree, hfin, ⟨F.toPinning hmax b⟩⟩

end HopfAlgebra
