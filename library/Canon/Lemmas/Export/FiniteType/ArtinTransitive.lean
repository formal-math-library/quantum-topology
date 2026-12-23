import Canon.Braid.ArtinEndomorphism
import Canon.Braid.Basic

/-!
# Artin's action moves the last generator to every generator

For a representation of the braid group by automorphisms of the free group that sends the
generators to Artin's endomorphisms, a product `σ i ⋯ σ (n - 2)` carries the last free generator
exactly to the generator `x_i`.

## Main results

* `Export.exists_artin_apply_of_last`: every generator is reached.
-/

namespace Export

open Braid

variable {n : ℕ}

/-- Artin's endomorphism of a letter sends the right one of its two generators to the left one. -/
theorem artinEndomorphism_of_right (j : Fin (n - 1)) :
    artinEndomorphism j (FreeGroup.of (⟨j + 1, by omega⟩ : Fin n)) =
      FreeGroup.of (⟨j, by omega⟩ : Fin n) := by
  simp [artinEndomorphism, FreeGroup.artinHom, FreeGroup.artinFun, Fin.ext_iff]

/-- Every generator is the image of the last one under some braid. -/
theorem exists_artin_apply_of_last {ρ : BraidGroup n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ j x, ρ (BraidGroup.σ j) x = artinEndomorphism j x) {l : Fin n} (hl : l.val + 1 = n)
    (i : Fin n) : ∃ β, ρ β (FreeGroup.of l) = FreeGroup.of i := by
  suffices key : ∀ d (i : Fin n), i.val + d = l.val →
      ∃ β, ρ β (FreeGroup.of l) = FreeGroup.of i from key (l - i) i (by omega)
  intro d
  induction d with
  | zero => exact fun i hi => ⟨1, by rw [show i = l from Fin.ext (by simpa using hi)]; simp⟩
  | succ d ih =>
    intro i hi
    obtain ⟨β, hβ⟩ := ih ⟨i + 1, by omega⟩ (by dsimp only; omega)
    refine ⟨BraidGroup.σ (⟨i, by omega⟩ : Fin (n - 1)) * β, ?_⟩
    rw [map_mul, MulAut.mul_apply, hβ, hρ]
    exact artinEndomorphism_of_right _

end Export
