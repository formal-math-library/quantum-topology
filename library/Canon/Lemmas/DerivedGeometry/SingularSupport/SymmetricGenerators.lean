import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Generators of a symmetric algebra

A symmetric algebra is generated over the base by the image of any generating set of the module, so
that it is Noetherian when the module is finite over a Noetherian ring.

* `SymmetricAlgebra.adjoin_image_eq_top`: generation.
* `SymmetricAlgebra.isNoetherianRing_of_finite`: Noetherianity.
-/

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The images of generators of the module generate the symmetric algebra. -/
theorem adjoin_image_eq_top {s : Set M} (hs : Submodule.span R s = ⊤) :
    Algebra.adjoin R (ι R M '' s) = ⊤ := by
  refine top_unique fun x _ => ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | mul a b ha hb => exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | ι m =>
    have hm : m ∈ Submodule.span R s := hs ▸ Submodule.mem_top
    exact Algebra.span_le_adjoin R _ <| Submodule.map_span (ι R M) s ▸ ⟨m, hm, rfl⟩

/-- The symmetric algebra of a finite module over a Noetherian ring is Noetherian. -/
theorem isNoetherianRing_of_finite [IsNoetherianRing R] [Module.Finite R M] :
    IsNoetherianRing (SymmetricAlgebra R M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have : Algebra.FiniteType R (SymmetricAlgebra R M) :=
    ⟨⟨s.image (ι R M), by rw [Finset.coe_image]; exact adjoin_image_eq_top hs⟩⟩
  exact Algebra.FiniteType.isNoetherianRing R (SymmetricAlgebra R M)

end SymmetricAlgebra
