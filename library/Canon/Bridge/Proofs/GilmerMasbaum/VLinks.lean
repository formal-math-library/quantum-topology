/-
The span of the links with components coloured by powers of `v` in the standard handlebody.
-/
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# Links coloured by powers of `v` in the standard handlebody

With `h = 1 - A²` the colour `v` is `h⁻¹ (z + 2)`.  The span over a subring `O` of the classes of
links in the standard handlebody with a power of `v` threaded on each component is the lattice of
Gilmer and Masbaum in the state space of the handlebody.

## Main definitions

* `Canon.BHMVPlanar.vColour A`: the polynomial `v`;
* `Canon.BHMVPlanar.vLinkVectors A g`: the classes of links coloured by powers of `v`;
* `Canon.BHMVPlanar.vLattice O A g`: their span over `O`.
-/

noncomputable section

open Polynomial
open scoped Manifold

namespace Canon.BHMVPlanar

/-- The colour `v = h⁻¹ (z + 2)`, with `h = 1 - A²`. -/
def vColour (A : ℂˣ) : ℂ[X] :=
  C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)

/-- The vectors of the links of the standard handlebody with a power of `v` on each component. -/
def vLinkVectors (A : ℂˣ) (g : ℕ) : Set (bhmvStateSpace ℂ A [g]) :=
  {v | ∃ (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (j : Fin L.numComponents → ℕ),
    v = Submodule.mkQ _
      (SkeinModule.threadEach (standardHandlebodyOrientation [g]) A L fun c => vColour A ^ j c)}

/-- The span over the subring `O` of the links coloured by powers of `v`. -/
def vLattice (O : Subring ℂ) (A : ℂˣ) (g : ℕ) : Submodule O (bhmvStateSpace ℂ A [g]) :=
  Submodule.span O (vLinkVectors A g)

/-- A link coloured by powers of `v` lies in the span. -/
theorem threadEach_mem_vLattice (O : Subring ℂ) (A : ℂˣ) {g : ℕ}
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (j : Fin L.numComponents → ℕ) :
    (Submodule.mkQ _ (SkeinModule.threadEach (standardHandlebodyOrientation [g]) A L
      fun c => vColour A ^ j c) : bhmvStateSpace ℂ A [g]) ∈ vLattice O A g :=
  Submodule.subset_span ⟨L, j, rfl⟩

/-- `z + 2 = h v` when `A² ≠ 1`. -/
theorem X_add_two_eq_mul_vColour {A : ℂˣ} (h : (A : ℂ) ^ 2 ≠ 1) :
    (X : ℂ[X]) + C 2 = C (1 - (A : ℂ) ^ 2) * vColour A := by
  rw [vColour, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm h)), C_1, one_mul]

end Canon.BHMVPlanar

end
