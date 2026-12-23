/-
Renumbering cylinders do not depend on the inverse of the renaming.
-/
import Canon.Lemmas.DefectTQFT.Bord.CategoryLaws

/-!
# The inverse of a renaming

A renumbering cylinder reads its outgoing end through an inverse of the renaming `f`. Every function
that undoes `f` on the vertices gives an isomorphic cylinder.

## Main results

* `DefectTQFT.Prebordism.isoRelEnds_renumber`.
-/

universe u

namespace DefectTQFT.Prebordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {N N' : DefectObj D} {f g : ℕ → ℕ}

/-- **The choice in a renumbering cylinder is harmless**: the cylinder with its outgoing end read
through any function `g` that undoes `f` on the vertices is isomorphic to it, relative to the
ends. -/
theorem isoRelEnds_renumber (hf : Set.InjOn f N.complex.vertices)
    (hN : N'.complex = N.complex.map f) (hg : ∀ v ∈ N.complex.vertices, g (f v) = v) :
    (renumber N N' f).IsoRelEnds
      (.mk (prism N.complex) (fun v => 3 * v) fun w => 3 * g w + 2) := by
  refine isoRelEnds_of_eqOn (.renumber hf hN) rfl (fun _ _ => rfl) fun w hw => ?_
  rw [hN, vertices_map hf] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  show 3 * g (f v) + 2 = 3 * Function.invFunOn f N.complex.vertices (f v) + 2
  rw [hg v hv, hf.leftInvOn_invFunOn hv]

end DefectTQFT.Prebordism
