/-
The sheets of the legs of a gadget.
-/
import Canon.Lemmas.CassonGordon.Gadget.Centre

/-!
# The sheets of the legs of a gadget

For an element of the group the plane of a leg maps to the gadget by the class map of that sheet;
the map is a local homeomorphism whose fibres are the orbits of the kernel of the character.

## Main definitions and results

* `CassonGordon.Gadget.legMap`, `CassonGordon.Gadget.legMap_eq_iff`,
  `CassonGordon.Gadget.isLocalHomeomorph_legMap`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon.Gadget

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  (Γ : Gadget K W)

/-- A sheet of a leg in the gadget. -/
def legMap (i : Fin 3) (g : G) : C((L i).Plane, W) :=
  ⟨Γ.leg i ∘ inducedClass (L i).char g,
    (Γ.isOpenEmbedding_leg i).continuous.comp (inducedClass (L i).char g).continuous⟩

/-- The fibres of a sheet are the orbits of the kernel of the character. -/
theorem legMap_eq_iff (i : Fin 3) (g : G) (v v' : (L i).Plane) :
    Γ.legMap i g v = Γ.legMap i g v' ↔ ∃ h ∈ (L i).char.ker, h • v' = v := by
  refine (Γ.isOpenEmbedding_leg i).injective.eq_iff.trans (inducedClass_eq_iff.trans ?_)
  refine exists_congr fun h => and_congr_left fun _ => ?_
  rw [MonoidHom.mem_ker, mul_eq_left, inv_eq_one]

/-- A sheet is a local homeomorphism. -/
theorem isLocalHomeomorph_legMap (i : Fin 3) (g : G) : IsLocalHomeomorph (Γ.legMap i g) :=
  (Γ.isLocalDiffeomorph_leg i g).isLocalHomeomorph

end CassonGordon.Gadget
