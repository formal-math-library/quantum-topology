/-
The homotopy colimit over `2^0_+` of the extension of a diagram on the cube `2^0`.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.HomotopyCoherent.HocolimPoint

/-!
# The realisation of a diagram on the cube of dimension zero

The cube `2^0` has one vertex, and the category `2^0_+` has this vertex and the further
object `∗`, with identity morphisms only. The homotopy colimit of the extension of a diagram
on `2^0` is therefore the space of the diagram at the vertex.

## Main results

* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_zero`: the space at the vertex is
  homeomorphic to the homotopy colimit of the extended diagram, by the inclusion.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

/-- The cube of dimension zero has one vertex. -/
theorem eq_of_cube_zero (v w : Cube 0) : w = v := by
  obtain ⟨w⟩ := w
  obtain ⟨v⟩ := v
  exact congrArg Cube.mk (funext fun i => i.elim0)

/-- For `n = 0` the homotopy colimit of the extension to `2^0_+` of a homotopy coherent
diagram on the cube `2^0` is the space of the diagram at the vertex of the cube: the
inclusion of that space is a homeomorphism onto the homotopy colimit, and it preserves the
base points. -/
theorem exists_homeomorph_hocolim_extend_zero {X : Cube 0 → Type w}
    [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v} (G : HomotopyCoherentDiagram X base)
    (v : Cube 0) :
    ∃ e : X v ≃ₜ (Hocolim (extend G)).right, e (base v) = (Hocolim (extend G)).pt ∧
      ∀ a : X v, e a = Hocolim.mk (extend G)
        (Quiver.Path.nil : Quiver.Path (vertex v) (vertex v)) (fun j => j.elim0) a := by
  have hx₀ : ∀ {y : CubePlus 0} (f : vertex v ⟶ y), ∃ h : vertex v = y, f = eqToHom h := by
    intro y f
    cases y with
    | vertex w =>
      obtain rfl := eq_of_cube_zero v w
      exact ⟨rfl, rfl⟩
    | star => exact absurd (eq_of_cube_zero _ _).symm f.down.down
  have hX : ∀ c : CubePlus 0, c ≠ vertex v → Subsingleton (Space X c) := by
    intro c hc
    cases c with
    | vertex w => exact absurd (congrArg vertex (eq_of_cube_zero v w)) hc
    | star => exact inferInstanceAs (Subsingleton PUnit)
  exact Hocolim.exists_homeomorph_of_forall_eqToHom (extend G) hx₀ hX

end CubePlus

end Burnside
