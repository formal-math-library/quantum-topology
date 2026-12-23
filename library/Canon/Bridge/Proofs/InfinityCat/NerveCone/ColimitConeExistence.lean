import Canon.Bridge.Proofs.InfinityCat.NerveCone.CylinderBridge

/-!
# Colimit cones from colimit cocones

A diagram on the nerve of a category in a quasicategory with a colimit cocone has a colimit cone
over the point (Lurie, *Higher topos theory*, Proposition 4.2.1.2).

## Main results

* `InfinityCat.NerveCone.exists_isColimitOver_of_isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K] {C : SSet.{u}}

/-- **A diagram with a colimit has a colimit cone over the point.** -/
theorem exists_isColimitOver_of_isColimitCocone [Quasicategory C] (h : nerve K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) (hh : IsColimitCocone h x) :
    ∃ F, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = ι₀ ≫ h ∧
      IsColimitOver (terminal.from C) F := by
  obtain ⟨F, hF, hapex, hmap⟩ := exists_cone.{0, u} h x hh.1
  refine ⟨F, hF, isColimitOver_of_isColimitCocone.{0, u} terminalIsTerminal _ ?_⟩
  have h' := hmap (𝟙 C) (by rw [Category.comp_id]; exact hh)
  rw [Category.comp_id] at h'
  rw [hapex]
  exact h'

end InfinityCat.NerveCone
