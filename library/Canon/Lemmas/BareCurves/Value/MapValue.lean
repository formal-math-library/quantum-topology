/-
Lemmas only: values of curves and additive maps.
-/
import Canon.Lemmas.BareCurves.Nodes

/-!
# Values of curves and additive maps

## Main result

* `BareCurves.IsCurveValue.map`: the image of a value of curves under an additive map is a value of
  curves.
-/

open Filter Manifold SkeinCount Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ℝ → EndoField E X} {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {V V' : Type*}
  [AddCommGroup V] [AddCommGroup V'] {T : ℝ × BareMap (range i) → V}

/-- The image of a value of curves under an additive map. -/
theorem IsCurveValue.map (h : IsCurveValue J i o T) (π : V →+ V') :
    IsCurveValue J i o fun q => π (T q) where
  clean t u hu hu' l hl hl' hc := (h.clean t u hu hu' l hl hl' hc).mono fun _ => congrArg π
  band t u w c hw hh hs := by
    obtain ⟨y, hy⟩ := h.band t u w c hw hh hs
    refine ⟨π y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨x, hx, hT⟩ := hy J₁ hJ₁ B
    refine ⟨π x, hx.mono fun _ => congrArg π, hT.mono fun s hs v e h1 h2 h3 => ?_⟩
    rw [hs v e h1 h2 h3, apply_ite π, map_add, Units.smul_def, Units.smul_def, map_zsmul]
  hole t u w c hw hh hs := by
    obtain ⟨y, hy⟩ := h.hole t u w c hw hh hs
    refine ⟨π y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨x, hx, hT⟩ := hy J₁ hJ₁ B
    refine ⟨π x, hx.mono fun _ => congrArg π, hT.mono fun s hs v e h1 h2 h3 => ?_⟩
    rw [hs v e h1 h2 h3, apply_ite π, map_add, Units.smul_def, Units.smul_def, map_zsmul]

end BareCurves
