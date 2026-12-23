/-
The coordinates on the second homology of a 2-handlebody given by the cores of its handles.
-/
import Canon.Lasagna.Cable

/-!
# Handle coordinates

In a 2-handlebody every core of a handle, capped off in the 0-handle, is a 2-cycle.  These cycles
identify `H₂(W; ℤ)` with `ℤᵐ`.

## Main definitions

* `Lasagna.IsHandleCoordinates o g η T κ`: `κ : H₂(W; ℤ) ≅ ℤᵐ` is this identification for the
  handle maps `g`, `η` of `(W, o)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- `κ : H₂(W; ℤ) ≅ ℤᵐ` gives the **coordinates of the handle cores** of the 2-handlebody `W`
of `T`, exhibited by the handle maps `g` and `η`: for all numbers of copies `k⁺`, `k⁻` of the
cores directed like the components and against them there is a filling by these parallel cores
that has a class, and `κ` takes the class of every such filling to `k⁺ - k⁻`.  So the `i`-th core
capped off, directed like `Lᵢ`, is the `i`-th unit vector.

See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: the capped-off cores are the fillings by parallel cores, whose cones lie in the input ball; `k⁺` counts the copies directed like the component. -/
def IsHandleCoordinates (o : Manifold.Orientation I W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin m → ℂ × ℂ → W) (T : Knot.Tube L)
    (κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)) : Prop :=
  IsHandleMaps o T g η ∧ (∀ k : (Fin m → ℕ) × (Fin m → ℕ),
    ∃ F : Filling o (OrientedFramedLink.empty I W) (fun _ : Fin 1 => cable T k),
      IsCoreFilling g η T F ∧ ∃ x, F.HasClass x) ∧
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ))
    (F : Filling o (OrientedFramedLink.empty I W) (fun _ : Fin 1 => cable T k)) x,
    IsCoreFilling g η T F → F.HasClass x → κ x = fun i => (k.1 i : ℤ) - k.2 i

end Lasagna

end
