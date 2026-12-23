/-
The weights of the three-torus of a toric Calabi-Yau threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant

/-!
# The weights of the three-torus

## Main results

* `GromovWitten.ToricTriangulation.torusWeight_eq`: the weights as linear forms.
* `GromovWitten.ToricTriangulation.map_tangentWeight`: the torus that fixes the volume form.
-/

noncomputable section

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The weights as linear forms. -/
theorem torusWeight_eq {K : Type*} [CommRing K] (u : Fin 3 → K) (σ : Fin X.numTriangles)
    (i : Fin 3) : X.torusWeight u σ i =
      ((X.vertex σ (i + 1) - X.vertex σ i).1 : K) * u 1 -
        ((X.vertex σ (i + 1) - X.vertex σ i).2 : K) * u 0 +
          (planeDet (X.vertex σ i) (X.vertex σ (i + 1)) : K) * u 2 := by
  simp [torusWeight, Matrix.det_fin_three, planeDet]
  ring

/-- The torus that fixes the volume form has the parameters `(s₁, s₂, 0)`. -/
theorem map_tangentWeight {K : Type*} [CommRing K] (φ : EquivariantField →+* K)
    (σ : Fin X.numTriangles) (i : Fin 3) : φ (X.tangentWeight σ i) =
      X.torusWeight (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) σ i := by
  simp [torusWeight_eq, tangentWeight]

end GromovWitten.ToricTriangulation
