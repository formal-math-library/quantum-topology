/-
Maps that are near an operator with one more unknown and one more equation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.NearMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SingleNear

/-!
# Near maps with one more unknown

Sections over surfaces with a thin part are close to sections with a pole over other surfaces.  The
coefficient of the pole is one more unknown, and the thin part gives one more equation.

## Main definition

* `FloerAnalysis.Orientation.IsPinchedAt`: the maps of such sections.

This file contains definitions for lemmas only.
-/

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U' T' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- The map `D'` of other sections is near, up to `ε`, the operator `L` with one more unknown `x`, along
the vector `χ`, and one more equation `m u = κ x`: a solution `w` for a combination of the vectors
`Ψ f` is close to a solution `(u, x)` for the same combination of the vectors `f`, where `x` is almost
`ℓ w`. -/
def IsPinchedAt (R : Realisation U0 T0 Q0 W E) (L : W →L[ℝ] E) (F : Finset T0)
    (G : Finset (U → ℝ)) (ε : ℝ) (χ : E) (m : W →L[ℝ] ℝ) (κ : ℝ) (D' : U' → T')
    (U0' : Submodule ℝ U') (Ψ : T → T') (Θ : (U → ℝ) → U' → ℝ) (ℓ : U' → ℝ) : Prop :=
  ∀ w ∈ U0', ∀ c : T0 → ℝ, D' w = ∑ f ∈ F, c f • Ψ f → ∃ (u : U0) (x : ℝ),
    let N := ‖R.emb u‖ + |x| + ∑ f ∈ F, |c f|
    ‖L (R.emb u) + x • χ - ∑ f ∈ F, c f • R.tgt f‖ ≤ ε * N ∧
      |m (R.emb u) - κ * x| ≤ ε * (1 + κ) * N ∧ |ℓ w - x| ≤ ε * N ∧
      (∀ q ∈ G, |Θ q w - q u| ≤ ε * N) ∧ (u = 0 → x = 0 → (∀ f ∈ F, c f = 0) → w = 0)

end FloerAnalysis.Orientation

end
