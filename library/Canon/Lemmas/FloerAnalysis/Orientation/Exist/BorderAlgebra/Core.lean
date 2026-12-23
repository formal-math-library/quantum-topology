/-
First lemmas: the algebra of relative signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra.Basic

/-!
# The algebra of relative signs: first lemmas
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- The relative signs of three framings multiply. -/
theorem relSign_trans (hD : IsLinearMap ℝ fun u : U0 => D u) {f g k : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (hk : k.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 f g * relSign D (U0 : Set U) T0 Q0 g k =
      relSign D (U0 : Set U) T0 Q0 f k :=
  relSign_mul hD hf hg hk (hf.index_eq hD hg) (hg.index_eq hD hk)

end FloerAnalysis.Orientation
