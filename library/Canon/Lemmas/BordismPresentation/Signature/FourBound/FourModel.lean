/-
Manifolds without boundary of dimension four, charted over Euclidean four-space.
-/
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Four-manifolds over Euclidean four-space

The open four-manifolds of the fillings are charted over `ℝ⁴`. A manifold over another
four-dimensional model without boundary, such as the product of the line with a 3-manifold, is
carried to that model by a linear change.

## Main definitions

* `BordismPresentation.Signature.OverFour I h M`: `M` charted over four-space.
* `BordismPresentation.Signature.OverFour.diffeomorph`,
  `BordismPresentation.Signature.OverFour.orientation`: the identification and the orientation.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

/-- A linear identification of a four-dimensional space with four-space. -/
def fourEquiv (h : finrank ℝ E = 4) : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [h, finrank_euclideanSpace_fin])

/-- The linear change of a four-dimensional model to four-space. -/
def fourChart (h : finrank ℝ E = 4) : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin 4)) :=
  (I.toHomeomorph.trans (fourEquiv h).toHomeomorph).toOpenPartialHomeomorph

/-- The change of model is smooth. -/
theorem contMDiffOn_fourChart (h : finrank ℝ E = 4) (k : WithTop ℕ∞) :
    ContMDiffOn I (𝓡 4) k (fourChart I h) (fourChart I h).source :=
  Manifold.contMDiffOn_of_model_eq (fourChart I h).continuousOn
    (fourEquiv h).contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- Its inverse is smooth. -/
theorem contMDiffOn_fourChart_symm (h : finrank ℝ E = 4) (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 4) I k (fourChart I h).symm (fourChart I h).target :=
  Manifold.contMDiffOn_of_model_eq (fourChart I h).continuousOn_symm
    (fourEquiv h).symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => I.right_inv (by simp [I.range_eq_univ])

/-- The change of model is defined everywhere. -/
theorem mem_fourChart_source (h : finrank ℝ E = 4) (z : H) : z ∈ (fourChart I h).source :=
  mem_univ z

variable (h : finrank ℝ E = 4) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- A manifold over a four-dimensional model without boundary, charted over four-space. -/
abbrev OverFour : Type := Manifold.ModelChange (fourChart I h) M fun _ => mem_fourChart_source I h _

namespace OverFour

variable [IsManifold I ∞ M]

instance : IsManifold (𝓡 4) ∞ (OverFour I h M) :=
  Manifold.ModelChange.isManifold I (𝓡 4) (contMDiffOn_fourChart I h ∞)
    (contMDiffOn_fourChart_symm I h ∞) M _

/-- The identification of a manifold with itself over four-space. -/
def diffeomorph : M ≃ₘ^∞⟮I, 𝓡 4⟯ OverFour I h M :=
  Manifold.ModelChange.diffeomorph I (𝓡 4) (contMDiffOn_fourChart I h ∞)
    (contMDiffOn_fourChart_symm I h ∞) M _

/-- The orientation over four-space which corresponds to that of `M`. -/
def orientation (o : Manifold.Orientation I M) : Manifold.Orientation (𝓡 4) (OverFour I h M) :=
  Manifold.ModelChange.orientation (contMDiffOn_fourChart I h 1)
    (contMDiffOn_fourChart_symm I h 1) o

/-- The identification preserves orientation. -/
theorem preserves_diffeomorph (o : Manifold.Orientation I M) :
    o.Preserves (orientation I h M o) (diffeomorph I h M) :=
  Manifold.ModelChange.preserves_equiv _ _ o

end OverFour

end BordismPresentation.Signature
