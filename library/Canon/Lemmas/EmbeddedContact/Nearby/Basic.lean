/-
Surfaces with complex tangent planes, and almost complex structures changed near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator

/-!
# Almost complex structures changed near closed orbits

An almost complex structure on `ℝ × M` that is invariant under translation is a field `X` of
endomorphisms of `ℝ × T M` over `M`.  We compare the complex surfaces of two structures that differ
only in thin tubes about closed curves.

## Main definitions

* `EmbeddedContact.HasComplexPlanes X v`: the surface `v` has complex tangent planes.
* `EmbeddedContact.IsInvariantStructure X`: the almost complex structures.
* `EmbeddedContact.tubeStructure X Ψ`: the structure in coordinates near a closed curve.
* `EmbeddedContact.IsTubeChange Ψ C η δ X X'`: the structure `X'` differs from `X` only in the tubes
  of radius `δ`, and not much there.
-/

universe u

open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The tangent planes of the surface `v` are complex lines for the structure `X`. -/
def HasComplexPlanes (X : M → ℝ × Space →L[ℝ] ℝ × Space) (v : Parametrisation M) : Prop :=
  ∀ z ∈ v.interior, ∀ h, ∃ h', X (v.map z).2 (curveDeriv v z h) = curveDeriv v z h'

variable [IsManifold (𝓡 3) ∞ M]

/-- The field `X` of endomorphisms is a smooth almost complex structure on `ℝ × M`, invariant under
translation. -/
structure IsInvariantStructure (X : M → ℝ × Space →L[ℝ] ℝ × Space) : Prop where
  contDiffOn (x₀ : M) : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target
  apply_apply (x : M) (w : ℝ × Space) : X x (X x w) = -w

/-- The structure `X` in the coordinates `Ψ` near a closed curve. -/
def tubeStructure (X : M → ℝ × Space →L[ℝ] ℝ × Space) (Ψ : ℝ × ℂ → M) (p : ℝ × ℂ) :
    ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (Ends.tubeDeriv 1 Ψ p).inverse.comp ((X (Ψ p)).comp (Ends.tubeDeriv 1 Ψ p))

/-- The structures `X` and `X'` agree off the tubes `Ψ i` of radius `δ` and on the curves inside
them. In the tubes the derivative of `X'` is bounded by `C`, and the part that determines the
linearised flow changes by at most `η`. -/
structure IsTubeChange {ι : Type*} (Ψ : ι → ℝ × ℂ → M) (C η δ : ℝ)
    (X X' : M → ℝ × Space →L[ℝ] ℝ × Space) : Prop where
  eq_of_notMem (x : M) : (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) → X' x = X x
  eq_zero (i : ι) (t : ℝ) : X' (Ψ i (t, 0)) = X (Ψ i (t, 0))
  norm_fderiv_le (i : ι) (p : ℝ × ℂ) : ‖p.2‖ < δ → ‖fderiv ℝ (tubeStructure X' (Ψ i)) p‖ ≤ C
  norm_sub_le (i : ι) (p : ℝ × ℂ) (h : ℂ) : ‖p.2‖ < δ →
    ‖(fderiv ℝ (tubeStructure X' (Ψ i)) p (0, h) (0, 1, 0)).2.2 -
      (fderiv ℝ (tubeStructure X (Ψ i)) (p.1, 0) (0, h) (0, 1, 0)).2.2‖ ≤ η * ‖h‖

end EmbeddedContact
