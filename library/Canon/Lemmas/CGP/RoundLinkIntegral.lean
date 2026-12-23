/-
An integral class on the surgery on the round circle.
-/
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.SingularCohomology.Coefficients

/-!
# An integral class on the surgery on the round circle

The manifold of the surgery on the round circle of the cube with its vertical framing carries,
for every integer `k`, a class with coefficients in `ℂ/2ℤ` which takes the value `k` on the
meridians of the circle and integral values on all closed curves: the image of an integral
class.

* `CGP.exists_isSurgeryPresentation_roundLinkTube_intCast`: the surgery presentation by the
  round annulus, with such a class.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A surgery presentation with a link and an integral class.**  The round annulus of the
cube, taken as the surgery link with its vertical framing, is a surgery presentation of a ribbon
graph without ribbons and without points in an oriented 3-manifold `M`; and for every integer
`k` there is a class of the first cohomology of the complement of the graph, with coefficients
in `ℂ/2ℤ`, that takes the value `k` on the image in `M` of the boundary of every meridian disc of
the annulus, and the class of an integer on every closed curve. -/
theorem exists_isSurgeryPresentation_roundLinkTube_intCast (X : C) (k : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ T.strands = ∅ ∧
        IsSurgeryPresentation roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) T ∧
        (∀ (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) (p u v : ℝ × ℝ × ℝ),
          (Diagram.roundAnnulus X true).IsMeridianDisc ρ p u v →
          ∀ μ : C(Circle, ↥(T.support)ᶜ),
            (∀ z : Circle, (μ z : M) =
              φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
            singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              (FundamentalGroup.circleLoop μ) w =
                ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ m : ℤ,
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
            ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨M, _, _, _, o, φ, T, hT, hP⟩ := exists_isSurgeryPresentation_roundLinkTube X
  obtain ⟨w₀, hw₀⟩ := exists_class_of_isSurgeryMap_roundLinkTube hP.1 X k
  have hpcM : PathConnectedSpace M :=
    ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
      ⟨φ, hP.1⟩).pathConnectedSpace_of_sphere
  let f : ℤ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))).comp (Int.castAddHom ℂ)
  obtain ⟨w₁, hw₁⟩ := singularCohomologyB.exists_evalLoop_eq_apply ℤ f w₀
  let ι : C(↥(T.support)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T,
    singularCohomologyB.map ℤ _ 1 ι w₁, hT, T.strands_eq_empty_of_support_eq_empty hT, hP,
    fun ρ p u v hd μ hμ => ?_, fun y γ => ?_⟩
  · rw [singularCohomologyB.evalLoop_map, hw₁]
    exact congrArg f (hw₀ ρ p u v hd (ι.comp μ) hμ)
  · rw [singularCohomologyB.evalLoop_map, hw₁]
    exact ⟨_, rfl⟩

end CGP
