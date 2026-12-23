/-
A surgery presentation with a link: the round annulus of the cube as the surgery link.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.CGP.RoundLink
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.RoundAnnulus

/-!
# The round annulus of the cube as a surgery link

The round circle of the cube, read in the 3-sphere through the inverse stereographic projection,
is the knot `CGP.roundLink` of the 3-sphere, and the vertical tube of the circle is the tube
`CGP.roundLinkTube` of it, which preserves orientation; its parallels are the vertical push-offs
of the circle.  The round annulus of the cube, whose framing is vertical, is the annulus of this
tube (`CGP.isAnnulusOf_roundLinkTube`).  So the diagram of the round annulus alone, with the
annulus over the knot, is a surgery presentation of the empty graph in the manifold obtained by
the surgery on the round circle framed by its vertical push-offs
(`CGP.exists_isSurgeryPresentation_roundLinkTube`).

This file contains lemmas and the auxiliary objects they are about.
-/

universe u

open CategoryTheory Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- At a real disc coordinate `c`, the point of the tube at the angle `θ` is the point of the
round circle of parameter `θ / 2π`, pushed upwards by `c`, read in the 3-sphere. -/
theorem roundLinkTube_ofReal (i : Fin 1) (θ c : ℝ) :
    roundLinkTube i (θ, (c : ℂ)) =
      sphereChart (roundStrand (θ / (2 * Real.pi)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :=
  roundLinkTube_ofReal_stereoInv i θ c

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round annulus of the cube, whose framing is vertical, is the annulus of the vertical tube
of the round circle. -/
theorem isAnnulusOf_roundLinkTube (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    IsAnnulusOf (fun x => roundLinkTube 0 x) (Diagram.roundAnnulus X d) ρ := by
  refine ⟨1, one_pos, fun s c _ => ?_⟩
  show _ = roundLinkTube 0 (2 * Real.pi * s, (c : ℂ))
  rw [roundLinkTube_ofReal, mul_div_cancel_left₀ _ (by positivity), mul_one]
  rfl

/-- The round annulus of the cube, taken as the surgery link with its vertical framing, is a
surgery presentation of the empty graph in an oriented 3-manifold: the result of the surgery on
the round circle of the 3-sphere framed by its vertical push-offs. -/
theorem exists_isSurgeryPresentation_roundLinkTube (X : C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o),
      T.support = ∅ ∧
        IsSurgeryPresentation roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) T := by
  have hdet : ∀ i : Fin 1, (0 : Fin 1 → ℤ) i * (0 : Fin 1 → ℤ) i -
      (1 : Fin 1 → ℤ) i * (fun _ : Fin 1 => (-1 : ℤ)) i = 1 := fun _ => by simp
  obtain ⟨oM, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3)
    roundLinkTube preservesOrientation_roundLinkTube hdet
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hs
  refine ⟨_, inferInstance, inferInstance, inferInstance, oM, φ,
    InManifold.void oM, InManifold.void_support _, hφ,
    Function.injective_of_subsingleton _,
    fun i => ⟨rfl, rfl, isAnnulusOf_roundLinkTube X true _⟩, ?_⟩
  have he : ({z ∈ (Diagram.roundAnnulus X true).figure.1 | ∀ (i : Fin 1) s,
      z.1 ≠ (Diagram.roundAnnulus X true).strand ((fun _ => (0 : Fin 1)) i) s},
      (Diagram.roundAnnulus X true).figure.2) = ((∅, ∅) : Figure C) := by
    refine Prod.ext ?_ ?_
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, hz⟩
      exact hz 0 s rfl
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨c, -⟩
      exact c.elim0
  rw [he, Figure.image_empty, InManifold.void_figure]

end CGP
