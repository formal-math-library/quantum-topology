/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.LocalCounts
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.Local

/-!
# Local equivalence along a deformation, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Proofs.Local`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter HeegaardFloer

noncomputable section

namespace FarFloer.Based.Beltrami.Deformation

open FloerAnalysis
open FloerAnalysis.Beltrami
open FloerAnalysis.Beltrami.Deformation

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Local equivalence.**  At parameters near a given one some path that is regular for the hat
complex has a complex equivalent to that of a given regular path there. -/
theorem eventually_exists_isHatRegular_areEquivalent (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D₀.IsAdmissible) (z : Finset D₀.Surface) (t₀ : ℝ)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀) (hr : (Beltrami.Deformation.diagramAt F
      t₀).IsHatRegular p J₀) :
    ∀ᶠ t in 𝓝 t₀, ∃ J, (Beltrami.Deformation.dataAt F A₀ t).IsPath J ∧
      (Beltrami.Deformation.diagramAt F t).IsHatRegular p J ∧
      AreHatEquivalent (Beltrami.Deformation.diagramAt F t₀) J₀ (Beltrami.Deformation.pointsAt F z
        t₀) (Beltrami.Deformation.diagramAt F t) J (Beltrami.Deformation.pointsAt F z t) := by
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (Beltrami.Deformation.dataAt F A₀ t₀).isOpen_nearDiagonal
      (Beltrami.Deformation.dataAt F A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hcount := Beltrami.Deformation.eventually_hatDifferential_eq_nearbyPullbacks F A₀ hWV hid
    (Beltrami.Deformation.isTrivialisedFamily F A₀ Φ hW hτ₀ hid hbase hmk hsm) hJ₀ hp hp' hD hr
  have h := Beltrami.Deformation.eventually_exists_areEquivalent F A₀ z (τ := τ) (Φ := Φ) hW hWV
    hτ₀ hid hcont hbase
    h₀ hsm hJ₀ (fun t => (Beltrami.Deformation.diagramAt F t).IsHatRegular p)
    (fun t => (Beltrami.Deformation.dataAt F A₀ t).holdsForGenericPath_isHatRegular hp hp')
    ((Beltrami.Deformation.dataAt F A₀ t₀).areEquivalent_of_two_isHatRegular hp hp'
      (Beltrami.Deformation.isAdmissible_diagramAt F hD t₀)
      hJ₀ hJ₀ hr hr _)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [h, Metric.ball_mem_nhds t₀ hε] with a ha hab
  rwa [hτ a hab] at ha

end FarFloer.Based.Beltrami.Deformation
