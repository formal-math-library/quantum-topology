/-
Along a deformation the hat complexes of regular paths are locally constant.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.LocalCounts
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct

/-!
# Local equivalence along a deformation

Near a parameter of a deformation the diffeomorphisms of the symmetric products carry paths of
the data to paths with the differential of a regular one, so at every nearby parameter some
regular path has an equivalent complex (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_exists_isHatRegular_areEquivalent`: the
  equivalence at nearby parameters.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Beltrami.Deformation

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Local equivalence.**  At parameters near a given one some path that is regular for the hat
complex has a complex equivalent to that of a given regular path there. -/
theorem eventually_exists_isHatRegular_areEquivalent (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D₀.IsAdmissible) (z : Finset D₀.Surface) (t₀ : ℝ)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hr : (F.diagramAt t₀).IsHatRegular p J₀) :
    ∀ᶠ t in 𝓝 t₀, ∃ J, (F.dataAt A₀ t).IsPath J ∧ (F.diagramAt t).IsHatRegular p J ∧
      AreHatEquivalent (F.diagramAt t₀) J₀ (F.pointsAt z t₀) (F.diagramAt t) J (F.pointsAt z t) := by
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hcount := F.eventually_hatDifferential_eq_nearbyPullbacks A₀ hWV hid
    (F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsm) hJ₀ hp hp' hD hr
  have h := F.eventually_exists_areEquivalent A₀ z (τ := τ) (Φ := Φ) hW hWV hτ₀ hid hcont hbase
    h₀ hsm hJ₀ (fun t => (F.diagramAt t).IsHatRegular p)
    (fun t => (F.dataAt A₀ t).holdsForGenericPath_isHatRegular hp hp')
    ((F.dataAt A₀ t₀).areEquivalent_of_two_isHatRegular hp hp' (F.isAdmissible_diagramAt hD t₀)
      hJ₀ hJ₀ hr hr _)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [h, Metric.ball_mem_nhds t₀ hε] with a ha hab
  rwa [hτ a hab] at ha

end FloerAnalysis.Beltrami.Deformation
