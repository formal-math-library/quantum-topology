/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramEnergy
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy

/-!
# Small squares near a parameter, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace

namespace FarFloer.Based

open FloerAnalysis

namespace IsTrivialisedFamily

open FloerAnalysis.IsTrivialisedFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

variable {O : Set S} {lamA lamB : S → ℂ →L[ℝ] ℝ} {a b : Fin d → Set S} {B : Set S}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : SymmetricProductSpace S d → X}

end IsTrivialisedFamily

/-- **Small squares of the strips of a diagram near a parameter.**  Near the base of a trivialised
family for the data of a diagram the discs of `w`-free classes that are smooth up to the boundary
have little energy on small squares, uniformly. -/
theorem AnalyticData.exists_eventually_small_energy_stripForm {D : BasedDiagram}
    (A : AnalyticData D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
    [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
    [∀ a, Nonempty (T a)]
    {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
      𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (T a) D.d}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) D.d)) s x)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : SymmetricProductSpace D.Surface D.d → X}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, X) ∞ e) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (fun w => e (stripForm u w)) w‖ ^ 2) ≤
              ENNReal.ofReal η := by
  obtain ⟨J', ⟨-, -, hVo, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨N, hNo, hwN, hN⟩ := hF.exists_avoid_basepoints hr₀U hg
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo hT hWV fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  obtain ⟨O, lamA, lamB, C, hC, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    A.exists_primitives hNo fun i => ⟨D.w i, mem_connectedComponentIn (D.w_notMem i), hwN i⟩
  obtain ⟨r, hr, hmain⟩ := hF.exists_eventually_small_energy (B := A.marked)
    (a := range ∘ D.lower) (b := range ∘ D.upper) ⟨hVo, hdiag, hBV, hT, hg⟩ hWV hJ₀ hτ hK hKac hKV
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) D.lower_disjoint
    D.upper_disjoint hlA hlB hC hbA hbB htA htB he hη (δ := 1) one_pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [hmain, hτ.eventually (ball_mem_nhds a₀ hr₀), hKV]
    with i hi hir hJV x y φ hφ u hu hsm
  intro z hz
  refine hi x y φ u hu hsm z hz fun w hw p hp => ?_
  have hball := StripDisc.stripMap_mem_closedBall
    (w := (w.1 : ℂ) + w.2 * Complex.I) (by simpa using hw.2.1)
  rw [show stripForm u w = u ⟨_, hball⟩ from StripDisc.diskExtension_apply hball] at hp
  exact hNO p (hN (τ i) hir (K i) hJV x y φ hφ u hu ⟨_, hball⟩ p hp)

end FarFloer.Based
