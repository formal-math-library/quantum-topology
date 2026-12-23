/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.DiscChartExists
import Canon.Lemmas.FloerApplications.Based.GLUA.EndsReduction
import Canon.Lemmas.FloerApplications.Based.GLUA.PairPieces
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable

/-!
# Gluing a broken pair, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.PairGluable`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

open FloerAnalysis.GLUB (IsGluable stripCurve)

section Diagram

variable {D : BasedDiagram} (A : AnalyticData D) {J : A.PathsOf} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}

/-- **Gluing two regular discs.**  Two consecutive regular discs of index one of a based
diagram are gluable in the class of their juxtaposition, seen through any embedding. -/
theorem isGluable_of_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤) (hI : TR.HasDiscIndex A p)
    (hsmooth : ∀ (a b : D.Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), TR.IsDisc A J a b v →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v a.1 b.1)
    (he : Topology.IsEmbedding e) {x y z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    {φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1}
    (hμ₁ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1)
    (hμ₂ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1)
    (hφ : juxtapose φ₁ φ₂ = φ)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ₁)
    (hu₂ : u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 z.1 φ₂)
    (hr₁ : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u₁)
    (hr₂ : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) y.1 z.1 u₂) :
    IsGluable 𝓘(ℝ, Fin D.d → ℂ) J.1 φ e u₁ u₂ := by
  have hab := D.crosses
  obtain ⟨hJ, hW₁, hq₁, hhol₁⟩ := id hu₁
  obtain ⟨-, hW₂, hq₂, hhol₂⟩ := id hu₂
  obtain ⟨hsm₁, hends₁⟩ := hsmooth x y u₁ ⟨hW₁, hhol₁⟩
  obtain ⟨hsm₂, hends₂⟩ := hsmooth y z u₂ ⟨hW₂, hhol₂⟩
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, h, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart_diagram A p J x y z hW₁ hsm₁ hends₁ hW₂ hsm₂ hends₂
  have hρ := h.fst.radius_pos
  have hnear : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ξ : TR.StripSections D.d p},
      TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) a b Φ Ψ V W ρ R →
      TR.IsSectionOf Φ ρ ξ u → (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) →
      ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 2 / 2 := by
    intro a b u Φ Ψ V W ξ hD hξ hb q hq
    obtain ⟨hW, hinv⟩ := hD.left_inv (q, CR.rep ξ q) (hD.subset_source
      ⟨hq, mem_ball_zero_iff.2 ((hb q).trans_lt (by linarith))⟩)
    rw [hξ.2 q hq]
    exact ⟨hW, by rw [hinv]; linarith [hb q]⟩
  have hn₁ := hnear h.fst hξ₁ hb₁
  have hn₂ := hnear h.snd hξ₂ hb₂
  obtain ⟨K, hW⟩ := exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  refine isGluable_comp_isometry hisom (isGluable_of_joinedChart hp hp' h (half_pos hρ)
    (half_lt_self hρ) hJ x.2 y.2 z.2 (u₁ := ⟨u₁, hW₁⟩) (u₂ := ⟨u₂, hW₂⟩) hhol₁ hhol₂ hsm₁ hsm₂
    hends₁ hends₂ ?_ ?_ ?_ (fun v hv => ?_) hn₁ hn₂
    (hW := hW) (surjective_and_finrank_ker_deriv_of_isClampedChart hp hp' hI hμ₁ hu₁ hr₁ h.fst hW
      (half_lt_self hρ) hn₁)
    (surjective_and_finrank_ker_deriv_of_isClampedChart hp hp' hI hμ₂ hu₂ hr₂ h.snd hW
      (half_lt_self hρ) hn₂))
  · exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper hab x.2 hμ₁
      one_ne_zero hW₁ hq₁
  · exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper hab y.2 hμ₂
      one_ne_zero hW₂ hq₂
  · rw [hq₁, hq₂, hφ]
  · obtain ⟨-, hWv, -, hholv⟩ := hv
    exact hsmooth x z v ⟨hWv, hholv⟩

/-- **Every broken pair can be glued** when all discs of index one are regular. -/
theorem isGluable_brokenPair (hp : 2 < p) (hp' : p ≠ ⊤) (hI : TR.HasDiscIndex A p)
    (hsmooth : ∀ (a b : D.Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), TR.IsDisc A J a b v →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v a.1 b.1)
    (hreg : ∀ (a b : D.Generator)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1 ψ,
      TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
    (he : Topology.IsEmbedding e) {x z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    (b : GLUB.BrokenPair D J.1 φ) :
    ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1, IsGluable 𝓘(ℝ, Fin D.d → ℂ) J.1 φ e u₁ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  have hm₁ := (GLUB.eq_setOf_isTranslate b.2.2.2.1.2 hu₁).2
  have hm₂ := (GLUB.eq_setOf_isTranslate b.2.2.2.2.2 hu₂).2
  exact isGluable_of_isRegularDisc A hp hp' hI hsmooth he b.2.1.2.2 b.2.2.1.2.2.1
    b.2.2.1.2.2.2 hm₁ hm₂ (hreg _ _ _ b.2.1.2.2 _ hm₁) (hreg _ _ _ b.2.2.1.2.2.1 _ hm₂)

end Diagram

end FarFloer.Based.GLUA
