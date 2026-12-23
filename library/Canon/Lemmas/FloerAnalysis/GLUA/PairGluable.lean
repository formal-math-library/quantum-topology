/-
Broken pairs of regular discs of index one can be glued.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.GluableIsometry
import Canon.Lemmas.FloerAnalysis.GLUA.GluedExistence
import Canon.Lemmas.FloerAnalysis.GLUA.GluedUnique
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces

/-!
# Gluing a broken pair

Two consecutive regular discs of index one lie in joined chart families and give there two joined
pieces with centres.  The spliced zeros are then the discs of the juxtaposed class near the
splice with both centres zero, so the pair is gluable.

## Main results

* `FloerAnalysis.GLUA.isGluable_of_joinedChart`: two discs well inside joined chart families.
* `FloerAnalysis.GLUA.isGluable_of_isRegularDisc`: two consecutive regular discs of index one of
  a pointed diagram, read through any embedding.
* `FloerAnalysis.GLUA.isGluable_brokenPair`: every broken pair, when the discs are regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB (IsGluable stripCurve)

section Joined

open GLUB (Coefficients IsClampedChart)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
  {hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K}
  {Tα Tβ : Set X} {x y z : X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}

/-- Two non-constant discs of a metric space that lie well inside joined chart families and have
there linearisations onto with kernels of dimension one can be glued in the class of their
juxtaposition, when the discs of that class are smooth up to the boundary with exponential
ends. -/
theorem isGluable_of_joinedChart (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr0 : 0 < r) (hr : r < ρ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
    {φ : WhitneyClass Tα Tβ x z}
    (hhol₁ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₁.1)
    (hhol₂ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₂.1)
    (hsm₁ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₁.1)
    (hsm₂ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₂.1)
    (hends₁ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₁.1 x y)
    (hends₂ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₂.1 y z)
    (hne₁ : ∃ a a', u₁.1 a ≠ u₁.1 a') (hne₂ : ∃ a a', u₂.1 a ≠ u₂.1 a')
    (hφ : φ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    (hdiscs : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x z)
    (hnear₁ : ∀ q ∈ strip, (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hnear₂ : ∀ q ∈ strip, (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hreg₁ : ∀ (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), IsClampedChart c Φ₁ J R r →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₁ (q, stripForm u₁.1 q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1)
    (hreg₂ : ∀ (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), IsClampedChart c Φ₂ J R r →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₂ (q, stripForm u₂.1 q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    IsGluable 𝓘(ℝ, Fin d → ℂ) J φ id u₁.1 u₂.1 := by
  obtain ⟨P₁, P₂, C₁, C₂, h₁, h₂, hjoin⟩ := exists_centredPieces
    (S := moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ) hp hp' h hr0 hr hJ u₁.2 u₂.2 hhol₁ hhol₂
    hsm₁ hsm₂ hends₁ hends₂ hne₁ hne₂ hnear₁ hnear₂ hreg₁ hreg₂
  have hc₁ := h₁.centre_left (P₂ := P₂) (Ψ₂ := Ψ₂) (stripCurve id u₂.1)
  have hc₂ := h₂.centre_right (P₁ := P₁) (Ψ₁ := Ψ₁) (stripCurve id u₁.1)
  have hf₁ : ∀ q ∈ strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q) := fun q hq => by
    rw [h₁.rep_sol hq]
    exact (h.fst.right_inv _ (hnear₁ q hq).1).2.symm
  have hf₂ : ∀ q ∈ strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q) := fun q hq => by
    rw [h₂.rep_sol hq]
    exact (h.snd.right_inv _ (hnear₂ q hq).1).2.symm
  refine ⟨C₁, C₂, h₁.isCentre_fst (stripCurve id u₂.1), h₂.isCentre_snd (stripCurve id u₁.1),
    fun ε hε => ?_, ?_⟩
  · obtain ⟨ε₁, hε₁, T₁, hi₁⟩ := hc₁
    obtain ⟨ε₂, hε₂, T₂, hi₂⟩ := hc₂
    exact exists_glued_disc hp hp' hJ h hr hx hy hz h₁.isClamped h₂.isClamped hjoin hf₁ hf₂ hφ
      ⟨ε₁, hε₁, T₁, fun T hT v η hrep hd h0 => (hi₁ T hT v η hrep hd).2 h0⟩
      ⟨ε₂, hε₂, T₂, fun T hT v η hrep hd h0 => (hi₂ T hT v η hrep hd).2 h0⟩ hε
  · exact exists_forall_eq_of_spliced hp hp' h hr hJ h₁.isClamped h₂.isClamped hjoin hnear₁
      hnear₂ h₁.rep_sol h₂.rep_sol hdiscs hc₁ hc₂

end Joined

section Diagram

variable {D : PointedDiagram} (A : AnalyticData D) {J : A.PathsOf} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}

/-- **Gluing two regular discs.**  Two consecutive regular discs of index one of a pointed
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

end FloerAnalysis.GLUA
