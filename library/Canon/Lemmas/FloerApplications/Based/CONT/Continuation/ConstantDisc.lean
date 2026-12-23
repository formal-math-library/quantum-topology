/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc

/-!
# The constant disc at a generator is regular, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
  FloerAnalysis.TorusChart

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

open TR

/-- At a generator there are coordinates in which the tori are the real and the imaginary vectors
and in which the standard form tames every path of the data at the centre. -/
theorem exists_tamedCoordinates {D : BasedDiagram} (A : NearlySymmetricData D) (x : D.Generator)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) :
    ∃ G : OpenPartialHomeomorph (Fin D.d → ℂ) (Fin D.d → ℂ),
      (0 : Fin D.d → ℂ) ∈ G.source ∧ G 0 = extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1 x.1 ∧
      G.target ⊆ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).symm (G z) ∈
        torus (range ∘ D.lower) ↔ coordIm D.d z = 0) ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).symm (G z) ∈
        torus (range ∘ D.upper) ↔ coordRe D.d z = 0) ∧
      ∀ J, A.IsPath J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin D.d → ℂ, v ≠ 0 →
        0 < standardForm D.d v (changeCoords (coefficients J x.1) G (s, 0) v) := by
  obtain ⟨G₀, form, h0, hG0, hGt, hG, hG', hα, hβ, hself, hfa, hfb, htame⟩ :=
    exists_generatorCoordinates (isCurveFamily D.lower_isSmoothEmbedding D.lower_disjoint)
      (isCurveFamily D.upper_isSmoothEmbedding D.upper_disjoint)
      (fun k => (circle_facts (D.lower_isSmoothEmbedding k)).2.1)
      (fun k => (circle_facts (D.upper_isSmoothEmbedding k)).2.1) D.transverse
        (TorusChart.metric_smul_I A)
      x.2.1 x.2.2 (TorusChart.notMem_nearDiagonal A (Or.inl x.2.1))
  have hskew : ∀ v w, form v w = -form w v := fun v w => by
    have h := hself (v + w)
    simp only [map_add, add_apply, hself v, hself w] at h
    linarith
  have hnd : ∀ w, w ≠ 0 → ∃ v, form v w ≠ 0 := fun w hw =>
    ⟨changeCoords (coefficients J₀ x.1) G₀ (0, 0) w, fun h => by
      have h' := htame J₀ hJ₀ 0 (left_mem_Icc.2 zero_le_one) w hw
      rw [hskew, h, neg_zero] at h'
      exact lt_irrefl _ h'⟩
  obtain ⟨P, hPa, hPb, hPf⟩ := exists_normalForm hskew hfa hfb hnd
  set G := P.toHomeomorph.toOpenPartialHomeomorph.trans G₀
  have hsrc : ∀ z, z ∈ G.source ↔ P z ∈ G₀.source := fun z => by simp [G]
  have htgt : ∀ z ∈ G.target, z ∈ G₀.target := fun z hz => hz.1
  have happ : ∀ z, G z = G₀ (P z) := fun z => rfl
  have hsymm : ∀ z, G.symm z = P.symm (G₀.symm z) := fun z => rfl
  refine ⟨G, (hsrc 0).2 (by simpa using h0), by simp [happ, hG0],
    fun y hy => hGt (htgt y hy),
    (hG.comp P.contDiff.contDiffOn fun z hz => (hsrc z).1 hz).congr fun z _ => happ z,
    (P.symm.contDiff.comp_contDiffOn (hG'.mono htgt)).congr fun z _ => hsymm z,
    fun z hz => (happ z) ▸ (hα _ ((hsrc z).1 hz)).trans (hPa z),
    fun z hz => (happ z) ▸ (hβ _ ((hsrc z).1 hz)).trans (hPb z), fun J hJ s hs v hv => ?_⟩
  have h0' : P 0 ∈ G₀.source := by simpa using h0
  have hd : fderiv ℝ G 0 = (fderiv ℝ G₀ 0).comp (P : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) := by
    rw [show (G : (Fin D.d → ℂ) → (Fin D.d → ℂ)) = G₀ ∘ P from funext happ]
    have h := ((hG.contDiffAt (G₀.open_source.mem_nhds h0')).differentiableAt
      (by simp)).hasFDerivAt.comp (0 : Fin D.d → ℂ) (P.hasFDerivAt (x := 0))
    rw [map_zero] at h
    exact h.fderiv
  have hd' : fderiv ℝ G.symm (G 0) =
      (P.symm : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)).comp (fderiv ℝ G₀.symm (G₀ 0)) := by
    rw [show (G.symm : (Fin D.d → ℂ) → (Fin D.d → ℂ)) = P.symm ∘ G₀.symm from funext hsymm,
      happ, map_zero]
    exact (P.symm.hasFDerivAt.comp (G₀ 0) ((hG'.contDiffAt
      (G₀.open_target.mem_nhds (G₀.map_source h0))).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have he : changeCoords (coefficients J x.1) G (s, 0) v =
      P.symm (changeCoords (coefficients J x.1) G₀ (s, 0) (P v)) := by
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [hd, hd']
    simp only [ContinuousLinearMap.comp_apply, happ, map_zero, ContinuousLinearEquiv.coe_coe]
  rw [he, ← hPf, P.apply_symm_apply]
  exact htame J hJ s hs _ fun h => hv (P.map_eq_zero_iff.1 h)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x : X} {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (h0 : (0 : Fin d → ℂ) ∈ G.source)
  (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target)
  (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)

variable {D : BasedDiagram} (A : NearlySymmetricData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The chart along the constant strip at a generator.** The constant disc is its zero section,
where the equation of a family of paths holds and has a bijective linearisation. -/
theorem exists_constantChart (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (x : D.Generator) :
    ∃ Φ Ψ V W ρ R, IsDiscChart (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
        Φ Ψ V W ρ R ∧
      IsSectionOf Φ ρ (0 : StripSections D.d p) (ContinuousMap.const _ x.1) ∧
      IsRegularZero (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, (0 : StripSections D.d p)) ∧
      Function.Bijective (fderiv ℝ (fun ξ : StripSections D.d p =>
        stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)) 0) := by
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ := exists_tamedCoordinates A x (hK 0)
  obtain ⟨Ψ, V, W, ρ, hchart, -, hzero⟩ :=
    exists_isDiscChart_turnedChart h0 hG0 hGt hG hG' hα hβ
  refine ⟨_, Ψ, V, W, ρ, 0, hchart, ⟨⟨0, hchart.radius_pos, fun q => by simp⟩,
    fun q _ => ?_⟩, ?_⟩
  · simp [stripForm, diskExtension, hzero]
  have hab := isStripCoeff_family hchart (T := T) (U := (univ : Set (EuclideanSpace ℝ (Fin 0))))
    isOpen_univ (fun _ => K) (fun _ _ t => h.isPath t)
    (contDiffOn_coefficients_const h univ)
    (fun _ _ t ht => (h.eq_top t ht).trans (h.eq_top T le_rfl).symm)
    (fun _ _ t ht => (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm)
    (fun _ _ t _ hz => TorusChart.exists_straightening_upper A (hK t) hz)
    fun _ _ t _ hz => TorusChart.exists_straightening_lower A (hK t) hz
  exact isRegularZero_turnedChart h0 hGt hG hG' hp hp'
    (le_trans (zero_le_one.trans (zero_add (1 : ℝ)).ge) (le_max_left (0 + 1) T)) hab
    fun t => htame (K t) (hK t)

/-- **The constant disc at a generator is regular** for every family of nearly symmetric paths
that joins two paths. -/
theorem isRegularMember_const (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (x : D.Generator) :
    IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
      (ContinuousMap.const _ x.1) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hchart, hsec, hzero, -⟩ := exists_constantChart A hp hp' h hK x
  exact ⟨Φ, Ψ, V, W, ρ, R, hchart, 0, hsec, hzero⟩

end FarFloer.Based.Continuation
