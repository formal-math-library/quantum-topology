/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.GLUA.RegularKernel

/-!
# The kernel at a regular disc, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.RegularKernel`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

variable {D : BasedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {n : ℕ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- At a disc of a class of index `n` where the linearisation is onto, its kernel has dimension
`n`. -/
theorem finrank_ker_linearisation (hI : TR.HasDiscIndex A p)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : TR.StripSections D.d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hsurj : Function.Surjective (TR.linearisation Φ J.1 ξ)) :
    FiniteDimensional ℝ (TR.linearisation Φ J.1 ξ).ker ∧
      Module.finrank ℝ (TR.linearisation Φ J.1 ξ).ker = n := by
  obtain ⟨-, hW, hclass, hhol⟩ := hu
  obtain ⟨hF, hidx⟩ := hI J x y u ⟨hW, hhol⟩ Φ Ψ V W ρ R hD ξ hξ
  refine ⟨hF.finite_ker, ?_⟩
  have h := hidx n (show IsMaslovIndex _ _ (Quot.mk _ ⟨u, hW⟩) _ from hclass.symm ▸ hμ)
  have := (Submodule.Quotient.subsingleton_iff (p := (TR.linearisation Φ J.1 ξ).range)).2
    (LinearMap.range_eq_top.2 hsurj)
  rw [LinearMap.index_eq_finrank_sub, Module.finrank_zero_of_subsingleton
    (M := _ ⧸ (TR.linearisation Φ J.1 ξ).range), Nat.cast_zero, sub_zero] at h
  exact_mod_cast h

/-- At a disc of a class of index `n`, regular in the chart, coefficients that are the equation
of the chart have derivative onto with kernel of dimension `n`, at every section that reads the
disc. -/
theorem surjective_and_finrank_ker_deriv (hp : 2 < p) (hp' : p ≠ ⊤) (hI : TR.HasDiscIndex A p)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hreg : ∀ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ ρ ξ u →
      Function.Surjective (TR.linearisation Φ J.1 ξ))
    {K : ℝ} (hW : IsJetSpace (TR.StripSections D.d p) isTimeInvariant_strip K)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin D.d → ℂ))
    (hrad : c.radius < ρ)
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin D.d → ℂ) c.radius,
      c.a q v = GLUB.chartA Φ J.1 (q, v))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin D.d → ℂ) c.radius,
      c.b q v = GLUB.chartB Φ J.1 (q, v))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ c.radius / 2)
    (w : TR.StripSections D.d p) (h : c.InBall hW.jets w)
    (hw : ⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    Function.Surjective (c.deriv hW.jets h) ∧
      Module.finrank ℝ (c.deriv hW.jets h).ker = n := by
  have hpos := c.radius_pos
  have hread : EqOn (CR.rep w) (fun q => Ψ (q, stripForm u q))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    refine CR.repFun_eqOn w (hD.contMDiffOn_inverse.continuousOn.comp
      (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm u)) fun q hq => (hnear q hq).1) ?_
    filter_upwards [hW.coeFn_jets w, hw] with q hq hq'
    exact hq.1.symm.trans hq'
  have hbound : ∀ q, ‖CR.rep w q‖ ≤ c.radius / 2 := fun q => by
    by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
    · rw [hread hq]
      exact (hnear q hq).2
    · rw [CR.rep_of_notMem w hq, norm_zero]
      linarith
  have hsec : TR.IsSectionOf Φ ρ w u := ⟨⟨_, by linarith, hbound⟩, fun q hq => by
    rw [hread hq]
    exact (hD.right_inv _ (hnear q hq).1).2.symm⟩
  rw [deriv_eq_linearisation hp hp' (TR.isStripCoeff_const hD (EuclideanSpace ℝ (Fin 0)) J) hW c
    hrad ha hb h (half_lt_self hpos) hbound]
  exact ⟨hreg w hsec,
    (finrank_ker_linearisation hI hμ hu hD hsec (hreg w hsec)).2⟩

end FarFloer.Based.GLUA
