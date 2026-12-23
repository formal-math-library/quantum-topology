/-
The linearisation at a regular disc: onto, with kernel of dimension the Maslov index.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The kernel at a regular disc

Coefficients that are the equation of a chart family on a ball have at a section well inside the
ball the linearisation of the chart family as their derivative.  So where the linearisation is
Fredholm with index the Maslov index `n` and onto, that derivative is onto with kernel of
dimension `n`: the regularity that gluing and the charts of the orbit spaces use.

## Main statements

* `FloerAnalysis.GLUA.deriv_eq_linearisation`, `FloerAnalysis.GLUA.hasFDerivAt_stripMap_slice`:
  the derivative of coefficients and of the equation in the section is the linearisation.
* `FloerAnalysis.GLUA.finrank_ker_linearisation`: its kernel on a diagram.
* `FloerAnalysis.GLUA.surjective_and_finrank_ker_deriv`: the same for coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ R : ℝ}

/-- Where the section stays inside the ball of the coefficients, the derivative of the equation in
the section is the linearisation. -/
theorem hasFDerivAt_stripMap_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    {ξ : TR.StripSections d p}
    (hξ : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain univ ρ) :
    HasFDerivAt (fun η => TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, η))
      (TR.linearisation Φ J ξ) ξ := by
  have hd := ((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
    ((TR.isOpen_stripDomain hp hp' hab.isOpen ρ).mem_nhds hξ)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)

/-- **Coefficients that are the equation of a chart family on their ball** have at a section well
inside the ball the linearisation as their derivative. -/
theorem deriv_eq_linearisation (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J)) {K : ℝ}
    (hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (hrad : c.radius < ρ)
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.a q v = GLUB.chartA Φ J (q, v))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.b q v = GLUB.chartB Φ J (q, v))
    {ξ : TR.StripSections d p} (h : c.InBall hW.jets ξ) {r : ℝ} (hr : r < c.radius)
    (hbound : ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    c.deriv hW.jets h = TR.linearisation Φ J ξ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hbound 0)
  obtain ⟨C, hCr, hCa, hCb, -⟩ :=
    TR.exists_coefficients_of_isStripCoeff p hab (mem_univ 0) c.radius_pos hrad
  have hJ : ∀ η : TR.StripSections d p, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      hW.jets.val η q = (CR.jet η q).1 ∧ hW.jets.ds η q = (CR.jet η q).2.1 ∧
        hW.jets.dt η q = (CR.jet η q).2.2 := fun η => hW.coeFn_jets η
  have hval : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      ‖hW.jets.val ξ q‖ ≤ r := by
    filter_upwards [hJ ξ, CR.rep_ae_eq ξ] with q hq hq'
    rw [hq.1, hq']
    exact hbound q
  have hin : C.InBall hW.jets ξ := hval.mono fun q hq =>
    mem_closedBall_zero_iff.2 ((hq.trans hr.le).trans_eq hCr.symm)
  have hslice := TR.fderiv_stripMap_slice hW.jets hJ hCa hCb hin (sub_pos.2 hr)
    (hval.mono fun q hq =>
    (add_le_add hq le_rfl).trans_eq ((add_sub_cancel r c.radius).trans hCr.symm))
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain univ ρ :=
    ⟨mem_univ _, r, hr.trans hrad, hbound⟩
  rw [(hasFDerivAt_stripMap_slice hp hp' hab hdom).unique hslice]
  refine ContinuousLinearMap.ext fun δ => Lp.ext ?_
  filter_upwards [c.coeFn_deriv hW.jets h δ, C.coeFn_deriv hW.jets hin δ, hval, c.ae_hasFDeriv_a,
    c.ae_hasFDeriv_b, C.ae_hasFDeriv_a, C.ae_hasFDeriv_b,
    ae_restrict_mem CR.measurableSet_strip] with q hc hC hq hA hB hA' hB' hqS
  have hball : hW.jets.val ξ q ∈ ball (0 : Fin d → ℂ) c.radius :=
    mem_ball_zero_iff.2 (hq.trans_lt hr)
  have hnhd := closedBall_mem_nhds_of_mem hball
  have hmem := ball_subset_closedBall hball
  rw [hCr] at hA' hB'
  have hDa : c.Da q (hW.jets.val ξ q) = C.Da q (hW.jets.val ξ q) :=
    (((hA _ hmem).congr (fun v hv => (hCa q v).trans (ha q hqS v hv).symm)
      ((hCa q _).trans (ha q hqS _ hmem).symm)).hasFDerivAt hnhd).unique
      ((hA' _ hmem).hasFDerivAt hnhd)
  have hDb : c.Db q (hW.jets.val ξ q) = C.Db q (hW.jets.val ξ q) :=
    (((hB _ hmem).congr (fun v hv => (hCb q v).trans (hb q hqS v hv).symm)
      ((hCb q _).trans (hb q hqS _ hmem).symm)).hasFDerivAt hnhd).unique
      ((hB' _ hmem).hasFDerivAt hnhd)
  refine hc.trans (Eq.trans ?_ hC.symm)
  simp only [GLUB.Coefficients.derivFun, GLUB.quasilinearDeriv, hDa, hDb, hCa,
    ha q hqS _ hmem, TR.chartLead]
  rfl

end General

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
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

end FloerAnalysis.GLUA
