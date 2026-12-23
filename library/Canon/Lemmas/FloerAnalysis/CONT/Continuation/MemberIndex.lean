/-
The index of the linearised continuation equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex

/-!
# The index of the linearised continuation equation

Along a disk of a joining family of paths of the data the linearised equation is Fredholm and its
index is the Maslov index of the class.  The proof is that for one path: in the frame of the bridge
the scaled members, each at its time, form a tamed family with the ends of `J₀` and `J₁`.

## Main results

* `FloerAnalysis.Continuation.isFredholm_index_equation`: the index.
* `FloerAnalysis.Continuation.finrank_ker_of_surjective`: the kernel at a regular disk.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR Gauge GLUB IndexBridge

variable {D : PointedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator}
  {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r : ℝ}
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)}

/-- The members of a joining family, each at its time, scaled and read in a frame. -/
def framedMember (hK : ∀ t, A.IsPath (K t))
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ))
    (z : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ)) : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) :=
  framedStructure Φ Q ⟨K z.1.2.2, hK z.1.2.2⟩ z.1.1 (z.1.2, z.2)

/-- The framed members are smooth. -/
theorem contDiffOn_framedMember (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hr : r < ρ)
    (hQs : ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r))
    (hQu : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
      IsUnit (Q z)) :
    ContDiffOn ℝ ∞ (framedMember hK Φ Q)
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : Fin D.d → ℂ) r) := by
  have hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : (ℝ × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (Scaling.scaledPath (fun _ _ => b.1.1) (K b.1.2)) x₀ b.2)
      ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
    intro x₀
    refine ContDiffOn.congr (fun b hb => ?_) fun b hb =>
      (A.toNearlySymmetricData.coefficients_scaledPath (hK b.1.2) hb.1.1 x₀ hb.2).2.2
    obtain ⟨hu₁, hu₂, -⟩ :=
      A.toNearlySymmetricData.coefficients_scaledPath (hK b.1.2) hb.1.1 x₀ hb.2
    exact ContDiffAt.comp_contDiffWithinAt
      (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
      (f := fun b : (ℝ × ℝ) × (ℝ × (Fin D.d → ℂ)) => (b.1.1, coefficients (K b.1.2) x₀ b.2)) b
      (Scaling.contDiffAt_scaleToI hu₁ hu₂)
      ((contDiff_fst.comp contDiff_fst).contDiffWithinAt.prodMk
        (((h.contDiffOn x₀).comp
          (f := fun b : (ℝ × ℝ) × (ℝ × (Fin D.d → ℂ)) => (b.1.2, b.2))
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun c hc' => ⟨mem_univ _, hc'.2⟩) b hb))
  set S : Set ((ℝ × ℝ × ℝ) × (Fin D.d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : Fin D.d → ℂ) r
  have hA := (contDiffOn_chartLead_and_chartZero hc.isOpen_source hc.contMDiffOn hc.isInvertible
    (fun c : ℝ × ℝ => Scaling.scaledPath (fun _ _ => c.1) (K c.2)) hsm
    (S := (fun z : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) =>
      ((z.1.2, (z.1.1, z.1.2.2), z.2) : (ℝ × ℝ) × (ℝ × ℝ) × (Fin D.d → ℂ))) '' S)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz.1.2.1, ⟨hz.1.1, mem_univ _⟩, mem_source hc hr ⟨hz.1.2, hz.2⟩⟩)).1
  have hA' : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) =>
      chartA Φ (Scaling.scaledPath (fun _ _ => z.1.1) (K z.1.2.2)) (z.1.2, z.2)) S :=
    hA.comp (f := fun z : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) =>
      ((z.1.2, (z.1.1, z.1.2.2), z.2) : (ℝ × ℝ) × (ℝ × ℝ) × (Fin D.d → ℂ)))
      ((contDiff_snd.comp contDiff_fst).prodMk (((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)).contDiffOn
      fun z hz => ⟨z, hz, rfl⟩
  have hQc : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) => Q (z.1.2, z.2)) S :=
    hQs.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨hz.1.2, hz.2⟩
  exact ((contDiffOn_ringInverse hQc fun z hz => hQu _ ⟨hz.1.2, hz.2⟩).clm_comp hA').clm_comp hQc

/-- Beyond the time of the frame and of the family the framed members do not depend on the
time. -/
theorem framedMember_static (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hr : r < ρ)
    (hQ : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
      IsUnit (Q z))
    (hQs : ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r)) {T₀ : ℝ}
    (hR : R < T₀) (hT : T ≤ T₀) (hpos : ∀ s v t, T₀ ≤ t → Q ((s, t), v) = Q ((s, T₀), v))
    (hneg : ∀ s v t, t ≤ -T₀ → Q ((s, t), v) = Q ((s, -T₀), v))
    {τ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : Fin D.d → ℂ}
    (hv : v ∈ closedBall (0 : Fin D.d → ℂ) r) :
    (∀ t, T₀ ≤ t → framedMember hK Φ Q ((τ, s, t), v) = framedMember hK Φ Q ((τ, s, T₀), v)) ∧
      ∀ t ≤ -T₀, framedMember hK Φ Q ((τ, s, t), v) = framedMember hK Φ Q ((τ, s, -T₀), v) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have e : K t = K T₀ := (h.eq_top t (hT.trans ht)).trans (h.eq_top T₀ hT).symm
    simp only [framedMember, e]
    exact (contDiffOn_static_framedStructure hc hr hQ hQs hR hpos hneg
      ⟨K T₀, hK T₀⟩).2.1 τ s hs t ht v hv
  · have hT' : -T₀ ≤ -T := neg_le_neg hT
    have e : K t = K (-T₀) := (h.eq_bot t (ht.trans hT')).trans (h.eq_bot _ hT').symm
    simp only [framedMember, e]
    exact (contDiffOn_static_framedStructure hc hr hQ hQs hR hpos hneg
      ⟨K (-T₀), hK (-T₀)⟩).2.2 τ s hs t ht v hv

/-- At scale one the framed member is the leading coefficient in the frame. -/
theorem framedMember_one (hK : ∀ t, A.IsPath (K t)) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (v : Fin D.d → ℂ) :
    framedMember hK Φ Q ((1, q), v) = Ring.inverse (Q (q, v)) *
      familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, v) * Q (q, v) :=
  congrArg (Ring.inverse _ * · * _)
    (chartA_scaledPath_one ⟨K q.2, hK q.2⟩ Φ (z := (q, v)) hq)

/-- **The index.**  Along a disk of a joining family of paths of the data the linearised equation
is Fredholm of index the Maslov index of the class. -/
theorem isFredholm_index_equation (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) :
    (fderiv ℝ (equation Φ K) ξ).IsFredholm ∧
      ∀ μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        LinearMap.index (fderiv ℝ (equation Φ K) ξ : StripSections D.d p →ₗ[ℝ]
          Lp (Fin D.d → ℂ) p (volume.restrict strip)) = μ := by
  obtain ⟨hw, hφ, -, -⟩ := (mem_discs_iff h).1 hu
  obtain ⟨hsmu, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  obtain ⟨hsm, hdec⟩ := hξ.smooth_decay hc hsmu hends
  obtain ⟨r₁, hr₁, hle₁⟩ := hξ.1
  set r := max r₁ (ρ / 2) with hrdef
  have hρ := hc.radius_pos
  have hr : r < ρ := max_lt hr₁ (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le (half_pos hρ) (le_max_right _ _)
  have hle : ∀ q, ‖CR.rep ξ q‖ ≤ r := fun q => (hle₁ q).trans (le_max_left _ _)
  obtain ⟨Q, T₁, φp, φm, hRT, hQs, hQ, hQp, hQm, hQe, hφ', hQend, hind⟩ :=
    exists_bridge D x.2 y.2 hc hr0.le hr
  set T₀ := max (max T₁ T) (R + 1) with hT₀
  have h1T : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hTT : T ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hRT₀ : R + 1 ≤ T₀ := le_max_right _ _
  have hQp' : ∀ s v t, T₀ ≤ t → Q ((s, t), v) = Q ((s, T₀), v) := fun s v t ht =>
    (hQp s v t (h1T.trans ht)).trans (hQp s v T₀ h1T).symm
  have hQm' : ∀ s v t, t ≤ -T₀ → Q ((s, t), v) = Q ((s, -T₀), v) := fun s v t ht =>
    (hQm s v t (ht.trans (neg_le_neg h1T))).trans (hQm s v (-T₀) (neg_le_neg h1T)).symm
  -- the tamed family along the section and its limits
  have hF := contDiffOn_framedMember h hK hc hr hQs fun z hz => (hQ z hz).1
  obtain ⟨hJs, hlim, hdlim⟩ := contDiffOn_hasEndLimits_comp_section hr0 hsm
    (fun q _ => hle q) hdec hF
    (T := T₀) (fun τ hτ s hs t ht v hv =>
      (framedMember_static h hK hc hr (fun z hz => (hQ z hz).1) hQs (by linarith) hTT hQp' hQm'
        hs hv).1 t ht)
    (fun τ hτ s hs t ht v hv =>
      (framedMember_static h hK hc hr (fun z hz => (hQ z hz).1) hQs (by linarith) hTT hQp' hQm'
        hs hv).2 t ht)
  have hedge : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q.1 = 0 ∨ q.1 = 1 →
      ∀ k, (CR.rep ξ q k).im = 0 := by
    rintro ⟨s, t⟩ - (rfl | rfl)
    exacts [CR.rep_mem_left ξ t, CR.rep_mem_right ξ t]
  have htame : ∀ g : ℝ × ℝ → Fin D.d → ℂ, (∀ q, ‖g q‖ ≤ r) →
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q.1 = 0 ∨ q.1 = 1 → ∀ k, (g q k).im = 0) →
      ∀ τf : ℝ × ℝ → ℝ × ℝ, (∀ q, (τf q).1 = q.1) →
      IsTamedFamily fun q : ℝ × ℝ × ℝ => framedMember hK Φ Q ((q.1, τf q.2), g q.2) := by
    intro g hg hge τf hτf
    have key := fun t₁ => isTamedFamily_framedStructure (J := ⟨K t₁, hK t₁⟩) hc hr hQ hQe
      (g := fun q => (τf q, g q)) fun q hq => ⟨hτf q, mem_closedBall_zero_iff.2 (hg q), hge q hq⟩
    exact ⟨fun τ hτ s hs t v => (key (τf (s, t)).2).sq τ hτ s hs t v,
      fun s hs t v => (key (τf (s, t)).2).start s hs t v,
      fun τ hτ s hs t => (key (τf (s, t)).2).tamed τ hτ s hs t⟩
  have hzero : ∀ q : ℝ × ℝ, ‖(0 : Fin D.d → ℂ)‖ ≤ r := fun _ => by rw [norm_zero]; exact hr0.le
  have hend : ∀ t₀ φ₀, T₁ ≤ t₀ ∧ φ₀ = φp ∨ t₀ ≤ -T₁ ∧ φ₀ = φm → ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTurnedTame φ₀ (fun a => framedMember hK Φ Q ((a.1, a.2, t₀), 0)) τ := by
    intro t₀ φ₀ ht τ hτ
    refine isTurnedTame_framedStructure (J := ⟨K t₀, hK t₀⟩) hc hr hQ hQe ?_ hr0.le
      (fun s hs => hQend s hs t₀ φ₀ ht (K t₀)) hτ
    rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (hRT.trans_le h1)
    · exact Or.inr (by linarith)
  have hconst : ∀ t₀ : ℝ, ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ => framedMember hK Φ Q ((q.1, q.2.1, t₀), 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun t₀ => hF.comp
    (f := fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1, t₀), (0 : Fin D.d → ℂ)))
    ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)).prodMk
      contDiff_const).contDiffOn
    fun q hq => ⟨⟨hq.1, hq.2.1, mem_univ _⟩, mem_closedBall_self hr0.le⟩
  -- the change of frame
  have hab := isStripCoeff_of_joining h hK hc
  obtain ⟨B, hB, hframe⟩ := exists_framed_strip hp hp' hab 0 hr0 hr hle hsm hdec
    (T := T₀) (max_le hRT₀ hTT) hQs (fun z hz => (hQ z hz).1) hQp' hQm' hQe
    (φp := φp) (φm := φm) fun s hs t ψ ht => hQend s hs t ψ
      (ht.imp (And.imp_left fun e => h1T.trans e.ge)
        (And.imp_left fun e => e.le.trans (neg_le_neg h1T))) (K t)
  obtain ⟨hfred, hidx⟩ := isFredholm_index_linOperator_of_tamedFamily hp hp'
    (htame (CR.rep ξ) hle hedge id fun _ => rfl) hJs
    (htame _ hzero (fun _ _ _ _ => Complex.zero_im) (fun q => (q.1, T₀)) fun _ => rfl)
    (hconst T₀)
    (htame _ hzero (fun _ _ _ _ => Complex.zero_im) (fun q => (q.1, -T₀)) fun _ => rfl)
    (hconst (-T₀)) hlim hdlim (fun k n => (hφ' k n).1) (fun k n => (hφ' k n).2) hB
    (hend T₀ φp (Or.inl ⟨h1T, rfl⟩)) (hend (-T₀) φm (Or.inr ⟨neg_le_neg h1T, rfl⟩))
  simp only [id, Prod.mk.eta] at hfred hidx
  rw [linOperator_congr_strip (K' := fun q => Ring.inverse (Q (q, CR.rep ξ q)) *
    linLead (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) q * Q (q, CR.rep ξ q))
    fun q hq => framedMember_one hK hq.1 _] at hfred hidx
  obtain ⟨hL, hLi⟩ := hframe hfred
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      stripDomain (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hξ.1⟩
  have hder : fderiv ℝ (equation (p := p) Φ K) ξ =
      (fderiv ℝ (stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections D.d p)) :=
    ((((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
        (by simp)).hasFDerivAt.comp ξ
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)).fderiv
  rw [hder]
  refine ⟨hL, fun μ hμ => (hLi.trans hidx).trans ?_⟩
  rw [← hφ] at hμ
  exact ((hind ⟨u, hw⟩ _ (isBallSection_rep hp hp' hξ.1) hξ.2 μ).1 hμ).symm

/-- **The kernel at a regular disk.**  Where the linearised equation is onto, the Maslov index is
not negative and is the dimension of the kernel. -/
theorem finrank_ker_of_surjective (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hsurj : Function.Surjective (fderiv ℝ (equation Φ K) ξ)) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
      (Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker : ℤ) = μ := by
  obtain ⟨hF, hi⟩ := isFredholm_index_equation h hK hp hp' hu hc hξ
  refine ⟨hF.finite_ker, ?_⟩
  rw [← hi μ hμ]
  exact (LinearMap.index_of_surjective hsurj).symm

end FloerAnalysis.Continuation
