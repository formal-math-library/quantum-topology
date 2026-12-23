/-
Charts along a constant strip at a common point of two tori.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex

/-!
# Charts along a constant strip

Let coordinates `z ↦ G z` at `x` make `Tα` the real and `Tβ` the imaginary vectors.  Turning by the
quarter turn `v ↦ i exp (-i π s / 2) v` gives a chart family along the constant strip at `x` in
which both tori are the real vectors on their edges.  In it the term of order zero of the equation
of every family of paths is the constant linear map `v ↦ -i π v / 2`.

## Main definitions and results

* `FloerAnalysis.Continuation.halfAngles d`, `FloerAnalysis.Continuation.quarterTurn d s`.
* `FloerAnalysis.Continuation.turnedChart x G`: the chart family.
* `FloerAnalysis.Continuation.exists_isDiscChart_turnedChart`: it is a chart along the constant
  strip.
* `FloerAnalysis.Continuation.turnedChart_coefficients`: its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.TorusChart

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ}

/-- The angles `-π / 2`. -/
def halfAngles (d : ℕ) : Fin d → ℝ := fun _ => -(Real.pi / 2)

/-- The angles `-π / 2` are no multiples of `π`. -/
theorem halfAngles_ne (k : Fin d) (n : ℤ) : halfAngles d k ≠ n * Real.pi := by
  intro h
  have h2 : (-1 : ℝ) = 2 * n := by
    have := Real.pi_pos
    simp only [halfAngles] at h
    nlinarith
  have h3 : (-1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- The quarter turn `v ↦ i exp (-i π s / 2) v`, the identity at `s = 1` and `i` at `s = 0`. -/
def quarterTurn (d : ℕ) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Gauge.mulI d).comp (endRotation (halfAngles d) s)

/-- Its inverse `v ↦ -exp (i π s / 2) i v`. -/
def quarterTurnBack (d : ℕ) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  -((endRotation (halfAngles d) (-s)).comp (Gauge.mulI d))

/-- The two turns are inverse to each other. -/
theorem quarterTurn_quarterTurnBack (s : ℝ) (v : Fin d → ℂ) :
    quarterTurn d s (quarterTurnBack d s v) = v ∧ quarterTurnBack d s (quarterTurn d s v) = v := by
  have h := endRotation_neg_apply (halfAngles d) (-s) (Complex.I • v)
  rw [neg_neg] at h
  constructor <;> simp only [quarterTurn, quarterTurnBack, ContinuousLinearMap.comp_apply,
    neg_apply, map_neg, Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  · rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rw [neg_neg, endRotation_neg_apply]

/-- The turn preserves the norm. -/
theorem norm_quarterTurn (s : ℝ) (v : Fin d → ℂ) : ‖quarterTurn d s v‖ = ‖v‖ := by
  rw [show quarterTurn d s v =
    (Complex.I * Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I * s)) • v by
      funext k
      simp [quarterTurn, halfAngles, mul_assoc], norm_smul, norm_mul, Complex.norm_I,
    Complex.norm_exp]
  simp

/-- The ends of the turn. -/
theorem quarterTurn_edges (v : Fin d → ℂ) :
    quarterTurn d 0 v = Complex.I • v ∧ quarterTurn d 1 v = v := by
  refine ⟨by simp [quarterTurn, endRotation_zero], funext fun k => ?_⟩
  have h : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_mul_I]
    simp
  simp only [quarterTurn, halfAngles, ContinuousLinearMap.comp_apply, Gauge.mulI_apply,
    endRotation_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_one,
    h]
  rw [← mul_assoc]
  simp

/-- The turn and its inverse are smooth. -/
theorem contDiff_quarterTurn {n : ℕ∞} :
    ContDiff ℝ n (quarterTurn d) ∧ ContDiff ℝ n (quarterTurnBack d) :=
  ⟨contDiff_const.clm_comp (contDiff_endRotation _),
    (((contDiff_endRotation _).comp contDiff_neg).clm_comp contDiff_const).neg⟩

/-- The derivative of the turn is the turn after `-i π / 2`. -/
theorem hasDerivAt_quarterTurn (s : ℝ) :
    HasDerivAt (quarterTurn d)
      ((quarterTurn d s).comp (CR.diagTerm (fun k _ => halfAngles d k) (0, 0))) s := by
  have h := (hasDerivAt_const s (Gauge.mulI d)).clm_comp (hasDerivAt_endRotation (halfAngles d) s)
  show HasDerivAt (fun y => (Gauge.mulI d).comp (endRotation (halfAngles d) y)) _ s
  simpa [quarterTurn, ContinuousLinearMap.comp_assoc] using h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The chart family of coordinates `G` at `x`, turned by the quarter turn. -/
def turnedChart (x : X) (G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
    (q : (ℝ × ℝ) × (Fin d → ℂ)) : X :=
  (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G (quarterTurn d q.1.1 q.2))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x : X} {Tα Tβ : Set X}
  {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} (h0 : (0 : Fin d → ℂ) ∈ G.source)
  (hG0 : G 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) x x)
  (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target)
  (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)

include hGt hG hG' in
/-- Where it is defined the turned chart is smooth with invertible fibre derivative, and it reads
`G` after the turn in the chart at `x`. -/
theorem turnedChart_facts {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : quarterTurn d q.1.1 q.2 ∈ G.source) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (turnedChart x G) q ∧
      turnedChart x G q ∈ (chartAt (Fin d → ℂ) x).source ∧
      (∀ w : (ℝ × ℝ) × (Fin d → ℂ),
        fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G) q w =
          fderiv ℝ G (quarterTurn d q.1.1 q.2) (quarterTurn d q.1.1
            (w.1.1 • CR.diagTerm (fun k _ => halfAngles d k) (0, 0) q.2 + w.2))) ∧
      (GLUB.fibreDeriv (turnedChart x G) q).IsInvertible := by
  set w₀ := quarterTurn d q.1.1 q.2 with hw₀
  set π : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) := fun r => quarterTurn d r.1.1 r.2
  have hπ : ContDiff ℝ ∞ π :=
    (contDiff_quarterTurn.1.comp (contDiff_fst.comp contDiff_fst)).clm_apply contDiff_snd
  have hπd : ∀ w, fderiv ℝ π q w = quarterTurn d q.1.1
      (w.1.1 • CR.diagTerm (fun k _ => halfAngles d k) (0, 0) q.2 + w.2) := fun w => by
    have h := ((hasDerivAt_quarterTurn q.1.1).hasFDerivAt.comp q
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.1)).comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))).clm_apply
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    rw [show fderiv ℝ π q = _ from h.fderiv]
    simp [add_comm]
  have hsrc : (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G w₀) ∈ (chartAt (Fin d → ℂ) x).source := by
    have := (extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_target (hGt (G.map_source hq))
    rwa [extChartAt_source] at this
  have hsm : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (turnedChart x G) q := by
    have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun r => G (π r)) q :=
      ((hG.contDiffAt (G.open_source.mem_nhds hq)).comp q hπ.contDiffAt).contMDiffAt
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (hGt (G.map_source hq)))).comp q h1
  have hgd : ∀ w, fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G) q w =
      fderiv ℝ G w₀ (fderiv ℝ π q w) := fun w => by
    have he : extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G =ᶠ[𝓝 q] fun r => G (π r) := by
      filter_upwards [(G.open_source.preimage hπ.continuous).mem_nhds hq] with r hr
      exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x).right_inv (hGt (G.map_source hr))
    rw [he.fderiv_eq]
    exact DFunLike.congr_fun ((((hG.contDiffAt (G.open_source.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.comp q (hπ.differentiable (by simp) q).hasFDerivAt).fderiv) w
  refine ⟨hsm, hsrc, fun w => (hgd w).trans (by rw [hπd]), ?_⟩
  have hr : ∀ v, fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G) q (0, v) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x) (turnedChart x G q)
        (GLUB.fibreDeriv (turnedChart x G) q v) := fun v =>
    GLUB.fderiv_extChartAt_comp (hsm.mdifferentiableAt (by simp)) hsrc _
  have hinj : ∀ v, GLUB.fibreDeriv (turnedChart x G) q v = 0 → v = 0 := fun v hv => by
    have h1 : fderiv ℝ G w₀ (quarterTurn d q.1.1 v) = 0 := by
      rw [← (show fderiv ℝ π q (0, v) = quarterTurn d q.1.1 v by simp [hπd]), ← hgd, hr,
        show GLUB.fibreDeriv (turnedChart x G) q v = 0 from hv]
      exact map_zero _
    have h2 : quarterTurn d q.1.1 v = 0 := by
      rw [← fderiv_symm_apply_fderiv hG hG' hq (quarterTurn d q.1.1 v), h1]
      exact map_zero _
    rw [← (quarterTurn_quarterTurnBack q.1.1 v).2, h2, map_zero]
  exact ⟨ContinuousLinearEquiv.ofBijective (GLUB.fibreDeriv (turnedChart x G) q)
    (LinearMap.ker_eq_bot'.2 hinj) (LinearMap.range_eq_top.2
      (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hinj)))),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

include h0 hG0 hGt hG hG' in
/-- **The turned chart is a chart along the constant strip.** -/
theorem exists_isDiscChart_turnedChart
    (hα : ∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈ Tα ↔ coordIm d z = 0)
    (hβ : ∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈ Tβ ↔ coordRe d z = 0) :
    ∃ Ψ V W ρ, IsDiscChart Tα Tβ x x (turnedChart x G) Ψ V W ρ 0 ∧
      (∀ q ∈ V, quarterTurn d q.1.1 q.2 ∈ G.source) ∧
      ∀ p : ℝ × ℝ, turnedChart x G (p, 0) = x := by
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 G.open_source 0 h0
  set V : Set ((ℝ × ℝ) × (Fin d → ℂ)) := {q | quarterTurn d q.1.1 q.2 ∈ G.source}
  set W : Set ((ℝ × ℝ) × X) :=
    {q | q.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source ∧ extChartAt 𝓘(ℝ, Fin d → ℂ) x q.2 ∈ G.target}
  set Ψ : (ℝ × ℝ) × X → (Fin d → ℂ) := fun q => quarterTurnBack d q.1.1
    (G.symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x q.2))
  have hπ : Continuous fun r : (ℝ × ℝ) × (Fin d → ℂ) => quarterTurn d r.1.1 r.2 :=
    ((contDiff_quarterTurn (n := 0)).1.continuous.comp
      (continuous_fst.comp continuous_fst)).clm_apply continuous_snd
  have hzero : ∀ p : ℝ × ℝ, turnedChart x G (p, 0) = x := fun p => by
    simp only [turnedChart, map_zero, hG0]
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv (mem_extChartAt_source x)
  have hball : ∀ (s : ℝ) (v : Fin d → ℂ), v ∈ ball (0 : Fin d → ℂ) ρ →
      quarterTurn d s v ∈ G.source := fun s v hv =>
    hρs (mem_ball_zero_iff.2 ((norm_quarterTurn s v).trans_lt (mem_ball_zero_iff.1 hv)))
  refine ⟨Ψ, V, W, ρ, ?_, fun q hq => hq, hzero⟩
  refine
  { radius_pos := hρ
    time_nonneg := le_rfl
    isOpen_source := G.open_source.preimage hπ
    isOpen_target := ?_
    subset_source := fun q hq => hball _ _ hq.2
    contMDiffOn := fun q hq => (turnedChart_facts hGt hG hG' hq).1.contMDiffWithinAt
    isInvertible := fun q hq => (turnedChart_facts hGt hG hG' hq).2.2.2
    contMDiffOn_inverse := ?_
    left_inv := fun q hq => ?_
    right_inv := fun q hq => ?_
    static_pos := fun q t hq _ _ => ⟨hq, rfl⟩
    static_neg := fun q t hq _ _ => ⟨hq, rfl⟩
    zero_pos := fun p _ _ => hzero p
    zero_neg := fun p _ _ => hzero p
    edge_zero := fun t v hv => ?_
    edge_one := fun t v hv => ?_ }
  · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      G.open_target |>.preimage continuous_snd
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun q : (ℝ × ℝ) × X => G.symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x q.2)) W :=
      hG'.contMDiffOn.comp ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
        contMDiff_snd.contMDiffOn fun q hq => by simpa using hq.1) fun q hq => hq.2
    exact (((contDiff_quarterTurn (d := d) (n := ⊤)).2.comp
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      ).contMDiff.comp contMDiff_fst).contMDiffOn.clm_apply h1
  · have hs := hGt (G.map_source hq)
    refine ⟨⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_target hs, ?_⟩, ?_⟩
    · rw [turnedChart, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).right_inv hs]
      exact G.map_source hq
    · simp only [Ψ, turnedChart, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).right_inv hs, G.left_inv hq]
      exact (quarterTurn_quarterTurnBack _ _).2
  · simp only [V, Ψ, turnedChart, mem_ofPred_eq, (quarterTurn_quarterTurnBack _ _).1]
    refine ⟨G.map_target hq.2, ?_⟩
    rw [G.right_inv hq.2]
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv hq.1
  · refine (hβ _ (hball 0 v hv)).trans ?_
    rw [(quarterTurn_edges v).1, coordRe_eq_zero_iff]
    exact forall_congr' fun k => by simp
  · refine (hα _ (hball 1 v hv)).trans ?_
    rw [(quarterTurn_edges v).2]
    exact coordIm_eq_zero_iff

include hGt hG hG' in
/-- **The coefficients in the turned chart.** The leading one is the structure in the coordinates
`G`, turned; the term of order zero is `v ↦ -i π v / 2`. -/
theorem turnedChart_coefficients {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : quarterTurn d q.1.1 q.2 ∈ G.source) :
    GLUB.chartB (turnedChart x G) J q = CR.diagTerm (fun k _ => halfAngles d k) (0, 0) q.2 ∧
      ∀ v, quarterTurn d q.1.1 (GLUB.chartA (turnedChart x G) J q v) =
        changeCoords (coefficients J x) G (q.1.1, quarterTurn d q.1.1 q.2)
          (quarterTurn d q.1.1 v) := by
  obtain ⟨hsm, hsrc, hd, hinv⟩ := turnedChart_facts hGt hG hG' hq
  obtain ⟨hi, hA, hB⟩ :=
    GLUB.chart_coefficients_eq (J := J) (hsm.mdifferentiableAt (by simp)) hsrc hinv
  have hg : (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G) q =
      G (quarterTurn d q.1.1 q.2) :=
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x).right_inv (hGt (G.map_source hq))
  refine ⟨?_, fun v => ?_⟩
  · rw [hB]
    refine hi.bijective.1 ?_
    rw [hi.self_apply_inverse]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hd]
    simp
  · have h := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      ((fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x ∘ turnedChart x G) q).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) (L v)) hA
    simp only [ContinuousLinearMap.comp_apply, hi.self_apply_inverse] at h
    simp only [ContinuousLinearMap.inr_apply, hd, zero_smul, Prod.fst_zero, zero_add, hg] at h
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [← h, fderiv_symm_apply_fderiv hG hG' hq]

end FloerAnalysis.Continuation
