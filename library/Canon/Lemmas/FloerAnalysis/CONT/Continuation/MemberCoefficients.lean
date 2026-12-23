/-
The coefficients of the members of a space of perturbations in a chart family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySpace
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli

/-!
# The coefficients of the members in a chart

In a chart family a member enters the equation at the point `x` of the strip through the finite
dimensional family of the conjugated paths, at the value of the series at `x` and the time of
`x`.  These are smooth in all variables and static far out, so at convergent parameters the
coefficients converge uniformly on the strip times a smaller ball, with their fibre derivatives.

## Main definitions and results

* `FloerAnalysis.Continuation.conjugatePath J Y`: the paths conjugated by a constant vector.
* `FloerAnalysis.Continuation.familyLead_member`, `FloerAnalysis.Continuation.familyZero_member`:
  the coefficients of a member through them.
* `FloerAnalysis.Continuation.IsPerturbation.isStripCoeff_member`: the strip equation of a member.
* `FloerAnalysis.Continuation.IsPerturbation.eventually_member_close`: uniform convergence.
-/

open Set Filter Function Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {D : PointedDiagram} {m : ℕ}

/-- The paths of the family `J` conjugated by a constant vector. -/
def conjugatePath
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (q : (Fin m → ℝ) × ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  fun s x => perturbed Y q.1 (J q.2 s) x

variable {A : AnalyticData D}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  {x y : SymmetricProductSpace D.Surface D.d}

/-- The leading coefficient of a member. -/
theorem familyLead_member {P : Type*} (c : ℕ → Fin m → ℝ) (z : ℝ × ℝ)
    (b : P × (Fin D.d → ℂ)) :
    familyLead Φ (fun _ : P => member J Y h c) z b =
      chartLead Φ (conjugatePath J Y) z ((series h c z, z.2), b.2) := by
  simp only [familyLead, chartLead, GLUB.chartA, GLUB.flatPath, member, conjugatePath,
    Prod.mk.eta]

/-- The term of order zero of a member. -/
theorem familyZero_member {P : Type*} (c : ℕ → Fin m → ℝ) (z : ℝ × ℝ)
    (b : P × (Fin D.d → ℂ)) :
    familyZero Φ (fun _ : P => member J Y h c) z b =
      chartZero Φ (conjugatePath J Y) z ((series h c z, z.2), b.2) := by
  simp only [familyZero, chartZero, GLUB.chartB, GLUB.flatPath, member, conjugatePath,
    Prod.mk.eta]

namespace IsPerturbation

variable (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O)

include H

/-- The conjugated paths by small vectors are paths of the data. -/
theorem isPath_conjugatePath {q : (Fin m → ℝ) × ℝ} (hq : ‖q.1‖ < 2 * δ) :
    A.IsPath (conjugatePath J Y q) := by
  obtain ⟨τ, hτ, hJ⟩ : ∃ τ ∈ Icc (-T) T, J q.2 = J τ := by
    rcases le_total T q.2 with h1 | h1
    · exact ⟨T, ⟨by linarith [H.time_pos], le_rfl⟩, H.eq_top _ h1⟩
    rcases le_total q.2 (-T) with h2 | h2
    · exact ⟨-T, ⟨le_rfl, by linarith [H.time_pos]⟩, H.eq_bot _ h2⟩
    · exact ⟨q.2, ⟨h2, h1⟩, rfl⟩
  have htame := fun s (hs : s ∈ Icc (0 : ℝ) 1) => H.tame q.1 hq (s, τ) ⟨hs, hτ⟩
  refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨fun s hs x v =>
    perturbed_sq (H.isInvertible q.1 hq x) ((H.isPath q.2).1.1 s hs x) v, fun x₀ => ?_⟩, ?_, ?_⟩
  · exact ((H.contDiffOn_perturbed x₀).comp (contDiff_const.prodMk
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).contDiffOn
      fun a ha => ⟨mem_ball_zero_iff.2 hq, ⟨ha.1, mem_univ q.2⟩, ha.2⟩).congr fun a _ => rfl
  · intro s hs
    simp only [conjugatePath, hJ]
    exact (htame s hs).2.1 s hs
  · intro s hs
    simp only [conjugatePath, hJ]
    exact (htame s hs).2.2 s hs

/-- In a chart family the conjugated paths give coefficients of the strip equation. -/
theorem isStripCoeff_conjugatePath
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x y Φ Ψ V W ρ R) :
    IsStripCoeff (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (univ : Set ℝ)) ρ (R + 1)
      (chartLead Φ (conjugatePath J Y)) (chartZero Φ (conjugatePath J Y)) := by
  have hf : ContDiff ℝ ∞ fun b : ((Fin m → ℝ) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
      (b.1.1, ((b.2.1, b.1.2), b.2.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_snd))
  exact isStripCoeff_chart hc (isOpen_ball.prod isOpen_univ) _
    (fun q hq => (H.isPath_conjugatePath (mem_ball_zero_iff.1 hq.1)).1)
    (fun x₀ => ((H.contDiffOn_perturbed x₀).comp hf.contDiffOn
      fun b hb => ⟨hb.1.1, ⟨hb.2.1, mem_univ _⟩, hb.2.2⟩).congr fun b _ => rfl)
    (fun q hq z hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData
      (H.isPath_conjugatePath (mem_ball_zero_iff.1 hq.1)) hz)
    fun q hq z hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData
      (H.isPath_conjugatePath (mem_ball_zero_iff.1 hq.1)) hz

/-- A member gives coefficients of the strip equation, static beyond `max (R + 1) T`. -/
theorem isStripCoeff_member {x y : D.Generator}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (c : ℕ → Fin m → ℝ) :
    IsStripCoeff univ ρ (max (R + 1) T)
      (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) :=
  isStripCoeff_of_joining (H.isPathJoining_member c) (H.isPath_member c) hc

/-- A function of the value of the series, the point and the fibre that is smooth, as the
coefficients are, converges uniformly with the parameters on compact pieces, with its fibre
derivative. -/
theorem eventually_close_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ) → F}
    (hf : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ) => f q.1 q.2)
      (strip ×ˢ (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (univ : Set ℝ)) ×ˢ ball 0 ρ))
    {r R' : ℝ} (hr : r < ρ) {ι : Type*} {l : Filter ι} {c : ι → ℕ → Fin m → ℝ}
    {c₀ : ℕ → Fin m → ℝ} (hlim : Tendsto c l (𝓝 c₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R') R', ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
      ‖f z ((series h (c i) z, z.2), v) - f z ((series h c₀ z, z.2), v)‖ ≤ ε ∧
        ‖fderiv ℝ (fun v => f z ((series h (c i) z, z.2), v)) v -
          fderiv ℝ (fun v => f z ((series h c₀ z, z.2), v)) v‖ ≤ ε := by
  set U := ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (univ : Set ℝ)
  set S : Set ((ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ)) := strip ×ˢ U ×ˢ ball 0 ρ
  have hSu : UniqueDiffOn ℝ S :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod
      ((isOpen_ball.prod isOpen_univ).prod isOpen_ball).uniqueDiffOn
  set g := fun q : (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ) => f q.1 q.2
  set inc : (Fin D.d → ℂ) →L[ℝ] (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ) :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
  have hd : ∀ q ∈ S, fderiv ℝ (fun v => f q.1 (q.2.1, v)) q.2.2 =
      (fderivWithin ℝ g S q).comp inc := by
    rintro ⟨z, b, v⟩ hq
    have hinc : HasFDerivAt (fun w : Fin D.d → ℂ => ((z, (b, w)) :
        (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ))) inc v :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (b, v)).comp v
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) b v)
    have h0 : HasFDerivWithinAt g (fderivWithin ℝ g S (z, (b, v))) S (z, (b, v)) :=
      ((hf.differentiableOn (by simp)) _ hq).hasFDerivWithinAt
    have hmaps : MapsTo (fun w : Fin D.d → ℂ => ((z, (b, w)) :
        (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ))) (ball 0 ρ) S :=
      fun w hw => ⟨hq.1, hq.2.1, hw⟩
    have h1 := HasFDerivWithinAt.comp (g := g) v h0 hinc.hasFDerivWithinAt hmaps
    exact (h1.hasFDerivAt (isOpen_ball.mem_nhds hq.2.2)).fderiv
  have hmaps : MapsTo (fun a : (ℕ → Fin m → ℝ) × (ℝ × ℝ) × (Fin D.d → ℂ) =>
      (a.2.1, (series h a.1 a.2.1, a.2.1.2), a.2.2))
      (univ ×ˢ ((Icc (0 : ℝ) 1 ×ˢ Icc (-R') R') ×ˢ closedBall 0 r)) S := fun a ha =>
    ⟨⟨ha.2.1.1, mem_univ _⟩, ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), mem_univ _⟩,
      closedBall_subset_ball hr ha.2.2⟩
  have hcont : Continuous fun a : (ℕ → Fin m → ℝ) × (ℝ × ℝ) × (Fin D.d → ℂ) =>
      (a.2.1, (series h a.1 a.2.1, a.2.1.2), a.2.2) :=
    (continuous_fst.comp continuous_snd).prodMk (((H.bumps.continuous_series.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-R') R') ×ˢ closedBall (0 : Fin D.d → ℂ) r) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have key : ∀ {G : Type _} [NormedAddCommGroup G]
      (F' : (ℝ × ℝ) × ((Fin m → ℝ) × ℝ) × (Fin D.d → ℂ) → G), ContinuousOn F' S →
      ∀ᶠ i in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R') R', ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
        ‖F' (z, (series h (c i) z, z.2), v) - F' (z, (series h c₀ z, z.2), v)‖ ≤ ε := by
    intro G _ F' hF'
    obtain ⟨N, hN, hNv⟩ := hK.mem_uniformity_of_prod (q := c₀)
      (f := fun (c : ℕ → Fin m → ℝ) (a : (ℝ × ℝ) × (Fin D.d → ℂ)) =>
        F' (a.1, (series h c a.1, a.1.2), a.2))
      (hF'.comp hcont.continuousOn hmaps) (mem_univ _) (Metric.dist_mem_uniformity hε)
    rw [nhdsWithin_univ] at hN
    filter_upwards [hlim.eventually_mem hN] with i hi z hz v hv
    rw [← dist_eq_norm]
    exact (hNv _ hi (z, v) ⟨hz, hv⟩).le
  filter_upwards [key g hf.continuousOn,
    key (fun q => (fderivWithin ℝ g S q).comp inc)
      ((hf.continuousOn_fderivWithin hSu (by simp)).clm_comp continuousOn_const)]
    with i hi hi' z hz v hv
  refine ⟨hi z hz v hv, ?_⟩
  have hmem : ∀ c, (z, (series h c z, z.2), v) ∈ S := fun c =>
    @hmaps (c, z, v) ⟨mem_univ _, hz, hv⟩
  rw [hd _ (hmem (c i)), hd _ (hmem c₀)]
  exact hi' z hz v hv

/-- **Uniform convergence of the coefficients.**  At convergent parameters the coefficients of the
members converge, with their fibre derivatives, uniformly on the strip times a smaller ball. -/
theorem eventually_member_close {x y : D.Generator}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) {r : ℝ} (hr : r < ρ)
    {ι : Type*} {l : Filter ι} {c : ι → ℕ → Fin m → ℝ} {c₀ : ℕ → Fin m → ℝ}
    (hlim : Tendsto c l (𝓝 c₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ strip, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
      (‖familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h (c i)) z (0, v) -
          familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀) z (0, v)‖ ≤ ε ∧
        ‖fderiv ℝ (fun v => familyLead Φ
            (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h (c i)) z (0, v)) v -
          fderiv ℝ (fun v => familyLead Φ
            (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀) z (0, v)) v‖ ≤ ε) ∧
      ‖familyZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h (c i)) z (0, v) -
          familyZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀) z (0, v)‖ ≤ ε ∧
        ‖fderiv ℝ (fun v => familyZero Φ
            (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h (c i)) z (0, v)) v -
          fderiv ℝ (fun v => familyZero Φ
            (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀) z (0, v)) v‖ ≤ ε := by
  set R' := max (R + 1) T
  have hR' : 0 ≤ R' := H.time_pos.le.trans (le_max_right _ _)
  have hconj := H.isStripCoeff_conjugatePath hc
  filter_upwards [H.eventually_close_of_contDiffOn hconj.contDiffOn_lead (R' := R') hr hlim hε,
    H.eventually_close_of_contDiffOn hconj.contDiffOn_zero (R' := R') hr hlim hε]
    with i hi hi'
  rintro ⟨s, t⟩ hz v hv
  obtain ⟨t', ht', hstat⟩ : ∃ t' ∈ Icc (-R') R', ∀ c : ℕ → Fin m → ℝ,
      ∀ w ∈ ball (0 : Fin D.d → ℂ) ρ,
        familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t) (0, w) =
            familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t') (0, w) ∧
          familyZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t) (0, w) =
            familyZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t') (0, w) := by
    rcases le_total R' t with ht | ht
    · exact ⟨R', ⟨by linarith, le_rfl⟩, fun c w hw =>
        (H.isStripCoeff_member hc c).static_pos s hz.1 t ht (0, w) ⟨mem_univ _, hw⟩⟩
    rcases le_total t (-R') with ht' | ht'
    · exact ⟨-R', ⟨le_rfl, by linarith⟩, fun c w hw =>
        (H.isStripCoeff_member hc c).static_neg s hz.1 t ht' (0, w) ⟨mem_univ _, hw⟩⟩
    · exact ⟨t, ⟨ht', ht⟩, fun c w _ => ⟨rfl, rfl⟩⟩
  have hev : ball (0 : Fin D.d → ℂ) ρ ∈ 𝓝 v :=
    isOpen_ball.mem_nhds (closedBall_subset_ball hr hv)
  have hA : ∀ c : ℕ → Fin m → ℝ,
      (fun w => familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t) (0, w))
        =ᶠ[𝓝 v] fun w => familyLead Φ
          (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t') (0, w) :=
    fun c => mem_of_superset hev fun w hw => (hstat c w hw).1
  have hB : ∀ c : ℕ → Fin m → ℝ,
      (fun w => familyZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t) (0, w))
        =ᶠ[𝓝 v] fun w => familyZero Φ
          (fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c) (s, t') (0, w) :=
    fun c => mem_of_superset hev fun w hw => (hstat c w hw).2
  rw [(hA (c i)).eq_of_nhds, (hA c₀).eq_of_nhds, (hA (c i)).fderiv_eq, (hA c₀).fderiv_eq,
    (hB (c i)).eq_of_nhds, (hB c₀).eq_of_nhds, (hB (c i)).fderiv_eq, (hB c₀).fderiv_eq]
  simp only [familyLead_member, familyZero_member]
  exact ⟨hi (s, t') ⟨hz.1, ht'⟩ v hv, hi' (s, t') ⟨hz.1, ht'⟩ v hv⟩

end IsPerturbation

end FloerAnalysis.Continuation
