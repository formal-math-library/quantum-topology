/-
Linearised operators with turned tame structures, static at the ends, are bijective.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex

/-!
# Bijective linearised operators

Let `K (s, t)` be complex structures of `ℂ^d` on the strip that do not depend on `t` beyond a time,
and let the rotations of speeds `φ`, with angles outside `π ℤ`, turn them into structures tamed by
one Hermitian form for which the real vectors and their rotations at time one are isotropic.
Scaling towards `i` is a tamed family, whose turned members are tamed by the same form; so the
operator `∂_s + K ∂_t + i diag φ` on sections with real edge values has index zero, and it is
bounded below, hence bijective.  This is the linearisation at a constant strip at a transverse
intersection point.

## Main results

* `FloerAnalysis.TR.isTamedFamily_scaleToI`: the scaled structures form a tamed family.
* `FloerAnalysis.TR.bijective_linOperator_of_turned`: the operator is bijective.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis.TR

open Gauge Scaling

variable {d : ℕ}

/-- A family that does not depend on `t` beyond a time `T` has limits at the ends, with its
derivative. -/
theorem hasEndLimits_of_static {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}
    {Jp Jm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hp : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ q.2.2 →
      J q = Jp (q.1, q.2.1))
    (hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q.2.2 ≤ -T →
      J q = Jm (q.1, q.2.1)) :
    HasEndLimits J Jp Jm ∧
      HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  set S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hS
  have haux : ∀ {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {U : Set ℝ} {l : Filter ℝ},
      IsOpen U → U ∈ l → ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => P (q.1, q.2.1)) S →
      (∀ q ∈ S, q.2.2 ∈ U → J q = P (q.1, q.2.1)) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto J (endFilter τ s l) (𝓝 (P (τ, s))) ∧
          Tendsto (fderivWithin ℝ J S) (endFilter τ s l)
            (𝓝 (fderivWithin ℝ (fun q => P (q.1, q.2.1)) S (τ, s, 0))) := by
    intro P U l hU hUl hPs heq τ hτ s hs
    have hmem : ∀ᶠ q in endFilter τ s l, q ∈ S ∧ q.2.2 ∈ U :=
      (eventually_mem_endFilter τ s l).and
        ((tendsto_snd.comp tendsto_snd).eventually hUl)
    have hPc : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hPs.continuousOn.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun a ha => ⟨ha.1, ha.2, trivial⟩
    have hPd : DifferentiableOn ℝ P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hPs.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun a ha => ⟨ha.1, ha.2, trivial⟩).differentiableOn (f := P) (by simp)
    refine ⟨?_, ?_⟩
    · refine Tendsto.congr' (hmem.mono fun q hq => (heq q hq.1 hq.2).symm) ?_
      refine (hPc (τ, s) ⟨hτ, hs⟩).tendsto.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ?_
      rw [nhdsWithin_prod_eq]
      exact tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
    · have hd : ∀ q ∈ S, q.2.2 ∈ U → fderivWithin ℝ J S q =
          fderivWithin ℝ (fun q => P (q.1, q.2.1)) S (q.1, q.2.1, 0) := fun q hq hqU => by
        rw [← fderivWithin_static hPd hq]
        refine EventuallyEq.fderivWithin_eq ?_ (heq q hq hqU)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hU.preimage (continuous_snd.comp continuous_snd)).mem_nhds hqU)] with r hr hrU
          using heq r hr hrU
      refine Tendsto.congr' (hmem.mono fun q hq => (hd q hq.1 hq.2).symm) ?_
      have hDc : ContinuousOn (fun a : ℝ × ℝ => fderivWithin ℝ (fun q => P (q.1, q.2.1)) S
          (a.1, a.2, 0)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (hPs.continuousOn_fderivWithin uniqueDiffOn_domain (by simp)).comp
          (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun a ha => ⟨ha.1, ha.2, trivial⟩
      refine (hDc (τ, s) ⟨hτ, hs⟩).tendsto.comp
        (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ?_
      rw [nhdsWithin_prod_eq]
      exact tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have htop := haux (isOpen_Ioi (a := T)) (Ioi_mem_atTop T) hJps fun q hq hqU =>
    hp q hq (mem_Ioi.1 hqU).le
  have hbot := haux (isOpen_Iio (a := -T)) (Iio_mem_atBot (-T)) hJms fun q hq hqU =>
    hm q hq (mem_Iio.1 hqU).le
  exact ⟨⟨hJs.continuousOn, fun τ hτ s hs => (htop τ hτ s hs).1,
      fun τ hτ s hs => (hbot τ hτ s hs).1⟩,
    hJs.continuousOn_fderivWithin uniqueDiffOn_domain (by simp),
    fun τ hτ s hs => (htop τ hτ s hs).2, fun τ hτ s hs => (hbot τ hτ s hs).2⟩

/-- If a Hermitian form `β` tames a structure turned by a rotation, then it tames its scalings
towards `i`, turned alike, and the two inverses that scaling needs exist. -/
theorem scaleToI_turned_pos {φ : Fin d → ℝ} {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hskew : ∀ v w, β v w = -β w v) (hI : ∀ v w, β (Complex.I • v) (Complex.I • w) = β v w)
    (hpos : ∀ v, v ≠ 0 → 0 < β v (Complex.I • v)) {s : ℝ}
    {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hsq : ∀ v, J (J v) = -v)
    (hJ : ∀ v, v ≠ 0 → 0 < β (endRotation φ s v) (endRotation φ s (J v)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsUnit (J + Scaling.mulI (Fin d → ℂ)) ∧ IsUnit (1 + τ • deviation J) ∧
      scaleToI τ J * scaleToI τ J = -1 ∧
      ∀ v, v ≠ 0 → 0 < β (endRotation φ s v) (endRotation φ s (scaleToI τ J v)) := by
  set R := endRotation φ s
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    β.bilinearComp R ((Scaling.mulI (Fin d → ℂ)).comp R) with hB
  have hBv : ∀ v w, B v w = β (R v) (Complex.I • R w) := fun v w => by simp [hB]
  have hii : ∀ v, Complex.I • Complex.I • v = -(v : Fin d → ℂ) := fun v => by simp [smul_smul]
  have hsymm : ∀ v w, B v w = B w v := fun v w => by
    rw [hBv, hBv, ← hI (R v) (Complex.I • R w), hii, map_neg]
    exact (hskew (R w) (Complex.I • R v)).symm
  have hR : ∀ v, R (Complex.I • v) = Complex.I • R v := endRotation_smul_I φ s
  have hBI : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w := fun v w => by
    rw [hBv, hBv, hR, hR, hI]
  have hR0 : ∀ v, v ≠ 0 → R v ≠ 0 := fun v hv h => hv (by
    rw [← endRotation_neg_apply φ s v, show endRotation φ s v = 0 from h, map_zero])
  have hBpos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => (hBv v v).symm ▸ hpos _ (hR0 v hv)
  have hBJ : ∀ v w, B (Complex.I • v) w = β (R v) (R w) := fun v w => by rw [hBv, hR, hI]
  have hsq' : J * J = -1 := ContinuousLinearMap.ext hsq
  have hJ' : ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (J v) := fun v hv =>
    (hBJ v (J v)).symm ▸ hJ v hv
  have hu := isUnit_one_add_smul_deviation B hsymm hBI hBpos hsq' hJ' hτ
  exact ⟨isUnit_add_mulI_of_pos B hBpos hJ', hu, scaleToI_mul_self hu,
    fun v hv => hBJ v _ ▸ scaleToI_pos B hsymm hBI hBpos hsq' hJ' hτ hv⟩

variable {φ : Fin d → ℝ} {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
  (hskew : ∀ v w, β v w = -β w v) (hI : ∀ v w, β (Complex.I • v) (Complex.I • w) = β v w)
  (hpos : ∀ v, v ≠ 0 → 0 < β v (Complex.I • v))
  (hiso : ∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
    β v w = 0 ∧ β (endRotation φ 1 v) (endRotation φ 1 w) = 0)
  {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hKs : ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ univ))
  (hsq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, K x (K x v) = -v)
  (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, v ≠ 0 →
    0 < β (endRotation φ x.1 v) (endRotation φ x.1 (K x v)))

include hskew hI hpos hiso hKs hsq htame in
/-- Scaled towards `i`, turned tame structures form a smooth tamed family, whose turned members
are tamed by the same form. -/
theorem isTamedFamily_scaleToI :
    IsTamedFamily (fun q : ℝ × ℝ × ℝ => scaleToI q.1 (K (q.2.1, q.2.2))) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => scaleToI q.1 (K (q.2.1, q.2.2)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, v ≠ 0 →
        0 < β v (endRotation φ x.1 (scaleToI τ (K x) (endRotation φ (-x.1) v))) := by
  have key := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =>
    scaleToI_turned_pos (φ := φ) hskew hI hpos (hsq x hx) (htame x hx) hτ
  refine ⟨⟨fun τ hτ s hs t v => DFunLike.congr_fun (key τ hτ (s, t) ⟨hs, trivial⟩).2.2.1 v,
    fun s _ t v => ?_, fun τ hτ s hs t => ⟨β.bilinearComp (endRotation φ s) (endRotation φ s),
      fun v hv => ?_, fun he x y hx hy => ?_⟩⟩, fun q hq => ?_, fun τ hτ x hx v hv => ?_⟩
  · simp only [scaleToI_zero]
    rfl
  · simp only [ContinuousLinearMap.bilinearComp_apply, endRotation_smul_I]
    refine ⟨hpos _ fun h => hv ?_, (key τ hτ (s, t) ⟨hs, trivial⟩).2.2.2 v hv⟩
    rw [← endRotation_neg_apply φ s v, h, map_zero]
  · simp only [ContinuousLinearMap.bilinearComp_apply]
    rcases he with rfl | rfl
    · simpa [endRotation_zero] using (hiso x y hx hy).1
    · exact (hiso x y hx hy).2
  · have hx : (q.2.1, q.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hq.2.1, trivial⟩
    obtain ⟨h₁, h₂, -⟩ := key q.1 hq.1 _ hx
    exact ContDiffAt.comp_contDiffWithinAt
      (g := fun r : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleToI r.1 r.2)
      (f := fun q : ℝ × ℝ × ℝ => (q.1, K (q.2.1, q.2.2))) q (contDiffAt_scaleToI h₁ h₂)
      (contDiff_fst.contDiffWithinAt.prodMk ((hKs _ hx).comp q
        ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)).contDiffWithinAt
        (fun r (hr : r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =>
          show (r.2.1, r.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨hr.2.1, trivial⟩)))
  · have h := (key τ hτ x hx).2.2.2 (endRotation φ (-x.1) v) fun h => hv (by
      rw [← endRotation_neg_apply φ (-x.1) v, h, map_zero])
    rwa [show endRotation φ x.1 (endRotation φ (-x.1) v) = v by
      simpa using endRotation_neg_apply φ (-x.1) v] at h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi) (hT : 0 ≤ T)
  (htop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ T, K (s, t) = K (s, T))
  (hbot : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -T, K (s, t) = K (s, -T))

include hskew hI hpos hiso hKs hsq htame hp hp' hφ hT htop hbot in
/-- **Operators with turned tame structures, static at the ends, are bijective.** -/
theorem bijective_linOperator_of_turned :
    Function.Bijective (linOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := p) K
      fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) := by
  set B₀ := CR.diagTerm (d := d) (fun k _ => φ k) (0, 0) with hB₀
  set J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    scaleToI q.1 (K (q.2.1, q.2.2)) with hJdef
  obtain ⟨hJ, hJs, hJt⟩ := isTamedFamily_scaleToI hskew hI hpos hiso hKs hsq htame
  have hend : ∀ t₀ : ℝ, ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => K (x.1, t₀)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun t₀ => hKs.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx.1, trivial⟩
  have hst := fun t₀ => isTamedFamily_scaleToI (K := fun x : ℝ × ℝ => K (x.1, t₀)) hskew hI hpos
    hiso (hend t₀) (fun x hx => hsq _ ⟨hx.1, trivial⟩) fun x hx => htame (x.1, t₀) ⟨hx.1, trivial⟩
  set Jp : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a => scaleToI a.1 (K (a.2, T)) with hJp
  set Jm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a => scaleToI a.1 (K (a.2, -T)) with hJm
  obtain ⟨hlim, hdlim⟩ := hasEndLimits_of_static (J := J) (T := T) (Jp := Jp) (Jm := Jm) hJs
    (hst T).2.1 (hst (-T)).2.1
    (fun q hq h => by simp only [J, Jp, htop _ hq.2.1 _ h])
    (fun q hq h => by simp only [J, Jm, hbot _ hq.2.1 _ h])
  have htp : ∀ t₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTurnedTame φ (fun a => scaleToI a.1 (K (a.2, t₀))) τ := fun t₀ τ hτ =>
    ⟨β, hskew, hiso, fun s hs v hv => (hst t₀).2.2 τ hτ (s, t₀) ⟨hs, trivial⟩ v hv⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hF, hi⟩ := isFredholm_index_linOperator_of_tamedFamily (p := p) hp hp' hJ hJs
    (Jp := Jp) (Jm := Jm) (hst T).1 (hst T).2.1 (hst (-T)).1 (hst (-T)).2.1 hlim hdlim
    (A := fun _ => B₀) (φp := φ) (φm := φ) hφ hφ (hasEndLimits_static continuousOn_const)
    (htp T) (htp (-T))
  -- uniform taming, by compactness
  obtain ⟨c, hc, hct⟩ : ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      c * ‖v‖ ^ 2 ≤ β v (endRotation φ x.1 (J (1, x.1, x.2) (endRotation φ (-x.1) v))) := by
    set S := (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) ×ˢ Metric.sphere (0 : Fin d → ℂ) 1
    have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
    have hrc : Continuous (endRotation φ) := (contDiff_endRotation φ (n := 0)).continuous
    have hq : ContinuousOn (fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
        β a.2 (endRotation φ a.1.1 (J (1, a.1.1, a.1.2) (endRotation φ (-a.1.1) a.2)))) S :=
      (β.continuous.comp continuous_snd).continuousOn.clm_apply
        ((hrc.comp (continuous_fst.comp continuous_fst)).continuousOn.clm_apply
          ((hJs.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn
            fun a ha => ⟨h1, ha.1.1, trivial⟩).clm_apply
            ((hrc.comp (continuous_fst.comp continuous_fst).neg).continuousOn.clm_apply
              continuous_snd.continuousOn)))
    obtain ⟨c, hc, hc'⟩ := hS.exists_forall_le' hq (a := 0) fun a ha => hJt 1 h1 a.1
      ⟨ha.1.1, trivial⟩ a.2 (ne_zero_of_mem_unit_sphere ⟨a.2, ha.2⟩)
    refine ⟨c, hc, fun x hx v => ?_⟩
    set t' := max (-T) (min T x.2) with ht'
    have ht : t' ∈ Icc (-T) T := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have he : J (1, x.1, x.2) = J (1, x.1, t') := by
      simp only [J, ht']
      rcases le_total T x.2 with h | h
      · rw [htop _ hx.1 _ h, min_eq_left h, max_eq_right (by linarith)]
      rcases le_total x.2 (-T) with h' | h'
      · rw [hbot _ hx.1 _ h', min_eq_right h, max_eq_left h']
      · rw [min_eq_right h, max_eq_right h']
    rw [he]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu := hc' ((x.1, t'), ‖v‖⁻¹ • v) ⟨⟨hx.1, ht⟩, by simp [norm_smul, hn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at hu
    calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * β v (endRotation φ x.1
          (J (1, x.1, t') (endRotation φ (-x.1) v)))) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp
  obtain ⟨C, hC⟩ := exists_norm_le_linOperator_of_turned (p := p) hp hp' hφ hJ hJs (Jp := Jp)
    (Jm := Jm) (hst T).1 (hst T).2.1 (hst (-T)).1 (hst (-T)).2.1 hlim hdlim h1 hskew hiso hc hct
  have heq : linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
      (p := p) (fun x => J (1, x.1, x.2)) (fun _ => B₀) = linOperator K fun _ => B₀ := by
    obtain ⟨a, ha⟩ := hlim.exists_bound
    have hE : EqOn (fun x : ℝ × ℝ => J (1, x.1, x.2)) K (Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx =>
      scaleToI_one (ContinuousLinearMap.ext (hsq x hx))
        (scaleToI_turned_pos (φ := φ) hskew hI hpos (hsq x hx) (htame x hx) h1).1
    refine ContinuousLinearMap.ext fun η => Lp.ext ?_
    have hA : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J (1, x.1, x.2)‖ ≤ max a ‖B₀‖ ∧
        ‖B₀‖ ≤ max a ‖B₀‖ := fun x hx =>
      ⟨(ha _ ⟨h1, hx.1, trivial⟩).trans (le_max_left _ _), le_max_right _ _⟩
    filter_upwards [linOperator_ae_eq (hKs.continuousOn.congr hE) continuousOn_const ⟨_, hA⟩ η,
      linOperator_ae_eq hKs.continuousOn continuousOn_const
        ⟨_, fun x hx => ⟨(congrArg norm (hE hx)).symm.trans_le (hA x hx).1, (hA x hx).2⟩⟩ η,
      CR.ae_mem_strip] with x h₁ h₂ hx
    rw [h₁, h₂, show J (1, x.1, x.2) = K x from hE hx]
  rw [heq] at hF hi hC
  rw [sub_self] at hi
  have hinj : Function.Injective (linOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := p) K fun _ => B₀) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ => norm_le_zero_iff.1 (by simpa [hξ] using hC ξ)
  refine ⟨hinj, ?_⟩
  rw [LinearMap.index_of_injective (f := (linOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := p) K fun _ => B₀).toLinearMap) hinj, neg_eq_zero,
    Nat.cast_eq_zero] at hi
  have := hF.finite_coker
  exact LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 hi))

end FloerAnalysis.TR
