/-
Axes in general position to circles, points and other axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Windows

/-!
# Generic axes

An axis `t ↦ ξ t` is tilted to `t ↦ ξ (t + h (1 - t²) I)`, which keeps its ends.  For all but
finitely many `h` the tilted axis misses finitely many given points and leaves its ends off
finitely many given axes, and for almost every `h` it is transverse to finitely many given
circles, so that it crosses them in finitely many points, each in the middle of a window.

## Main results

* `FloerAnalysis.Link.IsAxes.exists_generic`: axes in general position.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open BP

/-- The profile of a tilt: it vanishes at the two ends of the standard axis, and only there. -/
private def tilt (t : ℝ) : ℝ := 1 - t ^ 2

private theorem contDiff_tilt : ContDiff ℝ ∞ tilt := contDiff_const.sub (contDiff_id.pow 2)

private theorem hasDerivAt_tilt (t : ℝ) : HasDerivAt tilt (-(2 * t)) t :=
  ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by simp)

private theorem tilt_ne_zero {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : tilt t ≠ 0 := by
  simp only [tilt, ne_eq, sub_eq_zero]
  nlinarith [ht.1, ht.2]

private theorem shear_tilt_end (h : ℝ) {e : ℝ} (he : tilt e = 0) : shear tilt h e = e := by
  simp [shear, he]

/-- Shears by one profile add up. -/
private theorem shear_tilt_shear_tilt (a b : ℝ) (z : ℂ) :
    shear tilt a (shear tilt b z) = shear tilt (a + b) z := by
  apply Complex.ext
  · simp [shear_re]
  · simp only [shear_im, shear_re]; ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A free germ.**  All but one tilt of a disc leave an end of the axis off another axis. -/
private theorem exists_forall_eventually_notMem {ξ ζ : ℂ → S} {O P : Set ℂ} (hξ : IsDisc ξ O)
    (hζ : IsDisc ζ P) (hP : axisSeg ⊆ P) {e : ℝ} (he : (e : ℂ) ∈ O) (hte : tilt e = 0) :
    ∃ h₁ : ℝ, ∀ h ≠ h₁, ∀ᶠ t : ℝ in 𝓝[≠] e, ξ (shear tilt h t) ∉ ζ '' axisSeg := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have htend : ∀ h, Tendsto (fun t : ℝ => ξ (shear tilt h t)) (𝓝 e) (𝓝 (ξ e)) := fun h => by
    have h1 : ContinuousAt (fun t : ℝ => shear tilt h t) e :=
      ((contDiff_shear h contDiff_tilt).continuous.comp Complex.continuous_ofReal).continuousAt
    have h2 := (hξ.contMDiffOn.continuousOn.continuousAt (hξ.isOpen.mem_nhds he)).tendsto
    simpa [shear_tilt_end h hte, Function.comp_def] using
      h2.comp (show Tendsto (fun t : ℝ => shear tilt h t) (𝓝 e) (𝓝 (e : ℂ)) by
        simpa [shear_tilt_end h hte] using h1.tendsto)
  by_cases hmem : ξ e ∈ ζ '' axisSeg
  swap
  · exact ⟨0, fun h _ => ((htend h).eventually
      ((isCompact_image_axisSeg hζ hP).isClosed.isOpen_compl.mem_nhds hmem)).filter_mono
      nhdsWithin_le_nhds⟩
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀e⟩ := hmem
  have hrP : (r₀ : ℂ) ∈ P := hP ⟨r₀, hr₀, rfl⟩
  set q : ℂ → ℂ := invFunOn ξ O ∘ ζ with hq
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn ξ O) (ξ e) :=
    Manifold.isLocalDiffeomorphAt_invFunOn hξ.isOpen hξ.injOn he (hξ.isLocalDiffeomorphAt he)
  have hq₀ : q r₀ = e := by
    show invFunOn ξ O (ζ r₀) = e
    rw [hr₀e, hξ.injOn.leftInvOn_invFunOn he]
  have hqd : ContDiffAt ℝ ∞ q r₀ := contMDiffAt_iff_contDiffAt.1
    ((hr₀e ▸ hloc.contMDiffAt).comp (r₀ : ℂ)
      (hζ.contMDiffOn.contMDiffAt (hζ.isOpen.mem_nhds hrP)))
  set v : ℂ := fderiv ℝ q r₀ 1 with hv
  have hv0 : v ≠ 0 := by
    have hinj : Bijective (fderiv ℝ q r₀) := by
      rw [← mfderiv_eq_fderiv]
      show Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (invFunOn ξ O ∘ ζ) (r₀ : ℂ))
      rw [mfderiv_comp (r₀ : ℂ) ((hr₀e ▸ hloc.contMDiffAt).mdifferentiableAt (by simp))
        (hζ.mdifferentiableAt hrP)]
      exact ((hr₀e ▸ hloc).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        ((hζ.isLocalDiffeomorphAt hrP).mfderivToContinuousLinearEquiv (by simp)).bijective
    intro h0
    exact one_ne_zero (hinj.1 (h0.trans (map_zero (fderiv ℝ q r₀)).symm))
  have hqr : HasDerivAt (fun r : ℝ => q r) v r₀ := by
    have h1 : HasFDerivAt q (fderiv ℝ q r₀) (r₀ : ℂ) :=
      (hqd.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt r₀ ((hasDerivAt_id r₀).ofReal_comp.congr_deriv Complex.ofReal_one)
  refine ⟨v.im / (-(2 * e) * v.re), fun h hh => ?_⟩
  set φ : ℝ → ℝ := fun r => (q r).im - h * tilt (q r).re with hφ
  have hφd : HasDerivAt φ (v.im - h * (-(2 * e) * v.re)) r₀ := by
    have him : HasDerivAt (fun r : ℝ => (q r).im) v.im r₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r₀ hqr
    have hre : HasDerivAt (fun r : ℝ => (q r).re) v.re r₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r₀ hqr
    have ht : HasDerivAt tilt (-(2 * e)) (q r₀).re := by
      rw [hq₀]; simpa using hasDerivAt_tilt e
    exact him.sub
      ((HasDerivAt.comp r₀ (h₂ := tilt) (h := fun r : ℝ => (q r).re) ht hre).const_mul h)
  have hne : v.im - h * (-(2 * e) * v.re) ≠ 0 := fun h0 => by
    by_cases hvre : v.re = 0
    · exact hv0 (Complex.ext hvre (by simpa [hvre] using h0))
    · have he0 : e ≠ 0 := fun he0 => by simp [tilt, he0] at hte
      exact hh ((eq_div_iff (by simp [he0, hvre])).2 (by linarith))
  have hQ : ∀ᶠ r : ℝ in 𝓝 r₀, ζ (r : ℂ) ∈ ξ '' O ∧ (r ≠ r₀ → φ r ≠ 0) := by
    refine Eventually.and ?_
      ((eventually_nhdsWithin_iff.1 (hφd.eventually_ne hne)).mono fun r hr hr' => hr hr')
    exact ((hζ.contMDiffOn.continuousOn.continuousAt (hζ.isOpen.mem_nhds hrP)).comp
      Complex.continuous_ofReal.continuousAt).preimage_mem_nhds
      ((hξ.isOpen_image hξ.isOpen subset_rfl).mem_nhds ⟨e, he, hr₀e.symm⟩)
  obtain ⟨V, hV, hVo, hr₀V⟩ := _root_.eventually_nhds_iff.1 hQ
  set C : Set S := ζ '' (((↑) : ℝ → ℂ) '' (Icc (-1) 1 \ V)) with hC
  have hsubP : ((↑) : ℝ → ℂ) '' (Icc (-1) 1 \ V) ⊆ P := (image_mono sdiff_subset).trans hP
  have hCc : IsClosed C := (((isCompact_Icc.diff hVo).image
    Complex.continuous_ofReal).image_of_continuousOn
    (hζ.contMDiffOn.continuousOn.mono hsubP)).isClosed
  have heC : ξ e ∉ C := by
    rintro ⟨_, ⟨r, hr, rfl⟩, hre⟩
    have := hζ.injOn (hsubP ⟨r, hr, rfl⟩) hrP (hre.trans hr₀e.symm)
    exact hr.2 (Complex.ofReal_injective this ▸ hr₀V)
  have hsO : ∀ᶠ t : ℝ in 𝓝 e, shear tilt h t ∈ O :=
    (((contDiff_shear h contDiff_tilt).continuous.comp Complex.continuous_ofReal).continuousAt
      (x := e)).preimage_mem_nhds
        (hξ.isOpen.mem_nhds (by simpa [shear_tilt_end h hte] using he))
  filter_upwards [((htend h).eventually (hCc.isOpen_compl.mem_nhds heC)).filter_mono
    nhdsWithin_le_nhds, hsO.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htC htO hte'
  rintro ⟨_, ⟨r, hr, rfl⟩, hrt⟩
  by_cases hrV : r ∈ V
  swap
  · exact htC ⟨_, ⟨r, ⟨hr, hrV⟩, rfl⟩, hrt⟩
  have hqr : q r = shear tilt h t := by
    show invFunOn ξ O (ζ r) = _
    rw [hrt, hξ.injOn.leftInvOn_invFunOn htO]
  refine (hV r hrV).2 (fun hrr => hte' ?_) (by simp [hφ, hqr, shear_re, shear_im])
  have := congrArg Complex.re (hqr.symm.trans (hrr ▸ hq₀))
  simpa [shear_re] using this

/-- **Axes in general position.**  Axes off a closed set can be tilted, keeping their ends, to
axes off the set and off finitely many further points, which leave their ends off given other
axes and cross given embedded circles in finitely many parameters, each of which has windows of
the circle as small as one likes along the axis. -/
theorem IsAxes.exists_generic {k m : ℕ} {ι : Type*} [Finite ι] {x y : Fin k → S} {A : Set S}
    {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ) (hA : IsClosed A) {c : ι → Circle → S}
    (hc : ∀ l, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l)) (hci : ∀ l, Injective (c l))
    (hce : ∀ i l, x i ∉ range (c l) ∧ y i ∉ range (c l)) {F : Set S} (hF : F.Finite)
    (hFe : ∀ i, x i ∉ F ∧ y i ∉ F) {ζ : Fin m → ℂ → S}
    (hζ : ∀ j, ∃ O, BP.IsDisc (ζ j) O ∧ axisSeg ⊆ O) :
    ∃ ξ', IsAxes x y A ξ' ∧ Disjoint (axisSet ξ') F ∧
      (∀ i, (∀ᶠ t : ℝ in 𝓝[>] (-1), ξ' i t ∉ axisSet ζ) ∧
        ∀ᶠ t : ℝ in 𝓝[<] 1, ξ' i t ∉ axisSet ζ) ∧
      ∀ i l, {s : ℝ | s ∈ Icc (-1) 1 ∧ ξ' i s ∈ range (c l)}.Finite ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, ξ' i s ∈ range (c l) → ∀ W ∈ 𝓝 (ξ' i s),
          ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ψ, IsWindow ψ (range (c l)) ∧ ψ '' windowBox ⊆ W ∧
            ∀ u : ℝ, ψ u = ξ' i ((s + δ * u : ℝ) : ℂ) := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  choose O hξ hO using h.isDisc
  choose P hζd hP using hζ
  have hOr : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ O i := fun i t ht => hO i ⟨t, ht, rfl⟩
  have hz : ∀ t : ℝ, shear tilt 0 t = t := fun t => by simp [shear]
  -- small tilts keep the axes disjoint and off `A`
  have hre : Continuous fun z : ℝ × ℝ => (z.2 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hsh : Continuous fun z : ℝ × ℝ => shear tilt z.1 (z.2 : ℂ) :=
    hre.add ((Complex.continuous_ofReal.comp (continuous_fst.mul
      (contDiff_tilt.continuous.comp (Complex.continuous_re.comp hre)))).mul continuous_const)
  have hcont : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      ContinuousAt (fun z : ℝ × ℝ => ξ i (shear tilt z.1 (z.2 : ℂ))) (0, t) := fun i t ht =>
    ContinuousAt.comp (g := ξ i) (by
      simpa [hz] using (hξ i).contMDiffOn.continuousOn.continuousAt
        ((hξ i).isOpen.mem_nhds (hOr i t ht))) hsh.continuousAt
  have hin : ∀ i, ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1,
      shear tilt a t ∈ O i ∧ ξ i (shear tilt a t) ∉ A := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (show ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), shear tilt z.1 (z.2 : ℂ) ∈ O i from
        hsh.continuousAt.preimage_mem_nhds
          ((hξ i).isOpen.mem_nhds (by simpa [hz] using hOr i t ht))).and
        ((hcont i t ht).preimage_mem_nhds (hA.isOpen_compl.mem_nhds (by
          simpa [hz] using disjoint_left.1 (h.avoids i) ⟨_, ⟨t, ht, rfl⟩, rfl⟩)))
  have hdis : ∀ i j, i ≠ j → ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ξ i (shear tilt a.1 (t.1 : ℂ)) ≠ ξ j (shear tilt a.2 (t.2 : ℂ)) := fun i j hij =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun t ht => by
      have h1 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ =>
          (ξ i (shear tilt z.1.1 (z.2.1 : ℂ)), ξ j (shear tilt z.1.2 (z.2.2 : ℂ)))) (0, t) :=
        (ContinuousAt.comp (g := fun z : ℝ × ℝ => ξ i (shear tilt z.1 (z.2 : ℂ)))
          (hcont i t.1 ht.1) (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1))
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)).continuousAt).prodMk
        (ContinuousAt.comp (g := fun z : ℝ × ℝ => ξ j (shear tilt z.1 (z.2 : ℂ)))
          (hcont j t.2 ht.2) (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.2, z.2.2))
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd)).continuousAt)
      refine h1.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds fun he => ?_)
      exact disjoint_left.1 (h.disjoint hij) ⟨_, ⟨t.1, ht.1, rfl⟩, rfl⟩
        ⟨_, ⟨t.2, ht.2, rfl⟩, by simpa [hz] using (mem_diagonal_iff.1 he).symm⟩
  obtain ⟨ε₁, hε₁, hε₁in⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hin)
  obtain ⟨ε₂, hε₂, hε₂d⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (hdis i j))
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  -- the tilts which meet `F` or keep an end on another axis are finitely many
  set g : Fin k → S → ℝ := fun i f =>
    (invFunOn (ξ i) (O i) f).im / tilt (invFunOn (ξ i) (O i) f).re with hg
  have hgerm : ∀ i j, ∀ e ∈ ({-1, 1} : Set ℝ), ∃ h₁ : ℝ, ∀ a ≠ h₁, ∀ᶠ t : ℝ in 𝓝[≠] e,
      ξ i (shear tilt a t) ∉ ζ j '' axisSeg := fun i j e he =>
    exists_forall_eventually_notMem (hξ i) (hζd j) (hP j)
      (hOr i e (by rcases he with rfl | rfl <;> norm_num))
      (by rcases he with rfl | rfl <;> norm_num [tilt])
  choose hl hlspec using fun i j => hgerm i j (-1) (by simp)
  choose hr hrspec using fun i j => hgerm i j 1 (by simp)
  set B : Fin k → Set ℝ := fun i => g i '' F ∪ range (hl i) ∪ range (hr i) with hB
  have hBfin : ∀ i, (B i).Finite := fun i =>
    ((hF.image _).union (finite_range _)).union (finite_range _)
  -- a generic tilt of one axis
  have hstep : ∀ i, ∃ a : ℝ, |a| < ε ∧ a ∉ B i ∧
      ∀ l u, ∀ t ∈ Icc (-1 : ℝ) 1, c l u = ξ i (shear tilt a t) →
        signedArea (HeegaardFloer.velocity (c l) u)
          (curveVelocity (fun t' : ℝ => ξ i (shear tilt a t')) t) ≠ 0 := fun i => by
    obtain ⟨a₀, ha₀, ha₀B⟩ :=
      ((Ioo_infinite (by linarith : -ε < ε)).sdiff (hBfin i)).nonempty
    obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
      ((isOpen_Ioo.sdiff (hBfin i).isClosed).mem_nhds ⟨ha₀, ha₀B⟩)
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ shear tilt a₀ ⁻¹' O i := fun t ht =>
      (hε₁in (y := a₀) (by
        rw [Real.dist_0_eq_abs]
        exact lt_of_lt_of_le (abs_lt.2 ha₀) (min_le_left _ _)) i t ht).1
    have hne : ∀ l u, ∀ t ∈ Icc (-1 : ℝ) 1, c l u = (ξ i ∘ shear tilt a₀) t → tilt t ≠ 0 :=
      fun l u t ht e ht0 => by
      rw [comp_apply, shear_tilt_end _ ht0] at e
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact (hce i l).1 ⟨u, by rw [e]; simpa using h.left i⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact (hce i l).2 ⟨u, by rw [e]; simpa using h.right i⟩
      exact tilt_ne_zero ⟨h1, h2⟩ ht0
    obtain ⟨a, ha, -, htr⟩ := exists_transverse_shear ((hξ i).comp_shear a₀ contDiff_tilt) hmem
      hc contDiff_tilt (fun l u t ht e => Or.inl (hne l u t ht e)) hη
    obtain ⟨h1, h2⟩ := hηV (show a₀ + a ∈ ball a₀ η by simpa [Real.dist_eq] using ha)
    refine ⟨a₀ + a, abs_lt.2 h1, h2, fun l u t ht e => ?_⟩
    have := htr l u t ht (by simpa [comp_apply, shear_tilt_shear_tilt] using e)
    simpa [comp_apply, shear_tilt_shear_tilt] using this
  choose a ha haB hatr using hstep
  have hin' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      shear tilt (a i) t ∈ O i ∧ ξ i (shear tilt (a i) t) ∉ A := fun i =>
    hε₁in (y := a i) (by rw [Real.dist_0_eq_abs]; exact (ha i).trans_le (min_le_left _ _)) i
  have hends : ∀ i, ∀ e : ℝ, tilt e = 0 → (ξ i ∘ shear tilt (a i)) e = ξ i e := fun i e he => by
    rw [comp_apply, shear_tilt_end _ he]
  set ξ' : Fin k → ℂ → S := fun i => ξ i ∘ shear tilt (a i) with hξ'
  have hd' : ∀ i, BP.IsDisc (ξ' i) (shear tilt (a i) ⁻¹' O i) := fun i =>
    (hξ i).comp_shear (a i) contDiff_tilt
  have hax : IsAxes x y A ξ' := by
    refine ⟨fun i => ⟨_, hd' i, ?_⟩, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hin' i t ht).1
    · simpa [hξ', ← h.left i] using hends i (-1) (by norm_num [tilt])
    · simpa [hξ', ← h.right i] using hends i 1 (by norm_num [tilt])
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨_, ⟨t', ht', rfl⟩, e⟩
      refine hε₂d (y := (a i, a j)) ?_ i j hij (t, t') ⟨ht, ht'⟩ e.symm
      simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs]
      exact max_lt ((ha i).trans_le (min_le_right _ _)) ((ha j).trans_le (min_le_right _ _))
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact (hin' i t ht).2
  refine ⟨ξ', hax, ?_, fun i => ⟨?_, ?_⟩, fun i l => ?_⟩
  · refine disjoint_left.2 fun p hp hpF => ?_
    obtain ⟨i, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion.1 hp
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact (hFe i).1 (by simpa [← hax.left i] using hpF)
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact (hFe i).2 (by simpa [← hax.right i] using hpF)
    refine haB i (Or.inl (Or.inl ⟨_, hpF, ?_⟩))
    simp only [hg, hξ', comp_apply, (hξ i).injOn.leftInvOn_invFunOn (hin' i t ht).1]
    simp [shear_re, shear_im, tilt_ne_zero ⟨h1, h2⟩]
  · simp only [axisSet, mem_iUnion, not_exists]
    exact eventually_all.2 fun j => (hlspec i j (a i) fun e => haB i (Or.inl (Or.inr ⟨j, e.symm⟩)))
      |>.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  · simp only [axisSet, mem_iUnion, not_exists]
    exact eventually_all.2 fun j => (hrspec i j (a i) fun e => haB i (Or.inr ⟨j, e.symm⟩))
      |>.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  have hwin : ∀ s ∈ Icc (-1 : ℝ) 1, ξ' i s ∈ range (c l) → ∀ W ∈ 𝓝 (ξ' i s),
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ψ, IsWindow ψ (range (c l)) ∧ ψ '' windowBox ⊆ W ∧
        ∀ u : ℝ, ψ u = ξ' i ((s + δ * u : ℝ) : ℂ) := by
    rintro s hs ⟨u, hu⟩ W hW
    exact eventually_exists_window (hd' i) (hin' i s hs).1 (hc l) (hci l) hu
      (hatr i l u s hs hu) hW
  refine ⟨?_, hwin⟩
  have hK : IsCompact {s : ℝ | s ∈ Icc (-1) 1 ∧ ξ' i s ∈ range (c l)} :=
    isCompact_Icc.of_isClosed_subset (show IsClosed
      (Icc (-1 : ℝ) 1 ∩ (fun s : ℝ => ξ' i s) ⁻¹' range (c l)) from
      ContinuousOn.preimage_isClosed_of_isClosed
        ((hd' i).contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun t ht => (hin' i t ht).1) isClosed_Icc (isCompact_range (hc l).continuous).isClosed)
      fun s hs => hs.1
  refine hK.finite (isDiscrete_iff_nhdsNE.2 fun s hs => inf_principal_eq_bot.2 ?_)
  obtain ⟨δ, hδ, hδ0 : 0 < δ⟩ := ((hwin s hs.1 hs.2 univ univ_mem).and self_mem_nhdsWithin).exists
  obtain ⟨ψ, ⟨V, hψ, hV, hZ⟩, -, hψe⟩ := hδ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ0),
    self_mem_nhdsWithin] with t ht hts htK
  have hu : |(t - s) / δ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδ0, div_le_one hδ0]
    exact le_of_lt (by simpa [Real.dist_eq] using ht)
  have hmem : (((t - s) / δ : ℝ) : ℂ) ∈ V :=
    hV (axisSeg_subset_windowBox ⟨_, abs_le.1 hu, rfl⟩)
  have hψt : ψ (((t - s) / δ : ℝ) : ℂ) = ξ' i t := by
    rw [hψe, mul_div_cancel₀ _ (ne_of_gt hδ0), add_sub_cancel]
  have := (hZ _ hmem).1 (hψt ▸ htK.2)
  exact hts (by
    simpa [sub_eq_zero, ne_of_gt hδ0] using this)

end FloerAnalysis.Link

end
