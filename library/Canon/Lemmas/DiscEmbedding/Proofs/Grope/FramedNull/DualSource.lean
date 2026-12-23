import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Corner
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.SimpleSheet
import Canon.Lemmas.DiscEmbedding.Grope.StageChart
import Canon.Lemmas.DiscEmbedding.Proofs.Good.DualStep
import Canon.Lemmas.DiscEmbedding.Tower.DualSphereDiscs

/-!
# Dual discs from dual tori

A dual torus of a disc, all low levels of which lie in `W` and meet a closed set `S` in the
periods alone, with curves null-homotopic in `W \ S`, is compressed to a dual disc of the sheet
of `S` through the periods.  As the level varies the periods sweep an open part of the disc,
which so has dual discs in `W \ S`.

## Main results

* `DiscEmbedding.DualToriOf.exists_open_hasDualDiscs`: dual discs over an open part of the disc.
* `DiscEmbedding.DualTori.exists_hasDualDiscs`: at a simple point, in the complement of the discs.
* `DiscEmbedding.DualTori.exists_hasMeridianDiscs`: meridian discs in the complement of the discs.
* `DiscEmbedding.TubedDiscs.exists_hasDualDiscs_kept`: at a kept point, in the complement of the
  stages.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- The torus of a tube read with its fibre first: a chart about a period. -/
private theorem isSheetChart_swap {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) {W S : Set M}
    {N : ℝ} (hmemW : ∀ z w, w.re < N → R (z, w) ∈ W)
    (hmemS : ∀ z w, w.re < N → (R (z, w) ∈ S ↔ z ∈ gaussLattice)) :
    IsSheetChart J (W \ S) (fun p => R (p.2, p.1))
      ({w : ℂ | w.re < N} ×ˢ ball (0 : ℂ) (1 / 2)) := by
  have hshort : ∀ z : ℂ, ‖z‖ < 1 → (z ∈ gaussLattice ↔ z = 0) := fun z hz =>
    ⟨fun hl => by_contra fun h0 => (one_le_norm_of_mem_gaussLattice hl h0).not_gt hz,
      fun h0 => h0 ▸ zero_mem _⟩
  refine ⟨(isOpen_lt Complex.continuous_re continuous_const).prod isOpen_ball, fun p _ => ?_,
    fun p hp q hq he => ?_, fun p _ => hR.mem_interior _, fun p hp => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (g := R) _ _
      ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph p)
      (hR.isLocalDiffeomorphAt _)
  · obtain ⟨h1, h2⟩ := (hR.eq_iff (p.2, p.1) (q.2, q.1)).1 he
    refine Prod.ext h1 (sub_eq_zero.1 ((hshort _ ?_).1 h2)).symm
    linarith [norm_sub_le q.2 p.2, mem_ball_zero_iff.1 hp.2, mem_ball_zero_iff.1 hq.2]
  · rw [Set.mem_sdiff, hmemS _ _ hp.1, hshort _ ((mem_ball_zero_iff.1 hp.2).trans (by norm_num))]
    exact and_iff_right (hmemW _ _ hp.1)

variable [T2Space M] [SecondCountableTopology M]

/-- **Dual discs at the periods of a torus.** -/
private theorem hasDualDiscs_periods (hdim : finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) {X W S : Set M} (hW : IsOpen W)
    (hWX : W ⊆ J.interior M \ X) (hS : IsClosed S)
    (hthin : ∀ K ⊆ J.interior M \ X, IsCompact K → ∃ N : ℝ, ∀ z w, w.re < N → R (z, w) ∉ K)
    {N : ℝ} (hmemW : ∀ z w, w.re < N → R (z, w) ∈ W)
    (hmemS : ∀ z w, w.re < N → (R (z, w) ∈ S ↔ z ∈ gaussLattice))
    (hnull : ∀ w, w.re < N → IsNullIn (W \ S) R (Complex.I / 2) 1 w ∧
      IsNullIn (W \ S) R (1 / 2) Complex.I w) {w : ℂ} (hw : w.re < N) :
    HasDualDiscs J (W \ S) (fun p => R (p.2, p.1)) w := by
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  set L₀ : ℝ := N - 1
  have hlow : ∀ v : ℂ, v.re ≤ 0 → ((L₀ : ℂ) + v).re < N := fun v hv => by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  let Dsys : DualSystem J (W \ S) Unit :=
    { torus := fun _ p => R (p.1, (L₀ : ℂ) + p.2)
      isTube := fun _ => hR.translate_snd _
      mem_iff := fun _ z v hv => by
        rw [Set.mem_sdiff, hmemS _ _ (hlow v hv)]
        exact and_iff_right (hmemW _ _ (hlow v hv))
      thin := fun K hK hKc => by
        obtain ⟨N₁, hN₁⟩ := hthin K (fun y hy => hWX (hK hy).1) hKc
        refine ⟨N₁ - L₀, fun _ z v hv => hN₁ z _ ?_⟩
        rw [Complex.add_re, Complex.ofReal_re]
        linarith
      eq_or_ne := fun _ _ => Or.inl rfl
      null_fst := fun _ v hv => (hnull _ (hlow v hv)).1
      null_snd := fun _ v hv => (hnull _ (hlow v hv)).2 }
  set ν := (finBasis ℝ (ℂ × ℂ)).orientation
  obtain ⟨o', hpos⟩ : ∃ o' : Manifold.Orientation J M, ∀ p,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' (Dsys.torus ()) p := by
    have ht := Dsys.isTube ()
    have hconst : ∀ o' : Manifold.Orientation J M,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' (Dsys.torus ()) 0 →
        ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' (Dsys.torus ()) p :=
      fun o' h p => h.of_isPreconnected isPreconnected_univ
        (fun q _ => ht.contMDiff.contMDiffAt.of_le (by simp))
        (fun q _ => ht.bijective_mfderiv q) (mem_univ 0) (mem_univ p)
    rcases Manifold.Orientation.preservesAt_or_neg _ o (ht.bijective_mfderiv 0) with h | h
    exacts [⟨o, hconst o h⟩, ⟨-o, hconst (-o) h⟩]
  obtain ⟨δ, -, -⟩ := Dsys.exists_dualDisc_null hdim (hW.sdiff hS)
    (fun y hy => (hWX hy.1).1) () hpos
  obtain ⟨hc, hc4⟩ := δ.holeRadius_mem
  set c := δ.holeRadius
  set L : ℂ := (L₀ : ℂ) + δ.level
  have hL : L.re < N := hlow _ (by simpa using δ.level_nonpos)
  obtain ⟨r, hr, hgerm⟩ := δ.germ
  have hscale : ∀ q : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℂ × ℂ => (p.1, c • p.2)) q := fun q =>
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
        (Units.mk0 _ hc.ne'))).toDiffeomorph.isLocalDiffeomorph q
  have hdom : ∀ y : ℂ, ‖y‖ < 2 →
      (y, c • (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) δ.disc.radius := fun y hy =>
    ⟨mem_ball_zero_iff.2 hy, by rw [smul_zero]; exact mem_ball_self δ.disc.radius_pos⟩
  have hδ : IsRimDisc J (W \ S) (dualGerm (fun p => R (p.2, p.1)) L c)
      (fun p => δ.disc.toFun () (p.1, c • p.2)) := by
    refine ⟨fun y hy => IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (p.1, c • p.2))
        (g := δ.disc.toFun ()) _ _ (hscale _) (δ.disc.isLocalDiffeomorphAt_toFun () (hdom y hy)),
      ⟨min (1 - r) (min 1 (δ.disc.radius / c)),
        lt_min (by linarith) (lt_min one_pos (div_pos δ.disc.radius_pos hc)),
        fun y v hy hv => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨hy1, hy2, hy3⟩ : |‖y‖ - 1| < 1 - r ∧ |‖y‖ - 1| < 1 ∧ ‖v‖ < δ.disc.radius / c := by
        exact ⟨hy.trans_le (min_le_left _ _),
          hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      rw [hgerm y (c • v) (by linarith [(abs_lt.1 hy1).1]) (by linarith [(abs_lt.1 hy2).2])
        (by rw [norm_smul, Real.norm_of_nonneg hc.le, mul_comm]; exact (lt_div_iff₀ hc).1 hy3)]
      show R ((c : ℂ) / y, (L₀ : ℂ) + ((δ.level : ℂ) + c • v)) = R (c • y⁻¹, L + c • v)
      rw [add_assoc, Complex.real_smul (x := c) (z := y⁻¹), div_eq_mul_inv]
    · rw [smul_zero]
      exact δ.support_subset (mem_iUnion.2 ⟨(), y, mem_closedBall_zero_iff.2 hy.le, rfl⟩)
  have hchart := isSheetChart_swap hR hmemW hmemS
  have hU : ∀ v : ℂ, v.re < N →
      (v, (0 : ℂ)) ∈ {w : ℂ | w.re < N} ×ˢ ball (0 : ℂ) (1 / 2) := fun v hv =>
    ⟨hv, mem_ball_self (by norm_num)⟩
  refine (eventually_dualDisc_of_isRimDisc hchart hc (fun v hv => ⟨hL, ?_⟩) hδ).slide hchart
    (isOpen_lt Complex.continuous_re continuous_const)
    ((convex_Iio N).linear_preimage Complex.reLm).isPreconnected hU hL hw
  rw [mem_ball_zero_iff]
  linarith

variable {ι : Type*} {X W S : Set M}

/-- **Dual discs over an open part of a disc.**  The periods of the low levels of its torus fill
an open part of the disc, at each point of which the disc, wherever it is a sheet of `S`, has
dual discs in `W \ S`. -/
theorem DualToriOf.exists_open_hasDualDiscs (hdim : finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) {D : PlumbedDiscs J M ι} {S₀ : ι → Set M}
    (DT : DualToriOf J X S₀) (i : ι)
    (hW : IsOpen W) (hWX : W ⊆ J.interior M \ X) (hS : IsClosed S) {N : ℝ}
    (hmemW : ∀ z w, w.re < N → DT.torus i (z, w) ∈ W)
    (hmemS : ∀ z w, w.re < N → (DT.torus i (z, w) ∈ S ↔ z ∈ gaussLattice))
    (hmemD : ∀ w : ℂ, w.re < N → DT.torus i (0, w) ∈ D.disc i)
    (hnull : ∀ w, w.re < N → IsNullIn (W \ S) (DT.torus i) (Complex.I / 2) 1 w ∧
      IsNullIn (W \ S) (DT.torus i) (1 / 2) Complex.I w) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ Ω.Nonempty ∧ ∀ x ∈ Ω, ‖x‖ < 1 ∧ x ∉ D.centres i ∧
      D.toFun i (x, 0) ∈ W ∩ S ∧ ∀ U, IsSheetChart J (W \ S) (D.toFun i) U →
        (x, (0 : ℂ)) ∈ U → HasDualDiscs J (W \ S) (D.toFun i) x := by
  have hN' : ∀ w : ℂ, w.re < min N 0 → w.re < N := fun w hw => hw.trans_le (min_le_left _ _)
  set C : ℂ × ℂ → M := fun p => DT.torus i (p.2, p.1)
  have hchart := isSheetChart_swap (DT.isTube i) (N := min N 0)
    (fun z w hw => hmemW z w (hN' w hw)) (fun z w hw => hmemS z w (hN' w hw))
  have hdual : ∀ w : ℂ, w.re < min N 0 → HasDualDiscs J (W \ S) C w := fun w hw =>
    hasDualDiscs_periods hdim o (DT.isTube i) hW hWX hS
      (fun K hK hKc => (DT.thin K hK hKc).imp fun _ h => h i)
      (fun z w hw => hmemW z w (hN' w hw)) (fun z w hw => hmemS z w (hN' w hw))
      (fun w hw => hnull w (hN' w hw)) hw
  -- the points of the disc under the periods
  set P : Set ℂ := {x | ‖x‖ ≤ 1 ∧ ∃ w : ℂ, w.re < min N 0 ∧ D.toFun i (x, 0) = C (w, 0)}
  refine ⟨interior P \ D.centres i, isOpen_interior.sdiff (D.finite_centres i).isClosed, ?_,
    fun x hx => ?_⟩
  swap
  · obtain ⟨-, w, hw, he⟩ := interior_subset hx.1
    have hx1 : ‖x‖ < 1 := by
      have h := interior_mono (s := P) (t := closedBall (0 : ℂ) 1)
        (fun y hy => mem_closedBall_zero_iff.2 hy.1) hx.1
      rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
    refine ⟨hx1, hx.2, ⟨he ▸ hmemW 0 w (hN' w hw),
      he ▸ (hmemS 0 w (hN' w hw)).2 (zero_mem _)⟩, fun U hU hxU => ?_⟩
    exact (hdual w hw).transfer hchart hU ⟨hw, mem_ball_self (by norm_num)⟩ hxU he
  -- a period over no preimage of a double point
  have hpre : ∀ w : ℂ, w.re < N → ∃ x : ℂ, ‖x‖ ≤ 1 ∧ D.toFun i (x, 0) = C (w, 0) := fun w hw =>
    (hmemD w hw).imp fun x hx => ⟨mem_closedBall_zero_iff.1 hx.1, hx.2⟩
  obtain ⟨w₀, hw₀, hw₀c⟩ : ∃ w : ℂ, w.re < min N 0 ∧
      C (w, 0) ∉ (fun c => D.toFun i (c, 0)) '' D.centres i := by
    have hinj : InjOn (fun w : ℂ => C (w, 0)) {w | w.re < min N 0} := fun a _ b _ h =>
      (((DT.isTube i).eq_iff (0, a) (0, b)).1 h).1
    have hinf : {w : ℂ | w.re < min N 0}.Infinite :=
      ((Iio_infinite (min N 0)).image Complex.ofReal_injective.injOn).mono (by
        rintro _ ⟨t, ht, rfl⟩
        simpa using ht)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwc⟩ :=
      ((hinf.image hinj).sdiff ((D.finite_centres i).image fun c => D.toFun i (c, 0))).nonempty
    exact ⟨w, hw, hwc⟩
  obtain ⟨x₀, hx₀, he₀⟩ := hpre w₀ (hN' _ hw₀)
  have hx₀c : x₀ ∉ D.centres i := fun h => hw₀c ⟨x₀, h, he₀⟩
  have huniq : ∀ y : ℂ, ‖y‖ ≤ 1 → D.toFun i (y, 0) = C (w₀, 0) → y = x₀ := fun y hy he => by
    have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
    rcases D.eq_cases (mem_closedBall_zero_iff.2 hx₀) (mem_closedBall_zero_iff.2 hy) h0 h0
        (he₀.trans he.symm) with ⟨-, h, -⟩ | ⟨pq, hpq, ⟨h1, -, e1, -⟩ | ⟨h2, -, -, e2⟩⟩
    · exact h.symm
    · exact absurd ⟨pq, hpq, Or.inl (Prod.ext h1 (by simpa [sheetFlip_zero] using e1.symm))⟩ hx₀c
    · exact absurd ⟨pq, hpq, Or.inr (Prod.ext h2 (by simpa [sheetFlip_zero] using e2.symm))⟩ hx₀c
  -- near it the periods move openly in the disc
  have : CompleteSpace EM := FiniteDimensional.complete ℝ EM
  have hd₀ : (x₀, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (hx₀.trans_lt one_lt_two), mem_ball_self D.radius_pos⟩
  obtain ⟨e, hpe, hee⟩ := id (D.isLocalDiffeomorphAt_toFun i hd₀)
  have hee' : ∀ q ∈ e.source, D.toFun i q = e q := fun q hq => hee hq
  set ψ : ℂ × ℂ → ℂ × ℂ := fun q => e.symm (C q)
  have hC₀ : C (w₀, 0) = e (x₀, 0) := by rw [← he₀, hee' _ hpe]
  have hψd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ψ (w₀, 0) :=
    IsLocalDiffeomorphAt.comp (f := C) (g := e.symm) _ _
      (hchart.isLocalDiffeomorphAt (w₀, 0) ⟨hw₀, mem_ball_self (by norm_num)⟩)
      ⟨e.symm, by rw [hC₀]; exact e.map_source hpe, fun _ _ => rfl⟩
  have hψ₀ : ψ (w₀, 0) = (x₀, 0) := by
    show e.symm (C (w₀, 0)) = _
    rw [hC₀]
    exact e.left_inv hpe
  have hlift : ∀ᶠ w in 𝓝 w₀, ∃ y, ‖y‖ ≤ 1 ∧ D.toFun i (y, 0) = C (w, 0) ∧
      w.re < min N 0 ∧ ψ (w, 0) = (y, 0) := by
    set A : Set ℂ := closedBall 0 1 \ (fun y : ℂ => (y, (0 : ℂ))) ⁻¹' e.source
    have hA : IsCompact ((fun y : ℂ => D.toFun i (y, 0)) '' A) :=
      ((isCompact_closedBall _ _).diff
        (e.open_source.preimage (Continuous.prodMk_left _))).image_of_continuousOn
        ((D.contMDiffOn i).continuousOn.comp (by fun_prop) fun y hy =>
          ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt one_lt_two),
            mem_ball_self D.radius_pos⟩)
    have hCc : Continuous fun w : ℂ => C (w, 0) :=
      (DT.isTube i).contMDiff.continuous.comp (by fun_prop)
    have hout : C (w₀, 0) ∉ (fun y : ℂ => D.toFun i (y, 0)) '' A := fun ⟨y, hy, he⟩ =>
      hy.2 (huniq y (mem_closedBall_zero_iff.1 hy.1) he ▸ hpe)
    filter_upwards [hCc.continuousAt.eventually_mem (hA.isClosed.isOpen_compl.mem_nhds hout),
      Complex.continuous_re.continuousAt.eventually_lt_const hw₀] with w hwA hw
    obtain ⟨y, hy, he⟩ := hpre w (hN' _ hw)
    have hys : (y, (0 : ℂ)) ∈ e.source := by_contra fun h =>
      hwA ⟨y, ⟨mem_closedBall_zero_iff.2 hy, h⟩, he⟩
    refine ⟨y, hy, he, hw, ?_⟩
    show e.symm (C (w, 0)) = _
    rw [← he, hee' _ hys]
    exact e.left_inv hys
  have hψs : ContDiffAt ℝ ∞ ψ (w₀, 0) := contMDiffAt_iff_contDiffAt.1 hψd.contMDiffAt
  set f : ℂ → ℂ := fun w => (ψ (w, 0)).1
  have hf : HasStrictFDerivAt f ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((fderiv ℝ ψ (w₀, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) w₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasStrictFDerivAt.comp w₀
      ((hψs.hasStrictFDerivAt (by simp)).comp w₀ (f := fun w : ℂ => (w, (0 : ℂ)))
        (ContinuousLinearMap.inl ℝ ℂ ℂ).hasStrictFDerivAt)
  have hψi : Injective (fderiv ℝ ψ (w₀, 0)) := fun a b hab => by
    refine (hψd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ψ (w₀, 0) a =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ψ (w₀, 0) b
    rw [mfderiv_eq_fderiv]
    exact hab
  have hsnd : ∀ u : ℂ, (fderiv ℝ ψ (w₀, 0) (u, 0)).2 = 0 := fun u => by
    have h1 : HasFDerivAt (fun w : ℂ => (ψ (w, 0)).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ ψ (w₀, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) w₀ :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp w₀
        ((hψs.differentiableAt (by simp)).hasFDerivAt.comp (f := fun w : ℂ => (w, (0 : ℂ))) w₀
          (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A u) (h1.unique ((hasFDerivAt_const (0 : ℂ)
      w₀).congr_of_eventuallyEq (hlift.mono fun w ⟨_, _, _, _, h⟩ => congrArg Prod.snd h)))
  have hfi : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((fderiv ℝ ψ (w₀, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) :=
    (injective_iff_map_eq_zero _).2 fun u hu =>
      (Prod.ext_iff.1 (hψi (a₁ := (u, 0)) (a₂ := 0) (by
        rw [map_zero]
        exact Prod.ext hu (hsnd u)))).1
  have hx₀P : x₀ ∈ interior P := by
    have hmap : map f (𝓝 w₀) = 𝓝 (f w₀) := hf.map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hfi))
    rw [mem_interior_iff_mem_nhds, show x₀ = f w₀ by simp [f, hψ₀], ← hmap, Filter.mem_map]
    filter_upwards [hlift] with w ⟨y, hy, he, hw, hψ⟩
    show f w ∈ P
    rw [show f w = y by simp [f, hψ]]
    exact ⟨hy, w, hw, he⟩
  exact ⟨x₀, hx₀P, hx₀c⟩

/-- **Dual discs of plumbed discs.** -/
theorem DualTori.exists_hasDualDiscs (hdim : finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    [Finite ι] {D : PlumbedDiscs J M ι} (DT : DualTori J X D) (i : ι) (hW : IsOpen W)
    (hWX : W ⊆ J.interior M \ X) {N : ℝ} (hmemW : ∀ z w, w.re < N → DT.torus i (z, w) ∈ W)
    (hnull : ∀ w, w.re < N → IsNullIn (W \ D.support) (DT.torus i) (Complex.I / 2) 1 w ∧
      IsNullIn (W \ D.support) (DT.torus i) (1 / 2) Complex.I w) :
    ∃ x, D.IsSimple i x ∧ D.toFun i (x, 0) ∈ W ∧
      HasDualDiscs J (W \ D.support) (D.toFun i) x := by
  obtain ⟨Ω, -, ⟨x, hx⟩, h⟩ := DT.exists_open_hasDualDiscs hdim o i hW hWX D.isClosed_support
    (N := min N 0) (fun z w hw => hmemW z w (hw.trans_le (min_le_left _ _)))
    (fun z w hw => ⟨DT.mem_support i z w (hw.le.trans (min_le_right _ _)), fun hz => by
      rw [((DT.isTube i).eq_iff (z, w) (0, w)).2 ⟨rfl, by simpa using gaussLattice.neg_mem hz⟩]
      exact mem_iUnion.2 ⟨i, DT.mem_disc i w (hw.le.trans (min_le_right _ _))⟩⟩)
    (fun w hw => DT.mem_disc i w (hw.le.trans (min_le_right _ _)))
    (fun w hw => hnull w (hw.trans_le (min_le_left _ _)))
  obtain ⟨hx1, hxc, ⟨hxW, -⟩, hx'⟩ := h x hx
  obtain ⟨U, hU, hUx⟩ := D.exists_isSheetChart hW i
  have hs : D.IsSimple i x := D.isSimple_iff.2 ⟨hx1, hxc⟩
  exact ⟨x, hs, hxW, hx' U hU (hUx x hs hxW)⟩

/-- **Meridian discs of plumbed discs.**  The dual discs give meridian discs. -/
theorem DualTori.exists_hasMeridianDiscs (hdim : finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) [Finite ι] {D : PlumbedDiscs J M ι} (DT : DualTori J X D)
    (i : ι) (hW : IsOpen W) (hWX : W ⊆ J.interior M \ X) {N : ℝ}
    (hmemW : ∀ z w, w.re < N → DT.torus i (z, w) ∈ W)
    (hnull : ∀ w, w.re < N → IsNullIn (W \ D.support) (DT.torus i) (Complex.I / 2) 1 w ∧
      IsNullIn (W \ D.support) (DT.torus i) (1 / 2) Complex.I w) :
    ∃ x, D.IsSimple i x ∧ HasMeridianDiscs J (W \ D.support) (D.toFun i) x := by
  obtain ⟨x, hx, hxW, hd⟩ := DT.exists_hasDualDiscs hdim o i hW hWX hmemW hnull
  obtain ⟨U, hU, hUx⟩ := D.exists_isSheetChart hW i
  exact ⟨x, hx, hd.hasMeridianDiscs hU (hUx x hx hxW)⟩

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A point of the open disc in the stages is kept, or is a preimage of a double point. -/
private theorem TubedDiscs.mem_kept_of_mem_stage (T : TubedDiscs J M ι) {i : ι} {x : ℂ}
    (hx : ‖x‖ ≤ 1) (hc : x ∉ T.centres i) (h : T.toFun i (x, 0) ∈ ⋃ j, T.stage j) :
    x ∈ T.kept i := by
  have h0 : ‖(0 : ℂ)‖ < T.radius := by simpa using T.radius_pos
  rcases T.mem_iUnion_stage_iff.1 h with ⟨j, y, hy, he⟩ | ⟨pq, hpq, ht | hp⟩
  · rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx) (T.kept_subset_closedBall j hy)
        h0 h0 he.symm with ⟨rfl, rfl, -⟩ | ⟨z, hz, ⟨h1, -, e1, -⟩ | ⟨h2, -, -, e2⟩⟩
    · exact hy
    · exact absurd ⟨z, hz, Or.inl (Prod.ext h1 (by simpa [sheetFlip_zero] using e1.symm))⟩ hc
    · exact absurd ⟨z, hz, Or.inr (Prod.ext h2 (by simpa [sheetFlip_zero] using e2.symm))⟩ hc
  · obtain ⟨⟨a, t⟩, ⟨ha, ht'⟩, he⟩ := ht
    have ha' : ‖a‖ = T.tubeRadius := mem_sphere_zero_iff_norm.1 ha
    have ha0 : 0 < ‖a‖ ∧ ‖a‖ < T.radius := ha' ▸ ⟨T.tubeRadius_pos.1, T.tubeRadius_lt_radius⟩
    rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx)
        (PlumbedDiscs.add_mem_closedBall_fst hpq ha0.2) h0 (T.norm_ofReal_lt_radius ht') he.symm
      with ⟨rfl, rfl, -⟩ | ⟨z, hz, ⟨-, h2, -, e2⟩ | ⟨-, h1, e1, -⟩⟩
    · exact T.foot_mem_kept hpq ha'
    · rw [sheetFlip_zero, add_zero] at e2
      have := (T.separated pq hpq z hz).2.2 h2.symm
      rw [show pq.1.2 - z.2.2 = -a by rw [← e2]; ring, norm_neg] at this
      linarith [T.radius_pos]
    · rw [sheetFlip_zero, add_zero] at e1
      rcases eq_or_ne pq z with rfl | hne
      · exact absurd (norm_pos_iff.1 ha0.1) (by simpa using e1)
      · have := (T.separated pq hpq z hz).1 h1.symm hne
        rw [show pq.1.2 - z.1.2 = -a by rw [← e1]; ring, norm_neg] at this
        linarith [T.radius_pos]
  · obtain ⟨z, hz, he⟩ := hp
    have hl := T.torus_mem pq hpq z
      (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx, he.symm⟩)
    linarith [hz z hl, T.tubeRadius_pos.1, show ‖z - z‖ = 0 by simp]

/-- **Dual discs at kept points.**  A disc of tubed discs, whose stages have dual tori and tubes
and punctured tori off `X`, has, at a kept point off the feet of the tubes and the preimages of
double points, dual discs in the complement of the stages. -/
theorem TubedDiscs.exists_hasDualDiscs_kept (hdim : finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) [Finite ι] (T : TubedDiscs J M ι)
    (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (DT : DualToriOf J X T.stage) (i : ι) (hW : IsOpen W)
    (hWX : W ⊆ J.interior M \ X) {N : ℝ} (hmemW : ∀ z w, w.re < N → DT.torus i (z, w) ∈ W)
    (hmemS : ∀ z w, w.re < N →
      (DT.torus i (z, w) ∈ ⋃ j, T.stage j ↔ z ∈ gaussLattice))
    (hnull : ∀ w, w.re < N →
      IsNullIn (W \ ⋃ j, T.stage j) (DT.torus i) (Complex.I / 2) 1 w ∧
        IsNullIn (W \ ⋃ j, T.stage j) (DT.torus i) (1 / 2) Complex.I w) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ (∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖) ∧
      x ∉ T.centres i ∧ T.toFun i (x, 0) ∈ W ∧
      HasDualDiscs J (W \ ⋃ j, T.stage j) (T.toFun i) x := by
  have hS : IsClosed (⋃ j, T.stage j) :=
    isClosed_iUnion_of_finite fun j => (T.isCompact_stage j).isClosed
  -- low tori avoid tubes and punctured tori, so their points `0` are points of the disc
  obtain ⟨N₁, hN₁⟩ := DT.thin (⋃ pq ∈ T.pairs, T.tube pq ∪ T.punctured pq)
    (iUnion₂_subset fun pq h y hy => ⟨T.stage_subset_interior _
      (T.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, hy⟩)), disjoint_left.1 (htube pq h) hy⟩)
    (T.pairs.isCompact_biUnion fun pq h => (T.isCompact_tube h).union (T.isCompact_punctured h))
  have hlow : ∀ w : ℂ, w.re < min N (min N₁ 0) → w.re < N ∧ w.re < N₁ ∧ w.re ≤ 0 := fun w hw => by
    simp only [lt_min_iff] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.le⟩
  obtain ⟨Ω, hΩ, ⟨x, hx⟩, h⟩ := DT.exists_open_hasDualDiscs (D := T.toPlumbedDiscs) hdim o i hW
    hWX hS (N := min N (min N₁ 0)) (fun z w hw => hmemW z w (hlow w hw).1)
    (fun z w hw => hmemS z w (hlow w hw).1) (fun w hw => by
      obtain ⟨x, hx, he⟩ | ⟨pq, h, -, hy⟩ := T.mem_stage_iff.1 (DT.mem_disc i w (hlow w hw).2.2)
      · exact ⟨x, T.kept_subset_closedBall i hx, he⟩
      · exact absurd (mem_iUnion₂.2 ⟨pq, h, hy⟩) (hN₁ i 0 w (hlow w hw).2.1))
    fun w hw => hnull w (hlow w hw).1
  obtain ⟨hx1, hxc, ⟨hxW, -⟩, hx'⟩ := h x hx
  have hkept : ∀ y ∈ Ω, y ∈ T.kept i := fun y hy => by
    obtain ⟨hy1, hyc, ⟨-, hyS⟩, -⟩ := h y hy
    exact T.mem_kept_of_mem_stage hy1.le hyc hyS
  have hstrict : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖ := fun pq hpq hi => by
    refine lt_of_le_of_ne ((hkept x hx).2 pq hpq hi) fun heq => ?_
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (pq.1.2 - x) ∈ Ω ∧ s < 1 :=
      Filter.Eventually.and (((by fun_prop : Continuous fun s : ℝ => x + s • (pq.1.2 - x)).tendsto'
        0 x (by simp)).mono_left nhdsWithin_le_nhds |>.eventually (hΩ.mem_nhds hx))
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))
    obtain ⟨s, ⟨hs, hs1⟩, hs0 : 0 < s⟩ := (hev.and self_mem_nhdsWithin).exists
    have hle := (hkept _ hs).2 pq hpq hi
    rw [show x + s • (pq.1.2 - x) - pq.1.2 = (1 - s) • (x - pq.1.2) by module, norm_smul,
      Real.norm_of_nonneg (by linarith), ← heq] at hle
    nlinarith [T.tubeRadius_pos.1]
  refine ⟨x, hx1, hstrict, hxc, hxW, ?_⟩
  have hplane : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), T.toFun i q ∈ ⋃ j, T.stage j ↔ q.2 = 0 := by
    have hdom := T.mk_mem_domain (mem_closedBall_zero_iff.2 hx1.le)
      (show ‖(0 : ℂ)‖ < T.radius by simpa using T.radius_pos)
    have hc : ContinuousAt (T.toFun i) (x, 0) :=
      (T.continuousOn_toFun i).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hdom)
    have hpieces : ∀ᶠ y in 𝓝 (T.toFun i (x, 0)), ∀ pq ∈ T.pairs,
        y ∉ T.tube pq ∧ y ∉ T.punctured pq :=
      (eventually_all_finset T.pairs).2 fun pq hpq => by
        refine ((T.isCompact_tube hpq).isClosed.isOpen_compl.eventually_mem ?_).and
          ((T.isCompact_punctured hpq).isClosed.isOpen_compl.eventually_mem ?_)
        · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩
          obtain ⟨hi, rfl, -⟩ := T.eq_of_kept_tube hpq (hkept x hx)
            (mem_sphere_zero_iff_norm.1 ha) ht he.symm
          exact absurd (hstrict pq hpq hi.symm) (by simp [mem_sphere_zero_iff_norm.1 ha])
        · rintro ⟨z, hz, he⟩
          exact T.kept_ne_punctured hpq (hkept x hx) hz he.symm
    filter_upwards [(T.toPlumbedDiscs.isOpen_strip i).eventually_mem
      (T.toPlumbedDiscs.mk_zero_mem_strip hx1 hxc), hc.eventually hpieces,
      continuous_fst.continuousAt.eventually (T.eventually_mem_kept hx1 hstrict)] with q hq hp hk
    refine ⟨fun hq' => ?_, fun hq0 => ?_⟩
    · rcases T.mem_iUnion_stage_iff.1 hq' with ⟨j, y, hy, he⟩ | ⟨pq, hpq, hy⟩
      · exact ((T.toPlumbedDiscs.strip_mem_disc_iff hq (i := j)).1
          ⟨y, T.kept_subset_closedBall j hy, he⟩).2
      · exact (hy.elim (hp pq hpq).1 (hp pq hpq).2).elim
    · exact T.mem_iUnion_stage_iff.2
        (Or.inl ⟨i, q.1, hk, congrArg (T.toFun i) (Prod.ext rfl hq0.symm)⟩)
  have : CompleteSpace EM := FiniteDimensional.complete ℝ EM
  obtain ⟨U, hU, hxU⟩ := exists_sheetChart
    (T.toPlumbedDiscs.isLocalDiffeomorphAt_toFun i
      (T.mk_mem_domain (mem_closedBall_zero_iff.2 hx1.le) (by simpa using T.radius_pos)))
    (hWX hxW).1 hW.isClosed_compl (not_not_intro hxW) hplane
  rw [show J.interior M \ (Wᶜ ∪ ⋃ j, T.stage j) = W \ ⋃ j, T.stage j by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
    exact ⟨fun h => h.2, fun h => ⟨(hWX h.1).1, h⟩⟩] at hU
  exact hx' U hU hxU

end DiscEmbedding
