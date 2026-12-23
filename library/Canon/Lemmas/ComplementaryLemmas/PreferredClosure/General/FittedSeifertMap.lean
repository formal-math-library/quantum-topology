/-
Seifert maps of a given Seifert surface in a given solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.RadialTube
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TubeComparison

/-!
# Seifert maps in a given solid torus

`Supplements.SeifertMap.exists_seifertMap` finds, for a Seifert surface of a knot in a closed
oriented 3-manifold, a tube and a smooth map of the complement of the knot to the circle with the
surface as regular fibre over `1` that is a collapse of the angle in the tube.  Here the solid torus
is given as well: if the surface meets it in radii, as the capped Seifert surface of a closure of
the exterior of the knot does, then some tube of this kind has the same solid torus.  Inside the
solid torus this only turns the discs; outside it the tube has to follow the surface.

## Main results

* `ComplementaryLemmas.PreferredClosure.exists_seifertMap_of_meetsTubeInRadii`: the map and the tube.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Real ComplexConjugate ComplexOrder

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

/-- The points that the standard embedding of the plane in the disc of radius `ε` carries to the
unit disc. -/
theorem norm_univBall_lt_one_iff {ε : ℝ} (hε : 1 < ε) (z : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) ε z‖ < 1 ↔ ‖z‖ < √((ε ^ 2 - 1)⁻¹) := by
  have h0 : 0 < ε := one_pos.trans hε
  have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : 0 < ε ^ 2 - 1 := by nlinarith
  rw [Skein.Fibred.univBall_zero_apply h0, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.lt_sqrt (norm_nonneg _), ← sq_lt_one_iff₀ (by positivity), mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt h1.le, mul_right_comm, ← div_eq_mul_inv, div_lt_one h1, ← one_div,
    lt_div_iff₀ h2]
  constructor <;> intro h <;> linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The open solid torus of a tube of a knot. -/
theorem mem_openTube_iff (T : Knot.Tube K) {x : M} :
    x ∈ T.openTube ↔ ∃ t w, ‖w‖ < 1 ∧ T 0 (t, w) = x := by
  refine ⟨fun h => ?_, fun ⟨t, w, hw, h⟩ =>
    mem_iUnion.2 ⟨0, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, h⟩⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 h
  rw [Subsingleton.elim i 0] at h
  exact ⟨t, w, mem_ball_zero_iff.1 hw, h⟩

/-- **Seifert maps in a given tube**: if a Seifert surface of a knot in a closed oriented 3-manifold
meets a positive tube in radii, then it is the fibre over `1` of a smooth map of the complement of
the knot to the unit circle that is regular there and a collapse of the angle in a tube of radius
`2`, and the exterior of the latter tube is that of the given one. -/
theorem exists_seifertMap_of_meetsTubeInRadii [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {F : Set M} (hF : Knot.IsSeifertSurface K F)
    {T₁ : Knot.Tube K} (hT₁ : T₁.PreservesOrientation o)
    (h : Sutured.SuturedManifold.MeetsTubeInRadii T₁ F) :
    ∃ (T : Knot.Tube K) (δ : ℝ) (θ : M → ℂ), T.exterior = T₁.exterior ∧ T.PreservesOrientation o ∧
      0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
      (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
      (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = GaugeAnalysis.collapse δ (w / ‖w‖) := by
  obtain ⟨T', hT', hext, hTF⟩ := exists_tube_of_meetsTubeInRadii hF hT₁ h
  obtain ⟨A, hA, hAT, hAF⟩ := exists_normalFunction_of_tube o hF T' hTF
  have hA0 : ∀ t, A (K 0 t) = 0 := fun t => by
    rw [← T'.core]
    exact hAT t 0 (by simp)
  -- the surface near itself and in the solid torus
  set N := interior {x | (A x).im = 0 → 0 ≤ (A x).re → x ∈ F} with hN
  have hpos : ∀ w : ℂ, w.im = 0 → 0 ≤ w.re → w = ‖w‖ := fun w h0 h1 => by
    have h2 : w = (w.re : ℂ) := Complex.ext rfl h0
    rw [h2, Complex.norm_of_nonneg h1]
  have hTN : ∀ t w, ‖w‖ < 1 → T' 0 (t, w) ∈ N := fun t w hw => by
    refine mem_interior.2 ⟨T' 0 '' (univ ×ˢ ball 0 1), ?_,
      T'.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball), _, ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
    rintro _ ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩ h0 h1
    have hv1 := (mem_ball_zero_iff.1 hv).le
    rw [hAT s v hv1] at h0 h1
    exact (hTF s v hv1).2 (hpos v h0 h1)
  have hFN : F ⊆ N := fun x hx => by
    by_cases hxK : x ∈ K.carrier
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxK
      rw [Subsingleton.elim i 0, ← T'.core]
      exact hTN t 0 (by simp)
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [Supplements.SeifertMap.eventually_mem_of_isSurfaceAt (hF.2.1 x ⟨hx, hxK⟩) hx
        (Complex.imCLM.contMDiff.comp hA) (fun y hy => (hAF y hy).1) (hAF x hx).2.2.2]
        with y hy h0 _
      exact hy h0
  obtain ⟨R, hR, hRN⟩ : ∃ R : ℝ, 1 < R ∧ ∀ t w, ‖w‖ < R → T' 0 (t, w) ∈ N := by
    obtain ⟨R, hR, hRO⟩ := Supplements.exists_ball_subset_of_closedBall
      (isCompact_Icc (a := 0) (b := 2 * π)) zero_le_one
      (isOpen_interior.preimage (T'.contMDiff 0).continuous) fun ⟨t, w⟩ ⟨_, hw⟩ => by
        have hw1 := mem_closedBall_zero_iff.1 hw
        by_cases hx : T' 0 (t, w) ∈ F
        · exact hFN hx
        · refine mem_interior_iff_mem_nhds.2 ?_
          have hc : IsClosed {x | (A x).im = 0 ∧ 0 ≤ (A x).re} :=
            (isClosed_eq (Complex.continuous_im.comp hA.continuous) continuous_const).inter
              (isClosed_le continuous_const (Complex.continuous_re.comp hA.continuous))
          filter_upwards [hc.isOpen_compl.mem_nhds fun h => hx ((hTF t w hw1).2 (by
            rw [mem_ofPred_eq, hAT t w hw1] at h
            exact hpos w h.1 h.2))] with y hy h0 h1
          exact absurd ⟨h0, h1⟩ hy
    refine ⟨R, hR, fun t w hw => ?_⟩
    obtain ⟨t', ht', k, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    rw [ThinTube.apply_add_int_mul (T'.periodic 0)]
    exact @hRO (t', w) ⟨Ico_subset_Icc_self ht', mem_ball_zero_iff.2 hw⟩
  obtain ⟨r, ε, H, hrR, hr, hε, hinj, hH, hGH⟩ := Supplements.exists_unitDiscInverse
    (hA.comp (T'.contMDiff_self 0)).contDiff (fun t w => congrArg A (T'.periodic 0 t w)) hAT hR
  obtain ⟨T₂, hT₂, hAT₂⟩ := Supplements.exists_tube_of_discInverse T' hA hA0 (one_pos.trans hr)
    (one_pos.trans hε) hinj hH hGH
  have hl : 0 < √((ε ^ 2 - 1)⁻¹) := by
    have : 0 < ε ^ 2 - 1 := by nlinarith
    positivity
  set T := T₂.scale _ hl.ne'
  have hTv : ∀ t w, T 0 (t, w) = T₂ 0 (t, (√((ε ^ 2 - 1)⁻¹) : ℝ) * w) := fun t w => rfl
  -- the two solid tori agree
  have hin : ∀ t z, ‖OpenPartialHomeomorph.univBall (0 : ℂ) ε z‖ < 1 →
      T₂ 0 (t, z) = T' 0 (t, OpenPartialHomeomorph.univBall 0 ε z) := fun t z hz => by
    obtain ⟨w, hw, h⟩ := hT₂ t z
    rw [h]
    congr 2
    refine hinj t hw (mem_ball_zero_iff.2 (hz.trans hr)) ?_
    change A (T' 0 (t, w)) = A (T' 0 (t, _))
    rw [← h, hAT₂, hAT t _ hz.le]
  have hopen : T.openTube = T'.openTube := by
    ext x
    rw [mem_openTube_iff, mem_openTube_iff]
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      have hz : ‖OpenPartialHomeomorph.univBall (0 : ℂ) ε ((√((ε ^ 2 - 1)⁻¹) : ℝ) * w)‖ < 1 := by
        rw [norm_univBall_lt_one_iff hε, norm_mul, Complex.norm_of_nonneg hl.le]
        exact mul_lt_of_lt_one_right hl hw
      exact ⟨t, _, hz, (hin t _ hz).symm⟩
    · rintro ⟨t, v, hv, rfl⟩
      have hv' : v ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ε).target := by
        rw [OpenPartialHomeomorph.univBall_target _ (one_pos.trans hε)]
        exact mem_ball_zero_iff.2 (hv.trans hε)
      obtain ⟨z, rfl⟩ : ∃ z, OpenPartialHomeomorph.univBall (0 : ℂ) ε z = v :=
        ⟨_, (OpenPartialHomeomorph.univBall (0 : ℂ) ε).right_inv hv'⟩
      refine ⟨t, ((√((ε ^ 2 - 1)⁻¹) : ℝ) : ℂ)⁻¹ * z, ?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_of_nonneg hl.le, inv_mul_lt_one₀ hl]
        exact (norm_univBall_lt_one_iff hε z).1 hv
      · rw [hTv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hl.ne'), hin t z hv]
  have hAT' : ∀ t w, ∃ c : ℝ, 0 < c ∧ A (T 0 (t, w)) = c * w := fun t w => by
    rw [hTv, hAT₂, Skein.Fibred.univBall_zero_apply (one_pos.trans hε), Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul]
    exact ⟨_, by positivity, rfl⟩
  -- the tube is positive
  have hTo : T.PreservesOrientation o := by
    refine FurtherProofs.ContactClass.preservesOrientation_of_nonneg
      (Export.SphereGluing.preservesOrientation_squeeze hT' (fun _ => 1) fun _ => zero_le_one)
      (hA.mdifferentiable (by simp)) (fun i t => ?_) (fun i t => ?_) (fun i w => ?_) fun i w => ?_
    · rw [Subsingleton.elim i 0, ← T'.core]
      have h1 : A ∘ T' 0 =ᶠ[𝓝 (t, 0)] ContinuousLinearMap.snd ℝ ℝ ℂ := by
        filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
          (show (t, (0 : ℂ)) ∈ univ ×ˢ ball 0 1 by simp)] with p hp
        exact hAT p.1 p.2 (mem_ball_zero_iff.1 hp.2).le
      have h2 := mfderiv_comp (t, (0 : ℂ)) (hA.mdifferentiableAt (by simp))
        ((T'.contMDiff_self 0).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, h1.fderiv_eq, ContinuousLinearMap.fderiv] at h2
      intro z
      exact ⟨_, (DFunLike.congr_fun h2 (0, z)).symm⟩
    · rw [Subsingleton.elim i 0, hA0]
    · rw [Subsingleton.elim i 0]
      have hn : ‖Knot.radialShrink 1 w‖ ≤ 1 := by
        have h := Knot.mul_normSq_radialShrink_lt zero_le_one w
        rw [one_mul, Complex.normSq_eq_norm_sq] at h
        exact ((sq_lt_one_iff₀ (norm_nonneg _)).1 h).le
      change 0 ≤ A (T' 0 (0, Knot.radialShrink 1 w)) * conj w
      rw [hAT _ _ hn, Knot.radialShrink, Complex.real_smul, mul_assoc, Complex.mul_conj]
      exact_mod_cast mul_nonneg (by positivity) (Complex.normSq_nonneg w)
    · obtain ⟨c, hc, h⟩ := hAT' 0 w
      rw [Subsingleton.elim i 0, h, mul_assoc, Complex.mul_conj]
      exact_mod_cast mul_nonneg hc.le (Complex.normSq_nonneg w)
  obtain ⟨δ, θ, h⟩ := Supplements.SeifertMap.exists_circleMap hF.isCompact
    (Complex.imCLM.contMDiff.comp hA) (Complex.reCLM.contMDiff.comp hA) hAF isOpen_interior hFN
    (fun x hx => interior_subset hx) T
    (fun p => by
      obtain ⟨w, hw, h⟩ := hT₂ p.1 ((√((ε ^ 2 - 1)⁻¹) : ℝ) * p.2)
      rw [show T 0 p = T' 0 (p.1, w) from h]
      exact hRN _ _ ((mem_ball_zero_iff.1 hw).trans_le hrR))
    fun t w => by
      obtain ⟨c, hc, h⟩ := hAT' t w
      refine ⟨c, hc, ?_, ?_⟩
      · exact (congrArg Complex.re h).trans (Complex.re_ofReal_mul _ _)
      · exact (congrArg Complex.im h).trans (Complex.im_ofReal_mul _ _)
  refine ⟨T, δ, θ, ?_, hTo, h⟩
  rw [← hext, Knot.Tube.exterior, hopen, Knot.Tube.exterior]

end ComplementaryLemmas.PreferredClosure
