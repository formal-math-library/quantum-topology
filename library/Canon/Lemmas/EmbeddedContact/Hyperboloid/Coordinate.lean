/-
The coordinate of a curve with the image of the plane of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Plane
import Canon.Lemmas.RiemannSurface.Trap
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.DegreeOne
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Curves with the image of the plane

A somewhere injective curve all whose ends are positive and whose image is that of the plane is
the plane in another coordinate: the coordinate of the image point is a holomorphic bijection of
the punctured surface with `ℂ`.

## Main results

* `EmbeddedContact.Hyperboloid.exists_inverse_coordinate`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm Metric

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The coordinate of a point of the plane. -/
def coordinate (q : ℝ × Space3) : ℂ :=
  ((1 + Real.exp q.1 : ℝ) : ℂ) * ((q.2 0 : ℂ) + (q.2 1 : ℂ) * Complex.I)

theorem coordinate_planeFun (w : ℂ) : coordinate (planeFun w) = w :=
  ((planeFun_eq_iff w _).1 rfl).2.symm

theorem contDiff_coordinate : ContDiff ℝ ∞ coordinate := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space3 => ((q.2 i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_fst))).mul
      ((hp 0).add ((hp 1).mul contDiff_const))

/-- The plane is an immersion, and a vector at it which the structure does not see is zero. -/
theorem eq_zero_of_fderiv_planeFun {w d : ℂ} (h1 : (fderiv ℝ planeFun w d).1 = 0)
    (h2 : ∀ v, Manifold.extDeriv (𝓡 3) form (discMap w) ![(fderiv ℝ planeFun w d).2, v] = 0) :
    d = 0 := by
  have hS := size_pos w
  rw [fderiv_planeFun] at h1 h2
  simp at h1
  have hd : w.re * d.re + w.im * d.im = 0 := h1.resolve_right hS.ne'
  simp only [hd, zero_div, zero_smul, sub_zero] at h2
  have hρ := (density_pos (discMap w)).ne'
  have hR := reeb_discMap_two w
  have a := (extDeriv_form (discMap w) _ (EuclideanSpace.single (0 : Fin 3) 1)).symm.trans
    (h2 (EuclideanSpace.single (0 : Fin 3) 1))
  have b := (extDeriv_form (discMap w) _ (EuclideanSpace.single (1 : Fin 3) 1)).symm.trans
    (h2 (EuclideanSpace.single (1 : Fin 3) 1))
  simp [triple, hρ, hR, (by linarith : (1 + size w) ≠ 0), hS.ne'] at a b
  exact Complex.ext b a

variable (u : Parametrisation Space3)

/-- The coordinate of the image of a point of the surface. -/
def imageCoordinate (z : u.Domain) : ℂ := coordinate (u.map z)

variable {u}

theorem map_eq_planeFun (him : u.image ⊆ range planeFun) {z : u.Domain} (hz : z ∈ u.interior) :
    u.map z = planeFun (imageCoordinate u z) := by
  obtain ⟨w, hw⟩ : u.map z ∈ range planeFun := him (mem_image_of_mem _ hz)
  rw [imageCoordinate, ← hw, coordinate_planeFun]

theorem isOpen_interior [T1Space u.Domain] : IsOpen u.interior :=
  u.punctures.finite_toSet.isClosed.isOpen_compl

theorem contMDiffOn_imageCoordinate (hu : u.IsCurve form structureMap) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (imageCoordinate u) u.interior := by
  obtain ⟨-, -, -, -, hs, -⟩ := hu
  have h := hs
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contDiff_coordinate.contMDiff.comp_contMDiffOn h

/-- The differential of the coordinate is complex linear, and the differential of the curve is
that of the plane after it. -/
theorem exists_hasMFDerivAt_imageCoordinate (hu : u.IsCurve form structureMap)
    (him : u.image ⊆ range planeFun) {z : u.Domain} (hz : z ∈ u.interior) :
    ∃ c : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (imageCoordinate u) z
        (c • ContinuousLinearMap.id ℝ ℂ) ∧
      ∀ v, u.heightDeriv z v = (fderiv ℝ planeFun (imageCoordinate u z) (c * v)).1 ∧
        u.projDeriv z v = (fderiv ℝ planeFun (imageCoordinate u z) (c * v)).2 := by
  have hh := contMDiffOn_imageCoordinate hu
  obtain ⟨-, hT2, -, -, -, hhol, -, -⟩ := hu
  have hO := isOpen_interior (u := u)
  set h := imageCoordinate u
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z D :=
    ⟨_, ((hh.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hev : ∀ᶠ y in 𝓝 z, u.map y = planeFun (h y) :=
    Filter.eventually_of_mem (hO.mem_nhds hz) fun y hy => map_eq_planeFun him hy
  have hP := (contDiff_planeFun.differentiable (by simp) (h z)).hasFDerivAt
  have hu1 : ∀ v, u.heightDeriv z v = (fderiv ℝ planeFun (h z) (D v)).1 := fun v =>
    congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((hP.fst.hasMFDerivAt.comp z hD).congr_of_eventuallyEq
      (f₁ := fun y => (u.map y).1) (hev.mono fun y hy => by simp [hy])).mfderiv
  have hu2 : ∀ v, u.projDeriv z v = (fderiv ℝ planeFun (h z) (D v)).2 := fun v =>
    congrArg (fun L : ℂ →L[ℝ] Space3 => L v) ((hP.snd.hasMFDerivAt.comp z hD).congr_of_eventuallyEq
      (f₁ := fun y => (u.map y).2) (hev.mono fun y hy => by simp [hy])).mfderiv
  have hI : ∀ v, D (Complex.I * v) = Complex.I * D v := fun v => by
    have hp := isHolomorphicAt_plane (h z) (D v)
    have hq := hhol z hz v
    rw [heightDeriv_plane, projDeriv_plane] at hp
    rw [hu1, hu2, map_eq_planeFun him hz] at hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine sub_eq_zero.1 (eq_zero_of_fderiv_planeFun (w := h z) ?_ fun e => ?_)
    · rw [map_sub, Prod.fst_sub]
      exact sub_eq_zero.2 (hq1.trans hp1.symm)
    · set A := (fderiv ℝ planeFun (h z) (Complex.I * D v)).2
      set B := (fderiv ℝ planeFun (h z) (D (Complex.I * v))).2
      set X := turn (discMap (h z)) (fderiv ℝ planeFun (h z) (D v)).2
      have hA := hp2 e
      have hB := hq2 e
      rw [projDeriv_plane] at hA
      rw [hu2] at hB
      have a' : density (discMap (h z)) * triple (reeb (discMap (h z))) (A - X) e = 0 :=
        (extDeriv_form (discMap (h z)) (A - X) e).symm.trans hA
      have b' : density (discMap (h z)) * triple (reeb (discMap (h z))) (B - X) e = 0 :=
        (extDeriv_form (discMap (h z)) (B - X) e).symm.trans hB
      rw [map_sub, Prod.snd_sub]
      refine (extDeriv_form (discMap (h z)) (B - A) e).trans ?_
      simp [triple] at a' b' ⊢
      have ha := a'.resolve_left (density_pos _).ne'
      have hb := b'.resolve_left (density_pos _).ne'
      right
      linarith
  have hDc : D = D 1 • ContinuousLinearMap.id ℝ ℂ := ContinuousLinearMap.ext fun v => by
    have e : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by apply Complex.ext <;> simp
    conv_lhs => rw [e, map_add, map_smul, map_smul, hI]
    apply Complex.ext <;> simp <;> ring
  refine ⟨D 1, hDc ▸ hD, fun v => ?_⟩
  have : D v = D 1 * v := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hDc
  exact ⟨this ▸ hu1 v, this ▸ hu2 v⟩

/-- The coordinate is holomorphic. -/
theorem mdifferentiableOn_imageCoordinate (hu : u.IsCurve form structureMap)
    (him : u.image ⊆ range planeFun) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (imageCoordinate u) u.interior := fun z hz => by
  obtain ⟨c, ⟨hc, hd⟩, -⟩ := exists_hasMFDerivAt_imageCoordinate hu him hz
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simp only [mfld_simps, chartAt_self_eq] at hd ⊢
  exact (hasFDerivAt_of_restrictScalars (f' := c • ContinuousLinearMap.id ℂ ℂ) ℝ
    (hasFDerivWithinAt_univ.1 hd) (by ext; simp)).differentiableAt.differentiableWithinAt

/-- Where the curve is an immersion the coordinate is injective nearby. -/
theorem isSimpleAt_of_immersed (hu : u.IsCurve form structureMap)
    (him : u.image ⊆ range planeFun) {z : u.Domain} (hz : z ∈ u.interior)
    (himm : ∀ v : ℂ, u.heightDeriv z v = 0 → u.projDeriv z v = 0 → v = 0) :
    RiemannSurface.DegreeOne.IsSimpleAt u.interior (imageCoordinate u) z := by
  have hmd := mdifferentiableOn_imageCoordinate hu him
  obtain ⟨c, ⟨-, hd⟩, hcu⟩ := exists_hasMFDerivAt_imageCoordinate hu him hz
  have hc : c ≠ 0 := fun h => by
    have := himm 1 (by rw [(hcu 1).1, h]; simp) (by rw [(hcu 1).2, h]; simp)
    exact one_ne_zero this
  obtain ⟨-, hT2, -, hM, -⟩ := hu
  have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
  refine RiemannSurface.DegreeOne.exists_injOn_of_deriv_ne_zero isOpen_interior hmd z
    (mem_chart_source ℂ z) hz ?_
  simp only [mfld_simps, chartAt_self_eq] at hd
  rw [((hasFDerivAt_of_restrictScalars (f' := c • ContinuousLinearMap.id ℂ ℂ) ℝ
    (hasFDerivWithinAt_univ.1 hd) (by ext; simp)).hasDerivAt).deriv]
  simpa using hc

/-- At a positive puncture the coordinate tends to infinity. -/
theorem eventually_lt_norm_imageCoordinate (him : u.image ⊆ range planeFun) [T1Space u.Domain]
    {p : u.Domain} {C : Set Space3} {m : ℕ} (hp : u.IsEnd form p 1 C m) (M : ℝ) :
    ∀ᶠ z in 𝓝 p, z ∈ u.interior → z ≠ p → M < ‖imageCoordinate u z‖ := by
  obtain ⟨-, γ, T, c, -, -, ht, -⟩ := hp
  have hev := ht.eventually (eventually_gt_atTop M)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
  set φ := chartAt ℂ p with hφ
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  filter_upwards [φ.open_source.mem_nhds hps,
    (φ.continuousAt hps).preimage_mem_nhds (ball_mem_nhds _ hδ)] with z hz hzd hzi hzp
  set d := φ z - φ p with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun h => hzp (φ.injOn hz hps h)
  have he : u.endPoint p 1 (‖d‖, -Complex.arg d / (2 * Real.pi)) = z := by
    show φ.symm (φ p + _) = z
    have : φ p + (‖d‖ : ℂ) * Complex.exp (-(((1 : ℤˣ) : ℤ) : ℂ) *
        (2 * Real.pi * (-Complex.arg d / (2 * Real.pi)) : ℝ) * Complex.I) = φ z := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      simp only [Units.val_one, Int.cast_one, neg_mul, one_mul, Complex.ofReal_neg, neg_neg]
      rw [Complex.norm_mul_exp_arg_mul_I, hd, add_sub_cancel]
    rw [this, φ.left_inv hz]
  have hlt := hPQ (hsub ⟨norm_pos_iff.2 hd0, by simpa [dist_eq_norm] using hzd⟩)
    (show Q (-Complex.arg d / (2 * Real.pi)) from Filter.eventually_top.1 hQ _)
  simp only [he, map_eq_planeFun him hzi, Units.val_one, Int.cast_one, one_mul] at hlt
  refine lt_of_lt_of_le hlt ?_
  show Real.log (size _) ≤ _
  set w := imageCoordinate u z
  refine (Real.log_le_sub_one_of_pos (size_pos w)).trans ?_
  rw [sub_le_iff_le_add, size, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

/-- **The coordinate has an inverse**: a smooth map of the plane onto the punctured surface that
pulls the curve back to the plane and whose differentials are multiplications. -/
theorem exists_inverse_coordinate (hu : u.IsCurve form structureMap)
    (him : u.image = range planeFun) (hpos : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m) :
    ∃ k : ℂ → u.Domain, range k = u.interior ∧ Function.Injective k ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k ∧
      (∀ K : Set u.Domain, IsCompact K → K ⊆ u.interior → IsCompact (k ⁻¹' K)) ∧
      (∀ w, u.map (k w) = planeFun w) ∧
      ∀ w, ∃ c : ℂ, c ≠ 0 ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k w (c • ContinuousLinearMap.id ℝ ℂ) := by
  have hmd := mdifferentiableOn_imageCoordinate hu him.subset
  have hd := fun z (hz : z ∈ u.interior) => exists_hasMFDerivAt_imageCoordinate hu him.subset hz
  obtain ⟨hc, hT2, hconn, hM, -, -, -, z₀, hz₀, hone, himm⟩ := id hu
  have hs := isSimpleAt_of_immersed hu him.subset hz₀ himm
  have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
  set h := imageCoordinate u
  have hO : IsOpen u.interior := isOpen_interior
  have hpc : IsPreconnected u.interior := by
    have := RiemannSurface.Trap.isPreconnected_sdiff_finite isOpen_univ
      (isPreconnected_univ (α := u.Domain)) u.punctures.finite_toSet
    rwa [← compl_eq_univ_sdiff] at this
  have hsurj : SurjOn h u.interior univ := fun w _ => by
    obtain ⟨z, hz, e⟩ : planeFun w ∈ u.image := him ▸ mem_range_self w
    exact ⟨z, hz, by simp [h, imageCoordinate, e, coordinate_planeFun]⟩
  have hprop : ∀ R : ℝ, IsCompact (u.interior ∩ h ⁻¹' closedBall 0 R) := fun R => by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_))
    by_cases hzi : z ∈ u.interior
    · have hz' : h z ∈ (closedBall (0 : ℂ) R)ᶜ := fun e => hz ⟨hzi, e⟩
      filter_upwards [(hmd.continuousOn.continuousAt (hO.mem_nhds hzi)).preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds hz')] with y hy hy'
      exact hy hy'.2
    · obtain ⟨C, m, hend⟩ := hpos z (not_not.1 hzi)
      filter_upwards [eventually_lt_norm_imageCoordinate him.subset hend R] with y hy hy'
      have := hy hy'.1 (fun e => hzi (e ▸ hy'.1))
      exact this.not_ge (by simpa using hy'.2)
  have huniq : ∀ z ∈ u.interior, h z = h z₀ → z = z₀ := fun z hz e => hone z hz <| by
    rw [map_eq_planeFun him.subset hz, map_eq_planeFun him.subset hz₀]
    exact congrArg planeFun e
  obtain ⟨hinj, hopen⟩ :=
    RiemannSurface.DegreeOne.injOn hO hpc hmd hsurj hprop hz₀ hs huniq
  choose k hki hhk using fun w => hsurj (mem_univ w)
  have hkh : ∀ z ∈ u.interior, k (h z) = z := fun z hz => hinj (hki _) hz (hhk _)
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun w => tendsto_def.2 fun s hs' => by
    have := hopen (k w) (hki w) (image_mem_map (inter_mem hs' (hO.mem_nhds (hki w))))
    rw [hhk] at this
    filter_upwards [this]
    rintro _ ⟨a, ha, rfl⟩
    show k (h a) ∈ s
    rw [hkh a ha.2]
    exact ha.1
  have hkd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k := fun w =>
    (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hO isOpen_univ hmd
      ⟨mapsTo_univ _ _, hinj, hsurj⟩ ⟨fun z hz => hkh z hz, fun v _ => hhk v⟩ hkc.continuousOn
      w (mem_univ w)).mdifferentiableAt univ_mem
  refine ⟨k, Subset.antisymm (range_subset_iff.2 hki) fun z hz => ⟨h z, hkh z hz⟩,
    Function.LeftInverse.injective hhk, fun w => ?_, fun K hK hKi => ?_, fun w => ?_, fun w => ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨hkc.continuousAt, ?_⟩
    simp only [mfld_simps]
    set φ := chartAt ℂ (k w)
    have hV : IsOpen (k ⁻¹' φ.source) := φ.open_source.preimage hkc
    have hdiff : DifferentiableOn ℂ (φ ∘ k) (k ⁻¹' φ.source) := fun v hv =>
      (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (I := 𝓘(ℂ))
        (chart_mem_atlas ℂ (k w)) hv).comp v (hkd v))).differentiableWithinAt
    have := ((hdiff.contDiffOn (n := ∞) hV).restrict_scalars ℝ).contDiffAt
      (hV.mem_nhds (mem_chart_source ℂ (k w)))
    simpa [chartAt_self_eq] using this.contDiffWithinAt
  · have e : k ⁻¹' K = h '' K := by
      ext v
      exact ⟨fun hv => ⟨k v, hv, hhk v⟩, fun ⟨z, hz, e⟩ => by
        rw [← e, mem_preimage, hkh z (hKi hz)]; exact hz⟩
    rw [e]
    exact hK.image_of_continuousOn (hmd.continuousOn.mono hKi)
  · rw [map_eq_planeFun him.subset (hki w)]
    exact congrArg planeFun (hhk w)
  · obtain ⟨c, hc1, -⟩ := hd (k w) (hki w)
    obtain ⟨hkw, hkdw⟩ := (hkd w).hasMFDerivAt
    set e : ℂ := (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) k w) 1
    have hkR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k w (e • ContinuousLinearMap.id ℝ ℂ) := by
      refine ⟨hkw, ?_⟩
      simp only [mfld_simps, chartAt_self_eq] at hkdw ⊢
      refine (HasFDerivWithinAt.restrictScalars ℝ hkdw).congr_fderiv ?_
      ext v
      show (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) k w) v = e * v
      conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul]
      rw [smul_eq_mul, mul_comm]
    have hid : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h ∘ k) w
        (ContinuousLinearMap.id ℝ ℂ) := by
      rw [show h ∘ k = id from funext hhk]
      exact hasMFDerivAt_id w
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) ((hc1.comp w hkR).mfderiv.symm.trans hid.mfderiv)
    refine ⟨e, fun he => ?_, hkR⟩
    have h2 : c * (e * 1) = 1 := this
    simp [he] at h2

end EmbeddedContact.Hyperboloid

end
