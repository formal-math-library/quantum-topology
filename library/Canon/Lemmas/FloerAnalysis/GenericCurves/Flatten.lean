/-
A diffeomorphism of the surface of a diagram that makes the crossings of its circles flat.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedCircles
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.FloerAnalysis.Stab.LocalGerm
import Canon.Lemmas.Manifold.FiniteSetChart

/-!
# Flat crossings

The circles of a pointed diagram cross transversally.  So some diffeomorphism of the surface, close
to the crossings and with these as fixed points, makes the circles straight near the crossings, in
one holomorphic chart and at the angle of one radian.

## Main results

* `FloerAnalysis.GenericCurves.exists_germsDiffeo`: a diffeomorphism of the plane with given germs.
* `FloerAnalysis.GenericCurves.exists_isFlat_pushforward`: the diffeomorphism of the surface.
-/

open Set Filter Topology Metric Complex HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- **Diffeomorphisms with given germs.**  Smooth germs of the plane at finitely many points that
fix these points, with positive Jacobians, are those of one orientation preserving diffeomorphism,
which is the identity outside small discs. -/
theorem exists_germsDiffeo {ι : Type*} (T : Finset ι) {a : ι → ℂ} {H : ι → ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (a i) (a j))
    (hH : ∀ i ∈ T, ∀ᶠ z in 𝓝 (a i), ContDiffAt ℝ ∞ (H i) z) (ha : ∀ i ∈ T, H i (a i) = a i)
    (hdet : ∀ i ∈ T, 0 < (fderiv ℝ (H i) (a i)).det) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ i ∈ T, ∀ᶠ z in 𝓝 (a i), F z = H i z) ∧
      ∀ z, (∀ i ∈ T, ρ ≤ dist z (a i)) → F z = z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, .refl, by simp, fun z _ => rfl⟩
  | insert i T hi ih =>
    have hT : ∀ {j}, j ∈ T → j ∈ insert i T := Finset.mem_insert_of_mem
    have hi' := Finset.mem_insert_self i T
    obtain ⟨F, hF, hFH, hF0⟩ := ih (fun j hj k hk => hsep j (hT hj) k (hT hk))
      (fun j hj => hH j (hT hj)) (fun j hj => ha j (hT hj)) fun j hj => hdet j (hT hj)
    obtain ⟨G, hG, hGH, hG0⟩ := exists_germDiffeo (hH i hi') (ha i hi') (hdet i hi') hρ
    refine ⟨G.trans F, hG.trans hF, fun j hj => ?_, fun z hz => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hjT
      · have hGa : G (a j) = a j := by rw [hGH.self_of_nhds, ha j hj]
        filter_upwards [hGH, (G.continuous.tendsto' _ _ hGa).eventually (ball_mem_nhds _ hρ)]
          with z h1 h2
        rw [Homeomorph.trans_apply, hF0 _ fun k hk => ?_, h1]
        have h3 := hsep j hj k (hT hk) fun h => hi (h ▸ hk)
        have h4 := dist_triangle_left (a j) (a k) (G z)
        linarith [mem_ball.1 h2]
      · filter_upwards [hFH j hjT, ball_mem_nhds (a j) hρ] with z h1 h2
        rw [Homeomorph.trans_apply, hG0 z ?_, h1]
        have h3 := hsep j hj i hi' fun h => hi (h ▸ hjT)
        have h4 := dist_triangle_left (a j) (a i) z
        linarith [mem_ball.1 h2]
    · rw [Homeomorph.trans_apply, hG0 z (hz i hi'), hF0 z fun j hj => hz j (hT hj)]

/-- The linear map of the plane that keeps the real axis and takes the imaginary axis to the line
at the angle of one radian. -/
private def slant : ℂ →L[ℝ] ℂ := reCLM.smulRight 1 + imCLM.smulRight (exp I)

private lemma slant_apply (w : ℂ) : slant w = w.re + w.im * exp I := by
  simp [slant]

private lemma exp_I_im : (exp I).im = Real.sin 1 := by
  rw [← exp_ofReal_mul_I_im, ofReal_one, one_mul]

private lemma exp_neg_I_im : (exp (-I)).im = -Real.sin 1 := by
  rw [← Real.sin_neg, ← exp_ofReal_mul_I_im, ofReal_neg, ofReal_one, neg_one_mul]

private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])

private lemma det_slant : 0 < slant.det := by
  rw [slant, det_reCLM_smulRight_add, map_one, one_mul, exp_I_im]
  exact sin_one_pos

private lemma slant_im_eq_zero {w : ℂ} : (slant w).im = 0 ↔ w.im = 0 := by
  rw [slant_apply, add_im, ofReal_im, zero_add, im_ofReal_mul, exp_I_im, mul_eq_zero,
    or_iff_left sin_one_pos.ne']

private lemma slant_mul_im_eq_zero {w : ℂ} : (slant w * exp (-I)).im = 0 ↔ w.re = 0 := by
  rw [slant_apply, add_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one, add_im,
    ofReal_im, add_zero, im_ofReal_mul, exp_neg_I_im, mul_eq_zero,
    or_iff_left (neg_ne_zero.2 sin_one_pos.ne')]

/-- A straightening chart is smooth. -/
private lemma straightening_contMDiffOn {D : PointedDiagram} {p : D.Surface}
    {Ψ : OpenPartialHomeomorph D.Surface ℂ} (h : IsStraightening ⊤ p Ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source := by
  refine ((contMDiffOn_iff_contDiffOn.2 h.contDiffOn_symm).comp
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).mono h.source_subset)
    (fun x hx => mem_image_of_mem _ hx)).congr fun x hx => ?_
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv (h.source_subset hx)]

/-- The inverse of a straightening chart is smooth. -/
private lemma straightening_contMDiffOn_symm {D : PointedDiagram} {p : D.Surface}
    {Ψ : OpenPartialHomeomorph D.Surface ℂ} (h : IsStraightening ⊤ p Ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target := by
  have hsub : MapsTo Ψ.symm Ψ.target (chartAt ℂ p).source := fun z hz =>
    h.source_subset (Ψ.map_target hz)
  refine ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp
    (contMDiffOn_iff_contDiffOn.2 (h.target_eq ▸ h.contDiffOn :
      ContDiffOn ℝ ∞ (chartAt ℂ p ∘ Ψ.symm) Ψ.target))
    fun z hz => (chartAt ℂ p).map_source (hsub hz)).congr fun z hz => ?_
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv (hsub hz)]

/-- A straightening chart preserves orientation. -/
private lemma straightening_det_mfderiv_pos {D : PointedDiagram} {p : D.Surface}
    {Ψ : OpenPartialHomeomorph D.Surface ℂ} (h : IsStraightening ⊤ p Ψ) {x : D.Surface}
    (hx : x ∈ Ψ.source) : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det := by
  have hz := Ψ.map_source hx
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ x) :=
    ((straightening_contMDiffOn_symm h).contMDiffAt
      (Ψ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm (Ψ x)) := by
    rw [Ψ.left_inv hx]
    exact ((straightening_contMDiffOn h).contMDiffAt
      (Ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : Ψ.symm (Ψ x) ∈ (chartAt ℂ p).source := h.source_subset (Ψ.map_target hz)
  have h1 := det_mfderiv_comp (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p) hc) hd
  rw [mfderiv_eq_fderiv] at h1
  have h2 : 0 < (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (Ψ x)).det :=
    h.det_pos _ (h.target_eq ▸ hz)
  have h3 := pos_of_mul_pos_right (h1 ▸ h2) (det_mfderiv_chartAt_pos hc).le
  have h4 := det_mfderiv_pos_of_leftInverse hd' hd
    (eventually_of_mem (Ψ.open_target.mem_nhds hz) fun w hw => Ψ.right_inv hw) h3
  rwa [Ψ.left_inv hx] at h4

variable (D : PointedDiagram)

/-- At each crossing some germ of the plane carries the two circles, in a holomorphic chart, to
two lines at the angle of one radian. -/
private lemma exists_flatGerm {φ : OpenPartialHomeomorph D.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) {p : D.Surface} (hp : p ∈ φ.source)
    (hpD : p ∈ crossings D.lower D.upper) :
    ∃ H : ℂ → ℂ, (∀ᶠ z in 𝓝 (φ p), ContDiffAt ℝ ∞ H z) ∧ H (φ p) = φ p ∧
      0 < (fderiv ℝ H (φ p)).det ∧ ∀ᶠ z in 𝓝 (φ p),
        (φ.symm z ∈ Manifold3.circleSet D.lower ↔ (H z - φ p).im = 0) ∧
        (φ.symm z ∈ Manifold3.circleSet D.upper ↔ ((H z - φ p) * exp (-I)).im = 0) := by
  obtain ⟨⟨i, s, rfl⟩, j, t, ht⟩ : (∃ i s, D.lower i s = p) ∧ ∃ j t, D.upper j t = p := by
    simpa [crossings, Manifold3.circleSet] using hpD
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective t
  obtain ⟨-, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ :=
    exists_straightening_crossing (n := ⊤) (by simp) D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses D.contMDiff_lower D.contMDiff_upper ht.symm (U := univ) univ_mem
  set p := D.lower i (Circle.exp θ)
  have hN : φ.target ∩ φ.symm ⁻¹' Ψ.source ∈ 𝓝 (φ p) :=
    (φ.isOpen_inter_preimage_symm Ψ.open_source).mem_nhds ⟨φ.map_source hp, by
      rw [mem_preimage, φ.left_inv hp]
      exact hΨ.mem_source⟩
  have hφs : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm z := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_target.mem_nhds hz)
  have hΨs : ∀ x ∈ Ψ.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ x := fun x hx =>
    (straightening_contMDiffOn hΨ).contMDiffAt (Ψ.open_source.mem_nhds hx)
  have hG : ∀ z ∈ φ.target ∩ φ.symm ⁻¹' Ψ.source, ContDiffAt ℝ ∞ (Ψ ∘ φ.symm) z := fun z hz =>
    ((hΨs _ hz.2).comp z (hφs z hz.1)).contDiffAt
  have hp' := mem_of_mem_nhds hN
  refine ⟨fun z => φ p + slant (Ψ (φ.symm z)), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hN] with z hz
    exact contDiffAt_const.add (slant.contDiff.contDiffAt.comp z (hG z hz))
  · show φ p + slant (Ψ (φ.symm (φ p))) = φ p
    rw [φ.left_inv hp, hΨ.map_self, map_zero, add_zero]
  · have h1 : HasFDerivAt (fun z => φ p + slant (Ψ (φ.symm z)))
        (slant.comp (fderiv ℝ (Ψ ∘ φ.symm) (φ p))) (φ p) :=
      (slant.hasFDerivAt.comp _ ((hG _ hp').differentiableAt (by simp)).hasFDerivAt).const_add _
    have h2 := det_mfderiv_comp ((hΨs _ hp'.2).mdifferentiableAt (by simp))
      ((hφs _ hp'.1).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    have h3 : (slant.comp (fderiv ℝ (Ψ ∘ φ.symm) (φ p))).det =
      slant.det * (fderiv ℝ (Ψ ∘ φ.symm) (φ p)).det := LinearMap.det_comp _ _
    rw [h1.fderiv, h3]
    exact mul_pos det_slant (lt_of_lt_of_eq (mul_pos (straightening_det_mfderiv_pos hΨ hp'.2)
      (det_mfderiv_symm_pos_of_mem_maximalAtlas hφ hp'.1)) h2.symm)
  · filter_upwards [hN] with z hz
    rw [add_sub_cancel_left, slant_im_eq_zero, slant_mul_im_eq_zero]
    exact hax _ hz.2

/-- **Flat crossings.**  Some orientation preserving diffeomorphism of the surface of a diagram,
which fixes the crossings and the basepoints, makes the circles straight near the crossings. -/
theorem exists_isFlat_pushforward (D : PointedDiagram) :
    ∃ (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (φ : OpenPartialHomeomorph D.Surface ℂ),
      IsOrientationPreservingOn h univ ∧ (∀ q ∈ crossings D.lower D.upper, h q = q) ∧
      (∀ m, h (D.w m) = D.w m) ∧ (∀ m, D.w m ∉ φ.source) ∧
      IsFlat (fun i => h ∘ D.lower i) (fun i => h ∘ D.upper i) φ := by
  set P := crossings D.lower D.upper
  have hfin : P.Finite :=
    finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  obtain ⟨φ₀, hφ₀, hsrc₀⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) hfin
  -- a chart at all crossings, without the basepoints
  let φ := φ₀.restrOpen (range D.w)ᶜ (finite_range D.w).isClosed.isOpen_compl
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas hφ₀).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ₀).mono inter_subset_left)
  have hw : ∀ m, D.w m ∉ φ.source := fun m hm => hm.2 ⟨m, rfl⟩
  have hsrc : ∀ p ∈ P, p ∈ φ.source := fun p hp => ⟨hsrc₀ hp, by
    rintro ⟨m, rfl⟩
    exact D.w_notMem m (.inl hp.1)⟩
  choose! H hH ha hdet hline using fun p (hp : p ∈ P) => exists_flatGerm D hφ (hsrc p hp) hp
  -- small discs about the crossings
  obtain ⟨ρ, ⟨hρt, hρd⟩, hρ⟩ : ∃ ρ : ℝ, ((∀ p ∈ P, closedBall (φ p) ρ ⊆ φ.target) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ρ < dist (φ p) (φ q)) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), (∀ p ∈ P, closedBall (φ p) ρ ⊆ φ.target) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ρ < dist (φ p) (φ q) := by
      refine ((eventually_all_finite hfin).2 fun p hp => eventually_closedBall_subset
        (φ.open_target.mem_nhds (φ.map_source (hsrc p hp)))).and
        ((eventually_all_finite hfin).2 fun p hp => (eventually_all_finite hfin).2 fun q hq => ?_)
      by_cases hpq : p = q
      · exact .of_forall fun _ h => absurd hpq h
      · have h2 : 2 * (0 : ℝ) < dist (φ p) (φ q) := by
          rw [mul_zero, dist_pos]
          exact fun h => hpq (φ.injOn (hsrc p hp) (hsrc q hq) h)
        exact ((continuous_const_mul (2 : ℝ)).continuousAt.eventually (gt_mem_nhds h2)).mono
          fun _ h _ => h
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨F, hF, hFH, hF0⟩ := exists_germsDiffeo hfin.toFinset (a := φ) (H := H) hρ
    (fun p hp q hq hpq => (hρd p (hfin.mem_toFinset.1 hp) q (hfin.mem_toFinset.1 hq) hpq).le)
    (fun p hp => hH p (hfin.mem_toFinset.1 hp)) (fun p hp => ha p (hfin.mem_toFinset.1 hp))
    fun p hp => hdet p (hfin.mem_toFinset.1 hp)
  have hφr := mem_maximalAtlas_real hφ
  obtain ⟨Θ, hΘ, hin, hout⟩ := exists_supportedDiffeo_of_det_mul_pos
    (contMDiffOn_of_mem_maximalAtlas hφr) (contMDiffOn_symm_of_mem_maximalAtlas hφr)
    (fun z hz w hw => mul_pos (det_mfderiv_symm_pos_of_mem_maximalAtlas hφ hz)
      (det_mfderiv_symm_pos_of_mem_maximalAtlas hφ hw)) hF
    (hfin.isCompact_biUnion fun p _ => isCompact_closedBall (φ p) ρ) (iUnion₂_subset hρt)
    fun z hz => hF0 z fun p hp => by
      by_contra h
      exact hz (mem_biUnion (hfin.mem_toFinset.1 hp) (mem_closedBall.2 (not_le.1 h).le))
  have hFp : ∀ p ∈ P, F (φ p) = φ p := fun p hp => by
    rw [(hFH p (hfin.mem_toFinset.2 hp)).self_of_nhds, ha p hp]
  have hΘp : ∀ p ∈ P, Θ p = p := fun p hp => by
    have h1 := hin (φ p) (φ.map_source (hsrc p hp))
    rwa [hFp p hp, φ.left_inv (hsrc p hp)] at h1
  have hmem : ∀ (a : Fin D.d → Circle → D.Surface) (x : D.Surface),
      Θ x ∈ Manifold3.circleSet (fun i => Θ ∘ a i) ↔ x ∈ Manifold3.circleSet a := fun a x => by
    simp only [Manifold3.circleSet, mem_iUnion, mem_range, Function.comp_apply]
    exact exists₂_congr fun i t => ⟨fun e => Θ.injective e, fun e => congrArg Θ e⟩
  have hcr : crossings (fun i => Θ ∘ D.lower i) (fun i => Θ ∘ D.upper i) = P := by
    refine Subset.antisymm (fun q hq => ?_) fun p hp => ?_
    · obtain ⟨x, rfl⟩ : ∃ x, Θ x = q := Θ.surjective q
      have hx : x ∈ P := ⟨(hmem _ x).1 hq.1, (hmem _ x).1 hq.2⟩
      rwa [hΘp x hx]
    · rw [← hΘp p hp]
      exact ⟨(hmem _ p).2 hp.1, (hmem _ p).2 hp.2⟩
  -- the moved circles are straight near the crossings
  have hflat : ∀ p ∈ P, {z | (φ.symm z ∈ Manifold3.circleSet (fun i => Θ ∘ D.lower i) ↔
      (z - φ p).im = 0) ∧ (φ.symm z ∈ Manifold3.circleSet (fun i => Θ ∘ D.upper i) ↔
        ((z - φ p) * exp (-I)).im = 0)} ∈ 𝓝 (φ p) := fun p hp => by
    have h1 : Tendsto F.symm (𝓝 (φ p)) (𝓝 (φ p)) :=
      F.symm.continuous.tendsto' _ _ (by rw [F.symm_apply_eq, hFp p hp])
    filter_upwards [h1.eventually (hline p hp),
      h1.eventually (hFH p (hfin.mem_toFinset.2 hp)),
      h1.eventually (φ.open_target.mem_nhds (φ.map_source (hsrc p hp)))] with z h2 h3 h4
    have h5 := hin _ h4
    rw [F.apply_symm_apply] at h3 h5
    rw [← h3] at h2
    rw [← h5, hmem, hmem]
    exact h2
  obtain ⟨δ, ⟨hδρ, hδ⟩, hδ0⟩ : ∃ δ : ℝ, (δ < ρ ∧ ∀ p ∈ P, closedBall (φ p) δ ⊆
      {z | (φ.symm z ∈ Manifold3.circleSet (fun i => Θ ∘ D.lower i) ↔
        (z - φ p).im = 0) ∧ (φ.symm z ∈ Manifold3.circleSet (fun i => Θ ∘ D.upper i) ↔
          ((z - φ p) * exp (-I)).im = 0)}) ∧ 0 < δ :=
    (((gt_mem_nhds hρ).and ((eventually_all_finite hfin).2 fun p hp =>
      eventually_closedBall_subset (hflat p hp))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
  -- the discs of radius `δ` become discs of radius one
  have hδ' : ((δ⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (inv_ne_zero hδ0.ne')
  let φ' := φ.transHomeomorph (Homeomorph.mulLeft₀ ((δ⁻¹ : ℝ) : ℂ) hδ')
  have hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hφ)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ hu => hu
  have hsub : ∀ p z, ((δ⁻¹ : ℝ) : ℂ)⁻¹ * z - φ p = δ * (z - φ' p) := fun p z => by
    have h1 : φ' p = ((δ⁻¹ : ℝ) : ℂ) * φ p := rfl
    rw [h1, mul_sub, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hδ0.ne', ofReal_one, one_mul,
      ofReal_inv, inv_inv]
  have hnear : ∀ p z, z ∈ closedBall (φ' p) 1 → ((δ⁻¹ : ℝ) : ℂ)⁻¹ * z ∈ closedBall (φ p) δ :=
    fun p z hz => by
      rw [mem_closedBall_iff_norm, hsub, norm_mul, norm_real, Real.norm_of_nonneg hδ0.le]
      exact mul_le_of_le_one_right hδ0.le (mem_closedBall_iff_norm.1 hz)
  have him : ∀ p z u, ((((δ⁻¹ : ℝ) : ℂ)⁻¹ * z - φ p) * u).im = 0 ↔ ((z - φ' p) * u).im = 0 := by
    intro p z u
    rw [hsub, mul_assoc, im_ofReal_mul, mul_eq_zero, or_iff_right hδ0.ne']
  refine ⟨Θ, φ', hΘ, hΘp, fun m => hout _ fun ⟨z, hz, hzm⟩ => hw m (hzm ▸ φ.map_target
    (iUnion₂_subset hρt hz)), hw, hφ', ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => hsrc p (hcr.subset hp)
  · exact fun p hp z hz => hρt p (hcr.subset hp)
      (closedBall_subset_closedBall hδρ.le (hnear p z hz))
  · intro p hp q hq hpq
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := hρd p (hcr.subset hp) q (hcr.subset hq) hpq
    have h2 := dist_triangle_left (φ p) (φ q) (((δ⁻¹ : ℝ) : ℂ)⁻¹ * z)
    linarith [mem_closedBall.1 (hnear p z hz), mem_closedBall.1 (hnear q z hz')]
  · exact fun p hp z hz => ((hδ p (hcr.subset hp) (hnear p z hz)).1).trans
      (by simpa using him p z 1)
  · exact fun p hp z hz => ((hδ p (hcr.subset hp) (hnear p z hz)).2).trans (him p z _)

end FloerAnalysis.GenericCurves
