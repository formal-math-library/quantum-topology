/-
Axial embeddings of planes in themselves joined to the identity.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Deformation
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Families

/-!
# Axial embeddings of planes in themselves

An embedding of planes, each in itself, that keeps the real axes is joined to the identity by a
tame family of axial ones: its dilations at the origins tend to the derivatives, which are joined
to the identity by straight segments.

## Main results

* `FactorizationHomology.Bridge.exists_axial_path_refl`
* `FactorizationHomology.Bridge.exists_axial_path_comp`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {m n : ℕ}

/-- Planes embedded each in itself by maps of `ℂ`. -/
def diagonalEmbedding (g : Fin n → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i)) :
    PlanesEmbedding n n where
  index := id
  map i := planeCoords ∘ g i ∘ planeCoords.symm
  smooth i := planeCoords.contDiff.comp ((hg i).contDiff.comp planeCoords.symm.contDiff)
  injective i := planeCoords.injective.comp ((hg i).injective.comp planeCoords.symm.injective)
  positive i p := by
    rw [det_fderiv_conj p (hg i).differentiable]
    exact (hg i).det_pos _
  apart _ _ h e := absurd e h.ne

theorem complexMap_diagonalEmbedding (g : Fin n → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i))
    (i : Fin n) : complexMap (diagonalEmbedding g hg) i = g i :=
  funext fun z => by simp [complexMap, diagonalEmbedding]

theorem isAxial_diagonalEmbedding (g : Fin n → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i))
    (him : ∀ i (x : ℝ), (g i x).im = 0) (hmono : ∀ i, StrictMono fun x : ℝ => (g i x).re) :
    IsAxial (diagonalEmbedding g hg) where
  index_mono := monotone_id
  im_eq_zero i x := by rw [complexMap_diagonalEmbedding, him]
  strictMono i := by simpa only [complexMap_diagonalEmbedding] using hmono i
  lt_of_lt _ _ hi e := absurd e hi.ne

theorem eq_of_complexMap {f g : PlanesEmbedding m n} (hi : f.index = g.index)
    (h : ∀ i z, complexMap f i z = complexMap g i z) : f = g :=
  PlanesEmbedding.ext' hi (funext fun i => funext fun p => planeCoords.symm.injective (by
    have := h i (planeCoords.symm p)
    simpa [complexMap] using this))

theorem det_eq_of_im_eq_zero {M : ℂ →L[ℝ] ℂ} (h : (M 1).im = 0) :
    LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = (M 1).re * (M Complex.I).im := by
  conv_lhs => rw [← realLinear_eq M, det_realLinear]
  simp [Complex.normSq_apply, h]
  ring

theorem apply_ofReal (M : ℂ →L[ℝ] ℂ) (x : ℝ) : M (x : ℂ) = x • M 1 := by
  rw [← map_smul, Complex.real_smul, mul_one]

section Maps

variable {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) (him : ∀ x : ℝ, (g x).im = 0)
  (hmono : StrictMono fun x : ℝ => (g x).re)

include hg him in
theorem im_fderiv_one : (fderiv ℝ g 0 1).im = 0 := by
  have h2 : HasFDerivAt g (fderiv ℝ g 0) ((fun x : ℝ => (x : ℂ)) 0) := by
    simpa using (hg.differentiable 0).hasFDerivAt
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ)).ofReal_comp)).unique
      (by simpa [Function.comp_def, him] using hasDerivAt_const (0 : ℝ) (0 : ℝ))

include hg him hmono in
theorem re_fderiv_one_pos : 0 < (fderiv ℝ g 0 1).re ∧ 0 < (fderiv ℝ g 0 Complex.I).im := by
  have h2 : HasFDerivAt g (fderiv ℝ g 0) ((fun x : ℝ => (x : ℂ)) 0) := by
    simpa using (hg.differentiable 0).hasFDerivAt
  have hr : 0 ≤ (fderiv ℝ g 0 1).re := by
    rw [show (fderiv ℝ g 0 1).re = deriv (fun x : ℝ => (g x).re) 0 from
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ)).ofReal_comp)).deriv.symm]
    exact hmono.monotone.deriv_nonneg
  have hdet := hg.det_pos 0
  rw [det_eq_of_im_eq_zero (im_fderiv_one hg him)] at hdet
  exact (pos_and_pos_or_neg_and_neg_of_mul_pos hdet).resolve_right fun h => absurd h.1 hr.not_gt

/-- The dilation of `g` at the origin by `1 / s`, moved back by `s` times the centre. -/
def alexanderMap (g : ℂ → ℂ) (s : I) (y : ℂ) : ℂ :=
  (s : ℝ) • g 0 + dilation g s y

include hg in
theorem isPlaneEmbedding_alexanderMap (s : I) : IsPlaneEmbedding (alexanderMap g s) :=
  (isPlaneEmbedding_dilation hg _).const_add _

include hg in
theorem alexanderMap_one (y : ℂ) : alexanderMap g 1 y = g y := by
  have h := smul_dilation hg.contDiff (1 : ℝ) y
  rw [one_smul, one_smul] at h
  simp [alexanderMap, h]

theorem alexanderMap_zero (g : ℂ → ℂ) (y : ℂ) : alexanderMap g 0 y = fderiv ℝ g 0 y := by
  simp [alexanderMap, dilation_zero]

include hg him in
theorem im_alexanderMap (s : I) (x : ℝ) : (alexanderMap g s x).im = 0 := by
  have h0 : (g 0).im = 0 := by simpa using him 0
  rcases eq_or_ne (s : ℝ) 0 with hs | hs
  · rw [show s = 0 from Subtype.ext hs, alexanderMap_zero, apply_ofReal]
    simp [im_fderiv_one hg him]
  · have h := congrArg Complex.im (smul_dilation hg.contDiff (s : ℝ) (x : ℂ))
    rw [Complex.real_smul (z := (x : ℂ)), ← Complex.ofReal_mul, Complex.sub_im, him, h0,
      Complex.smul_im, sub_zero, smul_eq_mul, mul_eq_zero] at h
    simp [alexanderMap, h0, h.resolve_left hs]

include hg him hmono in
theorem strictMono_alexanderMap (s : I) : StrictMono fun x : ℝ => (alexanderMap g s x).re := by
  intro x y hxy
  rcases s.2.1.eq_or_lt with hs | hs
  · simp only [show s = 0 from Subtype.ext hs.symm, alexanderMap_zero, apply_ofReal,
      Complex.smul_re, smul_eq_mul]
    exact mul_lt_mul_of_pos_right hxy (re_fderiv_one_pos hg him hmono).1
  · have h : ∀ z : ℝ, (s : ℝ) * (dilation g s z).re = (g ((s * z : ℝ) : ℂ)).re - (g 0).re :=
      fun z => by
      have h := congrArg Complex.re (smul_dilation hg.contDiff (s : ℝ) (z : ℂ))
      rwa [Complex.real_smul (z := (z : ℂ)), ← Complex.ofReal_mul, Complex.sub_re,
        Complex.smul_re, smul_eq_mul] at h
    simp only [alexanderMap, Complex.add_re, add_lt_add_iff_left]
    refine lt_of_mul_lt_mul_left ?_ hs.le
    rw [h, h]
    simpa using hmono (mul_lt_mul_of_pos_left hxy hs)

/-- The straight segment from the derivative at the origin to the identity. -/
def segmentMap (g : ℂ → ℂ) (s : I) : ℂ →L[ℝ] ℂ :=
  (1 - (s : ℝ)) • fderiv ℝ g 0 + (s : ℝ) • ContinuousLinearMap.id ℝ ℂ

include hg him hmono in
theorem segmentMap_pos (s : I) : (segmentMap g s 1).im = 0 ∧ 0 < (segmentMap g s 1).re ∧
    0 < (segmentMap g s Complex.I).im := by
  obtain ⟨ha, hd⟩ := re_fderiv_one_pos hg him hmono
  have hp : ∀ a : ℝ, 0 < a → 0 < (1 - (s : ℝ)) * a + s := fun a ha => by
    rcases s.2.2.eq_or_lt with h | h
    · simp [h]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) s.2.1
  simp [segmentMap, im_fderiv_one hg him, hp _ ha, hp _ hd]

include hg him hmono in
theorem isPlaneEmbedding_segmentMap (s : I) : IsPlaneEmbedding (segmentMap g s) := by
  obtain ⟨h0, h1, h2⟩ := segmentMap_pos hg him hmono s
  exact IsPlaneEmbedding.of_linear _ (by rw [det_eq_of_im_eq_zero h0]; exact mul_pos h1 h2)

end Maps

/-- An axial embedding of planes, each in itself, is joined to the identity by a tame family of
axial ones. -/
theorem exists_axial_path_refl (h : PlanesEmbedding n n) (hax : IsAxial h) (hi : h.index = id) :
    ∃ H : I → PlanesEmbedding n n, IsTame H ∧ (∀ t, IsAxial (H t)) ∧ H 0 = h ∧
      H 1 = PlanesEmbedding.refl n := by
  set g := complexMap h
  have hg : ∀ i, IsPlaneEmbedding (g i) := isPlaneEmbedding_complexMap h
  have hseg := fun s i => isPlaneEmbedding_segmentMap (hg i) (hax.im_eq_zero i) (hax.strictMono i) s
  let P : I → PlanesEmbedding n n := fun t =>
    diagonalEmbedding (fun i => alexanderMap (g i) (unitInterval.symm t))
      fun i => isPlaneEmbedding_alexanderMap (hg i) _
  let Q : I → PlanesEmbedding n n := fun t =>
    diagonalEmbedding (fun i => segmentMap (g i) t) fun i => hseg t i
  have hP : IsTame P := by
    refine ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩
    · simp only [P, complexMap_diagonalEmbedding, alexanderMap]
      refine Continuous.add (Continuous.smul (continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)) continuous_const) ?_
      exact (continuous_dilation (T := Unit) (f := fun _ => g i)
        (((hg i).contDiff.continuous_fderiv (by simp)).comp continuous_snd)).comp
          (f := fun q : I × ℂ => ((), ((unitInterval.symm q.1 : I) : ℝ), q.2)) (by fun_prop)
    · have e : ∀ q : I × ℂ, fderiv ℝ (complexMap (P q.1) i) q.2 =
          fderiv ℝ (g i) (((unitInterval.symm q.1 : I) : ℝ) • q.2) := fun q => by
        rw [complexMap_diagonalEmbedding]
        exact ((hasFDerivAt_dilation (hg i).contDiff _ q.2).const_add _).fderiv
      simp only [e]
      exact ((hg i).contDiff.continuous_fderiv (by simp)).comp (by fun_prop)
  have hQ : IsTame Q := by
    have hc : ∀ i, Continuous fun t : I => segmentMap (g i) t := fun i => by
      unfold segmentMap
      fun_prop
    refine ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩
    · simp only [Q, complexMap_diagonalEmbedding]
      exact ((hc i).comp continuous_fst).clm_apply continuous_snd
    · have e : ∀ q : I × ℂ, fderiv ℝ (complexMap (Q q.1) i) q.2 = segmentMap (g i) q.1 :=
        fun q => by rw [complexMap_diagonalEmbedding]; exact (segmentMap (g i) q.1).fderiv
      simp only [e]
      exact (hc i).comp continuous_fst
  have hPQ : P 1 = Q 0 := eq_of_complexMap rfl fun i z => by
    simp [P, Q, complexMap_diagonalEmbedding, alexanderMap_zero, segmentMap]
  refine ⟨transFamily P Q, hP.trans hQ hPQ, transFamily_prop (fun t => ?_) fun t => ?_, ?_, ?_⟩
  · exact isAxial_diagonalEmbedding _ _ (fun i => im_alexanderMap (hg i) (hax.im_eq_zero i) _)
      fun i => strictMono_alexanderMap (hg i) (hax.im_eq_zero i) (hax.strictMono i) _
  · refine isAxial_diagonalEmbedding _ _ (fun i x => ?_) fun i x y hxy => ?_
    · obtain ⟨h0, -⟩ := segmentMap_pos (hg i) (hax.im_eq_zero i) (hax.strictMono i) t
      simp [apply_ofReal, h0]
    · obtain ⟨-, h1, -⟩ := segmentMap_pos (hg i) (hax.im_eq_zero i) (hax.strictMono i) t
      simp only [apply_ofReal, Complex.smul_re, smul_eq_mul]
      exact mul_lt_mul_of_pos_right hxy h1
  · rw [transFamily_zero]
    exact eq_of_complexMap hi.symm fun i z => by
      simp [P, complexMap_diagonalEmbedding, alexanderMap_one (hg i), g]
  · rw [transFamily_one]
    exact eq_of_complexMap rfl fun i z => by
      simp [Q, diagonalEmbedding, segmentMap, complexMap, PlanesEmbedding.refl]

/-- An axial embedding after an axial embedding of each plane in itself is joined to the
embedding alone by a tame family of axial ones. -/
theorem exists_axial_path_comp (h : PlanesEmbedding m m) (hax : IsAxial h) (hi : h.index = id)
    {g : PlanesEmbedding m n} (hg : IsAxial g) :
    ∃ H : I → PlanesEmbedding m n, IsTame H ∧ (∀ t, IsAxial (H t)) ∧ H 0 = h.comp g ∧ H 1 = g := by
  obtain ⟨H, hH, hA, h0, h1⟩ := exists_axial_path_refl h hax hi
  refine ⟨fun t => (H t).comp g, hH.comp (isTame_const g), fun t => (hA t).comp hg, by
    simp [h0], ?_⟩
  simp only [h1]
  exact PlanesEmbedding.ext' rfl rfl

end FactorizationHomology.Bridge

end
