/-
Gluing a field that runs against the cores of directed solid tori to distinguished fields.
-/
import Canon.Lemmas.EulerStructure.TubeDistinguished
import Canon.EulerStructure.Smooth

/-!
# Gluing along directed solid tori

Let a field without zeros have constant coordinates `(-A, B i w)`, `A ≠ 0`, on the tubes of radius
two.  Turned to the inward normal between the radii `3 / 2` and `7 / 4` it is the exterior part, the
profile against the core that turns to the outward normal is the distinguished part, and the two
glue to a field without zeros.  For `A > 0` it is homologous to the given one, through profiles.

## Main definitions

* `Knot.Tube.outerField`: the exterior part.

## Main results

* `Knot.Tube.exists_isGluedField_of_ne`: the gluing.
* `Knot.Tube.exists_isGluedField`: its class for a field against the cores.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold3.IsChargeStructure Manifold3.UnknotCharge SmoothEulerStructure

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
  (A B : Fin n → ℝ) {v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The cut-off which is `0` for `r ≤ 3 / 2` and `1` for `r ≥ 7 / 4`. -/
def turnCut (r : ℝ) : ℝ := unitClamp (4 * r - 6)

/-- The profile `P` inside, turned to the constant profile `(-A, B i)`. -/
def turnedProfile (P : ℝ → ℝ × ℂ) (i : Fin n) (r : ℝ) : ℝ × ℂ :=
  (1 - turnCut r) • P r + turnCut r • (-A i, (B i : ℂ) * Complex.I)

/-- The profile of the inward normal. -/
def outerProfile (r : ℝ) : ℝ × ℂ := (0, ((-1 / max r 1 : ℝ) : ℂ))

/-- The profile of the glued field. -/
def gluedProfile (r : ℝ) : ℝ × ℂ :=
  (Real.sin (Real.pi * unitClamp (3 / 2 - r)) - unitClamp (1 - 2 * r),
    ((-Real.cos (Real.pi * unitClamp (3 / 2 - r)) / max r (1 / 2) : ℝ) : ℂ))

/-- The field which is the inward normal of the tubes for the radii `1 ≤ r ≤ 3 / 2`, turns to the
field `v` up to the radius `7 / 4`, and is `v` beyond. -/
def outerField (v : ∀ x : M, TangentSpace (𝓡 3) x) : ∀ x : M, TangentSpace (𝓡 3) x :=
  profileField T 2 (turnedProfile A B outerProfile) v

theorem continuous_turnCut : Continuous turnCut :=
  continuous_unitClamp.comp (by fun_prop)

theorem turnCut_of_le {r : ℝ} (h : r ≤ 3 / 2) : turnCut r = 0 :=
  unitClamp_of_nonpos (by linarith)

theorem turnCut_of_ge {r : ℝ} (h : 7 / 4 ≤ r) : turnCut r = 1 :=
  unitClamp_of_one_le (by linarith)

variable {A B}

theorem turnedProfile_of_le (P : ℝ → ℝ × ℂ) (i : Fin n) {r : ℝ} (h : r ≤ 3 / 2) :
    turnedProfile A B P i r = P r := by
  simp [turnedProfile, turnCut_of_le h]

theorem turnedProfile_of_ge (P : ℝ → ℝ × ℂ) (i : Fin n) {r : ℝ} (h : 7 / 4 ≤ r) :
    turnedProfile A B P i r = (-A i, (B i : ℂ) * Complex.I) := by
  simp [turnedProfile, turnCut_of_ge h]

theorem continuous_turnedProfile {P : ℝ → ℝ × ℂ} (hP : Continuous P) (i : Fin n) :
    Continuous (turnedProfile A B P i) :=
  ((continuous_const.sub continuous_turnCut).smul hP).add
    (continuous_turnCut.smul continuous_const)

theorem continuous_gluedProfile : Continuous gluedProfile := by
  have h : Continuous fun r : ℝ => Real.pi * unitClamp (3 / 2 - r) :=
    continuous_const.mul (continuous_unitClamp.comp (by fun_prop))
  exact ((Real.continuous_sin.comp h).sub (continuous_unitClamp.comp (by fun_prop))).prodMk
    (Complex.continuous_ofReal.comp ((Real.continuous_cos.comp h).neg.div
      (continuous_id.max continuous_const) fun r =>
        (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne'))

/-- Up to the radius `1 / 2` the glued profile is the solid one. -/
theorem gluedProfile_of_le {r : ℝ} (h : r ≤ 1 / 2) : gluedProfile r = solidProfile 1 r := by
  have ht : unitClamp (3 / 2 - r) = 1 := unitClamp_of_one_le (by linarith)
  rw [gluedProfile, ht]
  simp [solidProfile, div_eq_mul_inv]

/-- From the radius `3 / 2` on the glued profile is the inward normal. -/
theorem gluedProfile_of_ge {r : ℝ} (h : 3 / 2 ≤ r) : gluedProfile r = outerProfile r := by
  have ht : unitClamp (3 / 2 - r) = 0 := unitClamp_of_nonpos (by linarith)
  have hc : unitClamp (1 - 2 * r) = 0 := unitClamp_of_nonpos (by linarith)
  rw [gluedProfile, ht, hc]
  simp [outerProfile, max_eq_left (show (1 : ℝ) ≤ r by linarith),
    max_eq_left (show (2⁻¹ : ℝ) ≤ r by norm_num; linarith), div_eq_mul_inv]

/-- The glued profile has no zero. -/
theorem gluedProfile_ne (r : ℝ) (hr : 0 ≤ r) :
    (gluedProfile r).1 ≠ 0 ∨ r ≠ 0 ∧ (gluedProfile r).2.re ≠ 0 := by
  by_cases hc : Real.cos (Real.pi * unitClamp (3 / 2 - r)) = 0
  · left
    have e := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) hc
    have hr1 : r = 1 := by
      rcases le_total r (1 / 2) with h | h
      · rw [unitClamp_of_one_le (by linarith)] at e
        norm_num at e
      rcases le_total (3 / 2) r with h' | h'
      · rw [unitClamp_of_nonpos (by linarith)] at e
        norm_num at e
      rw [unitClamp_of_mem ⟨by linarith, by linarith⟩] at e
      linarith
    show Real.sin _ - _ ≠ 0
    rw [e, mul_one_div, Real.sin_pi_div_two, hr1, unitClamp_of_nonpos (by norm_num)]
    norm_num
  · rcases hr.eq_or_lt with rfl | hr
    · left
      show Real.sin _ - _ ≠ 0
      rw [unitClamp_of_one_le (by norm_num : (1 : ℝ) ≤ 3 / 2 - 0),
        unitClamp_of_one_le (by norm_num : (1 : ℝ) ≤ 1 - 2 * 0), mul_one, Real.sin_pi]
      norm_num
    · exact Or.inr ⟨hr.ne', div_ne_zero (neg_ne_zero.2 hc)
        (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne'⟩

/-- Where the turning has begun the axial part is negative. -/
theorem turnedProfile_fst_neg {P : ℝ → ℝ × ℂ} (hP : ∀ r, 3 / 2 ≤ r → (P r).1 ≤ 0) {i : Fin n}
    (hA : 0 < A i) {r : ℝ} (h : turnCut r ≠ 0) : (turnedProfile A B P i r).1 < 0 := by
  have hr : 3 / 2 ≤ r := by
    by_contra hr
    exact h (turnCut_of_le (not_le.1 hr).le)
  have h0 : 0 < turnCut r := lt_of_le_of_ne (unitClamp_mem _).1 (Ne.symm h)
  have h1 : turnCut r ≤ 1 := (unitClamp_mem _).2
  show (1 - turnCut r) * (P r).1 + turnCut r * -A i < 0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (hP r hr), mul_pos h0 hA]

theorem gluedProfile_fst_nonpos {r : ℝ} (h : 3 / 2 ≤ r) : (gluedProfile r).1 ≤ 0 := by
  rw [gluedProfile_of_ge h]
  exact le_rfl

/-- A homotopy of profiles, constant beyond the radius `7 / 4`, shows the fields at its ends
homologous. -/
theorem homologous_family [T2Space M]
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (hv0 : ∀ x, v x ≠ 0)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v (T i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (-A i, (B i : ℂ) * Complex.I * p.2))
    {F : ℝ → Fin n → ℝ → ℝ × ℂ} (hF : ∀ j, Continuous fun a : ℝ × ℝ => F a.1 j a.2)
    (hend : ∀ t j r, 7 / 4 ≤ r → F t j r = (-A j, (B j : ℂ) * Complex.I))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j r, 0 ≤ r → (F t j r).1 ≠ 0 ∨ r ≠ 0 ∧ (F t j r).2 ≠ 0) :
    Homologous (𝓡 3) (profileField T 2 (F 0) v) (profileField T 2 (F 1) v) := by
  have hc := T.continuous_profileField (R := 2) (r := 7 / 4) (F := F) (v := v) (by norm_num) hF hv
    fun t j p h1 h2 => by rw [hvT j p h2, profileVec, hend t j _ h1.le]
  refine fun x => ⟨fun t => profileField T 2 (F t) v, hc.continuousOn, fun t ht y _ => ⟨?_, ?_⟩,
    fun y _ => ⟨rfl, rfl⟩⟩
  · refine T.profileField_ne_zero hv0 (fun j p _ => ?_) y
    rcases hne t ht j ‖p.2‖ (norm_nonneg _) with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨norm_ne_zero_iff.1 h, h'⟩
  · intro hb
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vector of a real profile of size `c / r` at a point of a polar chart. -/
theorem profileVec_polar {a c : ℝ} (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ × ℂ}
    (hrp : r = 3 / 2 + -1 * p.2.2) (hf : f r = (a, ((c / r : ℝ) : ℂ))) :
    profileVec f (polarMap (3 / 2) (-1) p) =
      (a, (c : ℂ) * Complex.exp (p.2.1 * Complex.I)) := by
  have hw : (polarMap (3 / 2) (-1) p).2 = (r : ℂ) * Complex.exp (p.2.1 * Complex.I) := by
    rw [hrp]
    rfl
  have hn : ‖(polarMap (3 / 2) (-1) p).2‖ = r := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  rw [profileVec, hn, hf, hw, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

/-- **Gluing along directed solid tori.**  The exterior part `outerField` of a field without
zeros with constant coordinates along the cores on the tubes of radius two glues with fields that
represent the distinguished structures of the solid tori; when the field runs against the cores
the gluing is homologous to it. -/
theorem exists_isGluedField_of_ne [T2Space M] (hv : IsRelativeVectorField (𝓡 3) v)
    (hA : ∀ i, A i ≠ 0)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v (T i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (-A i, (B i : ℂ) * Complex.I * p.2)) :
    ∃ (u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
      (∀ i, IsDistinguishedField T i u₁) ∧ IsGluedField T (T.outerField A B v) u₁ G ∧
        ((∀ i, 0 < A i) → SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk v hv) := by
  set G := profileField T 2 (turnedProfile A B gluedProfile) v with hGdef
  set u₁ := profileField T 2 (turnedProfile A B (solidProfile 1)) v with hu₁def
  have hvc := hv.1
  have hend : ∀ (P : ℝ → ℝ × ℂ) i r, 7 / 4 ≤ r →
      turnedProfile A B P i r = (-A i, (B i : ℂ) * Complex.I) := fun P i r h =>
    turnedProfile_of_ge P i h
  have hneG : ∀ i r, 0 ≤ r → (turnedProfile A B gluedProfile i r).1 ≠ 0 ∨
      r ≠ 0 ∧ (turnedProfile A B gluedProfile i r).2.re ≠ 0 := fun i r hr => by
    by_cases h : turnCut r = 0
    · simpa [turnedProfile, h] using gluedProfile_ne r hr
    · refine Or.inl ?_
      have h' : 3 / 2 ≤ r := not_lt.1 fun hlt => h (turnCut_of_le hlt.le)
      simpa [turnedProfile, gluedProfile_of_ge h', outerProfile] using And.intro h (hA i)
  have hG : IsRelativeVectorField (𝓡 3) G := by
    refine ⟨(T.continuous_profileField (R := 2) (r := 7 / 4) (Z := Unit)
      (F := fun _ => turnedProfile A B gluedProfile) (v := v) (by norm_num)
      (fun j => (continuous_turnedProfile continuous_gluedProfile j).comp continuous_snd) hvc
      fun _ j p h1 h2 => by rw [hvT j p h2, profileVec, hend _ _ _ h1.le]).comp
        (continuous_const.prodMk continuous_id (f := fun _ => ())),
      T.profileField_ne_zero hv.2.1 fun j p _ => ?_, fun x hx => ?_⟩
    · rcases hneG j ‖p.2‖ (norm_nonneg _) with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨norm_ne_zero_iff.1 h, fun e => h' (by rw [e]; rfl)⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (notMem_empty x)
  refine ⟨u₁, G, hG, fun i => ?_, ⟨fun i p hp => ?_, fun i p hp => ?_, fun x hx => ?_⟩, ?_⟩
  · have he : ∀ r ∈ Icc (0 : ℝ) 1, turnedProfile A B (solidProfile 1) i r = solidProfile 1 r :=
      fun r hr => turnedProfile_of_le _ _ (by linarith [hr.2])
    refine T.isDistinguishedField_profileField one_lt_two i
      (continuous_turnedProfile (continuous_solidProfile 1)) (fun r hr => ?_) ?_ ?_
    · rw [he r hr]
      exact ⟨Complex.ofReal_im _,
        Or.inr (div_pos one_pos (lt_of_lt_of_le (by norm_num) (le_max_right r _))).ne'⟩
    · rw [he 0 (by norm_num)]
      simp [solidProfile, unitClamp_of_one_le (le_refl (1 : ℝ))]
    · rw [he 1 (by norm_num)]
      exact div_pos one_pos (lt_of_lt_of_le (by norm_num) (le_max_right (1 : ℝ) _))
  · -- the seam in the exterior
    set r := 3 / 2 + -1 * p.2.2 with hr
    have hr1 : 1 ≤ r := by simp only [r]; linarith [hp.2]
    have hr2 : r ≤ 3 / 2 := by simp only [r]; linarith [hp.1]
    have hlt : ‖(polarMap (3 / 2) (-1) p).2‖ < 2 := by
      show ‖((r : ℝ) : ℂ) * _‖ < 2
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have ht : unitClamp (3 / 2 - r) = p.2.2 := by
      rw [show 3 / 2 - r = p.2.2 by simp only [r]; ring,
        unitClamp_of_mem ⟨hp.1, by linarith [hp.2]⟩]
    have hc : unitClamp (1 - 2 * r) = 0 := unitClamp_of_nonpos (by linarith)
    have hf₀ : turnedProfile A B outerProfile i r = ((0 : ℝ), ((-1 / r : ℝ) : ℂ)) := by
      rw [turnedProfile_of_le _ _ hr2, outerProfile, max_eq_left hr1]
    have hfG : turnedProfile A B gluedProfile i r = (Real.sin (Real.pi * p.2.2),
        ((-Real.cos (Real.pi * p.2.2) / r : ℝ) : ℂ)) := by
      rw [turnedProfile_of_le _ _ hr2, gluedProfile, ht, hc, sub_zero,
        max_eq_left (by linarith : (1 : ℝ) / 2 ≤ r)]
    rw [SphereTube.seam_eq_polar]
    dsimp only
    rw [T.mfderiv_comp_polarMap, T.mfderiv_comp_polarMap, fderiv_polarMap, fderiv_polarMap,
      outerField, T.profileField_apply i _ hlt, hGdef, T.profileField_apply i _ hlt,
      profileVec_polar p (by linarith) hr hf₀, profileVec_polar p (by linarith) hr hfG]
    refine ⟨by congr 1; simp; rfl, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· + ·) (T.smul_mfderiv_apply i _ _ _).symm
      (T.smul_mfderiv_apply i _ _ _).symm)
    refine Eq.trans ?_ ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (polarMap (3 / 2) (-1) p) :
      (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _)
    congr 1
    refine Prod.ext (by simp; exact (zero_add _).symm) ?_
    simp
    exact (add_zero _).symm
  · -- the seam in the solid tori
    set r := 3 / 2 + -1 * p.2.2 with hr
    have hr1 : 1 / 2 ≤ r := by simp only [r]; linarith [hp.2]
    have hr2 : r ≤ 1 := by simp only [r]; linarith [hp.1]
    have hlt : ‖(polarMap (3 / 2) (-1) p).2‖ < 2 := by
      show ‖((r : ℝ) : ℂ) * _‖ < 2
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have ht : unitClamp (3 / 2 - r) = p.2.2 := by
      rw [show 3 / 2 - r = p.2.2 by simp only [r]; ring,
        unitClamp_of_mem ⟨by linarith [hp.1], hp.2⟩]
    have hc : unitClamp (1 - 2 * r) = 0 := unitClamp_of_nonpos (by linarith)
    have hf₁ : turnedProfile A B (solidProfile 1) i r = ((0 : ℝ), (((1 : ℝ) / r : ℝ) : ℂ)) := by
      rw [turnedProfile_of_le _ _ (by linarith), solidProfile, hc, neg_zero, max_eq_left hr1]
    have hfG : turnedProfile A B gluedProfile i r = (Real.sin (Real.pi * p.2.2),
        ((-Real.cos (Real.pi * p.2.2) / r : ℝ) : ℂ)) := by
      rw [turnedProfile_of_le _ _ (by linarith), gluedProfile, ht, hc, sub_zero, max_eq_left hr1]
    rw [SphereTube.seam_eq_polar]
    dsimp only
    rw [T.mfderiv_comp_polarMap, T.mfderiv_comp_polarMap, fderiv_polarMap, fderiv_polarMap,
      hu₁def, T.profileField_apply i _ hlt, hGdef, T.profileField_apply i _ hlt,
      profileVec_polar p (by linarith) hr hf₁, profileVec_polar p (by linarith) hr hfG]
    refine ⟨by congr 1; simp; rfl, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· + ·) (T.smul_mfderiv_apply i _ _ _).symm
      (T.smul_mfderiv_apply i _ _ _).symm)
    refine Eq.trans ?_ ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (polarMap (3 / 2) (-1) p) :
      (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _)
    congr 1
    refine Prod.ext (by simp; exact (zero_add _).symm) ?_
    simp
    exact (add_zero _).symm
  · -- away from the seams
    by_cases h : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ T i q = x
    · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := h
      have hout : ‖w‖ < 1 / 2 ∨ 3 / 2 < ‖w‖ := by
        by_contra hh
        simp only [not_or, not_lt] at hh
        refine hx i (t, Complex.arg w, 3 / 2 - ‖w‖) ⟨by linarith [hh.2], by linarith [hh.1]⟩ ?_
        show T i (t, w) = seam T i (t, Complex.arg w, 3 / 2 - ‖w‖)
        unfold seam
        dsimp only
        rw [show 3 / 2 - (3 / 2 - ‖w‖) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
      constructor
      · intro hE
        have : 3 / 2 ≤ ‖w‖ := by
          rcases hout with h | h
          · exact (hE (mem_iUnion.2 ⟨i, (t, w),
              ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩)).elim
          · exact h.le
        rw [outerField, hGdef, T.profileField_apply i _ hw, T.profileField_apply i _ hw]
        congr 1
        simp [profileVec, turnedProfile, gluedProfile_of_ge this]
        rfl
      · intro hC
        have : ‖w‖ ≤ 1 / 2 := by
          rcases hout with h | h
          · exact h.le
          · obtain ⟨j, ⟨s, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 hC
            rw [(T.injective e).2.1, mem_closedBall_zero_iff] at hz
            linarith
        rw [hGdef, hu₁def, T.profileField_apply i _ hw, T.profileField_apply i _ hw]
        congr 1
        simp [profileVec, turnedProfile, gluedProfile_of_le this]
        rfl
    · simp only [not_exists, not_and] at h
      rw [hGdef, hu₁def, outerField, T.profileField_of_forall_ne h, T.profileField_of_forall_ne h]
      exact ⟨fun _ => rfl, fun _ => (T.profileField_of_forall_ne h).symm⟩
  · -- the gluing is homologous to the field
    intro hA
    refine Quotient.sound ?_
    let c : Fin n → ℝ × ℂ := fun i => (-A i, (B i : ℂ) * Complex.I)
    let X : Fin n → ℝ → ℝ × ℂ := fun i r =>
      turnedProfile A B gluedProfile i r + (1 - turnCut r) • ((0 : ℝ), Complex.I)
    let Y : Fin n → ℝ → ℝ × ℂ := fun i r =>
      (-A i, ((turnCut r * B i + (1 - turnCut r) : ℝ) : ℂ) * Complex.I)
    have hXc : ∀ i, Continuous (X i) := fun i =>
      (continuous_turnedProfile continuous_gluedProfile i).add
        ((continuous_const.sub continuous_turnCut).smul continuous_const)
    have hYc : ∀ i, Continuous (Y i) := fun i =>
      continuous_const.prodMk ((Complex.continuous_ofReal.comp
        ((continuous_turnCut.mul continuous_const).add
          (continuous_const.sub continuous_turnCut))).mul continuous_const)
    have hXe : ∀ i r, 7 / 4 ≤ r → X i r = c i := fun i r h => by
      simp [X, c, hend _ _ _ h, turnCut_of_ge h]
    have hYe : ∀ i r, 7 / 4 ≤ r → Y i r = c i := fun i r h => by
      simp [Y, c, turnCut_of_ge h]
    have hX : ∀ i r, turnCut r ≠ 0 → (X i r).1 < 0 := fun i r h => by
      simpa [X] using turnedProfile_fst_neg (B := B) (fun r => gluedProfile_fst_nonpos) (hA i) h
    have hXim : ∀ i r, (X i r).2.im = (Y i r).2.im := fun i r => by
      have hg : (gluedProfile r).2.im = 0 := Complex.ofReal_im _
      simp [X, Y, turnedProfile, hg]
    have hX0 : ∀ i, (X i 0).1 < 0 := fun i => by
      have h0 : turnCut 0 = 0 := turnCut_of_le (by norm_num)
      simp [X, turnedProfile, h0, gluedProfile_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        solidProfile, unitClamp_of_one_le (le_refl (1 : ℝ))]
    -- the three homotopies
    have h₁ : Homologous (𝓡 3) G (profileField T 2 X v) := by
      have key := T.homologous_family hvc hv.2.1 hvT (F := fun t i r =>
        turnedProfile A B gluedProfile i r + (t * (1 - turnCut r)) • ((0 : ℝ), Complex.I))
        (fun i => ((continuous_turnedProfile continuous_gluedProfile i).comp continuous_snd).add
          ((continuous_fst.mul (continuous_const.sub
            (continuous_turnCut.comp continuous_snd))).smul continuous_const))
        (fun t i r h => by simp [hend _ _ _ h, turnCut_of_ge h]) fun t _ i r hr => ?_
      · simpa [hGdef, X] using key
      · rcases hneG i r hr with h | ⟨h, h'⟩
        · exact Or.inl (by simpa using h)
        · exact Or.inr ⟨h, fun e => h' (by simpa using congrArg Complex.re e)⟩
    have h₂ : Homologous (𝓡 3) (profileField T 2 X v) (profileField T 2 Y v) := by
      have key := T.homologous_family hvc hv.2.1 hvT
        (F := fun t i r => (1 - t) • X i r + t • Y i r)
        (fun i => ((continuous_const.sub continuous_fst).smul ((hXc i).comp continuous_snd)).add
          (continuous_fst.smul ((hYc i).comp continuous_snd)))
        (fun t i r h => by
          show (1 - t) • X i r + t • Y i r = c i
          rw [hXe i r h, hYe i r h, ← add_smul, sub_add_cancel, one_smul]) fun t ht i r _ => ?_
      · simpa using key
      · have hneg : ∀ r, (X i r).1 < 0 → ((1 - t) • X i r + t • Y i r).1 ≠ 0 := fun r h =>
          (show (1 - t) * (X i r).1 + t * -A i < 0 from
            SphereTube.combination_neg ht h (neg_lt_zero.2 (hA i))).ne
        by_cases h : turnCut r = 0
        · by_cases hr0 : r = 0
          · exact Or.inl (hneg r (hr0 ▸ hX0 i))
          · refine Or.inr ⟨hr0, fun e => ?_⟩
            have := congrArg Complex.im e
            simp [hXim] at this
            have hY : (Y i r).2.im = 1 := by simp [Y, h]
            rw [hY] at this
            linarith
        · exact Or.inl (hneg r (hX i r h))
    have h₃ : Homologous (𝓡 3) (profileField T 2 Y v) v := by
      have key := T.homologous_family hvc hv.2.1 hvT (F := fun t i r => (1 - t) • Y i r + t • c i)
        (fun i => ((continuous_const.sub continuous_fst).smul ((hYc i).comp continuous_snd)).add
          (continuous_fst.smul continuous_const))
        (fun t i r h => by
          show (1 - t) • Y i r + t • c i = c i
          rw [hYe i r h, ← add_smul, sub_add_cancel, one_smul]) fun t _ i r _ => Or.inl ?_
      · have e : profileField T 2 (fun i _ => c i) v = v :=
          funext fun x => T.profileField_eq fun i p hp _ => hvT i p hp
        simpa [e] using key
      · show (1 - t) * -A i + t * -A i ≠ 0
        linarith [hA i]
    exact (h₁.trans h₂).trans h₃

/-- A field without zeros with constant coordinates against the cores on the tubes of radius two
is homologous to the gluing of its exterior part `outerField` with fields that represent the
distinguished structures of the solid tori. -/
theorem exists_isGluedField [T2Space M] (hv : IsRelativeVectorField (𝓡 3) v)
    (hA : ∀ i, 0 < A i)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v (T i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (-A i, (B i : ℂ) * Complex.I * p.2)) :
    ∃ (u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
      (∀ i, IsDistinguishedField T i u₁) ∧ IsGluedField T (T.outerField A B v) u₁ G ∧
        SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk v hv := by
  obtain ⟨u₁, G, hG, hd, hg, he⟩ := T.exists_isGluedField_of_ne hv (fun i => (hA i).ne') hvT
  exact ⟨u₁, G, hG, hd, hg, he hA⟩

end Knot.Tube

end
