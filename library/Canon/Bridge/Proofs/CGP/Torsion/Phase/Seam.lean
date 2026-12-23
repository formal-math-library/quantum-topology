/-
A representative of a glued field with one constant value on all rims.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorHomologous
import Canon.Bridge.Proofs.CGP.Torsion.Phase.OutDegree
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Profile
import Canon.Lemmas.EulerStructure.TorusProfiles

/-!
# The seam of a glued field in the frames of the new solid tori

On a boundary torus of a directed tube the glued field runs along the tube, so in the frames of
the new solid tori its plane part depends on the twisting of the component.  Adding on the seams
a multiple of the rotation in the discs removes that part: the new field is homotopic to the
glued one and equals the vector `(1 / 2π, 0)` on all rims.  On a chain in the exterior and on a
meridian disc it is joined linearly to the fields that were glued.

## Main definitions

* `Knot.Tube.seamTwist`, `Knot.Tube.seamField`

## Main results

* `Knot.Tube.SpaceReading.tube_of_seam`: the field of the exterior on the boundary tori.
* `Knot.Tube.SpaceReading.exists_seamField`: the representative and its degrees.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology unitInterval
open Set Function Metric Canon Canon.FieldDegree Manifold3.IsChargeStructure
  Manifold3.UnknotCharge

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {K : Link (𝓡 3) M n} (T' : Tube K) (s : Fin n → ℤ)
  {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the tube as a linear map of the model spaces. -/
theorem exists_linear_mfderiv (j : Fin n) (q : ℝ × ℂ) :
    ∃ D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective D ∧ ∀ v : ℝ × ℂ,
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) q v : EuclideanSpace ℝ (Fin 3)) = D v :=
  ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) q, fun a b hab => T'.mfderiv_injective j q
    ((mfderiv_prod_eq_self T' j _ a).trans (hab.trans (mfderiv_prod_eq_self T' j _ b).symm)),
    fun _ => rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The glued field and its parts on a seam, in the coordinates of the tube.** -/
theorem isGluedField_apply_tube (h : IsGluedField T' u₀ u₁ G) (j : Fin n) (x : ℝ) {w : ℂ}
    (hw : ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (G (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w)
        (Real.sin (π * (3 / 2 - ‖w‖)),
          ((-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖ : ℝ) : ℂ) * w) ∧
      (1 ≤ ‖w‖ → (u₀ (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w) (0, ((-1 / ‖w‖ : ℝ) : ℂ) * w)) ∧
      (‖w‖ ≤ 1 → (u₁ (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w) (0, ((1 / ‖w‖ : ℝ) : ℂ) * w)) := by
  set p : ℝ × ℝ × ℝ := (x, Complex.arg w, 3 / 2 - ‖w‖)
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hw.1])
  have hpolar : polarMap (3 / 2) (-1) p = (x, w) := by
    simp only [polarMap, p]
    rw [show (3 / 2 + -1 * (3 / 2 - ‖w‖) : ℝ) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
  have hp : seam T' j p = T' j (x, w) := by
    rw [SphereTube.seam_eq_polar]
    exact congrArg (T' j) hpolar
  have hd : ∀ a c : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T' j) p (a, 0, c) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w) (a, ((-c / ‖w‖ : ℝ) : ℂ) * w) := fun a c => by
    rw [SphereTube.seam_eq_polar, T'.mfderiv_comp_polarMap, hpolar, mfderiv_prod_eq_self,
      fderiv_polarMap]
    congr 1
    refine Prod.ext rfl ?_
    simp only [p, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    conv_rhs => rw [show w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) from
      (Complex.norm_mul_exp_arg_mul_I w).symm]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    push_cast
    field_simp
  obtain ⟨D, -, hDv⟩ := exists_linear_mfderiv T' j (x, w)
  simp only [hDv] at hd ⊢
  have hcomb : ∀ a b c : ℝ, a • (D (0, (c : ℂ) * w)) +
      b • D (1, ((-(0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) =
      D (b, ((a * c : ℝ) : ℂ) * w) := fun a b c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext (by simp) ?_
    simp [Complex.real_smul]
    ring
  have houter : 3 / 2 - ‖w‖ ≤ 1 / 2 →
      (u₀ (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) = D (0, ((-1 / ‖w‖ : ℝ) : ℂ) * w) ∧
      (G (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) = D (Real.sin (π * (3 / 2 - ‖w‖)),
        ((-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖ : ℝ) : ℂ) * w) := fun ht => by
    obtain ⟨h0, hG⟩ := h.1 j p ⟨by show 0 ≤ 3 / 2 - ‖w‖; linarith [hw.2], ht⟩
    rw [hp] at h0 hG
    have h0' := h0.trans (hd 0 1)
    refine ⟨h0', hG.trans ((congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) =>
      Real.cos (π * (3 / 2 - ‖w‖)) • a + Real.sin (π * (3 / 2 - ‖w‖)) • b) h0' (hd 1 0)).trans
        ((hcomb _ _ _).trans (congrArg D (Prod.ext rfl ?_))))⟩
    show ((Real.cos _ * (-1 / ‖w‖) : ℝ) : ℂ) * w = _
    congr 2
    ring
  have hinner : 1 / 2 ≤ 3 / 2 - ‖w‖ →
      (u₁ (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) = D (0, ((1 / ‖w‖ : ℝ) : ℂ) * w) ∧
      (G (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) = D (Real.sin (π * (3 / 2 - ‖w‖)),
        ((-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖ : ℝ) : ℂ) * w) := fun ht => by
    obtain ⟨h1, hG⟩ := h.2.1 j p ⟨ht, by show 3 / 2 - ‖w‖ ≤ 1; linarith [hw.1]⟩
    rw [hp] at h1 hG
    have h1' : (u₁ (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        D (0, ((1 / ‖w‖ : ℝ) : ℂ) * w) := by
      refine (h1.trans (hd 0 (-1))).trans (congrArg D (Prod.ext rfl ?_))
      simp
    refine ⟨h1', hG.trans ((congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) =>
      -Real.cos (π * (3 / 2 - ‖w‖)) • a + Real.sin (π * (3 / 2 - ‖w‖)) • b) h1' (hd 1 0)).trans
        ((hcomb _ _ _).trans (congrArg D (Prod.ext rfl ?_))))⟩
    show ((-Real.cos _ * (1 / ‖w‖) : ℝ) : ℂ) * w = _
    congr 2
    ring
  refine ⟨?_, fun h1 => (houter (by linarith)).1, fun h1 => (hinner (by linarith)).1⟩
  rcases le_total ‖w‖ 1 with h1 | h1
  · exact (hinner (by linarith)).2
  · exact (houter (by linarith)).2

/-- The profile of the rotation that corrects the glued field on the seams. -/
def seamProfile (j : Fin n) (r : ℝ) : ℝ × ℂ :=
  (0, -(((s j : ℝ) * Real.sin (π * unitClamp (3 / 2 - r)) : ℝ) : ℂ) * Complex.I)

/-- The rotation in the discs over the seams, zero outside them. -/
def seamTwist : ∀ x : M, TangentSpace (𝓡 3) x :=
  profileField T' 2 (seamProfile s) fun _ => 0

/-- The field corrected on the seams. -/
def seamField (G : ∀ x : M, TangentSpace (𝓡 3) x) (x : M) : TangentSpace (𝓡 3) x :=
  G x + seamTwist T' s x

theorem seamProfile_eq_zero (j : Fin n) {r : ℝ} (hr : r ≤ 1 / 2 ∨ 3 / 2 ≤ r) :
    seamProfile s j r = 0 := by
  rcases hr with h | h
  · simp [seamProfile, unitClamp_of_one_le (show (1 : ℝ) ≤ 3 / 2 - r by linarith)]
  · simp [seamProfile, unitClamp_of_nonpos (show 3 / 2 - r ≤ 0 by linarith)]

theorem continuous_seamTwist [T2Space M] :
    Continuous fun x : M => (⟨x, seamTwist T' s x⟩ : TangentBundle (𝓡 3) M) := by
  have hv : Continuous fun x : M => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  exact (T'.continuous_profileField (r := 3 / 2) (R := 2) (Z := Unit)
    (F := fun _ => seamProfile s) (v := fun _ => 0) (by norm_num)
    (fun j => by
      have := continuous_unitClamp
      unfold seamProfile
      fun_prop) hv
    fun _ j p h1 _ => by
      rw [show profileVec (seamProfile s j) p = 0 by
        rw [profileVec, seamProfile_eq_zero s j (Or.inr h1.le)]
        simp [Prod.ext_iff]]
      exact (map_zero _).symm).comp (continuous_const.prodMk continuous_id (f := fun _ => ()))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The rotation on a seam. -/
theorem seamTwist_apply (j : Fin n) (x : ℝ) {w : ℂ} (hw : ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (seamTwist T' s (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w)
        (0, -(((s j : ℝ) * Real.sin (π * (3 / 2 - ‖w‖)) : ℝ) : ℂ) * Complex.I * w) := by
  rw [seamTwist, T'.profileField_apply j (x, w) (show ‖w‖ < 2 by linarith [hw.2]),
    mfderiv_prod_eq_self]
  simp only [profileVec, seamProfile]
  rw [unitClamp_of_mem ⟨by linarith [hw.2], by linarith [hw.1]⟩]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Off the seams there is no rotation. -/
theorem seamTwist_eq_zero {y : M}
    (hy : ∀ j x (w : ℂ), ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) → T' j (x, w) ≠ y) :
    seamTwist T' s y = 0 := by
  refine T'.profileField_eq fun j p hp e => ?_
  have hr : ‖p.2‖ ≤ 1 / 2 ∨ 3 / 2 ≤ ‖p.2‖ := by
    by_contra hh
    simp only [not_or, not_le] at hh
    exact hy j p.1 p.2 ⟨hh.1.le, hh.2.le⟩ e
  rw [show profileVec (seamProfile s j) p = 0 by
    rw [profileVec, seamProfile_eq_zero s j hr]; simp [Prod.ext_iff]]
  exact (map_zero _).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Off the seams the glued field is one of its parts. -/
theorem isGluedField_apply_off (h : IsGluedField T' u₀ u₁ G) {y : M}
    (hy : ∀ j x (w : ℂ), ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) → T' j (x, w) ≠ y) :
    (y ∈ T'.exterior → G y = u₀ y) ∧ (y ∈ T'.closedTube → G y = u₁ y) := by
  refine h.2.2 y fun j p hp e => hy j p.1 _ ?_ e.symm
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hp.2])]
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The glued field and the rotation stay free of zeros. -/
theorem add_smul_seamTwist_ne_zero (h : IsGluedField T' u₀ u₁ G) (h0 : ∀ y, G y ≠ 0) (l : ℝ)
    (y : M) : (G y : EuclideanSpace ℝ (Fin 3)) +
      l • (seamTwist T' s y : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  by_cases hy : ∀ j x (w : ℂ), ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) → T' j (x, w) ≠ y
  · rw [seamTwist_eq_zero T' s hy]
    exact fun e => h0 y (by simpa using e)
  push Not at hy
  obtain ⟨j, x, w, hw, rfl⟩ := hy
  rw [(isGluedField_apply_tube T' h j x hw).1, seamTwist_apply T' s j x hw]
  intro e
  obtain ⟨D, hD, hDv⟩ := exists_linear_mfderiv T' j (x, w)
  rw [hDv, hDv] at e
  have e' := ((D.map_add _ _).trans (congrArg (D _ + ·) (D.map_smul l _))).trans
    (e.trans (map_zero D).symm)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hD e')
  have hs : Real.sin (π * (3 / 2 - ‖w‖)) = 0 := by simpa using e1
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [hw.1])
  simp [hs, hw0, -Complex.ofReal_cos] at e2
  have := Real.sin_sq_add_cos_sq (π * (3 / 2 - ‖w‖))
  rw [hs, e2] at this
  norm_num at this

omit [IsManifold (𝓡 3) ∞ M] in
/-- The corrected field on a seam. -/
theorem seamField_apply_tube (h : IsGluedField T' u₀ u₁ G) (j : Fin n) (x : ℝ) {w : ℂ}
    (hw : ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (seamField T' s G (T' j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (x, w) (Real.sin (π * (3 / 2 - ‖w‖)),
        w * (⟨-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖,
          -((s j : ℝ) * Real.sin (π * (3 / 2 - ‖w‖)))⟩ : ℂ)) := by
  refine (congrArg₂ (· + ·) (isGluedField_apply_tube T' h j x hw).1
    (seamTwist_apply T' s j x hw)).trans ?_
  obtain ⟨D, -, hDv⟩ := exists_linear_mfderiv T' j (x, w)
  simp only [hDv]
  refine (D.map_add _ _).symm.trans (congrArg D (Prod.ext (by simp) ?_))
  simp only [Prod.mk_add_mk]
  rw [show (⟨-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖,
      -((s j : ℝ) * Real.sin (π * (3 / 2 - ‖w‖)))⟩ : ℂ) =
    ((-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖ : ℝ) : ℂ) +
      ((-((s j : ℝ) * Real.sin (π * (3 / 2 - ‖w‖))) : ℝ) : ℂ) * Complex.I from
    Complex.ext (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
      (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])]
  push_cast
  ring

namespace SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
    φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
  {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
  {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}

include g hs in
/-- The surgery map carries the exterior into the exterior of the directed tube. -/
theorem surgery_mem_exterior {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∈ T.exterior) :
    φ q ∈ T'.exterior := by
  have hout : ∀ y, (∀ j b, T j (b, 0) ≠ y) → S.toDiffeo y ∉ S.link.toLink.sphereImage := by
    rintro y hy ⟨x, hx, e⟩
    obtain ⟨i, b, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, rfl⟩ := S.index.surjective i
    rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
      compressDisc_zero] at e
    exact hy j _ (S.toDiffeo.injective e)
  have hqout : ∀ j b, T j (b, 0) ≠ q := fun j b e =>
    hq (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_self one_pos⟩, e⟩)
  intro hmem
  obtain ⟨j, ⟨x, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hmem
  rw [mem_ball_zero_iff] at hw
  rcases eq_or_ne w 0 with rfl | hw0
  · refine g.core_notMem (S.index j) (x / (2 * π)) ⟨S.toDiffeo q, hout q hqout, ?_⟩
    rw [solidTubes_apply, compressDisc_zero, map_zero, mul_zero,
      mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), e]
    simp
  · have hexp : Complex.exp ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw0),
        Complex.norm_mul_exp_arg_mul_I]
    set q' := T j (-Complex.arg w - (s j : ℝ) * x,
      Complex.exp ((Real.log ‖w‖ : ℂ) + (x : ℂ) * Complex.I))
    have hq' : ∀ i b, T i (b, 0) ≠ q' := fun i b e' =>
      Complex.exp_ne_zero _ (T.injective e').2.1.symm
    have heq : φ q' = φ q := by rw [← e, ← hexp, hs]
    have := S.toDiffeo.injective (g.exterior_injective (hout q' hq') (hout q hqout)
      (by simpa using heq))
    refine hq (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, this⟩)
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_log (norm_pos_iff.2 hw0)]
    exact hw

include S g hs in
/-- **The field of the exterior on the boundary tori is the inward normal.** -/
theorem tube_of_seam (hu₀ : ∀ y ∈ T.exterior,
      (u₀ (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hG : IsGluedField T' u₀ u₁ G) (j : Fin n) (x : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    (u (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * ((-1 : ℝ) : ℂ)) := by
  have hexp : Complex.exp (((0 : ℝ) : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w := by
    rw [Complex.ofReal_zero, zero_add]
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  set t := Complex.arg w
  set θ := -x - (s j : ℝ) * t with hθ
  have hx : -θ - (s j : ℝ) * t = x := by rw [hθ]; ring
  have hmem : T j (x, w) ∈ T.exterior := apply_mem_exterior j x hw.ge
  have hl := S.isLocalDiffeomorphAt_surgery g hmem
  set η := Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) with hη
  have hη1 : ‖η‖ = 1 := by simp [hη, Complex.norm_exp]
  have hp : T' j (t, η) = φ (T j (x, w)) := by rw [hη, hs, hexp, hx]
  have hm := mfderiv_surgery_tube hs j t 0 θ 0 (-1) 0
    (by rw [hexp, hx]; exact hl.contMDiffAt.mdifferentiableAt (by simp))
  rw [hexp, hx] at hm
  refine (bijective_differential hl (by simp)).1 ?_
  refine ((hu₀ _ hmem).symm.trans ?_).trans (Eq.trans hm.symm ?_)
  · rw [← hp, (isGluedField_apply_tube T' hG j t (w := η)
      (by rw [hη1]; norm_num)).2.1 hη1.ge]
    rw [hη1, ← hη]
    congr 1
    refine Prod.ext rfl ?_
    simp [mul_comm η]
  · congr 1
    refine congrArg _ ?_
    refine Prod.ext ?_ ?_
    · simp
    · simp

/-- The coefficient of the compression in `solidCoeff`. -/
private def stretch (z : ℂ) : ℝ := 1 + 64 / 3 * Complex.normSq z

private theorem stretch_pos (z : ℂ) : 0 < stretch z := by
  have := Complex.normSq_nonneg z
  unfold stretch
  positivity

private theorem compressRadius_le_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : compressRadius ‖z‖ ≤ 1 :=
  (compressRadius_strictMono.monotoneOn (norm_nonneg z) (by norm_num) hz).trans_eq
    compressRadius_eighth

include g in
/-- The corrected field in the coordinates of a new solid torus. -/
theorem coordField_seamField (hG : IsGluedField T' u₀ u₁ G) (j : Fin n) (t : ℝ) {z : ℂ}
    (hz : compressRadius ‖z‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j))
        (seamField T' s G) (t, z) =
      vec (Real.sin (π * (3 / 2 - compressRadius ‖z‖)) / (2 * π)) (z *
        ((-Real.cos (π * (3 / 2 - compressRadius ‖z‖)) / compressRadius ‖z‖ * stretch z : ℝ) :
          ℂ)) := by
  have hn := norm_discPoint (s j) t z
  refine (S.coordField_solidTubes g j t z _ _
    (seamField_apply_tube T' s hG j _ (by rw [hn]; exact hz))).trans ?_
  rw [hn]
  congr 2
  refine Complex.ext ?_ ?_ <;> simp [solidCoeff, stretch, -Complex.ofReal_cos, -Complex.ofReal_sin]

include g in
/-- The field of the solid tori in their coordinates. -/
theorem coordField_inner (hG : IsGluedField T' u₀ u₁ G) (j : Fin n) (t : ℝ) {z : ℂ}
    (hz : compressRadius ‖z‖ ∈ Icc (1 / 2 : ℝ) 1) :
    Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) u₁ (t, z) =
      vec 0 (z * ((1 / compressRadius ‖z‖ * stretch z : ℝ) : ℂ)) := by
  have hn := norm_discPoint (s j) t z
  have h := (isGluedField_apply_tube T' hG j (2 * π * t) (w := discPoint (s j) t z)
    (by rw [hn]; exact ⟨hz.1, by linarith [hz.2]⟩)).2.2 (by rw [hn]; exact hz.2)
  rw [mul_comm _ (discPoint (s j) t z)] at h
  refine (S.coordField_solidTubes g j t z _ _ h).trans ?_
  rw [hn, zero_div]
  congr 2
  refine Complex.ext ?_ ?_ <;> simp [solidCoeff, stretch, -Complex.ofReal_cos, -Complex.ofReal_sin]

include g in
/-- On the rims the corrected field is one vector. -/
theorem coordField_seamField_rim (hG : IsGluedField T' u₀ u₁ G) (j : Fin n) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ = 1 / 8) :
    Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j))
        (seamField T' s G) (t, z) = vec (1 / (2 * π)) 0 := by
  rw [S.coordField_seamField g hG j t (by rw [hz, compressRadius_eighth]; norm_num), hz,
    compressRadius_eighth, show π * (3 / 2 - 1) = π / 2 by ring, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  simp

theorem smul_vec_add (a b x y : ℝ) (z w : ℂ) :
    a • vec x z + b • vec y w = vec (a * x + b * y) ((a : ℂ) * z + (b : ℂ) * w) := by
  rw [vec, vec, vec, ← map_smul, ← map_smul, ← map_add]
  simp [Complex.real_smul]

include g in
/-- On a meridian disc the segment from the field of the solid tori has no zero. -/
theorem segment_coordField_ne_zero (hG : IsGluedField T' u₀ u₁ G) (j : Fin n) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 8)
    (hne : Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) u₁ (0, z) ≠ 0)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (1 - l) • Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) u₁ (0, z) +
      l • Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j))
        (seamField T' s G) (0, z) ≠ 0 := by
  have h1 := compressRadius_le_one hz
  rcases lt_or_ge (compressRadius ‖z‖) (1 / 2) with h2 | h2
  · have hp : S.solidTubes T' s (S.index j) (0, z) =
        T' j (2 * π * 0, discPoint (s j) 0 z) := S.solidTubes_apply T' s j 0 z
    have hn := norm_discPoint (s j) 0 z
    have hy : ∀ i x (w : ℂ), ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        T' i (x, w) ≠ S.solidTubes T' s (S.index j) (0, z) := fun i x w hw e => by
      rw [hp] at e
      rw [(T'.injective e).2.1, hn] at hw
      linarith [hw.1]
    have hX : seamField T' s G (S.solidTubes T' s (S.index j) (0, z)) =
        u₁ (S.solidTubes T' s (S.index j) (0, z)) := by
      rw [seamField, seamTwist_eq_zero T' s hy, add_zero]
      exact (isGluedField_apply_off T' hG hy).2 (mem_iUnion.2
        ⟨j, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by rw [hn]; linarith)⟩, hp.symm⟩)
    have e : Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j))
        (seamField T' s G) (0, z) =
        Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) u₁ (0, z) := by
      simp only [Canon.Link.IsSurgeryGluing.coordField, hX]
    rwa [e, ← add_smul, sub_add_cancel, one_smul]
  · rw [S.coordField_inner g hG j 0 ⟨h2, h1⟩,
      S.coordField_seamField g hG j 0 ⟨h2, by linarith⟩, smul_vec_add, Ne, vec_eq_zero]
    rintro ⟨e1, e2⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num [compressRadius] at h2
    have hρ : (0 : ℝ) < compressRadius ‖z‖ := by linarith
    set ρ := compressRadius ‖z‖
    rw [mul_left_comm _ z, mul_left_comm _ z, ← mul_add, mul_eq_zero, or_iff_right hz0,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_eq_zero] at e2
    replace e2 : (1 - l) + l * -Real.cos (π * (3 / 2 - ρ)) = 0 := by
      have h : ((1 - l) + l * -Real.cos (π * (3 / 2 - ρ))) * (stretch z / ρ) = 0 := by
        linear_combination e2
      exact (mul_eq_zero.1 h).resolve_right (div_ne_zero (stretch_pos z).ne' hρ.ne')
    simp only [mul_zero, zero_add, mul_eq_zero, div_eq_zero_iff] at e1
    rcases e1 with rfl | hsin | hpi
    · norm_num at e2
    · rcases eq_or_lt_of_le h2 with h | h
      · rw [← h, show π * (3 / 2 - 1 / 2) = π by ring, Real.cos_pi] at e2
        norm_num at e2
      · exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])).ne' hsin
    · rcases hpi with h | h
      · norm_num at h
      · exact Real.pi_ne_zero h

include g hs in
/-- In the exterior the segment from the outer field has no zero. -/
theorem segment_seamField_ne_zero (hu₀ : ∀ y ∈ T.exterior,
      (u₀ (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hG : IsGluedField T' u₀ u₁ G) {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : q ∈ T.exterior) (hu : u q ≠ 0) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (1 - l) • (u₀ (φ q) : EuclideanSpace ℝ (Fin 3)) +
      l • (seamField T' s G (φ q) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  have hext := S.surgery_mem_exterior g hs hq
  by_cases hy : ∀ j x (w : ℂ), ‖w‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) → T' j (x, w) ≠ φ q
  · have hX : seamField T' s G (φ q) = u₀ (φ q) := by
      rw [seamField, seamTwist_eq_zero T' s hy, add_zero]
      exact (isGluedField_apply_off T' hG hy).1 hext
    rw [hX, ← add_smul, sub_add_cancel, one_smul, hu₀ q hq]
    intro e
    exact hu ((bijective_differential (S.isLocalDiffeomorphAt_surgery g hq) (by simp)).1
      (e.trans (map_zero _).symm))
  push Not at hy
  obtain ⟨j, x, w, hw, e⟩ := hy
  have h1 : 1 ≤ ‖w‖ := by
    by_contra hlt
    exact (e.symm ▸ hext : T' j (x, w) ∈ T'.exterior)
      (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hlt)⟩, rfl⟩)
  rw [← e, (isGluedField_apply_tube T' hG j x hw).2.1 h1, seamField_apply_tube T' s hG j x hw]
  intro h0
  obtain ⟨D, hD, hDv⟩ := exists_linear_mfderiv T' j (x, w)
  rw [hDv, hDv] at h0
  have h0' := ((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul (1 - l) _)
    (D.map_smul l _))).trans (h0.trans (map_zero D).symm)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hD h0')
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have e1' : l * Real.sin (π * (3 / 2 - ‖w‖)) = 0 := by simpa using e1
  have e2' : (1 - l) + l * Real.cos (π * (3 / 2 - ‖w‖)) = 0 := by
    simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul, Prod.snd_zero] at e2
    have h : (((1 - l : ℝ) : ℂ) * ((-1 / ‖w‖ : ℝ) : ℂ) +
        (l : ℂ) * (⟨-Real.cos (π * (3 / 2 - ‖w‖)) / ‖w‖,
          -((s j : ℝ) * Real.sin (π * (3 / 2 - ‖w‖)))⟩ : ℂ)) * w = 0 := by
      linear_combination e2
    have hre := congrArg Complex.re ((mul_eq_zero.1 h).resolve_right hw0)
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hre
    generalize Real.cos (π * (3 / 2 - ‖w‖)) = γ at hre ⊢
    field_simp at hre
    linarith
  rcases mul_eq_zero.1 e1' with rfl | hsin
  · norm_num at e2'
  · rcases eq_or_lt_of_le hw.2 with h | h
    · rw [h, sub_self, mul_zero, Real.cos_zero] at e2'
      norm_num at e2'
    · exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).ne' hsin

include g hs in
/-- **A representative of the glued field with one value on all rims.** -/
theorem exists_seamField [T2Space M]
    (hu : IsRelativeOn (range fun j => collar T j 1) T.exterior u)
    (hu₀ : ∀ y ∈ T.exterior,
      (u₀ (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hG : IsGluedField T' u₀ u₁ G) (hGr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G) :
    ∃ X : Canon.NonsingularVectorField 3 M, Canon.AreHomotopicOn univ G (fun x => X x) ∧
      g.IsRimConstant (show (0 : ℝ) < 1 / 8 by norm_num)
        (pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) fun x => X x)
        (vec (1 / (2 * π)) 0) ∧
      (∀ (i : Fin S.link.numComponents) (c : Fin S.link.numComponents → ℤ)
        (Sc : singularChains (EuclideanSpace ℝ (Fin 3)) 2),
        Sc ∈ chainsWithin S.spaceExterior 2 →
        singularBoundary _ 1 Sc = tubeBoundary g.tubes i c (1 / 8) →
        degreeClass (fieldPush
            (pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) fun x => X x) 2 Sc) -
            degreeClass (fieldPush (S.read u) 2 Sc) =
          g.rimArc i c (show (0 : ℝ) < 1 / 8 by norm_num) (rimVec (-1) 0) (vec (1 / (2 * π)) 0)) ∧
      ∀ (j : Fin n) (W W' : C(ℂ, EuclideanSpace ℝ (Fin 3))) (m : ℤ), (∀ z, W z ≠ 0) →
        (∀ z : ℂ, ‖z‖ ≤ 1 → W z = Canon.Link.IsSurgeryGluing.coordField
          (S.solidTubes T' s (S.index j)) u₁ (0, ((1 / 8 : ℝ) : ℂ) * z)) →
        (∀ z : ℂ, ‖z‖ ≤ 1 → W' z = Canon.Link.IsSurgeryGluing.coordField
          (S.solidTubes T' s (S.index j)) (fun x => X x) (0, ((1 / 8 : ℝ) : ℂ) * z)) →
        HasOutDegree (g.longFrame (S.index j) (show (0 : ℝ) < 1 / 8 by norm_num)) W m →
        HasDiscDegree (g.longFrame (S.index j) (show (0 : ℝ) < 1 / 8 by norm_num)) W'
          (vec (1 / (2 * π)) 0) m := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ : vec (1 / (2 * π)) (0 : ℂ) ≠ 0 := fun h =>
    (div_ne_zero one_ne_zero (by positivity)) (vec_eq_zero.1 h).1
  set F := seamField T' s G with hF
  have hXc : Continuous fun x : M => (⟨x, F x⟩ : TangentBundle (𝓡 3) M) := by
    simpa [hF, seamField] using Manifold.continuous_tangent_smul_add_smul hGr.1
      (continuous_seamTwist T' s) (continuous_const (y := (1 : ℝ)))
      (continuous_const (y := (1 : ℝ)))
  let X : Canon.NonsingularVectorField 3 M :=
    ⟨F, hXc, fun x h => add_smul_seamTwist_ne_zero T' s hG hGr.2.1 1 x
      ((congrArg ((G x : EuclideanSpace ℝ (Fin 3)) + ·) (one_smul ℝ _)).trans h)⟩
  have hrimF : ∀ a (x : Circle), pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) F
      (g.rimLoop (S.index a) (1 / 8) none x) =
        twisted (g.longFrame (S.index a) hr) (x, vec (1 / (2 * π)) 0) := fun a x => by
    show pullVector _ F (g.longPoint (S.index a) (1 / 8) x) = _
    rw [g.pullVector_longPoint (S.index a) hr F x,
      S.coordField_seamField_rim g hG a 0 (by simp [Circle.norm_coe]), twisted_apply, rot_vec,
      mul_zero]
  have hconst : g.IsRimConstant hr
      (pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) F) (vec (1 / (2 * π)) 0) := by
    refine ⟨fun i x => ?_, fun i x => ?_⟩ <;> obtain ⟨a, rfl⟩ := S.index.surjective i
    · exact hrimF a x
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, g.pullVector_merPoint (S.index a) hr,
        S.coordField_seamField_rim g hG a _ (by simp)]
  refine ⟨X, ?_, hconst, fun i c Sc hS hSb => ?_, fun j W W' m hW0 hW hW' h => ?_⟩
  · refine ⟨fun l x => G x + (l : ℝ) • seamTwist T' s x, ?_,
      fun l x => add_smul_seamTwist_ne_zero T' s hG hGr.2.1 l x,
      fun x => by simp, fun x => ?_⟩
    · have := Manifold.continuous_tangent_smul_add_smul
        (p := fun p : I × (univ : Set M) => (p.2 : M))
        (hGr.1.comp (continuous_subtype_val.comp continuous_snd))
        ((continuous_seamTwist T' s).comp (continuous_subtype_val.comp continuous_snd))
        (continuous_const (y := (1 : ℝ))) (continuous_subtype_val.comp continuous_fst)
      simpa using this
    · show G x + ((1 : I) : ℝ) • seamTwist T' s x = seamField T' s G x
      simp [seamField]
  · -- the exterior
    let f := pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) F
    have hloc : ∀ y ∈ S.spaceExterior, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) y := fun y hy =>
      (S.isLocalDiffeomorphAt_spaceMap y).comp (hg := S.isLocalDiffeomorphAt_surgery g hy)
    have hφc : Continuous fun y : S.spaceExterior => φ (S.spaceMap y) :=
      continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := φ)
        (S.isLocalDiffeomorphAt_surgery g y.2).contMDiffAt.continuousAt
        (S.continuous_spaceMap.comp continuous_subtype_val).continuousAt
    have hfc : ContinuousOn f S.spaceExterior :=
      continuousOn_iff_continuous_domRestrict.2 <| continuous_iff_continuousAt.2 fun y =>
        continuousAt_inverse_differential (f := (φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree)
          (y := fun z : S.spaceExterior => (z : EuclideanSpace ℝ (Fin 3)))
          (W := fun z : S.spaceExterior =>
            (⟨φ (S.spaceMap z), F (φ (S.spaceMap z))⟩ : TangentBundle (𝓡 3) M))
          continuous_subtype_val.continuousAt (hXc.comp hφc).continuousAt (fun _ => rfl)
          (hloc y y.2)
    let cl : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
    have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
    have hcl0 : cl 0 = 0 := by simp [cl]
    have hcl1 : cl 1 = 1 := by simp [cl]
    let H : C(↥S.spaceExterior × ℝ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun q => (1 - cl q.2) • S.read u q.1 + cl q.2 • f q.1,
        ((continuous_const.sub (hclc.comp continuous_snd)).smul
          ((S.continuousOn_read hu.1).domRestrict.comp continuous_fst)).add
          ((hclc.comp continuous_snd).smul (hfc.domRestrict.comp continuous_fst))⟩
    have hH : ∀ q, H q ≠ 0 := by
      rintro ⟨⟨y, hy⟩, t⟩ e
      have hread : S.read u y = pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) u₀ y :=
        S.read_eq_pullVector (S.isLocalDiffeomorphAt_surgery g hy) (hu₀ _ hy)
      have e' := congrArg
        (differential (𝓡 3) (𝓡 3) ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) y) e
      change differential (𝓡 3) (𝓡 3) _ y ((1 - cl t) • S.read u y + cl t • f y) = _ at e'
      rw [map_add, map_smul, map_smul, map_zero, hread, differential_pullVector (hloc y hy),
        differential_pullVector (hloc y hy)] at e'
      exact S.segment_seamField_ne_zero g hs hu₀ hG hy (hu.2.1 _ hy) (hcl t) e'
    let l : Option (Fin S.link.numComponents) → C(Circle, ↥S.spaceExterior) := fun a =>
      ⟨fun x => ⟨g.rimLoop i (1 / 8) a x, S.rimLoop_mem g i a x⟩,
        (g.rimLoop i (1 / 8) a).continuous.subtype_mk _⟩
    rw [g.degreeClass_sub_eq_rimSum i c (f := S.read u) (f' := f) H hH
      (fun y => show (1 - cl 0) • S.read u y.1 + cl 0 • f y.1 = S.read u y.1 by simp [hcl0])
      (fun y => show (1 - cl 1) • S.read u y.1 + cl 1 • f y.1 = f y.1 by simp [hcl1])
      hS hSb l (fun _ _ => rfl),
      g.rimArc_eq_rimSum]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    refine cylinderClass_eq_arcClass (g.isFrame_rimFrame i hr a)
      ⟨fun t => (1 - cl t) • rimVec (-1) 0 + cl t • vec (1 / (2 * π)) 0, by fun_prop⟩
      (fun x t _ => ?_) (fun t _ h => ?_) (by simp [hcl0]) (by simp [hcl1])
      singularBoundary_circleCycle
    · show (1 - cl t) • S.read u (g.rimLoop i (1 / 8) a x) +
        cl t • f (g.rimLoop i (1 / 8) a x) = _
      rw [S.read_rimLoop_of_torus g i hs (S.tube_of_seam g hs hu₀ hG) a x,
        show f (g.rimLoop i (1 / 8) a x) = g.rimFrame i hr a (x, vec (1 / (2 * π)) 0) by
          cases a with
          | none => exact hconst.1 i x
          | some k => exact hconst.2 k x]
      exact (g.rimFrame_linear i hr a x _ _ _ _).symm
    · change (1 - cl t) • rimVec (-1) 0 + cl t • vec (1 / (2 * π)) 0 = 0 at h
      rw [rimVec, smul_vec_add, vec_eq_zero, mul_zero, zero_add, mul_eq_zero,
        or_iff_left (div_ne_zero one_ne_zero (by positivity))] at h
      obtain ⟨h0, h2⟩ := h
      rw [h0] at h2
      norm_num at h2
      exact absurd (congrArg Complex.re h2) (by norm_num)
  · -- the meridian disc
    set A := g.longFrame (S.index j) hr
    have hA : IsFrame A := g.isFrame_longFrame (S.index j) hr
    let cl : C(ℝ, ℝ) := ⟨fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
      continuous_subtype_val.comp continuous_projIcc⟩
    have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
    have hcl_eq : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by simp [cl, projIcc_of_mem _ ht]
    have hnz : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ l ∈ Icc (0 : ℝ) 1, (1 - l) • W z + l • W' z ≠ 0 :=
      fun z hz l hl => by
      have hz' : ‖((1 / 8 : ℝ) : ℂ) * z‖ ≤ 1 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hz
      have := hW0 z
      rw [hW z hz] at this ⊢
      rw [hW' z hz]
      exact S.segment_coordField_ne_zero g hG j hz' this hl
    have hrim : ∀ (a : Circle) (l : ℝ), (1 - l) • W a + l • W' a =
        rot (a, vec (l / (2 * π)) (((1 - l) / 6 : ℝ) : ℂ)) := fun a l => by
      have hz : ‖((1 / 8 : ℝ) : ℂ) * a‖ = 1 / 8 := by simp [Circle.norm_coe]
      rw [hW _ (Circle.norm_coe a).le, hW' _ (Circle.norm_coe a).le,
        S.coordField_inner g hG j 0 (by rw [hz, compressRadius_eighth]; norm_num),
        show Canon.Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j))
          (fun x => X x) (0, ((1 / 8 : ℝ) : ℂ) * a) = vec (1 / (2 * π)) 0 from
          S.coordField_seamField_rim g hG j 0 hz, smul_vec_add, rot_vec, hz,
        compressRadius_eighth, stretch, Complex.normSq_eq_norm_sq, hz]
      congr 1
      · ring
      · push_cast
        ring
    let H : C(ℝ × ℂ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun p => (1 - cl p.1) • W (discRetract p.2) + cl p.1 • W' (discRetract p.2), by fun_prop⟩
    have hH : ∀ p, H p ≠ 0 := fun p => hnz _ (norm_discRetract_le _) _ (hcl _)
    have hHz : ∀ (l : ℝ) (z : ℂ), l ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ 1 →
        H (l, z) = (1 - l) • W z + l • W' z := fun l z hl hz => by
      simp [H, hcl_eq l hl, discRetract_of_le hz]
    have hHa : ∀ (l : ℝ) (a : Circle), l ∈ Icc (0 : ℝ) 1 →
        H (l, (a : ℂ)) = rot (a, vec (l / (2 * π)) (((1 - l) / 6 : ℝ) : ℂ)) := fun l a hl =>
      (hHz l a hl (Circle.norm_coe a).le).trans (hrim a l)
    -- half way the field still points outwards
    let H₁ : C(ℝ × ℂ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun p => H (cl p.1 / 2, p.2), by fun_prop⟩
    let Wm : C(ℂ, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => H (1 / 2, z), by fun_prop⟩
    have h₁ : HasOutDegree A Wm m := h.congr hA (H := H₁) (fun p => hH _)
      (fun t ht a => by
        show 0 < radialPart a (H (cl t / 2, (a : ℂ)))
        rw [hcl_eq t ht, hHa _ a ⟨by linarith [ht.1], by linarith [ht.2]⟩, radialPart_rot,
          Complex.ofReal_re]
        linarith [ht.2])
      (fun z hz => by
        show H (cl 0 / 2, z) = W z
        rw [hcl_eq 0 ⟨le_rfl, zero_le_one⟩, zero_div, hHz 0 z ⟨le_rfl, zero_le_one⟩ hz]
        simp)
      fun z _ => by
        show H (cl 1 / 2, z) = H (1 / 2, z)
        rw [hcl_eq 1 ⟨zero_le_one, le_rfl⟩]
    set ρ' := vec ((1 / 2) / (2 * π)) (((1 - 1 / 2) / 6 : ℝ) : ℂ)
    have h₂ : HasDiscDegree A Wm ρ' m :=
      (hasOutDegree_iff hA (by norm_num) fun a =>
        hHa (1 / 2) a ⟨by norm_num, by norm_num⟩).1 h₁
    let H₂ : C(ℝ × ℂ, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun p => H ((1 + cl p.1) / 2, p.2), by fun_prop⟩
    refine h₂.congr hA (H := H₂) (fun p => hH _) (fun z _ => ?_) (fun z hz => ?_)
      (fun e => (by norm_num : (((1 : ℝ) - 1 / 2) / 6 : ℝ) ≠ 0)
        (Complex.ofReal_eq_zero.1 (vec_eq_zero.1 e).2)) hρ
      (cylinderClass_eq_arcClass (isFrame_twisted hA)
        ⟨fun t => vec ((1 + cl t) / 2 / (2 * π)) (((1 - (1 + cl t) / 2) / 6 : ℝ) : ℂ),
          by unfold vec; fun_prop⟩
        (fun a t ht => ?_) (fun t _ e => ?_) ?_ ?_ singularBoundary_circleCycle)
    · show H ((1 + cl 0) / 2, z) = H (1 / 2, z)
      rw [hcl_eq 0 ⟨le_rfl, zero_le_one⟩, add_zero]
    · show H ((1 + cl 1) / 2, z) = W' z
      rw [hcl_eq 1 ⟨zero_le_one, le_rfl⟩, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
        hHz 1 z ⟨zero_le_one, le_rfl⟩ hz]
      simp
    · show A (a, H ((1 + cl t) / 2, (a : ℂ))) = _
      rw [hHa _ a ⟨by linarith [(hcl t).1], by linarith [(hcl t).2]⟩, twisted_apply]
      rfl
    · have h' := (vec_eq_zero.1 e).1
      have := (hcl t).1
      have : (0 : ℝ) < (1 + cl t) / 2 / (2 * π) := by positivity
      linarith
    · simp [hcl_eq 0 ⟨le_rfl, zero_le_one⟩]
    · simp [hcl_eq 1 ⟨zero_le_one, le_rfl⟩]

end SpaceReading

end Knot.Tube
