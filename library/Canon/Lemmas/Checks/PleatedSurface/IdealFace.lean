/-
Parametrised ideal triangles of hyperbolic 3-space with given vertices.
-/
import Canon.Lemmas.Checks.BonahonLiu.IdealTriangle
import Canon.Lemmas.Checks.FareySet.ShearBendCoordinates
import Canon.Lemmas.Hyperbolic.FuchsianShearBend
import Canon.Lemmas.Hyperbolic.LiftedFaceVertices
import Canon.Lemmas.Teichmuller.ShearExistence

/-!
# Ideal triangles with given vertices

The ideal triangle of hyperbolic 3-space with three given vertices at infinity is parametrised by
the ideal triangle of barycentric coordinates, with a prescribed speed along each side.  Two of
these triangles with a common side fit together along it when the squares of the speeds there are
the modulus of the cross-ratio of their four vertices.
-/

open Filter Topology Set Matrix Surface Teichmuller
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

variable {w w' : Fin 3 → OnePoint ℂ} {κ κ' : Fin 3 → ℝ}

/-- Two matrices that move three distinct points at infinity in the same way act in the same way on
hyperbolic space. -/
theorem smul_eq_smul_of_boundary {g h : SL(2, ℂ)} {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : SpecialLinearGroup.toGL g • a = SpecialLinearGroup.toGL h • a)
    (hb : SpecialLinearGroup.toGL g • b = SpecialLinearGroup.toGL h • b)
    (hc : SpecialLinearGroup.toGL g • c = SpecialLinearGroup.toGL h • c) (q : UpperHalfSpace) :
    g • q = h • q :=
  Pleated.smul_eq_smul_of_coe_eq (Checks.FareySet.eq_of_pslBoundary_eq hab hac hbc ha hb hc) q

/-- Three distinct points at infinity are the images of `∞`, `-1` and `0`. -/
theorem exists_frame (hw : Function.Injective w) : ∃ g : SL(2, ℂ),
    SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ) = w 0 ∧
      SpecialLinearGroup.toGL g • ((-1 : ℂ) : OnePoint ℂ) = w 1 ∧
      SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) = w 2 := by
  obtain ⟨g, h0, h1, h2⟩ := Checks.BonahonLiu.exists_smul_eq
    (hw.ne (show (0 : Fin 3) ≠ 1 by decide)) (hw.ne (show (1 : Fin 3) ≠ 2 by decide))
    (hw.ne (show (0 : Fin 3) ≠ 2 by decide))
  obtain ⟨k, k0, k1, k2⟩ := Checks.BonahonLiu.exists_smul_eq
    (OnePoint.infty_ne_coe (-1 : ℂ)) (show ((-1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) by
      rw [Ne, OnePoint.coe_eq_coe]; norm_num) (OnePoint.infty_ne_coe (0 : ℂ))
  refine ⟨g * k⁻¹, ?_, ?_, ?_⟩
  · rw [map_mul, map_inv, mul_smul, ← k0, inv_smul_smul, h0]
  · rw [map_mul, map_inv, mul_smul, ← k1, inv_smul_smul, h1]
  · rw [map_mul, map_inv, mul_smul, ← k2, inv_smul_smul, h2]

/-- A matrix that sends `∞`, `-1`, `0` to the points `w 0`, `w 1`, `w 2`. -/
def frame (hw : Function.Injective w) : SL(2, ℂ) :=
  (exists_frame hw).choose

/-- The parametrised ideal triangle with the vertices `w 0`, `w 1`, `w 2`, for the speeds `κ`. -/
def idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) (y : idealTriangle) :
    UpperHalfSpace :=
  frame hw • Pleated.verticalPlane (shearFace κ hκ y)

/-- The triangle with moved vertices is the moved triangle. -/
theorem idealFace_smul (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) {g : SL(2, ℂ)}
    (hw' : Function.Injective w') (h : ∀ i, w' i = SpecialLinearGroup.toGL g • w i)
    (y : idealTriangle) : idealFace hw' hκ y = g • idealFace hw hκ y := by
  obtain ⟨a0, a1, a2⟩ := (exists_frame hw).choose_spec
  obtain ⟨b0, b1, b2⟩ := (exists_frame hw').choose_spec
  rw [idealFace, idealFace, smul_smul]
  refine smul_eq_smul_of_boundary (OnePoint.infty_ne_coe (-1 : ℂ)) (OnePoint.infty_ne_coe (0 : ℂ))
    (show ((-1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) by
      rw [Ne, OnePoint.coe_eq_coe]; norm_num) ?_ ?_ ?_ _
  · rw [map_mul, mul_smul]
    exact b0.trans ((h 0).trans (congrArg _ a0.symm))
  · rw [map_mul, mul_smul]
    exact b1.trans ((h 1).trans (congrArg _ a1.symm))
  · rw [map_mul, mul_smul]
    exact b2.trans ((h 2).trans (congrArg _ a2.symm))

/-- The vertices of the triangle. -/
theorem hasIdealVertex_idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) (i : Fin 3) :
    HasIdealVertex (idealFace hw hκ) i (w i) := by
  obtain ⟨a0, a1, a2⟩ := (exists_frame hw).choose_spec
  obtain ⟨h2, h0, h1⟩ := Pleated.hasIdealVertex_of_isStandardFace (isStandardFace_shearFace hκ)
  fin_cases i
  · exact a0 ▸ h0.smul _
  · exact a1 ▸ h1.smul _
  · exact a2 ▸ h2.smul _

/-- The side `k` in normal position: a matrix that sends `0`, `∞`, `-1` to the vertices `k`,
`k + 1`, `k + 2` carries the vertical half-line to the side, at the given speed. -/
theorem idealFace_side (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) (k : Fin 3) :
    ∃ g : SL(2, ℂ), SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) = w k ∧
      SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ) = w (k + 1) ∧
      SpecialLinearGroup.toGL g • ((-1 : ℂ) : OnePoint ℂ) = w (k + 2) ∧
      ∀ (y : idealTriangle) (t : ℝ) (ht : 0 < t), (y : Fin 3 → ℝ) (k + 2) = 0 →
        κ k * (y : Fin 3 → ℝ) (k + 1) / (y : Fin 3 → ℝ) k = t →
          idealFace hw hκ y = g • UpperHalfSpace.mk 0 t ht := by
  have hr : ∀ y, idealFace hw hκ y =
      (frame hw * (SpecialLinearGroup.map Complex.ofRealHom (triRot k))⁻¹) •
        Pleated.verticalPlane (triRot k • shearFace κ hκ y) := fun y => by
    rw [Pleated.verticalPlane_sl2_smul, mul_smul, inv_smul_smul, idealFace]
  obtain ⟨v0, v1, v2⟩ := Pleated.hasIdealVertex_of_isStandardFace
    (isStandardFace_triRot_smul_shearFace hκ k)
  refine ⟨_, ((v0.smul _).congr hr).unique (hasIdealVertex_idealFace hw hκ k),
    ((v1.smul _).congr hr).unique (hasIdealVertex_idealFace hw hκ (k + 1)),
    ((v2.smul _).congr hr).unique (hasIdealVertex_idealFace hw hκ (k + 2)), fun y t ht hy h => ?_⟩
  rw [hr]
  congr 1
  have h1 := triRot_smul_shearFace hκ k y hy
  rw [h] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre him
  apply UpperHalfSpace.ext
  · change (((triRot k • shearFace κ hκ y : UpperHalfPlane).re : ℝ) : ℂ) = 0
    exact_mod_cast hre
  · exact him

/-- The image of the side `k` is a complete geodesic. -/
theorem isGeodesicLine_idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) (k : Fin 3) :
    IsGeodesicLine (idealFace hw hκ '' {y | (y : Fin 3 → ℝ) (k + 2) = 0}) := by
  obtain ⟨g, -, -, -, hg⟩ := idealFace_side hw hκ k
  have h0 : IsGeodesicLine {p : UpperHalfSpace | p.z = 0} := Or.inl ⟨0, rfl⟩
  convert Pleated.isGeodesicLine_image_smul g h0 using 1
  have hk := hκ k
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p0, p1⟩ := idealTriangle_pos_of_side y.2 hy
    exact ⟨_, rfl, (hg y _ (by positivity) hy rfl).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p.z = 0 := hp
    have ht := p.t_pos
    have h1 : 0 < κ k + p.t := by positivity
    have ht1 : p.t / (κ k + p.t) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one h1]; linarith⟩
    refine ⟨sidePoint k ⟨_, ht1⟩, sidePoint_add_two k _, ?_⟩
    rw [hg (sidePoint k ⟨_, ht1⟩) p.t ht (sidePoint_add_two k _) ?_]
    · exact congrArg (g • ·) (UpperHalfSpace.ext hp0.symm rfl)
    · change κ k * sideAt k (p.t / (κ k + p.t)) (k + 1) / sideAt k (p.t / (κ k + p.t)) k = p.t
      rw [sideAt_add_one, sideAt_self, one_sub_div h1.ne', add_sub_cancel_right]
      field_simp

/-- Near a point at infinity one leaves every compact set. -/
theorem idealNhds_le_cocompact (v : OnePoint ℂ) : idealNhds v ≤ cocompact UpperHalfSpace := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
  refine mem_comap.2 ⟨_, (hK.image (OnePoint.continuous_coe.comp
    UpperHalfSpace.isOpenEmbedding_coords.continuous)).isClosed.isOpen_compl.mem_nhds ?_,
    fun p hp => hKs fun h => hp ⟨p, h, rfl⟩⟩
  rintro ⟨p, -, e⟩
  cases v using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ e
  | coe b => exact p.t_pos.ne' (congrArg Prod.snd (OnePoint.coe_injective e))

/-- A continuous injective map of the triangle with ideal vertices is an embedding. -/
theorem isEmbedding_of_hasIdealVertex {ψ : idealTriangle → UpperHalfSpace} (hc : Continuous ψ)
    (hi : Function.Injective ψ) (h : ∀ i, HasIdealVertex ψ i (w i)) : IsEmbedding ψ := by
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap hc hi
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc, fun s hs => ?_⟩).isClosedMap).isEmbedding
  choose ε hε _ hs' using fun i => exists_nearCorner_subset (i := i)
    ((h i).mono_right (idealNhds_le_cocompact _) hs)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ, 0 < δ ∧ ∀ i, δ ≤ ε i :=
    ⟨min (ε 0) (min (ε 1) (ε 2)), lt_min (hε 0) (lt_min (hε 1) (hε 2)), fun i => by
      fin_cases i <;> simp⟩
  refine mem_cocompact.2 ⟨_, isCompact_awayFromCorners hδ, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := not_forall.1 hy
  exact hs' j (show 1 - ε j < (y : Fin 3 → ℝ) j by linarith [not_le.1 hj, hδε j])

/-- The parametrised triangle is embedded. -/
theorem isEmbedding_idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) :
    IsEmbedding (idealFace hw hκ) :=
  isEmbedding_of_hasIdealVertex ((continuous_const_smul (frame hw)).comp
    (Pleated.continuous_verticalPlane.comp (continuous_shearFace hκ)))
    ((MulAction.injective (frame hw)).comp
      (Pleated.isEmbedding_verticalPlane.injective.comp (shearFace_injective hκ)))
    (hasIdealVertex_idealFace hw hκ)

/-- The image of the parametrised triangle is an ideal triangle. -/
theorem isIdealTriangle_idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i) :
    IsIdealTriangle (range (idealFace hw hκ)) := by
  have e : {z : UpperHalfPlane | (1 : SL(2, ℤ)) • z ∈ Pleated.sphereTile 1} = standardTriangle := by
    ext z
    rw [mem_ofPred_eq, one_smul, Pleated.mem_sphereTile_one, mem_standardTriangle_iff,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by nlinarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by nlinarith⟩
  have h := Pleated.isIdealTriangle_image_smul (frame hw)
    (Pleated.isIdealTriangle_verticalPlane_image 1 1)
  rw [e, ← range_shearFace hκ, ← range_comp, ← range_comp] at h
  exact h

/-- **Two triangles with a common side.**  When the cross-ratio of the four vertices has the modulus
of the product of the two speeds, the points of the side correspond. -/
theorem idealFace_eq_idealFace (hw : Function.Injective w) (hκ : ∀ i, 0 < κ i)
    (hw' : Function.Injective w') (hκ' : ∀ i, 0 < κ' i) {k l : Fin 3} (h0 : w' l = w (k + 1))
    (h1 : w' (l + 1) = w k)
    (hx : κ k * κ' l = ‖shearBendRatio (w k) (w (k + 1)) (w (k + 2)) (w' (l + 2))‖)
    {y y' : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) = 0) (hy' : (y' : Fin 3 → ℝ) (l + 2) = 0)
    (e0 : (y' : Fin 3 → ℝ) l = (y : Fin 3 → ℝ) (k + 1))
    (e1 : (y' : Fin 3 → ℝ) (l + 1) = (y : Fin 3 → ℝ) k) :
    idealFace hw hκ y = idealFace hw' hκ' y' := by
  obtain ⟨g, g0, g1, g2, hg⟩ := idealFace_side hw hκ k
  obtain ⟨g', g0', g1', g2', hg'⟩ := idealFace_side hw' hκ' l
  obtain ⟨p0, p1⟩ := idealTriangle_pos_of_side y.2 hy
  have hk := hκ k
  have hl := hκ' l
  rw [hg y _ (by positivity) hy rfl, hg' y' (κ' l * (y : Fin 3 → ℝ) k / (y : Fin 3 → ℝ) (k + 1))
    (by positivity) hy' (by rw [e0, e1])]
  -- the fourth vertex in the normal position of the first side is the cross-ratio
  obtain ⟨v, hv⟩ := MulAction.surjective (SpecialLinearGroup.toGL g) (w' (l + 2))
  have hv' : v ≠ ∞ := by
    rintro rfl
    exact hw'.ne (show l ≠ l + 2 by fin_cases l <;> decide) (h0.trans (g1.symm.trans hv))
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hv'
  have hxx : shearBendRatio (w k) (w (k + 1)) (w (k + 2)) (w' (l + 2)) = x := by
    rw [← g0, ← g1, ← g2, ← hv, shearBendRatio, crossRatio_smul, idealBracket_coe_infty,
      idealBracket_coe_infty, idealBracket_coe_coe, idealBracket_coe_coe]
    ring
  rw [hxx] at hx
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by norm_num)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [← hr, zero_pow two_ne_zero, norm_zero] at hx
    exact (mul_pos hk hl).ne' hx
  obtain ⟨h, hh⟩ : ∃ h : SL(2, ℂ), (h : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -r; r⁻¹, 0] :=
    ⟨⟨_, by rw [det_fin_two_of]; field_simp; ring⟩, rfl⟩
  have hh' : (SpecialLinearGroup.toGL h : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -r; r⁻¹, 0] := hh
  have e : ∀ q : UpperHalfSpace, g' • q = (g * h) • q := by
    refine smul_eq_smul_of_boundary (OnePoint.infty_ne_coe (-1 : ℂ))
      (OnePoint.infty_ne_coe (0 : ℂ)) (show ((-1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) by
        rw [Ne, OnePoint.coe_eq_coe]; norm_num) ?_ ?_ ?_
    · rw [map_mul, mul_smul, g1', h1, ← g0, OnePoint.smul_infty_eq_ite, hh']
      simp [hr0]
    · rw [map_mul, mul_smul, g2', ← hv, OnePoint.smul_some_eq_ite, hh', ← hr]
      simp [hr0, pow_two]
    · rw [map_mul, mul_smul, g0', h0, ← g1, OnePoint.smul_some_eq_ite, hh']
      simp
  rw [e, mul_smul]
  congr 1
  apply UpperHalfSpace.ext
  · rw [Geodesic.smul_z, hh]
    simp
  · rw [Geodesic.smul_t, hh]
    have hn : Complex.normSq r = κ k * κ' l := by
      rw [hx, ← hr, norm_pow, Complex.normSq_eq_norm_sq]
    simp [hn]
    field_simp

end Hyperbolic
