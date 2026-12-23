/-
The tubes of a surgery presentation seen in the 3-sphere.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Tubes in the cube seen in the 3-sphere

The cube of a surgery presentation is carried affinely back onto the box and from there into the
3-sphere.  The tubes around the circles, reparametrised on the whole of `S¹ × ℂ` without moving
their solid tori, become disjoint open embeddings whose cores are the circles.

## Main definitions and results

* `FiniteTypeFoundations.cubeToBox`: the affine map inverse to `boxToCube`.
* `FiniteTypeFoundations.sphereTube`: a tube seen in the 3-sphere.
* `FiniteTypeFoundations.AreTubesOf.isOpenEmbedding_sphereTube`.
-/

open Set Metric Topology Function Knot
open scoped ContDiff Manifold

noncomputable section

namespace FiniteTypeFoundations

/-- A scaling of the three coordinates by positive factors. -/
def coordScale (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) : Space ≃L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i =>
        ContinuousLinearEquiv.smulLeft (Units.mk0 (d i) (hd i))).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)

/-- The coordinates of a scaled point. -/
@[simp] theorem coordScale_apply (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (x : Space) (i : Fin 3) :
    coordScale d hd x i = d i * x i := by
  simp [coordScale, Units.smul_def]

/-- The determinant of a scaling of the coordinates. -/
theorem det_coordScale (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) :
    LinearMap.det ((coordScale d hd).toLinearEquiv : Space →ₗ[ℝ] Space) = d 0 * d 1 * d 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rw [show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((coordScale d hd).toLinearEquiv : Space →ₗ[ℝ] Space) = Matrix.diagonal d from
    Matrix.ext fun i j => by
      rw [LinearMap.toMatrix_apply]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]]
  rw [Matrix.det_diagonal, Fin.prod_univ_three]

variable {a k : ℕ}

/-- The factors of the affine map of the cube onto the box of a tangle are not zero. -/
theorem boxScale_ne_zero (S : TangleB a k) :
    ∀ i, ![S.width / 2, 1, S.height / 2] i ≠ 0 := by
  intro i
  fin_cases i <;> simp [S.width_pos.ne', S.height_pos.ne']

/-- The linear part of `cubeToBox`. -/
def cubeToBoxLinear (S : TangleB a k) : Space ≃L[ℝ] Space :=
  coordScale ![S.width / 2, 1, S.height / 2] (boxScale_ne_zero S)

/-- The affine map of the cube onto the box of a tangle, in the coordinates of `ℝ³`. -/
def cubeToBox (S : TangleB a k) : Space ≃ₜ Space :=
  (cubeToBoxLinear S).toHomeomorph.trans (Homeomorph.addRight !₂[S.width / 2, 0, S.height / 2])

/-- The affine map, written out. -/
theorem cubeToBox_apply (S : TangleB a k) (x : Space) :
    cubeToBox S x = cubeToBoxLinear S x + !₂[S.width / 2, 0, S.height / 2] := rfl

/-- The affine map is smooth. -/
theorem contDiff_cubeToBox (S : TangleB a k) : ContDiff ℝ ∞ (cubeToBox S) :=
  ((cubeToBoxLinear S).contDiff.add contDiff_const :)

variable {g f : ℕ}

/-- It undoes `boxToCube`. -/
theorem cubeToBox_boxToCube (S : TangleB (g + f) k) (q : ℝ × ℝ × ℝ) :
    cubeToBox S (boxToCube S q) = Kontsevich.ofBoxSpace q := by
  rw [Kontsevich.ofBoxSpace_apply]
  have := S.width_pos
  have := S.height_pos
  ext i
  fin_cases i <;> simp [cubeToBox_apply, cubeToBoxLinear, boxToCube] <;> field_simp <;> ring

/-- Its linear part undoes `boxToCubeLinear`. -/
theorem cubeToBoxLinear_boxToCubeLinear (S : TangleB (g + f) k) (v : ℝ × ℝ × ℝ) :
    cubeToBoxLinear S (boxToCubeLinear S v) = Kontsevich.ofBoxSpace v := by
  rw [Kontsevich.ofBoxSpace_apply]
  have := S.width_pos
  have := S.height_pos
  ext i
  fin_cases i <;> simp [cubeToBoxLinear, boxToCubeLinear] <;> field_simp

/-- The reparametrisation of the disc coordinate: the plane onto the open disc of radius `2`,
keeping the unit circle. -/
def discShrink (w : ℂ) : ℂ :=
  (2 / √3 : ℝ) • radialShrink (1 / 3) w

/-- The reparametrisation, written out. -/
theorem discShrink_eq (w : ℂ) :
    discShrink w = (2 / √(3 + ‖w‖ ^ 2) : ℝ) • w := by
  rw [discShrink, radialShrink, smul_smul, Complex.normSq_eq_norm_sq]
  congr 1
  rw [show 1 + 1 / 3 * ‖w‖ ^ 2 = (3 + ‖w‖ ^ 2) / 3 by ring,
    Real.sqrt_div (by positivity)]
  have : √3 ≠ 0 := by positivity
  field_simp

/-- The reparametrisation fixes the unit circle. -/
theorem discShrink_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : discShrink w = w := by
  rw [discShrink_eq, hw, show (3 : ℝ) + 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
    div_self two_ne_zero, one_smul]

/-- The square of the reparametrised modulus. -/
theorem norm_discShrink_sq (w : ℂ) :
    ‖discShrink w‖ ^ 2 = 4 * ‖w‖ ^ 2 / (3 + ‖w‖ ^ 2) := by
  rw [discShrink_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The reparametrised points lie in the open disc of radius `2`. -/
theorem norm_discShrink_lt (w : ℂ) : ‖discShrink w‖ < 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_two ?_
  rw [norm_discShrink_sq, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

/-- The reparametrisation keeps the closed unit disc. -/
theorem norm_discShrink_le_one_iff (w : ℂ) : ‖discShrink w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_discShrink_sq, div_le_one (by positivity),
    ← sq_le_one_iff₀ (norm_nonneg w)]
  constructor <;> intro h <;> linarith

/-- The reparametrisation keeps the open unit disc. -/
theorem norm_discShrink_lt_one_iff (w : ℂ) : ‖discShrink w‖ < 1 ↔ ‖w‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_discShrink_sq, div_lt_one (by positivity),
    ← sq_lt_one_iff₀ (norm_nonneg w)]
  constructor <;> intro h <;> linarith

/-- The reparametrisation is smooth. -/
theorem contDiff_discShrink : ContDiff ℝ ∞ discShrink :=
  (contDiff_radialShrink contDiff_const contDiff_id fun _ => by norm_num).const_smul _

/-- Its derivative at the centre. -/
theorem hasFDerivAt_discShrink_zero :
    HasFDerivAt discShrink ((2 / √3 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => (√(1 + 1 / 3 * Complex.normSq w))⁻¹) 0 :=
    (((differentiableAt_const _).add ((differentiableAt_const _).mul
      ((contDiff_normSq.differentiable (by simp)) 0))).sqrt (by simp)).inv (by simp)
  have h2 : HasFDerivAt (radialShrink (1 / 3)) (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
    refine (h1.hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv ?_
    simp
  exact h2.const_smul (2 / √3 : ℝ)

/-- The reparametrisation is injective. -/
theorem discShrink_injective : Injective discShrink := fun v w h =>
  radialShrink_injective (s := 1 / 3) (by norm_num)
    (smul_right_injective ℂ (r := (2 / √3 : ℝ)) (by positivity) h)

/-- It fills the open disc of radius `2`. -/
theorem exists_discShrink_eq {v : ℂ} (hv : ‖v‖ < 2) : ∃ w, discShrink w = v := by
  have hq : (0 : ℝ) < 4 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  refine ⟨(√3 / √(4 - ‖v‖ ^ 2)) • v, ?_⟩
  rw [discShrink_eq, norm_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hq.le,
    show 3 + 3 / (4 - ‖v‖ ^ 2) * ‖v‖ ^ 2 = 4 * 3 / (4 - ‖v‖ ^ 2) by field_simp; ring,
    Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have h3 : √3 ≠ 0 := by positivity
  have := (Real.sqrt_pos.2 hq).ne'
  rw [show 2 / (2 * √3 / √(4 - ‖v‖ ^ 2)) * (√3 / √(4 - ‖v‖ ^ 2)) = 1 by field_simp, one_smul]

/-- A tube in the cube seen in the box, on the reparametrised disc coordinate and with period
`2π`. -/
def boxTube (S : TangleB a k) (J : ℝ × ℂ → Space) (p : ℝ × ℂ) : Space :=
  cubeToBox S (J (p.1 / (2 * Real.pi), discShrink p.2))

/-- A tube in the cube seen in the 3-sphere. -/
def sphereTube (S : TangleB a k) (J : ℝ × ℂ → Space) (p : Circle × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereoInv (boxTube S J (Complex.arg (p.1 : ℂ), p.2))

variable {T : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The boxed tubes have period `2π`. -/
theorem AreTubesOf.boxTube_periodic (h : AreTubesOf T K J) (i : Fin k) (w : ℂ) :
    Periodic (fun t => boxTube T.toTangleB (J i) (t, w)) (2 * Real.pi) := fun t => by
  have e : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by field_simp
  simp only [boxTube, e, (h.2.2.2.2.1 i _ _ (norm_discShrink_lt w).le).2]

/-- The boxed tubes are smooth. -/
theorem AreTubesOf.contDiff_boxTube (h : AreTubesOf T K J) (i : Fin k) :
    ContDiff ℝ ∞ (boxTube T.toTangleB (J i)) :=
  (contDiff_cubeToBox _).comp ((h.2.1 i).1.comp
    ((contDiff_fst.div_const _).prodMk (contDiff_discShrink.comp contDiff_snd)))

/-- The tubes seen in the sphere at an angle. -/
theorem AreTubesOf.sphereTube_exp (h : AreTubesOf T K J) (i : Fin k) (t : ℝ) (w : ℂ) :
    sphereTube T.toTangleB (J i) (Circle.exp t, w) =
      stereoInv (boxTube T.toTangleB (J i) (t, w)) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  show stereoInv (boxTube T.toTangleB (J i) (Complex.arg ((Circle.exp t : Circle) : ℂ), w)) = _
  rw [hn]
  exact congrArg stereoInv ((h.boxTube_periodic i w).int_mul n t)

/-- The core of a boxed tube is the circle. -/
theorem AreTubesOf.boxTube_zero (h : AreTubesOf T K J) (i : Fin k) (t : ℝ) :
    boxTube T.toTangleB (J i) (t, 0) = Kontsevich.circleLink3 T.toTangleB i t := by
  rw [boxTube, show discShrink 0 = 0 by simp [discShrink],
    ((h.2.1 i).2 _ (mem_univ _)).1, cubeToBox_boxToCube]
  rfl

/-- The direction `1` of a boxed tube is the framing up to a positive factor and a tangent
vector. -/
theorem AreTubesOf.exists_fderiv_boxTube (h : AreTubesOf T K J) (i : Fin k) (t : ℝ) :
    ∃ c d : ℝ, 0 < c ∧ fderiv ℝ (boxTube T.toTangleB (J i)) (t, 0) (0, 1) =
      c • Kontsevich.ofBoxSpace (T.circleFrame i (t / (2 * Real.pi))) +
        d • deriv (Kontsevich.circleLink3 T.toTangleB i) t := by
  set s := t / (2 * Real.pi) with hs
  obtain ⟨hJ, hJc⟩ := h.2.1 i
  obtain ⟨-, c, d, hc, hcd⟩ := hJc s (mem_univ _)
  have hρ : (fun w => discShrink w) 0 = 0 := by simp [discShrink]
  have hin : HasFDerivAt (fun p : ℝ × ℂ => (p.1 / (2 * Real.pi), discShrink p.2))
      (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((2 / √3 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      ((t, 0) : ℝ × ℂ) := by
    refine HasFDerivAt.prodMk ?_
      (HasFDerivAt.comp (g := discShrink) ((t, 0) : ℝ × ℂ) hasFDerivAt_discShrink_zero
        hasFDerivAt_snd)
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ))).const_smul
      (2 * Real.pi)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => div_eq_inv_mul p.1 _)
  have hout : HasFDerivAt (cubeToBox T.toTangleB)
      (cubeToBoxLinear T.toTangleB : Space →L[ℝ] Space) (J i (s, 0)) :=
    ((cubeToBoxLinear T.toTangleB).hasFDerivAt.add_const _ :)
  have hJd : HasFDerivAt (J i) (fderiv ℝ (J i) (s, 0)) (s, discShrink 0) := by
    rw [show discShrink 0 = 0 from hρ]
    exact (hJ.differentiable (by simp) _).hasFDerivAt
  have hall : HasFDerivAt (boxTube T.toTangleB (J i))
      (((cubeToBoxLinear T.toTangleB : Space →L[ℝ] Space).comp (fderiv ℝ (J i) (s, 0))).comp
        (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (((2 / √3 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))
      ((t, 0) : ℝ × ℂ) := by
    have h12 : HasFDerivAt (cubeToBox T.toTangleB ∘ J i)
        ((cubeToBoxLinear T.toTangleB : Space →L[ℝ] Space).comp (fderiv ℝ (J i) (s, 0)))
        (s, discShrink 0) := by
      refine HasFDerivAt.comp _ ?_ hJd
      rwa [show discShrink 0 = 0 from hρ]
    exact HasFDerivAt.comp (g := cubeToBox T.toTangleB ∘ J i)
      (f := fun p : ℝ × ℂ => (p.1 / (2 * Real.pi), discShrink p.2)) ((t, 0) : ℝ × ℂ) h12 hin
  -- the velocity of the circle
  have hv : deriv (Kontsevich.circleLink3 T.toTangleB i) t =
      (2 * Real.pi)⁻¹ • cubeToBoxLinear T.toTangleB
        (deriv (fun t => boxToCube T.toTangleB (T.circle i t)) s) := by
    have hd : DifferentiableAt ℝ (fun t => boxToCube T.toTangleB (T.circle i t)) s :=
      ((hJ.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => ((hJc x (mem_univ _)).1).symm)
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (2 * Real.pi)⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * Real.pi)⁻¹
    have h2 := (((cubeToBoxLinear T.toTangleB).hasFDerivAt.add_const
      !₂[T.width / 2, 0, T.height / 2]).comp_hasDerivAt s hd.hasDerivAt).scomp t h1
    refine (HasDerivAt.deriv ?_).trans rfl
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact (cubeToBox_boxToCube T.toTangleB _).symm.trans rfl
  refine ⟨2 / √3 * c, 2 * Real.pi * (2 / √3 * d), by positivity, ?_⟩
  rw [hall.fderiv, hv]
  have e : (((0 : ℝ), (2 / √3 : ℝ) • (1 : ℂ)) : ℝ × ℂ) = (2 / √3 : ℝ) • ((0 : ℝ), (1 : ℂ)) := by
    simp [Prod.smul_mk]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, smul_zero, e, map_smul, hcd,
    ContinuousLinearEquiv.coe_coe, map_add, cubeToBoxLinear_boxToCubeLinear, smul_add, smul_smul]
  congr 2
  field_simp

/-- The tubes seen in the sphere are disjoint open embeddings. -/
theorem AreTubesOf.isOpenEmbedding_sphereTube (h : AreTubesOf T K J) :
    (∀ i, IsOpenEmbedding (sphereTube T.toTangleB (J i))) ∧
      Pairwise fun i j => Disjoint (range (sphereTube T.toTangleB (J i)))
        (range (sphereTube T.toTangleB (J j))) := by
  have hmod : ∀ (j : Fin k) (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 →
      J j (Int.fract t, w) = J j (t, w) := fun j t w hw => by
    have hp : Periodic (fun t => J j (t, w)) 1 := fun t => (h.2.2.2.2.1 j t w hw).2
    have := hp.int_mul (-⌊t⌋) t
    simpa [Int.fract, sub_eq_add_neg] using this
  have hinj : ∀ i j p q, sphereTube T.toTangleB (J i) p = sphereTube T.toTangleB (J j) q →
      i = j ∧ p = q := by
    rintro i j ⟨z, w⟩ ⟨z', w'⟩ e
    have e' := (cubeToBox T.toTangleB).injective (stereoInv_injective e)
    rw [← hmod i _ _ (norm_discShrink_lt w).le, ← hmod j _ _ (norm_discShrink_lt w').le] at e'
    obtain ⟨hij, hp⟩ := Prod.ext_iff.1 <| h.2.2.2.2.2.2.1
      (x₁ := (i, Int.fract _, discShrink w)) (x₂ := (j, Int.fract _, discShrink w'))
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (norm_discShrink_lt w).le⟩
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (norm_discShrink_lt w').le⟩ e'
    obtain ⟨ht, hw⟩ := Prod.ext_iff.1 hp
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 ht
    refine ⟨hij, Prod.ext ?_ (discShrink_injective hw)⟩
    show z = z'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    refine Circle.exp_eq_exp.2 ⟨n, ?_⟩
    field_simp at hn
    linarith
  refine ⟨fun i => ?_, fun i j hij => disjoint_left.2 fun _ ⟨_, e⟩ ⟨_, e'⟩ =>
    hij (hinj i j _ _ (e.trans e'.symm)).1⟩
  have hq : IsQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id)
      (Circle.exp_surjective.prodMap surjective_id))
  have hbox : Continuous fun p : Circle × ℂ =>
      boxTube T.toTangleB (J i) (Complex.arg (p.1 : ℂ), p.2) := by
    rw [hq.continuous_iff]
    refine (h.contDiff_boxTube i).continuous.congr fun p => ?_
    exact stereoInv_injective (h.sphereTube_exp i p.1 p.2).symm
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℂ) (Circle × ℂ) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle ℂ ℂ
  have ho := Brouwer.isOpenMap_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3)) hE
    continuous_id injective_id (fun p => ⟨cs.chartAt p, cs.mem_chart_source p⟩)
    (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) hbox
    (fun p q e => (hinj i i p q (congrArg stereoInv e)).2)
  exact isOpenEmbedding_stereoInv.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap hbox
    (fun p q e => (hinj i i p q (congrArg stereoInv e)).2) ho)

end FiniteTypeFoundations

end
