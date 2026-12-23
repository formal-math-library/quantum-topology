/-
The germs at the zeros of the slope, on the flat tori.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapCoordinates
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Germs at the zeros of the slope

For a small radius `germRadius` the map `(t, (ξ, τ)) ↦ (ξ, φⱼ (radial t · e (τ)))` of the line
times the 3-torus into the 4-torus runs along the circle bundle where the slope has that modulus,
decreasing the modulus; it is equivariant and reverses orientation.

## Main definitions

* `Knot.CassonGordon.Hex.germRadius`, `Knot.CassonGordon.Hex.radial`,
  `Knot.CassonGordon.Hex.germLift`, `Knot.CassonGordon.Hex.germPoint`.

## Main results

* `Knot.CassonGordon.Hex.germPoint_deck₃`, `Knot.CassonGordon.Hex.slope_base_germPoint`.
* `Knot.CassonGordon.Hex.preservesAt_germPoint`: the germs reverse orientation.
-/

open Set Filter Topology Complex Function Metric
open scoped Real Manifold ContDiff
open Manifold (FlatTorus polar)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

theorem exists_germRadius : ∃ ε : ℝ, 0 < ε ∧ 4 * ε < capRadius ∧
    ∀ z : ℂ, ‖z‖ ≤ 4 * ε → Injective fun j => classOf (sections.φ j z) := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, i ≠ j →
      classOf (sections.φ i z) ≠ classOf (sections.φ j z) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun z h => absurd hij h
    have h : ∀ k, ContinuousAt (fun z => classOf (sections.φ k z)) 0 := fun k =>
      continuous_classOf.continuousAt.comp
        (sections.analytic_φ k 0 (mem_ball_self sections.r_pos)).continuousAt
    refine (((h i).prodMk (h j)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ?_)).mono
      fun z hz _ e => hz e
    simp only [mem_compl_iff, mem_diagonal_iff, sections.φ_zero]
    exact fun e => hij (fixedPoint_injective e)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hc := capRadius_pos
  refine ⟨min R capRadius / 8, by positivity, ?_, fun z hz i j e => ?_⟩
  · have := min_le_right R capRadius
    linarith
  · by_contra hne
    have hm : (0 : ℝ) < min R capRadius := lt_min hR hc
    have := min_le_left R capRadius
    exact hball (by rw [dist_zero_right]; linarith) i j hne e

/-- The radius of the germs. -/
def germRadius : ℝ := Classical.choose exists_germRadius

theorem germRadius_pos : 0 < germRadius := (Classical.choose_spec exists_germRadius).1

theorem four_mul_germRadius_lt : 4 * germRadius < capRadius :=
  (Classical.choose_spec exists_germRadius).2.1

theorem two_mul_germRadius_lt : 2 * germRadius < capRadius := by
  have := germRadius_pos
  have := four_mul_germRadius_lt
  linarith

/-- Up to four times the radius of the germs the sections at the three zeros differ. -/
theorem four_mul_germRadius_injective {z : ℂ} (hz : ‖z‖ ≤ 4 * germRadius) :
    Injective fun j => classOf (sections.φ j z) :=
  (Classical.choose_spec exists_germRadius).2.2 z hz

theorem germRadius_injective {z : ℂ} (hz : ‖z‖ ≤ germRadius) :
    Injective fun j => classOf (sections.φ j z) :=
  four_mul_germRadius_injective (hz.trans (by linarith [germRadius_pos]))

/-- The radius along a germ. -/
def radial (t : ℝ) : ℝ := germRadius * (1 - Real.sin t / 2)

theorem radial_zero : radial 0 = germRadius := by simp [radial]

theorem radial_pos (t : ℝ) : 0 < radial t :=
  mul_pos germRadius_pos (by linarith [Real.sin_le_one t])

theorem radial_lt (t : ℝ) : radial t < capRadius := by
  have h1 : 1 - Real.sin t / 2 ≤ 2 := by linarith [Real.neg_one_le_sin t]
  have := mul_le_mul_of_nonneg_left h1 germRadius_pos.le
  have := two_mul_germRadius_lt
  unfold radial
  linarith

theorem contDiff_radial : ContDiff ℝ ∞ radial :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_sin.div_const 2))

theorem hasDerivAt_radial_zero : HasDerivAt radial (-(germRadius / 2)) 0 := by
  have h := (((Real.hasDerivAt_sin 0).div_const 2).const_sub 1).const_mul germRadius
  refine (show HasDerivAt radial _ 0 from h).congr_deriv ?_
  rw [Real.cos_zero]
  ring

/-- A point of the plane as a pair of lattice coordinates. -/
def pairCoord : ℂ ≃L[ℝ] ℝ × ℝ :=
  toComplex.symm.trans (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : Plane => (x 0, x 1)
      invFun := fun p => !₂[p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => PiLp.ext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl })

theorem pairCoord_apply (z : ℂ) : pairCoord z = (toComplex.symm z 0, toComplex.symm z 1) := rfl

/-- The four coordinates as two pairs. -/
def fourCoord : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  planes 0 1 2 3 (by decide)

/-- The germ over the slope coordinate. -/
def germBase (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  fourCoord.symm ((p.2 0, p.2 1), pairCoord (polar (2 * π) (radial p.1, p.2 2)))

/-- A section applied to the slope coordinate. -/
def sectionMap (j : Fin 3) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  fourCoord.symm ((fourCoord y).1, pairCoord (sections.φ j (pairCoord.symm (fourCoord y).2)))

/-- The germs, in coordinates. -/
def germLift (j : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  sectionMap j (germBase p)

/-- **The germs on the tori.** -/
def germPoint (j : Fin 3) (p : ℝ × FlatTorus 3) : FlatTorus 4 :=
  join₄ (fibre (d := 1) p.2)
    (classOf (sections.φ j ((radial p.1 : ℂ) * (AddCircle.toCircle (p.2 2) : ℂ))))

theorem polar_eq_mul_toCircle (r τ : ℝ) :
    polar (2 * π) (r, τ) = (r : ℂ) * (AddCircle.toCircle (τ : AddCircle (1 : ℝ)) : ℂ) := by
  rw [polar, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem proj_germLift (j : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    proj (germLift j p) = germPoint j (p.1, proj p.2) := by
  have hg : germPoint j (p.1, proj p.2) = join₄ (proj (pick 0 1 p.2))
      (classOf (sections.φ j (polar (2 * π) (radial p.1, p.2 2)))) := by
    rw [polar_eq_mul_toCircle, ← fibre_proj₃]
    rfl
  rw [← join₄_fibre_base (proj (germLift j p)), fibre_proj₄, base_proj, hg, classOf]
  simp only [germLift, sectionMap, germBase, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  set w := pairCoord (sections.φ j (polar (2 * π) (radial p.1, p.2 2)))
  set v := fourCoord.symm ((p.2 0, p.2 1), w)
  have hv : ((v 0, v 1), (v 2, v 3)) = ((p.2 0, p.2 1), w) := fourCoord.apply_symm_apply _
  simp only [Prod.mk.injEq] at hv
  have hw := hv.2
  rw [show w = _ from pairCoord_apply _, Prod.mk.injEq] at hw
  congr 2
  · exact PiLp.ext fun i => by fin_cases i <;> simp [pick, hv.1.1, hv.1.2]
  · exact PiLp.ext fun i => by fin_cases i <;> simp [pick, hw.1, hw.2]

theorem norm_slopeArg (t : ℝ) (x : AddCircle (1 : ℝ)) :
    ‖(radial t : ℂ) * (AddCircle.toCircle x : ℂ)‖ = radial t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (radial_pos t).le]

theorem slopeArg_mem (t : ℝ) (x : AddCircle (1 : ℝ)) :
    (radial t : ℂ) * (AddCircle.toCircle x : ℂ) ∈ ball (0 : ℂ) sections.r := by
  rw [mem_ball_zero_iff, norm_slopeArg]
  exact (radial_lt t).trans_le capRadius_le

theorem slope_base_germPoint (j : Fin 3) (p : ℝ × FlatTorus 3) :
    slope (base (germPoint j p)) = (radial p.1 : ℂ) * (AddCircle.toCircle (p.2 2) : ℂ) := by
  rw [germPoint, base_join₄, slope_classOf, sections.ratio_φ j _ (slopeArg_mem _ _)]

theorem germPoint_mem_upper (j : Fin 3) (p : ℝ × FlatTorus 3) : germPoint j p ∈ Upper := by
  rw [mem_upper, slope_base_germPoint]
  exact mul_ne_zero (ofReal_ne_zero.2 (radial_pos _).ne') (Circle.coe_ne_zero _)

theorem turn_iterate_section (j : Fin 3) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) sections.r) :
    turn^[k] (classOf (sections.φ j z)) = classOf (sections.φ j (omega ^ k * z)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, turn_classOf, sections.turn_φ j _ (by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
      exact mem_ball_zero_iff.1 hz), pow_succ', mul_assoc]

/-- **The germs are equivariant.** -/
theorem germPoint_deck₃ (j : Fin 3) (g : Deck) (t : ℝ) (q : FlatTorus 3) :
    germPoint j (t, deck₃ g q) = deck₄ g (germPoint j (t, q)) := by
  have hc : (AddCircle.toCircle ((deck₃ g q) 2) : ℂ) =
      omega ^ g.2.val * (AddCircle.toCircle (q 2) : ℂ) := by
    rw [deck₃, join₃_time, AddCircle.toCircle_add, Circle.coe_mul, mul_comm,
      AddCircle.toCircle_apply_mk, div_one,
      show 2 * π * ((g.2.val : ℝ) / 3) = (g.2.val : ℝ) * (2 * π / 3) by ring, ← coe_phase]
    rfl
  rw [germPoint, germPoint, deck₄, fibre_join₄, base_join₄, hc, mul_left_comm,
    show fibre (d := 1) (deck₃ g q) = deck g (fibre (d := 1) q) from fibre_join₃ _ _]
  congr 1
  rw [deck, turn_iterate_section j _ (slopeArg_mem _ _)]
  simp

theorem contDiff_germBase : ContDiff ℝ ∞ germBase := by
  have h2 : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  exact fourCoord.symm.contDiff.comp (((h2 0).prodMk (h2 1)).prodMk (pairCoord.contDiff.comp
    ((Manifold.contDiff_polar _).comp ((contDiff_radial.comp contDiff_fst).prodMk (h2 2)))))

theorem germBase_mem (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    pairCoord.symm (fourCoord (germBase p)).2 ∈ ball (0 : ℂ) sections.r := by
  rw [germBase, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    polar_eq_mul_toCircle]
  exact slopeArg_mem _ _

theorem contDiffAt_sectionMap (j : Fin 3) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : pairCoord.symm (fourCoord y).2 ∈ ball (0 : ℂ) sections.r) :
    ContDiffAt ℝ ∞ (sectionMap j) y := by
  have h2 : ContDiffAt ℝ ∞ (fun z => pairCoord.symm (fourCoord z).2) y :=
    (pairCoord.symm.contDiff.comp (contDiff_snd.comp fourCoord.contDiff)).contDiffAt
  exact fourCoord.symm.contDiff.contDiffAt.comp y
    ((contDiff_fst.comp fourCoord.contDiff).contDiffAt.prodMk
      (pairCoord.contDiff.contDiffAt.comp y
        ((((sections.analytic_φ j _ hy).contDiffAt (n := ∞)).restrict_scalars ℝ).comp y h2)))

theorem contDiff_germLift (j : Fin 3) : ContDiff ℝ ∞ (germLift j) :=
  contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_sectionMap j (germBase_mem p)).comp p contDiff_germBase.contDiffAt

theorem contMDiff_germPoint (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (germPoint j) := by
  rintro ⟨t, q⟩
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)) (t, x) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x)
  refine Manifold.contMDiffAt_of_eventually_comp_eq hl (b := proj ∘ germLift j) ?_
    (Eventually.of_forall fun p => (proj_germLift j p).symm)
  have h := (contDiff_germLift j).contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact (Manifold.FlatTorus.contMDiff_proj ∞ _).comp (t, x) (h (t, x))

/-- A section preserves the orientation of the four coordinates. -/
theorem preservesAt_sectionMap (j : Fin 3) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : pairCoord.symm (fourCoord y).2 ∈ ball (0 : ℂ) sections.r) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      (sectionMap j) y := by
  have hφ := sections.analytic_φ j _ hy
  set a := deriv (sections.φ j) (pairCoord.symm (fourCoord y).2)
  have ha : a ≠ 0 := by
    intro h
    have h1 := (analyticAt_ratio (sections.φ_mem j _ hy)).differentiableAt.hasDerivAt.comp _
      hφ.differentiableAt.hasDerivAt
    rw [show deriv (sections.φ j) _ = 0 from h, mul_zero] at h1
    exact one_ne_zero (h1.unique ((hasDerivAt_id _).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => sections.ratio_φ j z hz))).symm
  let G' : ℝ × ℝ →L[ℝ] ℝ × ℝ := (pairCoord : ℂ →L[ℝ] ℝ × ℝ).comp ((a • (1 : ℂ →L[ℝ] ℂ)).comp
    (pairCoord.symm : ℝ × ℝ →L[ℝ] ℂ))
  have hG : HasFDerivAt (fun w => pairCoord (sections.φ j (pairCoord.symm w))) G'
      (fourCoord y).2 :=
    pairCoord.hasFDerivAt.comp _ (hφ.differentiableAt.hasDerivAt.complexToReal_fderiv.comp _
      pairCoord.symm.hasFDerivAt)
  let D := (fourCoord.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap G').comp
      (fourCoord : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))
  have hD : HasFDerivAt (sectionMap j) D y :=
    fourCoord.symm.hasFDerivAt.comp y
      (((hasFDerivAt_id _).prodMap (fourCoord y) hG).comp y fourCoord.hasFDerivAt)
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos (D := D) rfl rfl
    (by rw [mfderiv_eq_fderiv, hD.fderiv]) ?_
  have hdet : LinearMap.det (D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      LinearMap.det
        (((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).toLinearMap) := by
    rw [show (D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      fourCoord.symm.toLinearEquiv.toLinearMap ∘ₗ
        ((LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).prodMap (G' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ∘ₗ
          fourCoord.symm.toLinearEquiv.symm.toLinearMap from LinearMap.ext fun v => rfl,
      LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    rw [show (G' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = pairCoord.toLinearEquiv.toLinearMap ∘ₗ
        ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).toLinearMap ∘ₗ
          pairCoord.toLinearEquiv.symm.toLinearMap from LinearMap.ext fun v => by
      simp [G', mul_comm], LinearMap.det_conj]
  rw [hdet, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  rw [← Complex.normSq_apply]
  exact Complex.normSq_pos.2 ha

/-- The derivative of the two pairs of coordinates of a germ at level zero. -/
def germDeriv (x : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  let P := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  ((P 0).prod (P 1)).prod ((pairCoord : ℂ →L[ℝ] ℝ × ℝ).comp
    ((Manifold.polarFDeriv (2 * π) (germRadius, x 2)).comp
      (((-(germRadius / 2)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod (P 2))))

theorem hasFDerivAt_germBase (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt germBase ((fourCoord.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (germDeriv x)) ((0 : ℝ), x) := by
  let P := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  let τ := (-(germRadius / 2)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  have hr : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => radial p.1) τ (0, x) :=
    HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1) ((0 : ℝ), x)
      hasDerivAt_radial_zero hasFDerivAt_fst
  have hp := Manifold.hasFDerivAt_polar (2 * π) (radial 0, x 2)
  have hL : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((p.2 0, p.2 1), pairCoord (polar (2 * π) (radial p.1, p.2 2)))) (germDeriv x) (0, x) := by
    refine (((P 0).hasFDerivAt.prodMk (P 1).hasFDerivAt).prodMk (pairCoord.hasFDerivAt.comp _
      (hp.comp ((0 : ℝ), x) (hr.prodMk (P 2).hasFDerivAt)))).congr_fderiv ?_
    rw [radial_zero]
    rfl
  exact fourCoord.symm.hasFDerivAt.comp _ hL

theorem isLocalDiffeomorphAt_germBase (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ germBase (0, x) := by
  let P := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  let τ := (-(germRadius / 2)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let L := germDeriv x
  have hbij : Bijective L := by
    have hεne : germRadius / 2 ≠ 0 := (half_pos germRadius_pos).ne'
    have hrest := Manifold.bijective_polarFDeriv (c := 2 * π) (p := (germRadius, x 2))
      (mul_ne_zero two_ne_zero Real.pi_ne_zero) germRadius_pos.ne'
    refine ⟨fun u v h => ?_, fun w => ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := hrest.1 (pairCoord.injective (congrArg Prod.snd h))
      have h1' : (u.2 0, u.2 1) = (v.2 0, v.2 1) := h1
      have h2' : (-(germRadius / 2) * u.1, u.2 2) = (-(germRadius / 2) * v.1, v.2 2) := h2
      simp only [Prod.mk.injEq] at h1' h2'
      refine Prod.ext (mul_left_cancel₀ (neg_ne_zero.2 hεne) h2'.1) (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [h1'.1, h1'.2, h2'.2]
    · obtain ⟨q, hq⟩ := hrest.2 (pairCoord.symm w.2)
      refine ⟨(-(q.1 / (germRadius / 2)), !₂[w.1.1, w.1.2, q.2]), Prod.ext rfl ?_⟩
      have hq' : ((τ.prod (P 2)) (-(q.1 / (germRadius / 2)), !₂[w.1.1, w.1.2, q.2])) = q := by
        refine Prod.ext ?_ rfl
        show -(germRadius / 2) * -(q.1 / (germRadius / 2)) = q.1
        rw [neg_mul_neg, mul_div_cancel₀ _ hεne]
      show pairCoord (Manifold.polarFDeriv _ _ ((τ.prod (P 2)) _)) = _
      rw [hq', hq, ContinuousLinearEquiv.apply_symm_apply]
  have h := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (f := germBase)
    (f' := (fourCoord.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp L)
    (x := ((0 : ℝ), x))
    (Eventually.of_forall fun p => contDiff_germBase.contDiffAt)
    (hasFDerivAt_germBase x) (fourCoord.symm.bijective.comp hbij)
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- At the origin a germ reverses orientation: its radius decreases. -/
theorem preservesAt_germBase_zero :
    (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-Manifold.Orientation.euclidean 4) germBase
      ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := by
  have hn : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  let b : Module.Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ((Module.Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
      (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4)
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn finrank_euclideanSpace_fin b
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ?_ ?_ ?_
  · have h := _root_.Orientation.prod_reindex_orientation (Module.finrank_self ℝ)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (Module.Basis.singleton (Fin 1) ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (hn.symm : 1 + 3 = _)
    rw [Module.Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at h
    exact h
  · exact (Module.Basis.orientation_reindex _ _).symm
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) germBase
      ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
      ((fourCoord.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp (germDeriv 0)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_germBase 0)
  rw [hm.mfderiv]
  -- the images of the four vectors
  have hsymm : ∀ u v w z : ℝ, fourCoord.symm ((u, v), (w, z)) = !₂[u, v, w, z] := fun u v w z =>
    fourCoord.injective (by rw [ContinuousLinearEquiv.apply_symm_apply]; rfl)
  have hval : ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      fourCoord.symm (germDeriv 0 (τ, v)) = !₂[v 0, v 1,
        -(germRadius / 2) * τ - 2 * π * germRadius * v 2 / omega.im * omega.re,
        2 * π * germRadius * v 2 / omega.im] := fun τ v => by
    have h : pairCoord (Manifold.polarFDeriv (2 * π) (germRadius, (0 : ℝ))
        (-(germRadius / 2) * τ, v 2)) =
        (-(germRadius / 2) * τ - 2 * π * germRadius * v 2 / omega.im * omega.re,
          2 * π * germRadius * v 2 / omega.im) := by
      simp [Manifold.polarFDeriv, pairCoord_apply, toComplex]
    show fourCoord.symm ((v 0, v 1), pairCoord (Manifold.polarFDeriv (2 * π) (germRadius, (0 : ℝ))
      (-(germRadius / 2) * τ, v 2))) = _
    rw [h, hsymm]
  have hb : ∀ (i : Fin 4) (z : Fin 1 ⊕ Fin 3), finSumFinEquiv.symm i = z → b i =
      Sum.elim (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
        (fun k => (0, EuclideanSpace.single k 1)) z := fun i z hz => by
    simp only [b, Module.Basis.reindex_apply, hz, Module.Basis.prod_apply]
    rcases z with z | z <;> simp
  have hvec : (fun i => ((fourCoord.symm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (germDeriv 0)) (b i)) = ![!₂[0, 0, -(germRadius / 2), 0], !₂[1, 0, 0, 0], !₂[0, 1, 0, 0],
      !₂[0, 0, -(2 * π * germRadius / omega.im * omega.re), 2 * π * germRadius / omega.im]] := by
    funext i
    fin_cases i
    · simp [hb 0 (Sum.inl 0) (by decide), hval]
    · simp [hb 1 (Sum.inr 0) (by decide), hval]
    · simp [hb 2 (Sum.inr 1) (by decide), hval]
    · simp [hb 3 (Sum.inr 2) (by decide), hval]
  have hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (![!₂[0, 0, -(germRadius / 2), 0], !₂[1, 0, 0, 0], !₂[0, 1, 0, 0],
        !₂[0, 0, -(2 * π * germRadius / omega.im * omega.re), 2 * π * germRadius / omega.im]] :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) < 0 := by
    rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Module.Basis.toMatrix_apply]
    have := germRadius_pos
    have := omega_im_pos
    positivity
  exact lt_of_eq_of_lt (congrArg _ hvec) hdet

/-- **The germs reverse orientation.** -/
theorem preservesAt_germPoint (j : Fin 3) (q : FlatTorus 3) :
    (Manifold.lineOrientation.prod (FlatTorus.orientation 3)).PreservesAt
      (-FlatTorus.orientation 4) (germPoint j) ((0 : ℝ), q) := by
  set oD := Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)
  have hS : IsPreconnected ((fun x => ((0 : ℝ), x)) '' (univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hbase : ∀ x, oD.PreservesAt (-Manifold.Orientation.euclidean 4) germBase ((0 : ℝ), x) := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg oD
      (Manifold.Orientation.euclidean 4) (n := ∞) (by simp) hS (fun p hp => by
        obtain ⟨x, -, rfl⟩ := hp
        exact isLocalDiffeomorphAt_germBase x) with h | h
    · exact absurd preservesAt_germBase_zero (h _ ⟨0, trivial, rfl⟩).not_neg
    · exact fun x => h _ ⟨x, trivial, rfl⟩
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have hl : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)) ((0 : ℝ), x) :=
    mdifferentiableAt_id.prodMap ((Manifold.FlatTorus.contMDiff_proj 1 x).mdifferentiableAt
      one_ne_zero)
  have hlp : oD.PreservesAt (Manifold.lineOrientation.prod (FlatTorus.orientation 3))
      (Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)) ((0 : ℝ), x) :=
    (Manifold.Orientation.preservesAt_id _ _).prodMap (Manifold.FlatTorus.preserves_proj 3 x)
      mdifferentiableAt_id ((Manifold.FlatTorus.contMDiff_proj 1 x).mdifferentiableAt one_ne_zero)
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (j := Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3))
    (w := ((0 : ℝ), x)) hlp ?_
    ((contMDiff_germPoint j).mdifferentiableAt (by simp)) hl
  have hb := (isLocalDiffeomorphAt_germBase x).mdifferentiableAt (n := ∞) (by simp)
  have hs : MDifferentiableAt (𝓡 4) (𝓡 4) (sectionMap j) (germBase (0, x)) :=
    (contDiffAt_sectionMap j (germBase_mem _)).contMDiffAt.mdifferentiableAt (by simp)
  refine (((Manifold.FlatTorus.preserves_proj 4 _).neg_neg).comp
    ((preservesAt_sectionMap j (germBase_mem _)).neg_neg.comp (hbase x) hs hb)
    ((Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
    (hs.comp _ hb)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun p => proj_germLift j p

end Knot.CassonGordon.Hex

end
