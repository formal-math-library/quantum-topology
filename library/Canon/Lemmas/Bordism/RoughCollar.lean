/-
A collar of the end point `0` of the interval that is `C¹` and not smooth.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel

/-!
# A rough collar of the interval

The function `s ↦ 3 s / 8 + 1 / 16 + (s - 1/4) |s - 1/4|` is an increasing `C¹` diffeomorphism of
the line which fixes `0` and `1` and is not twice differentiable at `1/4`.  Followed by it, the
collar of the end point `0` of the interval has every property of a collar except smoothness.

## Main definitions

* `BordismB.roughCollar`: the collar of the end point `0` followed by this diffeomorphism.
-/

open scoped ContDiff Topology Manifold
open Set Filter Manifold

noncomputable section

namespace BordismB

/-- The increasing function `s ↦ 3 s / 8 + 1 / 16 + (s - 1/4) |s - 1/4|`. -/
def roughLineFun (s : ℝ) : ℝ := 3 / 8 * s + 1 / 16 + (s - 1 / 4) * |s - 1 / 4|

theorem roughLineFun_zero : roughLineFun 0 = 0 := by norm_num [roughLineFun]

theorem roughLineFun_one : roughLineFun 1 = 1 := by norm_num [roughLineFun]

theorem hasDerivAt_roughLineFun (s : ℝ) :
    HasDerivAt roughLineFun (3 / 8 + 2 * |s - 1 / 4|) s := by
  have h1 : HasDerivAt (fun x : ℝ => 3 / 8 * x + 1 / 16) (3 / 8) s := by
    simpa using ((hasDerivAt_id s).const_mul (3 / 8 : ℝ)).add_const (1 / 16 : ℝ)
  exact h1.add (((Real.hasDerivAt_mul_abs (s - 1 / 4)).comp_sub_const s (1 / 4) :))

theorem contDiff_one_roughLineFun : ContDiff ℝ 1 roughLineFun :=
  ((contDiff_const.mul contDiff_id).add contDiff_const).add
    (Real.contDiff_one_mul_abs.comp (contDiff_id.sub contDiff_const))

theorem strictMono_roughLineFun : StrictMono roughLineFun :=
  strictMono_of_hasDerivAt_pos hasDerivAt_roughLineFun fun s => by positivity

theorem surjective_roughLineFun : Function.Surjective roughLineFun := by
  refine contDiff_one_roughLineFun.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 8))
    filter_upwards [eventually_ge_atTop (1 / 4 : ℝ)] with s hs
    have h : 0 ≤ (s - 1 / 4) * |s - 1 / 4| := mul_nonneg (by linarith) (abs_nonneg _)
    simp only [roughLineFun, id]
    linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (1 / 16 : ℝ)
      (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3 / 8)))
    filter_upwards [eventually_le_atBot (1 / 4 : ℝ)] with s hs
    have h : (s - 1 / 4) * |s - 1 / 4| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
    simp only [roughLineFun, id]
    linarith

/-- The function as a homeomorphism of the line. -/
def roughLine : ℝ ≃ₜ ℝ :=
  (strictMono_roughLineFun.orderIsoOfSurjective _ surjective_roughLineFun).toHomeomorph

theorem coe_roughLine : ⇑roughLine = roughLineFun := rfl

theorem contDiff_one_roughLine_symm : ContDiff ℝ 1 (roughLine.symm : ℝ → ℝ) :=
  roughLine.contDiff_symm_deriv (f' := fun s => 3 / 8 + 2 * |s - 1 / 4|)
    (fun s => ne_of_gt (by positivity)) hasDerivAt_roughLineFun contDiff_one_roughLineFun

theorem roughLine_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : roughLine t ∈ Icc (0 : ℝ) 1 :=
  ⟨roughLineFun_zero.symm.le.trans (strictMono_roughLineFun.monotone ht.1),
    (strictMono_roughLineFun.monotone ht.2).trans roughLineFun_one.le⟩

theorem roughLine_symm_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    roughLine.symm t ∈ Icc (0 : ℝ) 1 := by
  have h : roughLineFun (roughLine.symm t) = t := roughLine.apply_symm_apply t
  constructor
  · by_contra hc
    have := strictMono_roughLineFun (not_le.1 hc)
    rw [h, roughLineFun_zero] at this
    exact absurd ht.1 (not_le.2 this)
  · by_contra hc
    have := strictMono_roughLineFun (not_le.1 hc)
    rw [h, roughLineFun_one] at this
    exact absurd ht.2 (not_le.2 this)

/-- The function as a `C¹` diffeomorphism of the interval. -/
def roughInterval : Icc (0 : ℝ) 1 ≃ₘ^1⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun z := ⟨roughLine z, roughLine_mem_Icc z.2⟩
  invFun z := ⟨roughLine.symm z, roughLine_symm_mem_Icc z.2⟩
  left_inv z := Subtype.ext (roughLine.symm_apply_apply _)
  right_inv z := Subtype.ext (roughLine.apply_symm_apply _)
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(roughLine.continuous.comp continuous_subtype_val).subtype_mk _,
      contDiff_one_roughLineFun.contMDiff.comp (contMDiff_subtypeVal_Icc (n := 1))⟩
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(roughLine.symm.continuous.comp continuous_subtype_val).subtype_mk _,
      contDiff_one_roughLine_symm.contMDiff.comp (contMDiff_subtypeVal_Icc (n := 1))⟩

/-- The collar of the end point `0` of the interval followed by the rough diffeomorphism. -/
def roughCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) : Icc (0 : ℝ) 1 :=
  roughInterval (intervalInCollar p)

theorem coe_roughCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    (roughCollar p : ℝ) = roughLineFun (collarProfile (halfLineCoord p.1)) :=
  congrArg roughLineFun (coe_intervalInCollar p)

/-- The rough collar is a local `C¹` diffeomorphism. -/
theorem isLocalDiffeomorph_one_roughCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) 1 roughCollar := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Icc (0 : ℝ) 1)
    (isLocalDiffeomorph_intervalInCollar.of_le (by simp) p) (roughInterval.isLocalDiffeomorph _)

theorem injective_roughCollar : Function.Injective roughCollar :=
  roughInterval.injective.comp injective_intervalInCollar

theorem disjoint_range_roughCollar :
    Disjoint (range roughCollar) (range intervalOutCollar) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : (roughCollar p : ℝ) < roughLineFun (1 / 2) := by
    rw [coe_roughCollar]
    exact strictMono_roughLineFun (collarProfile_lt_half (halfLineCoord_nonneg p.1))
  have h2 : 1 / 2 < (intervalOutCollar q : ℝ) := cylinderOutCollar_fst_gt q
  rw [hq] at h2
  norm_num [roughLineFun] at h1
  linarith

theorem boundary_interval_rough :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) =
      roughCollar '' {p | p.1.1 0 = 0} ∪ intervalOutCollar '' {p | p.1.1 0 = 0} := by
  rw [boundary_interval]
  congr 1
  refine Set.image_congr fun p hp => Subtype.ext ?_
  have hp' : halfLineCoord p.1 = 0 := hp
  rw [coe_roughCollar, hp', collarProfile_zero, roughLineFun_zero]
  exact (coe_intervalInCollar p).trans (by rw [hp', collarProfile_zero])

/-- For the positive point, the rough collar preserves orientation. -/
theorem preserves_roughCollar :
    (halfLine.prod (Manifold.Orientation.euclidean 0)).Preserves (Manifold.Orientation.icc 0 1)
      roughCollar := by
  intro p
  have hf : ∀ t : EuclideanHalfSpace 1,
      ((roughInterval (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) :
        Icc (0 : ℝ) 1) : ℝ) = (roughLineFun ∘ collarProfile) (halfLineCoord t) := by
    intro t
    show roughLineFun _ = _
    rw [coe_projIcc_collarProfile]
    rfl
  obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg p.1)
  have hcomp := (hasDerivAt_roughLineFun _).comp (halfLineCoord p.1) hφ
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun t : EuclideanHalfSpace 1 =>
      roughInterval (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))))
    (f := Prod.fst)
    (Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hf hcomp
      (mul_pos (by positivity) hd))
    (halfLine.preservesAt_fst_prod_euclidean_zero p)
    (mdifferentiableAt_halfLine_icc hf hcomp) mdifferentiableAt_fst

/-- The rough collar is not smooth. -/
theorem not_contMDiff_roughCollar :
    ¬ ContMDiff ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ roughCollar := by
  intro h
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ) ∞ fun p => (roughCollar p : ℝ) :=
    contMDiff_subtypeVal_Icc.comp h
  have h4 : ∀ᶠ s in 𝓝 (1 / 4 : ℝ), 0 ≤ s ∧ s < 1 / 2 :=
    (eventually_ge_nhds (by norm_num)).and (eventually_lt_nhds (by norm_num))
  have hinv : ContDiffAt ℝ ∞ collarProfileInv (1 / 4) :=
    contDiffOn_collarProfileInv.contDiffAt (Iio_mem_nhds (by norm_num))
  have hmk : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun s => halfLineMk (collarProfileInv s)) (1 / 4) := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine hinv.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h4] with s hs
    exact halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hs.1 hs.2)
  have h5 : ContDiffAt ℝ ∞ roughLineFun (1 / 4) := by
    refine ((h1.contMDiffAt.comp (1 / 4 : ℝ) (hmk.prodMk
      (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 0)))))).contDiffAt).congr_of_eventuallyEq
        ?_
    filter_upwards [h4] with s hs
    show roughLineFun s = (roughCollar (halfLineMk (collarProfileInv s), _) : ℝ)
    rw [coe_roughCollar, halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hs.1 hs.2),
      collarProfile_collarProfileInv hs.2]
  have h6 : ContDiffAt ℝ ∞ (fun x : ℝ => roughLineFun (x + 1 / 4) - (3 / 8 * x + 5 / 32)) 0 :=
    ContDiffAt.sub
      (show ContDiffAt ℝ ∞ (roughLineFun ∘ fun x : ℝ => x + 1 / 4) 0 from
        ContDiffAt.comp (0 : ℝ) (by simpa using h5) (contDiffAt_id.add contDiffAt_const))
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  refine Real.not_contDiff_two_mul_abs (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · refine (h6.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [roughLineFun, add_sub_cancel_right]
    ring
  · exact (contDiffAt_id.mul (contDiffAt_abs hx) :)

end BordismB
