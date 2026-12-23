import Canon.Geometry.Manifold.Bordism.Haloed.Sanity
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.SmoothLeftInverse

open Set Topology Manifold Module TopologicalSpace SmoothManifoldCat HaloedBordism
open HaloedBordism.PointInterval HaloTwist
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.IntervalSqueeze

/-- A diffeomorphism of a vector space, as the germ of a map of halations. -/
def diffeoGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E) :=
  ⟨fun p => D (p : E), Manifold.isSmoothEmbedding_of_contMDiffOn_leftInverse (by simp)
      (g := fun y => ⟨D.symm y, trivial⟩) isOpen_univ (fun _ => trivial)
      (D.contMDiff.comp contMDiff_subtype_val)
      ((ContMDiff.subtypeVal_comp_iff _ _).1 D.symm.contMDiff).contMDiffOn fun p => Subtype.ext (D.symm_apply_apply _),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The line has an increasing diffeomorphism that is the identity near `0` and the translation by
`-1 / 2` near `1`. -/
theorem exists_squeeze : ∃ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ ∧ (∀ t, 0 < deriv Φ t) ∧
    (∀ t, t ≤ 8⁻¹ → Φ t = t) ∧ ∀ t, 7 / 8 ≤ t → Φ t = t - 2⁻¹ := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 8⁻¹)
    (b := 7 / 8) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -2⁻¹) (by norm_num) one_pos one_pos
    (by norm_num)
  exact ⟨Φ, h₁, h₂, fun t ht => by rw [h₃ t ht]; ring, fun t ht => by rw [h₄ t ht]; ring⟩

/-- A diffeomorphism of the line that squeezes the interval to half its length and is a
translation near its ends. -/
def squeeze : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := exists_squeeze.choose

/-- The squeeze is increasing. -/
theorem squeeze_strictMono : StrictMono squeeze := exists_squeeze.choose_spec.1

/-- The squeeze is the identity near `0`. -/
theorem squeeze_of_le {t : ℝ} (h : t ≤ 8⁻¹) : squeeze t = t :=
  exists_squeeze.choose_spec.2.2.1 t h

/-- The squeeze is the translation by `-1 / 2` near `1`. -/
theorem squeeze_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : squeeze t = t - 2⁻¹ :=
  exists_squeeze.choose_spec.2.2.2 t h

/-- The squeeze takes the interval to its first half. -/
theorem squeeze_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : squeeze t ∈ Icc (0 : ℝ) 2⁻¹ := by
  have h0 := squeeze_strictMono.monotone h.1
  have h1 := squeeze_strictMono.monotone h.2
  rw [squeeze_of_le (t := 0) (by norm_num)] at h0
  rw [squeeze_of_ge (t := 1) (by norm_num)] at h1
  exact ⟨h0, by linarith⟩

/-- The interval squeezed onto its first half, for `c = 0`, or onto its second half, for
`c = 1 / 2`. -/
def halfMap (c : ℝ) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  projIcc (0 : ℝ) 1 zero_le_one (squeeze t + c)

/-- The value of the squeezed interval. -/
theorem coe_halfMap {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (t : Icc (0 : ℝ) 1) :
    (halfMap c t : ℝ) = squeeze t + c :=
  congrArg Subtype.val (projIcc_of_mem _
    (by have h := squeeze_mem t.2; constructor <;> linarith [h.1, h.2, hc.1, hc.2]))

/-- The squeezed interval is a smooth closed submanifold of the interval. -/
theorem isSmoothClosedEmbedding_halfMap {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) (halfMap c) := by
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => squeeze x + c) :=
    ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x + c).contMDiff).comp squeeze.contMDiff
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfMap c) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
      (hg.comp contMDiff_subtypeVal_Icc)
      fun t => by have h := squeeze_mem t.2; constructor <;> linarith [h.1, h.2, hc.1, hc.2]
  have hinj : Function.Injective (halfMap c) := fun t u h => Subtype.ext (by
    have := congrArg Subtype.val h
    rw [coe_halfMap hc, coe_halfMap hc] at this
    exact squeeze_strictMono.injective (by linarith))
  refine ⟨hs, hs.continuous.isClosedEmbedding hinj, fun t => ?_⟩
  let G : Icc (0 : ℝ) 1 → ℝ := fun s => squeeze.symm ((s : ℝ) - c)
  have hG : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ G :=
    squeeze.symm.contMDiff.comp (((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x - c).contMDiff).comp
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1)))
  have e : G ∘ halfMap c = Subtype.val := funext fun s => by
    show squeeze.symm ((halfMap c s : ℝ) - c) = s
    rw [coe_halfMap hc, add_sub_cancel_right, Diffeomorph.symm_apply_apply]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) t)
  have hsur : Function.Surjective L.toLinearMap := fun r =>
    ⟨r • u, by
      have hu : L u = 1 := mfderiv_subtypeVal_Icc_one t
      simp [hu]⟩
  have hv : Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by simp)).2
      hsur
  rw [← e, mfderiv_comp t (hG.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp] at hv
  exact hv.of_comp

/-- The squeeze of the line followed by the translation by `c`. -/
def lineMap (c : ℝ) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun x := squeeze x + c
  invFun x := squeeze.symm (x - c)
  left_inv x := by
    change squeeze.symm (squeeze x + c - c) = x
    rw [add_sub_cancel_right, Diffeomorph.symm_apply_apply]
  right_inv x := by
    change squeeze (squeeze.symm (x - c)) + c = x
    rw [Diffeomorph.apply_symm_apply, sub_add_cancel]
  contMDiff_toFun :=
    ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x + c).contMDiff).comp squeeze.contMDiff
  contMDiff_invFun :=
    squeeze.symm.contMDiff.comp ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x - c).contMDiff)

/-- The squeeze of the first coordinate of the plane followed by the translation by `(c, 0)`. -/
def planeMap (c : ℝ) : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun x := (lineMap c x.1, x.2)
  invFun x := ((lineMap c).symm x.1, x.2)
  left_inv x := Prod.ext ((lineMap c).symm_apply_apply _) rfl
  right_inv x := Prod.ext ((lineMap c).apply_symm_apply _) rfl
  contMDiff_toFun := by
    have h := (contMDiff_iff_contDiff.1 (lineMap c).contMDiff)
    exact contMDiff_iff_contDiff.2 ((h.comp contDiff_fst).prodMk contDiff_snd)
  contMDiff_invFun := by
    have h := (contMDiff_iff_contDiff.1 (lineMap c).symm.contMDiff)
    exact contMDiff_iff_contDiff.2 ((h.comp contDiff_fst).prodMk contDiff_snd)

/-- The value of the squeeze of the plane. -/
theorem planeMap_apply (c : ℝ) (y : ℝ × ℝ) : planeMap c y = (squeeze y.1 + c, y.2) := rfl

/-- The squeezed interval as a map of its halos. -/
def halfHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    intervalHalo.Hom intervalHalo (halfMap c) where
  low := ⟨topNbhd intervalLowEmb, diffeoGerm (lineMap c), fun t => (coe_halfMap hc t).symm⟩
  top := ⟨topNbhd intervalTopEmb, diffeoGerm (planeMap c), fun t =>
    Prod.ext (coe_halfMap hc t).symm rfl⟩
  incl_comm y _ _ _ _ := by
    change planeMap c (((y, (0 : ℝ)) : ℝ × ℝ) + 0) = ((lineMap c y, (0 : ℝ)) : ℝ × ℝ) + 0
    rw [add_zero, add_zero]
    rfl

/-- The squeeze of the plane keeps the second unit vector. -/
theorem mfderiv_planeMap (c : ℝ) (y : (⊤ : Opens (ℝ × ℝ))) (b : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (diffeoGerm (planeMap c)).toFun y ((0 : ℝ), b) =
      ((0 : ℝ), b) := by
  have hs : HasFDerivAt squeeze (fderiv ℝ squeeze (y : ℝ × ℝ).1) (y : ℝ × ℝ).1 :=
    ((contMDiff_iff_contDiff.1 squeeze.contMDiff).differentiable (by simp) _).hasFDerivAt
  have h : HasFDerivAt (fun z : ℝ × ℝ => (squeeze z.1 + c, z.2))
      (((fderiv ℝ squeeze (y : ℝ × ℝ).1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (y : ℝ × ℝ) :=
    ((hs.comp (y : ℝ × ℝ) hasFDerivAt_fst).add_const c).prodMk hasFDerivAt_snd
  have h' := (hasMFDerivAt_opens_comp (U := ⊤) y h).mfderiv
  refine (DFunLike.congr_fun h' ((0 : ℝ), b)).trans (Prod.ext ?_ rfl)
  exact map_zero (fderiv ℝ squeeze (y : ℝ × ℝ).1)

/-- The squeezed interval keeps the coorientations of the interval in the line and in the plane. -/
theorem halfHom_preservesCoorientation (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    (halfHom c hc).PreservesCoorientation := by
  constructor
  · intro x
    refine ⟨frameBasis intervalLowEmb intervalLowEmb_codim _ intervalLow_frame x,
      frameBasis intervalLowEmb intervalLowEmb_codim _ intervalLow_frame (halfMap c x), rfl, rfl,
      fun i => (Fin.cast intervalLowEmb_codim i).elim0⟩
  · intro x
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x,
      frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame (halfMap c x), rfl, rfl,
      fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x i, ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame
      (halfMap c x) i).trans (congrArg _ ?_)
    have h : ∀ j : Fin 1, ![((0 : ℝ), (1 : ℝ))] j = ((0 : ℝ), (1 : ℝ)) := fun j =>
      Matrix.cons_val_fin_one _ _ _
    rw [h]
    exact (mfderiv_planeMap c ⟨intervalTopEmb.toFun x, trivial⟩ 1).symm

/-- The first half begins at `0`. -/
theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 2⁻¹ := ⟨le_rfl, by norm_num⟩

/-- The second half begins at `1 / 2`. -/
theorem half_mem : (2 : ℝ)⁻¹ ∈ Icc (0 : ℝ) 2⁻¹ := ⟨by norm_num, le_rfl⟩

/-- The inverse of the squeeze takes the first half to the interval. -/
theorem squeeze_symm_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 2⁻¹) : squeeze.symm t ∈ Icc (0 : ℝ) 1 := by
  constructor <;> refine le_of_not_gt fun hlt => ?_
  · have := squeeze_strictMono hlt
    rw [Diffeomorph.apply_symm_apply, squeeze_of_le (t := 0) (by norm_num)] at this
    linarith [h.1]
  · have := squeeze_strictMono hlt
    rw [Diffeomorph.apply_symm_apply, squeeze_of_ge (t := 1) (by norm_num)] at this
    linarith [h.2]

/-- The interval is the composite of two intervals along their halations at the common point. -/
theorem isHaloGluing_interval :
    interval.IsHaloGluing interval interval (halfHom 0 zero_mem) (halfHom 2⁻¹ half_mem) := by
  have hO : {y : ℝ | |y| < 8⁻¹} ∈ 𝓝ˢ (range point.halo.low.emb.toFun) := by
    refine (isOpen_lt (continuous_abs (G := ℝ)) continuous_const).mem_nhdsSet.2 ?_
    rintro _ ⟨x, rfl⟩
    change |pointLowEmb.toFun x| < 8⁻¹
    have : pointLowEmb.toFun x = 0 := by simp [pointLowEmb]
    rw [this]
    norm_num
  have hO' : {y : ℝ × ℝ | |y.1| < 8⁻¹} ∈ 𝓝ˢ (range point.halo.top.emb.toFun) := by
    refine (isOpen_lt ((continuous_abs (G := ℝ)).comp continuous_fst) continuous_const).mem_nhdsSet.2 ?_
    rintro _ ⟨x, rfl⟩
    change |(pointTopEmb.toFun x).1| < 8⁻¹
    have : pointTopEmb.toFun x = 0 := by simp [pointTopEmb]
    rw [this]
    norm_num
  refine ⟨isSmoothClosedEmbedding_halfMap zero_mem, isSmoothClosedEmbedding_halfMap half_mem, ?_,
    ?_, halfHom_preservesCoorientation 0 zero_mem, halfHom_preservesCoorientation _ half_mem,
    ⟨?_, ⟨_, hO, fun (y : ℝ) hy _ _ _ _ _ => ?_⟩, ⟨_, hO', fun (y : ℝ × ℝ) hy _ _ _ _ _ => ?_⟩⟩,
    ⟨?_, ⟨_, hO, fun (y : ℝ) hy _ _ _ _ _ => ?_⟩, ⟨_, hO', fun (y : ℝ × ℝ) hy _ _ _ _ _ => ?_⟩⟩,
    ⟨?_, ⟨_, hO, fun (y : ℝ) hy _ _ _ _ _ => ?_⟩, ⟨_, hO', fun (y : ℝ × ℝ) hy _ _ _ _ _ => ?_⟩⟩,
    ?_, ?_⟩
  · refine eq_univ_of_forall fun (t : Icc (0 : ℝ) 1) => ?_
    rcases le_total (t : ℝ) 2⁻¹ with h | h
    · exact Or.inl ⟨⟨squeeze.symm t, squeeze_symm_mem ⟨t.2.1, h⟩⟩,
        Subtype.ext (by rw [coe_halfMap zero_mem, Diffeomorph.apply_symm_apply, add_zero])⟩
    · exact Or.inr ⟨⟨squeeze.symm (t - 2⁻¹), squeeze_symm_mem ⟨by linarith, by linarith [t.2.2]⟩⟩,
        Subtype.ext (by rw [coe_halfMap half_mem, Diffeomorph.apply_symm_apply, sub_add_cancel])⟩
  · ext (t : Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1), rfl⟩, ⟨(v : Icc (0 : ℝ) 1), hv⟩⟩
      have h := congrArg Subtype.val hv
      rw [coe_halfMap zero_mem, coe_halfMap half_mem] at h
      have hu := squeeze_mem u.2
      have hv' := squeeze_mem v.2
      refine ⟨(0 : EuclideanSpace ℝ (Fin 0)), congrArg (halfMap 0) (Subtype.ext ?_)⟩
      show (1 : ℝ) = u
      refine squeeze_strictMono.injective ?_
      rw [squeeze_of_ge (t := 1) (by norm_num)]
      linarith [hu.2, hv'.1]
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, interval.inclIn x, Subtype.ext (by
        show (halfMap 2⁻¹ ⟨0, zero_mem_Icc⟩ : ℝ) = (halfMap 0 ⟨1, one_mem_Icc⟩ : ℝ)
        rw [coe_halfMap half_mem, coe_halfMap zero_mem, squeeze_of_le (by norm_num),
          squeeze_of_ge (by norm_num)]
        norm_num)⟩
  · funext x
    refine Subtype.ext ?_
    show (halfMap 0 ⟨1, one_mem_Icc⟩ : ℝ) = (halfMap 2⁻¹ ⟨0, zero_mem_Icc⟩ : ℝ)
    rw [coe_halfMap zero_mem, coe_halfMap half_mem, squeeze_of_le (t := 0) (by norm_num),
      squeeze_of_ge (t := 1) (by norm_num)]
    norm_num
  · have hy' := abs_lt.1 (show |y| < 8⁻¹ from hy)
    show squeeze (y + 1) + 0 = squeeze (y + 0) + 2⁻¹
    rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
    norm_num
    ring
  · have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    show squeeze (y.1 + 1) + 0 = squeeze (y.1 + 0) + 2⁻¹
    rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
    norm_num
    ring
  · funext x
    refine Subtype.ext ?_
    show (halfMap 0 ⟨0, zero_mem_Icc⟩ : ℝ) = (0 : ℝ)
    rw [coe_halfMap zero_mem, squeeze_of_le (t := 0) (by norm_num), add_zero]
  · have hy' := abs_lt.1 (show |y| < 8⁻¹ from hy)
    show squeeze (y + 0) + 0 = y + 0
    rw [squeeze_of_le (by linarith), add_zero]
  · have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    show squeeze (y.1 + 0) + 0 = y.1 + 0
    rw [squeeze_of_le (by linarith), add_zero]
  · funext x
    refine Subtype.ext ?_
    show (halfMap 2⁻¹ ⟨1, one_mem_Icc⟩ : ℝ) = (1 : ℝ)
    rw [coe_halfMap half_mem, squeeze_of_ge (t := 1) (by norm_num), sub_add_cancel]
  · have hy' := abs_lt.1 (show |y| < 8⁻¹ from hy)
    show squeeze (y + 1) + 2⁻¹ = y + 1
    rw [squeeze_of_ge (by linarith), sub_add_cancel]
  · have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    show squeeze (y.1 + 1) + 2⁻¹ = y.1 + 1
    rw [squeeze_of_ge (by linarith), sub_add_cancel]
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ) _ =>
      Or.inl ⟨⟨(lineMap 0).symm y, trivial⟩, (lineMap 0).apply_symm_apply y⟩
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(planeMap 0).symm y, trivial⟩, (planeMap 0).apply_symm_apply y⟩

end AdditionalLemmas.IntervalSqueeze
