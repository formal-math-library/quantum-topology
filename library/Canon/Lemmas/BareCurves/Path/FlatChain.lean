/-
The four-chain of the shifted conormal in the flat part.
-/
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.BareCurves.OfficialHits
import Canon.Lemmas.BareCurves.Path.FlatPart
import Canon.Lemmas.BareCurves.PhaseRoom
import Canon.Lemmas.BareCurves.SpaceTube
import Canon.Lemmas.FurtherProofs.SkeinCount.FourChainMap
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# The four-chain in the flat part

The shifted conormal of a knot bounds a four-chain in the flat part of the cotangent bundle: two
sheets, in the directions `r N` and `-r N` of the base.

## Main results

* `BareCurves.exists_sheet`: the sheets.
* `BareCurves.exists_isFourChain_conormalSheet`: the chain.
-/

open Homfly (Annulus.region vertical)
open KnotContact Manifold Set SkeinCount SkeinsOnBranes.Flat
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h₀ κ : ℝ}

/-- The points of the sheets with the direction `N`. -/
private theorem conormalPoint_apply (h : IsConormalFrame K b g N N') (c q : ℝ) (x : ℝ × ℂ) :
    conormalPoint K b g N N' c 0 q x = (K 0 x.1 + c • N x.1,
      (g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.im) • N' x.1 +
        ((b x.1 + q) / ‖deriv (K 0) x.1‖ ^ 2) • deriv (K 0) x.1) := by
  obtain ⟨h1, h2⟩ := h.inner_deriv x.1
  simp [conormalPoint, inner_add_left, real_inner_smul_left, h1, h2]

/-- The length of a covector in an adapted frame. -/
private theorem norm_sq_covector (h : IsConormalFrame K b g N N') (t a a' p : ℝ) :
    ‖a • N t + a' • N' t + (p / ‖deriv (K 0) t‖ ^ 2) • deriv (K 0) t‖ ^ 2 =
      a ^ 2 + a' ^ 2 + (p / ‖deriv (K 0) t‖) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.orthonormal t
  obtain ⟨h3, h4⟩ := h.inner_deriv t
  have h5 : ‖N t‖ = 1 := h1 0
  have h6 : ‖N' t‖ = 1 := h1 1
  have h7 : ⟪N t, N' t⟫ = 0 := h2 (i := 0) (j := 1) (by simp)
  have h8 := norm_pos_iff.2 (K.deriv_ne_zero 0 t)
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, h3, h4, h7, norm_smul, h5,
    h6, mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  field_simp

/-- The sheet in the direction `r • N` as a function of the coordinates. -/
private def sheetMap (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (r : ℝ) (q : ℝ × ℝ × ℂ) :
    Phase :=
  conormalPoint K b g N N' (r * q.1 / √(1 + q.1 ^ 2)) 0 (q.1 ^ 2) q.2

private theorem hasDerivAt_shift (r : ℝ) : HasDerivAt (fun t : ℝ => r * t / √(1 + t ^ 2)) r 0 := by
  have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul r).fun_div
    (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by simp)) (by simp)
  simpa using h1

private theorem contDiff_sheetMap (h : IsConormalFrame K b g N N') (r : ℝ) :
    ContDiff ℝ ∞ (sheetMap K b g N N' r) := by
  have hd {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h1 := (K.contDiff 0).comp hθ
  have h2 := h.contDiff.1.comp hθ
  have h3 := h.contDiff.2.comp hθ
  have h4 := (hd (K.contDiff 0)).comp hθ
  have h5 := h.contDiff_shift.1.comp hθ
  have h6 := h.contDiff_shift.2.comp hθ
  have h7 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h8 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h9 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => r * q.1 / √(1 + q.1 ^ 2) :=
    (contDiff_const.mul contDiff_fst).div
      ((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun q => by positivity) fun q => by positivity
  rw [funext fun q => show sheetMap K b g N N' r q = _ from conormalPoint_apply h _ _ _]
  exact (h1.add (h9.smul h2)).prodMk ((((h6.mul h7).smul h2).add
    ((h6.mul h8).smul h3)).add (((h5.add (contDiff_fst.pow 2)).div (h4.norm_sq ℝ)
      fun q => pow_ne_zero 2 (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 _))).smul h4))

private theorem sheetMap_add (h : IsConormalFrame K b g N N') (r : ℝ) (q : ℝ × ℝ × ℂ) :
    sheetMap K b g N N' r (q + (0, 2 * Real.pi, 0)) = sheetMap K b g N N' r q := by
  have h1 : deriv (K 0) (q.2.1 + 2 * Real.pi) = deriv (K 0) q.2.1 := by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  have h2 := K.periodic 0 q.2.1
  have h3 := h.periodic.1 q.2.1
  have h4 := h.periodic.2 q.2.1
  have h5 := h.periodic_shift.1 q.2.1
  have h6 := h.periodic_shift.2 q.2.1
  simp [sheetMap, conormalPoint_apply h, h1, h2, h3, h4, h5, h6]

/-- The direction of the sheet at its edge. -/
private theorem fderiv_sheetMap (h : IsConormalFrame K b g N N') (r : ℝ) (x : ℝ × ℂ) :
    fderiv ℝ (sheetMap K b g N N' r) (0, x) (1, 0) = (r • N x.1, 0) := by
  have h1 := ((contDiff_sheetMap h r).differentiable (by simp) (0, x)).hasFDerivAt.hasLineDerivAt
    (1, 0)
  refine HasDerivAt.unique (F := Phase) h1 ?_
  have h2 := ((hasDerivAt_shift r).smul_const (N x.1)).const_add (K 0 x.1)
  have h3 := ((((hasDerivAt_pow 2 (0 : ℝ)).const_add (b x.1)).div_const
    (‖deriv (K 0) x.1‖ ^ 2)).smul_const (deriv (K 0) x.1)).const_add
      ((g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.im) • N' x.1)
  have h4 := h2.prodMk h3
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_div, zero_smul] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [sheetMap, conormalPoint_apply h]

/-- **A sheet** in the direction `r • N`, as a map to the flat part. -/
theorem exists_sheet {i : thickening Annulus.region → flatPart R h₀}
    (h : IsConormalFrame K b g N N') (hh : 0 < h₀) {M δ r : ℝ} (hM : ∀ t, ‖K 0 t‖ ≤ M)
    (hr : M + |r| < R) (hrδ : |r| < δ)
    (hδ : ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ →
      tubeBase K N N' q = tubeBase K N N' q' → q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi))
    (hb : ∀ q ∈ knotConormal K b, 4 * h₀ ≤ ‖q.2‖)
    (hi : ∀ m, (i m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)) :
    ∃ f : wall (thickening Annulus.region) → flatPart R h₀, ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ f ∧
      (IsProperMap fun p => (f p : Phase)) ∧ (∀ p, (f p : Phase) = conormalSheet K b g N N' r 0 p) ∧
      (∀ p, ‖(f p : Phase).1‖ ≤ M + |r| ∧ 4 * h₀ ≤ ‖(f p : Phase).2‖) ∧
      (∀ m, f (wallEdge _ m) = i m) ∧ (r ≠ 0 → ∀ p, f p ∈ range i → p.1.1 0 = 0) ∧
      ∀ m, (show Phase from mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase) f (wallEdge _ m)
        (EuclideanSpace.single 0 1)) = (r • N (torusCoord 0 m).1, 0) := by
  obtain ⟨G, hG⟩ : ∃ G, G = sheetMap K b g N N' r := ⟨_, rfl⟩
  have hG1 (q : ℝ × ℝ × ℂ) : ‖(G q).1‖ ≤ M + |r| := by
    rw [hG, sheetMap, conormalPoint_apply h]
    refine (norm_add_le _ _).trans (add_le_add (hM _) ?_)
    rw [norm_smul, show ‖N q.2.1‖ = 1 from (h.orthonormal _).1 0, mul_one]
    exact abs_displacement_le r q.1
  have hG2 (q : ℝ × ℝ × ℂ) : 4 * h₀ ≤ ‖(G q).2‖ := by
    obtain ⟨t, θ, v⟩ := q
    obtain ⟨h1, h2⟩ := h.inner_deriv θ
    have h3 := norm_pos_iff.2 (K.deriv_ne_zero 0 θ)
    have h4 := (h.shift_pos θ).1
    refine (hb (K 0 θ, (g θ * v.re) • N θ + (g θ * v.im) • N' θ +
      (b θ / ‖deriv (K 0) θ‖ ^ 2) • deriv (K 0) θ) ⟨θ, rfl, ?_⟩).trans ?_
    · simp [inner_add_left, real_inner_smul_left, h1, h2, h3.ne']
    · rw [hG, sheetMap, conormalPoint_apply h, ← pow_le_pow_iff_left₀ (norm_nonneg _)
        (norm_nonneg _) two_ne_zero, norm_sq_covector h, norm_sq_covector h]
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg t)
  have he : IsSmoothEmbedding 𝓘(ℝ, Phase) 𝓘(ℝ, Phase) ∞ (Subtype.val : flatPart R h₀ → Phase) :=
    .of_opens _
  obtain ⟨f, hf, hfG, hfd⟩ := exists_wallMap he (G := G) (hG ▸ contDiff_sheetMap h r)
    (fun q => hG ▸ sheetMap_add h r q)
    fun q => ⟨⟨G q, (hG1 q).trans_lt hr, (by linarith : h₀ < 4 * h₀).trans_le (hG2 q)⟩, rfl⟩
  have hfc (p) : (f p : Phase) = G (p.1.1 0, torusCoord 0 (edgeInv p.1)) :=
    hfG p _ (congrArg Subtype.val (torusPoint_torusCoord 0 ⟨_, p.2⟩)).symm
  have h0 (m : thickening Annulus.region) :
      edgeInv (wallEdge _ m).1 = torusPoint (torusCoord 0 (m : EuclideanSpace ℝ (Fin 3))) :=
    (edgeInv_edge _).trans (congrArg Subtype.val (torusPoint_torusCoord 0 m)).symm
  have h00 (m : thickening Annulus.region) : (wallEdge _ m).1.1 0 = 0 :=
    congrFun (edgeLinear_apply _) 0
  refine ⟨f, hf, ?_, fun p => (hfc p).trans (hG ▸ rfl), fun p => ?_, fun m => Subtype.ext ?_,
    fun hr0 p => ?_, fun m => ?_⟩
  · -- The covectors grow with the coordinates.
    have hd : Continuous (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.continuous
    have hdp : (deriv (K 0)).Periodic (2 * Real.pi) := fun t => by
      rw [← deriv_comp_add_const, funext (K.periodic 0)]
    obtain ⟨M', hM'⟩ := (hdp.compact_of_continuous (by positivity) hd).isBounded.exists_norm_le
    obtain ⟨_, ⟨t₀, rfl⟩, h1⟩ := (h.periodic_shift.2.compact_of_continuous (by positivity)
      h.contDiff_shift.2.continuous).exists_isMinOn (range_nonempty g) continuousOn_id
    have h2 := (h.shift_pos t₀).2
    refine isProperMap_wall (e := id) (continuous_subtype_val.comp hf.continuous) .id fun ρ =>
      ⟨1 + |ρ| * M' + |ρ| / g t₀, fun p x hx hρ => ?_⟩
    have h3 : ‖(G (p.1.1 0, x)).2‖ ≤ |ρ| := by
      rw [← hfG p x hx]
      exact (norm_snd_le _).trans (hρ.trans (le_abs_self ρ))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [hG, sheetMap, conormalPoint_apply h, norm_sq_covector h] at h4
    have h5 := norm_pos_iff.2 (K.deriv_ne_zero 0 x.1)
    have h6 : ‖deriv (K 0) x.1‖ ≤ M' := hM' _ (mem_range_self _)
    have h7 : g t₀ ≤ g x.1 := h1 (mem_range_self _)
    have h8 := (h.shift_pos x.1).1
    have h9 : 0 ≤ |ρ| * M' := mul_nonneg (abs_nonneg _) (h5.le.trans h6)
    have h10 : 0 ≤ |ρ| / g t₀ := div_nonneg (abs_nonneg _) h2.le
    constructor
    · have h11 : (b x.1 + p.1.1 0 ^ 2) / ‖deriv (K 0) x.1‖ ≤ |ρ| :=
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (g x.1 * x.2.re), sq_nonneg (g x.1 * x.2.im)])
          (abs_nonneg ρ) |>.2
      rw [div_le_iff₀ h5] at h11
      nlinarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg ρ), sq_nonneg (p.1.1 0 - 1)]
    · have h11 : g x.1 * ‖x.2‖ ≤ |ρ| := abs_le_of_sq_le_sq' (by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg ((b x.1 + p.1.1 0 ^ 2) / ‖deriv (K 0) x.1‖)]) (abs_nonneg ρ) |>.2
      have h12 : ‖x.2‖ ≤ |ρ| / g t₀ := (le_div_iff₀' h2).2
        ((mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans h11)
      linarith
  · rw [hfc]
    exact ⟨hG1 _, hG2 _⟩
  · rw [hfG _ _ (h0 m), hi, h00, hG]
    simp [sheetMap]
  · rintro ⟨m, hm⟩
    set c := r * p.1.1 0 / √(1 + p.1.1 0 ^ 2)
    set θ := (torusCoord 0 (edgeInv p.1)).1
    have h1 : ‖![c, 0]‖ < δ := (pi_norm_lt_iff ((abs_nonneg r).trans_lt hrδ)).2
      (Fin.forall_fin_two.2 ⟨(abs_displacement_le r _).trans_lt hrδ, by
        simpa using (abs_nonneg r).trans_lt hrδ⟩)
    have h2 := congrArg Prod.fst ((hfc p).symm.trans ((congrArg Subtype.val hm).symm.trans (hi m)))
    rw [hG, sheetMap, conormalPoint_apply h, conormalPoint_apply h] at h2
    have h3 := (hδ (θ, ![c, 0]) ((torusCoord 0 m).1, 0) h1 (by
      simpa using (abs_nonneg r).trans_lt hrδ) (by simpa [tubeBase] using h2)).1
    have h4 : c = 0 := congrFun h3 0
    have h5 : √(1 + p.1.1 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simpa [c, hr0, h5] using h4
  · have h1 := hfd (torusCoord 0 m)
    rw [torusPoint_torusCoord, mfderiv_opens_subtype_val, hG, fderiv_sheetMap h] at h1
    exact h1

/-- The derivative of the shifted conormal along the vertical field. -/
private theorem mfderiv_vertical {i : thickening Annulus.region → flatPart R h₀}
    (h : IsConormalFrame K b g N N')
    (hi : ∀ m, (i m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m))
    (m : thickening Annulus.region) : (show Phase from mfderiv (𝓡 3) 𝓘(ℝ, Phase) i m vertical) =
      (0, g (torusCoord 0 m).1 • N (torusCoord 0 m).1) := by
  have h0 (x : ℝ × ℂ) : sheetMap K b g N N' 0 (0, x) = conormalPoint K b g N N' 0 0 0 x := by
    simp [sheetMap]
  have h1 := (contMDiff_of_torusPoint (e := Subtype.val) (.of_opens _)
    (contDiff_conormalPoint_zero h) fun x => (hi _).trans ((h0 _).symm.trans
      ((apply_eq_of_periodic (sheetMap_add h 0) 0
        (torusPoint_torusCoord 0 (torusPoint x)).symm).trans (h0 x)))).2 (torusCoord 0 m)
  obtain ⟨Z, hZ⟩ := fderiv_conormalPoint_zero h (torusCoord 0 m)
  rw [torusPoint_torusCoord, mfderiv_opens_subtype_val] at h1
  rw [show vertical = EuclideanSpace.single 2 1 by ext j; fin_cases j <;> simp [vertical]]
  exact h1.trans ((hZ (0, 1)).trans (by simp))

/-- **The four-chain** of the two sheets in the directions `r • N` and `-r • N`, for all slopes. -/
theorem exists_isFourChain_conormalSheet {i : thickening Annulus.region → flatPart R h₀}
    (h : IsConormalFrame K b g N N') (hh : 0 < h₀) (hR : ∀ t, ‖K 0 t‖ < R)
    (hb : ∀ q ∈ knotConormal K b, 4 * h₀ ≤ ‖q.2‖)
    (hi : ∀ m, (i m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m))
    {v : ∀ m : thickening Annulus.region, TangentSpace (𝓡 3) m} (hv : ∀ m, v m = vertical) :
    ∃ R₁ < R, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ f f' : wall (thickening Annulus.region) → flatPart R h₀,
      (∀ κ > 0, IsFourChain (slopeField κ) i (thickeningOrientation Annulus.region) v
        ((halfOrientation.restrictOpens (wall _)).sum (halfOrientation.restrictOpens (wall _)))
        (Sum.elim f f') (Sum.map (wallEdge _) (wallEdge _))) ∧
      (IsProperMap fun w => (Sum.elim f f' w).1) ∧
      (∀ w, ‖(Sum.elim f f' w).1.1‖ ≤ R₁ ∧ 4 * h₀ ≤ ‖(Sum.elim f f' w).1.2‖) ∧
      ∀ w, (Sum.elim f f' w).1 =
        Sum.elim (conormalSheet K b g N N' r 0) (conormalSheet K b g N N' (-r) 0) w := by
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).exists_isMaxOn (range_nonempty (K 0)) continuous_norm.continuousOn
  have hM (t : ℝ) : ‖K 0 t‖ ≤ ‖K 0 t₀‖ := ht₀ (mem_range_self t)
  have hMR := hR t₀
  generalize ‖K 0 t₀‖ = M at hM hMR
  obtain ⟨δ, hδ0, -, hδ⟩ := exists_tube_radius h.toIsSpaceFrame
  refine ⟨(M + R) / 2, by linarith, min δ ((R - M) / 2), lt_min hδ0 (by linarith), fun r hr => ?_⟩
  obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hr.2
  have hr3 : |r| = r := abs_of_pos hr.1
  have hr4 : |-r| = r := (abs_neg r).trans hr3
  obtain ⟨f, hf, hfp, hfc, hfb, hfe, hfi, hfd⟩ := exists_sheet (r := r) h hh hM
    (by rw [hr3]; linarith) (by rwa [hr3]) hδ hb hi
  obtain ⟨f', hf', hfp', hfc', hfb', hfe', hfi', hfd'⟩ := exists_sheet (r := -r) h hh hM
    (by rw [hr4]; linarith) (by rwa [hr4]) hδ hb hi
  refine ⟨f, f', fun κ hκ => ?_, (congrArg IsProperMap (Sum.comp_elim Subtype.val f f')).mpr
    (TopologicalFour.HalfSpaceModels.isProperMap_sumElim hfp hfp'), ?_, Sum.rec hfc hfc'⟩
  · -- the field with the direction `r • N`
    let c (m : thickening Annulus.region) : ℝ := r * (κ * ‖(i m : Phase).2‖) / g (torusCoord 0 m).1
    have hy (m) : 0 < ‖(i m : Phase).2‖ := hh.trans (i m).2.2
    have hg (m : thickening Annulus.region) := (h.shift_pos (torusCoord 0 m).1).2
    have hc (m) : 0 < c m := div_pos (mul_pos hr.1 (mul_pos hκ (hy m))) (hg m)
    have hd (m) : turnedField (slopeField κ) i (fun m => c m • v m) m =
        (r • N (torusCoord 0 m).1, 0) := by
      have h1 : turnedField (slopeField κ) i v m = slopeStructure (κ * ‖(i m : Phase).2‖)
          (0, g (torusCoord 0 m).1 • N (torusCoord 0 m).1) :=
        congrArg (slopeStructure (κ * ‖(i m : Phase).2‖))
          ((congrArg _ (hv m)).trans (mfderiv_vertical h hi m))
      rw [turnedField_smul, h1, slopeStructure_apply]
      refine Prod.ext ((smul_smul _ _ _).trans ((smul_smul _ _ _).trans
        (congrArg (· • N (torusCoord 0 m).1) ?_))) (by simp)
      have h2 := hy m
      have h3 := hg m
      simp only [c]
      field_simp
    have h0 : EuclideanSpace.single 0 1 + edgeLinear 0 = .single (0 : Fin 4) (1 : ℝ) := by
      rw [map_zero, add_zero]
    have hp {f : wall (thickening Annulus.region) → flatPart R h₀}
        (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ f) (hfp : IsProperMap fun p => (f p : Phase)) :
        IsProperMap f :=
      isProperMap_of_comp_of_inj hf.continuous continuous_subtype_val hfp Subtype.val_injective
    -- it is smooth
    have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c := by
      have hx (x : ℝ × ℂ) := (torusPoint_torusCoord 0 (torusPoint x)).symm
      have h1 (x) : (i (torusPoint x) : Phase) = conormalPoint K b g N N' 0 0 0 x := by
        have h2 := apply_eq_of_periodic (sheetMap_add h 0) 0 (hx x)
        rw [hi]
        simpa [sheetMap] using h2
      have h2 (x) : g (torusCoord 0 (torusPoint x)).1 = g x.1 :=
        apply_eq_of_periodic (G := fun q => g q.2.1) (fun q => h.periodic_shift.2 q.2.1) 0 (hx x)
      refine (contMDiff_of_torusPoint (e := id) .id (g := fun x =>
        r * (κ * ‖(conormalPoint K b g N N' 0 0 0 x).2‖) / g x.1) ?_
          fun x => by simp [c, h1, h2]).1
      refine (contDiff_const.mul (contDiff_const.mul ((contDiff_conormalPoint_zero h).snd.norm ℝ
        fun x => ?_))).div (h.contDiff_shift.2.comp contDiff_fst) fun x => (h.shift_pos x.1).2.ne'
      rw [← h1]
      exact norm_pos_iff.1 (hy _)
    obtain ⟨σ, -, hJ, hσ, hL, -⟩ := exists_flatForm h hκ hh hi
    obtain rfl : v = upward _ := funext fun m => (hv m).trans (PiLp.ext fun j => by
      fin_cases j <;> rfl)
    have h1 := (isFourChain_sumElim (v := fun m => c m • upward _ m) hJ hσ hL
      (hcs.smul_section (contMDiff_upward _))
      (fun m => smul_ne_zero (hc m).ne' SkeinsOnBranes.Flat.field_ne_zero) hf hf' (hp hf hfp)
      (hp hf' hfp') hfe hfe' (hfi hr.1.ne') (hfi' (neg_ne_zero.2 hr.1.ne'))
      (fun m => ⟨0, (congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase) f (wallEdge _ m)) h0).trans
        ((hfd m).trans (hd m).symm)⟩)
      fun m => ⟨0, (congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase) f' (wallEdge _ m)) h0).trans
        ((hfd' m).trans (by rw [hd, Prod.neg_mk, neg_smul, neg_zero]))⟩).smul
        (hcs.inv₀ fun m => (hc m).ne') fun m => inv_pos.2 (hc m)
    rwa [funext fun m => inv_smul_smul₀ (hc m).ne' (upward _ m)] at h1
  · rintro (p | p)
    · exact ⟨(hfb p).1.trans (by rw [hr3]; linarith), (hfb p).2⟩
    · exact ⟨(hfb' p).1.trans (by rw [hr4]; linarith), (hfb' p).2⟩

end BareCurves
