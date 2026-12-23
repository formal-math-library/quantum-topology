/-
The circles of a dot configuration: tubes, isotopy to the trivial link, surgery, reflection.
-/
import Canon.Bridge.Proofs.Kirby.HollowBoundary
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Knot.CoaxialCircles

/-!
# The circles of a dot configuration

The circles `{w = c i}` of the 3-sphere, for points `c i` of the open unit disc, form a trivial
link, and for a dot configuration they have tubes whose solid tori are `{‖w - c i‖ ≤ ε}`.  Surgery
on this link with framings zero gives the boundary of the hollow ball, with either orientation.

## Main results

* `Kirby.exists_dotCircles_tube`
* `Kirby.isotopicB_toSphere_of_dotCircles`
* `Kirby.sphereLinkingNumber_eq_zero_of_dotCircles`
* `Kirby.exists_homeomorph_hollowSphere`
* `Kirby.IsSurgery.neg_of_dotCircles`
-/

open scoped Manifold ContDiff
open Set Metric Topology Filter

noncomputable section

namespace Kirby

section Squeeze

variable {R : ℝ}

/-- The plane pressed into the disc of radius `R`, fixing the unit circle. -/
private def squeeze (R : ℝ) (b : ℂ) : ℂ := (R / √(R ^ 2 - 1 + ‖b‖ ^ 2)) • b

/-- The inverse of `squeeze R` on the disc of radius `R`. -/
private def unsqueeze (R : ℝ) (y : ℂ) : ℂ := (√(R ^ 2 - 1) / √(R ^ 2 - ‖y‖ ^ 2)) • y

private theorem squeeze_den_pos (hR : 1 < R) (b : ℂ) : 0 < R ^ 2 - 1 + ‖b‖ ^ 2 := by
  nlinarith [sq_nonneg ‖b‖]

private theorem norm_squeeze_sq (hR : 1 < R) (b : ℂ) :
    ‖squeeze R b‖ ^ 2 = R ^ 2 * ‖b‖ ^ 2 / (R ^ 2 - 1 + ‖b‖ ^ 2) := by
  rw [squeeze, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt (squeeze_den_pos hR b).le, div_mul_eq_mul_div]

private theorem norm_squeeze_lt (hR : 1 < R) (b : ℂ) : ‖squeeze R b‖ < R := by
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [norm_squeeze_sq hR, div_lt_iff₀ (squeeze_den_pos hR b)]
  exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

private theorem norm_squeeze_le_one_iff (hR : 1 < R) (b : ℂ) :
    ‖squeeze R b‖ ≤ 1 ↔ ‖b‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_squeeze_sq hR, div_le_one (squeeze_den_pos hR b),
    ← sq_le_one_iff₀ (norm_nonneg b)]
  have h : (0 : ℝ) < R ^ 2 - 1 := by nlinarith
  constructor <;> intro _ <;> nlinarith

private theorem unsqueeze_squeeze (hR : 1 < R) (b : ℂ) : unsqueeze R (squeeze R b) = b := by
  have h := squeeze_den_pos hR b
  have e : R ^ 2 - ‖squeeze R b‖ ^ 2 = R ^ 2 * (R ^ 2 - 1) / (R ^ 2 - 1 + ‖b‖ ^ 2) := by
    rw [norm_squeeze_sq hR]
    field_simp
    ring
  rw [unsqueeze, e, squeeze, smul_smul,
    Real.sqrt_div (mul_nonneg (sq_nonneg R) (by nlinarith)),
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
  have hs : √(R ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hs' := (Real.sqrt_pos.2 h).ne'
  have hR0 : R ≠ 0 := by linarith
  convert one_smul ℝ b using 2
  field_simp

private theorem squeeze_unsqueeze (hR : 1 < R) {y : ℂ} (hy : ‖y‖ < R) :
    squeeze R (unsqueeze R y) = y := by
  have h : 0 < R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  have e : R ^ 2 - 1 + ‖unsqueeze R y‖ ^ 2 = R ^ 2 * (R ^ 2 - 1) / (R ^ 2 - ‖y‖ ^ 2) := by
    rw [unsqueeze, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt h1.le,
      Real.sq_sqrt h.le]
    field_simp
    ring
  rw [squeeze, e, unsqueeze, smul_smul, Real.sqrt_div (mul_nonneg (sq_nonneg R) h1.le),
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
  have hs := (Real.sqrt_pos.2 h).ne'
  have hs' := (Real.sqrt_pos.2 h1).ne'
  have hR0 : R ≠ 0 := by linarith
  convert one_smul ℝ y using 2
  field_simp

private theorem contDiff_squeeze (hR : 1 < R) : ContDiff ℝ ∞ (squeeze R) :=
  (contDiff_const.div ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    fun b => (squeeze_den_pos hR b).ne')
      fun b => (Real.sqrt_pos.2 (squeeze_den_pos hR b)).ne').smul contDiff_id

private theorem differentiableAt_unsqueeze {y : ℂ} (hy : ‖y‖ < R) :
    DifferentiableAt ℝ (unsqueeze R) y := by
  have h : 0 < R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  exact ((contDiffAt_const.div ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt h.ne')
    (Real.sqrt_pos.2 h).ne').smul contDiffAt_id).differentiableAt (n := 1) one_ne_zero

end Squeeze

variable {n : ℕ} {c : Fin n → ℂ} {ε : ℝ}

/-- The circles of a dot configuration form a link, with a tube whose solid tori are the closed
neighbourhoods `{‖w - c i‖ ≤ ε}` and whose parallels are circles `{w = const}`. -/
theorem exists_dotCircles_tube (hc : IsDotConfiguration (range c) ε)
    (hinj : Function.Injective c) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      (∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) =
        overDisc ((Circle.exp t : ℂ), c i)) ∧
      (∀ i, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε}) ∧
      ∀ i b, ∃ w : ℂ, ‖w‖ < 1 ∧
        ∀ t, (T i (t, b) : EuclideanSpace ℝ (Fin 4)) = overDisc ((Circle.exp t : ℂ), w) := by
  obtain ⟨-, hε, hlt, hsep⟩ := hc
  obtain ⟨R, ⟨hR1, hR2⟩, hR : 1 < R⟩ :
      ∃ R, ((∀ i, ‖c i‖ + ε * R < 1) ∧ ∀ i j, i ≠ j → 2 * ε * R < ‖c i - c j‖) ∧ 1 < R := by
    have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), ∀ i, ‖c i‖ + ε * R < 1 := eventually_all.2 fun i =>
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt_const
        (by simpa using hlt _ (mem_range_self i))
    have h2 : ∀ᶠ R in 𝓝 (1 : ℝ), ∀ i j, i ≠ j → 2 * ε * R < ‖c i - c j‖ :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        have h := hsep _ (mem_range_self i) _ (mem_range_self j) fun h => hij (hinj h)
        exact ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
          (by simpa using h)).mono fun _ h _ => h
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  -- the tori in `ℂ × ℂ`, and in space
  set w : Fin n → ℂ → ℂ := fun i b => c i + ε • squeeze R b with hw
  have hwd : ∀ i b, ‖w i b - c i‖ = ε * ‖squeeze R b‖ := fun i b => by
    simp [hw, abs_of_pos hε]
  have hw1 : ∀ i b, ‖w i b‖ < 1 := fun i b => by
    have := norm_le_norm_add_norm_sub' (w i b) (c i)
    have := mul_lt_mul_of_pos_left (norm_squeeze_lt hR b) hε
    linarith [hR1 i, hwd i b]
  have hwu : ∀ i (b : ℂ), unsqueeze R (ε⁻¹ • (w i b - c i)) = b := fun i b => by
    simp [hw, hε.ne', unsqueeze_squeeze hR]
  set F : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun i p => overDisc (Complex.exp (p.1 * Complex.I), w i p.2) with hF
  have hFs : ∀ i, ContDiff ℝ ∞ (F i) := fun i => contDiff_iff_contDiffAt.2 fun p => by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Complex.exp (p.1 * Complex.I), w i p.2) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.prodMk
        (contDiff_const.add (((contDiff_squeeze hR).comp contDiff_snd).const_smul ε))
    exact ContDiffAt.comp (g := overDisc) p
      (contDiffAt_overDisc (q := (Complex.exp (p.1 * Complex.I), w i p.2)) (hw1 i p.2)) h.contDiffAt
  have hFm : ∀ i p, F i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i p =>
    mem_sphere_zero_iff_norm.2 <| by
      change ‖overDisc (_, w i p.2)‖ = 1
      rw [← Circle.coe_exp]
      exact norm_overDisc_circle _ (hw1 i p.2).le
  have hFd : ∀ i p, Function.Injective (fderiv ℝ (F i) p) := fun i p => by
    -- a left inverse, up to the exponential
    set Ψ : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun y =>
      ((√(1 - ‖secondCoord y‖ ^ 2))⁻¹ • firstCoord y,
        unsqueeze R (ε⁻¹ • (secondCoord y - c i))) with hΨ
    have hΨF : Ψ ∘ F i = fun p : ℝ × ℂ => (Complex.exp (p.1 * Complex.I), p.2) := funext fun q => by
      have hs : √(1 - ‖w i q.2‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by nlinarith [hw1 i q.2, norm_nonneg (w i q.2)])).ne'
      simp only [hΨ, hF, Function.comp_apply, secondCoord_overDisc, firstCoord_overDisc, hwu]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs]
      simp
    have h4 : ∀ k : Fin 4, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y k :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hfc : ContDiff ℝ ∞ firstCoord :=
      Complex.equivRealProdCLM.symm.contDiff.comp ((h4 0).prodMk (h4 1))
    have hsc : ContDiff ℝ ∞ secondCoord :=
      Complex.equivRealProdCLM.symm.contDiff.comp ((h4 2).prodMk (h4 3))
    have hΨd : DifferentiableAt ℝ Ψ (F i p) := by
      have hpos : 0 < 1 - ‖secondCoord (F i p)‖ ^ 2 := by
        rw [hF, secondCoord_overDisc]
        nlinarith [hw1 i p.2, norm_nonneg (w i p.2)]
      have hy : ‖ε⁻¹ • (secondCoord (F i p) - c i)‖ < R := by
        rw [hF, secondCoord_overDisc, norm_smul, hwd, norm_inv, Real.norm_of_nonneg hε.le,
          inv_mul_cancel_left₀ hε.ne']
        exact norm_squeeze_lt hR _
      refine DifferentiableAt.prodMk (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp))
        ((differentiableAt_unsqueeze hy).comp (f := fun y => ε⁻¹ • (secondCoord y - c i)) _
          (((hsc.differentiable (by simp) _).sub_const (c i)).const_smul ε⁻¹))
      exact (((contDiffAt_const.sub (hsc.contDiffAt.norm_sq ℝ)).sqrt hpos.ne').inv
        (Real.sqrt_pos.2 hpos).ne').smul hfc.contDiffAt
    have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (p.1 * Complex.I) * Complex.I) p.1 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const Complex.I).cexp
    have h := (hΨd.hasFDerivAt.comp p ((hFs i).differentiable (by simp) p).hasFDerivAt)
    rw [hΨF] at h
    have h' := h.unique ((he.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e := congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ × ℂ => A v) h'
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e
    refine Prod.ext ?_ (congrArg Prod.snd e).symm
    have e1 : v.1 • (Complex.exp (p.1 * Complex.I) * Complex.I) = 0 := (congrArg Prod.fst e).symm
    exact (smul_eq_zero.1 e1).resolve_right (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  have hFi : ∀ i j s t b b', F i (s, b) = F j (t, b') →
      i = j ∧ b = b' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t b b' h => by
    have h0 := overDisc_injOn (hw1 i b) h
    have h2 : w i b = w j b' := congrArg Prod.snd h0
    have hij : i = j := by
      by_contra hij
      have h3 : ‖c i - c j‖ ≤ ε * ‖squeeze R b‖ + ε * ‖squeeze R b'‖ := by
        rw [← hwd i b, ← hwd j b', h2, norm_sub_rev (w j b') (c i)]
        exact norm_sub_le_norm_sub_add_norm_sub (c i) (w j b') (c j)
      have := mul_lt_mul_of_pos_left (norm_squeeze_lt hR b) hε
      have := mul_lt_mul_of_pos_left (norm_squeeze_lt hR b') hε
      linarith [hR2 i j hij]
    subst hij
    refine ⟨rfl, by rw [← hwu i b, h2, hwu], ?_⟩
    have h1 : Circle.exp s = Circle.exp t := Circle.ext (by
      simpa only [Circle.coe_exp] using congrArg Prod.fst h0)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨k, by rw [hk]; ring⟩
  set G : Fin n → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i => Set.codRestrict (F i) _ (hFm i) with hG
  have hGs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G i) := fun i =>
    Knot.SphereTube.contMDiff_codRestrict (hFs i) (hFm i)
  have hGd : ∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G i) p) := fun i p =>
    Knot.SphereTube.mfderiv_codRestrict_injective (hFs i) (hFm i) p (hFd i p)
  have hGp : ∀ i t b, G i (t + 2 * Real.pi, b) = G i (t, b) := fun i t b => Subtype.ext <| by
    change overDisc _ = overDisc _
    simp [add_mul, Complex.exp_add]
  let L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    { toFun := fun i t => G i (t, 0)
      contMDiff' := fun i =>
        Knot.Tube.contMDiff_comp_curve (hGs i) contDiff_id contDiff_const
      periodic' := fun i t => hGp i t 0
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hGs i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hGd i _)
      injective' := fun i j s t h => by
        obtain ⟨h1, -, h3⟩ := hFi i j s t 0 0 (congrArg Subtype.val h)
        exact ⟨h1, h3⟩ }
  let T : Knot.Tube L :=
    { toFun := G
      contMDiff' := hGs
      periodic' := hGp
      mfderiv_injective' := hGd
      injective' := fun i j s t b b' h => hFi i j s t b b' (congrArg Subtype.val h)
      core' := fun _ _ => rfl }
  refine ⟨L, T, fun i t => ?_, fun i => ?_, fun i b => ⟨w i b, hw1 i b, fun t => ?_⟩⟩
  · change overDisc _ = _
    simp [hw, squeeze, Circle.coe_exp]
  ext x
  constructor
  · rintro ⟨⟨t, b⟩, ⟨-, hb⟩, rfl⟩
    change ‖w i b - c i‖ ≤ ε
    rw [hwd]
    exact mul_le_of_le_one_right hε.le
      ((norm_squeeze_le_one_iff hR b).2 (mem_closedBall_zero_iff.1 hb))
  · intro hx
    set y := ε⁻¹ • (secondCoord (x : EuclideanSpace ℝ (Fin 4)) - c i) with hy
    have hy1 : ‖y‖ ≤ 1 := by
      rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε, mul_one]
      exact hx
    have hsy : squeeze R (unsqueeze R y) = y := squeeze_unsqueeze hR (by linarith)
    have hwy : w i (unsqueeze R y) = secondCoord (x : EuclideanSpace ℝ (Fin 4)) := by
      simp only [hw, hsy]
      rw [hy, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
    obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq (mem_sphere_zero_iff_norm.1 x.2).le
    have hn : ‖ζ‖ = 1 := by
      refine (norm_overDisc_eq_one_iff (q := (ζ, _)) ?_).1
        ((congrArg norm hζ).trans (mem_sphere_zero_iff_norm.1 x.2))
      rw [← hwy]
      exact hw1 i _
    refine ⟨(Complex.arg ζ, unsqueeze R y), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩,
      Subtype.ext ?_⟩
    · rw [← norm_squeeze_le_one_iff hR, hsy]
      exact hy1
    · change overDisc (_, w i (unsqueeze R y)) = _
      rw [hwy]
      conv_rhs => rw [← hζ]
      congr 2
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I ζ
  · change overDisc _ = _
    simp [Circle.coe_exp]

/-- The circles `{w = c i}` are isotopic to the standard trivial link. -/
theorem isotopicB_toSphere_of_dotCircles (hc : ∀ i, ‖c i‖ < 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = overDisc ((Circle.exp t : ℂ), c i))
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL' : ∀ i t, L' i t = Knot.xyCircle (3 * (i : ℕ)) t) : L.IsotopicB L'.toSphere := by
  set q : Fin n → ℝ := fun i => 1 - (c i).im with hq
  have hq0 : ∀ i, 0 < q i := fun i => by
    have := (Complex.abs_im_le_norm (c i)).trans_lt (hc i)
    simp only [hq]
    linarith [le_abs_self (c i).im]
  set r : Fin n → ℝ := fun i => √(1 - ‖c i‖ ^ 2) with hr
  have hc2 : ∀ i, (0 : ℝ) < 1 - ‖c i‖ ^ 2 := fun i => by nlinarith [hc i, norm_nonneg (c i)]
  have hρ : ∀ i, 0 < r i / q i := fun i => div_pos (Real.sqrt_pos.2 (hc2 i)) (hq0 i)
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    !₂[r i / q i * Real.cos t, r i / q i * Real.sin t, (c i).re / q i] with hγ
  have hst : ∀ i t, Knot.stereoInv (γ i t) = L i t := fun i t => Subtype.ext <| by
    rw [Knot.stereoInv_coe, hL]
    have hn : ‖γ i t‖ ^ 2 + 1 = 2 / q i := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [hγ, Real.norm_eq_abs, sq_abs]
      simp
      have h1 : r i ^ 2 = 1 - ((c i).re ^ 2 + (c i).im ^ 2) := by
        rw [hr, Real.sq_sqrt (hc2 i).le, Complex.sq_norm, Complex.normSq_apply]
        ring
      have h3 : q i = 1 - (c i).im := rfl
      have := (hq0 i).ne'
      field_simp
      linear_combination (r i ^ 2) * Real.cos_sq_add_sin_sq t + h1 + (q i - 1 - (c i).im) * h3
    have hn' : ‖γ i t‖ ^ 2 = 2 / q i - 1 := by linarith
    rw [hn]
    simp only [Knot.stereoVec, hn']
    have := (hq0 i).ne'
    ext k
    fin_cases k <;>
      simp [overDisc, Complex.exp_re, Complex.exp_im, Circle.coe_exp, hγ, hr] <;>
      field_simp
    simp [hq]
    ring
  let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := Knot.Link.ofContDiff γ
    (fun i => contDiff_euclidean.2 fun k => by fin_cases k <;> simp [hγ] <;> fun_prop)
    (fun i t => by simp [hγ])
    (fun i t => by
      have hd : HasDerivAt (γ i) (!₂[r i / q i * -Real.sin t, r i / q i * Real.cos t, 0] :
          EuclideanSpace ℝ (Fin 3)) t := by
        refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
        fin_cases k
        · exact (Real.hasDerivAt_cos t).const_mul _
        · exact (Real.hasDerivAt_sin t).const_mul _
        · exact hasDerivAt_const t _
      rw [hd.deriv]
      intro h0
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0
      have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h0
      simp [(hρ i).ne'] at e1 e2
      simpa [e1, e2] using Real.sin_sq_add_cos_sq t)
    fun i j s t h => L.injective (by rw [← hst, ← hst, h])
  have hK : K.toSphere = L := Knot.Link.ext fun i t => hst i t
  rw [← hK]
  exact (Knot.Link.isotopicB_xyCircle_of_coaxial _ _ hρ (fun _ _ => rfl) hL').toSphere

/-- The circles `{w = c i}` have linking numbers zero. -/
theorem sphereLinkingNumber_eq_zero_of_dotCircles (hc : ∀ i, ‖c i‖ < 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = overDisc ((Circle.exp t : ℂ), c i))
    (i j : Fin n) : L.sphereLinkingNumber i j = 0 := by
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere (k := Knot.unlink n)
    (isotopicB_toSphere_of_dotCircles hc hL fun i t =>
      congrFun (Knot.unlinkCurve_eq_xyCircle i) t), Knot.Link.linkingNumber_unlink]

/-- Surgery on a zero-framed link with such a tube gives the boundary of the hollow ball. -/
theorem exists_homeomorph_hollowSphere
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hc : IsDotConfiguration (range c) ε) (hfr : ∀ i, L.framing i = 0) (T : Knot.Tube L.toLink)
    (hT : ∀ i, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε}) :
    ∃ T' : Knot.Tube L.toLink, (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Nonempty (Trace.surgeredSphere (attachingMap T') ≃ₜ hollowSphere (range c) ε) := by
  let f : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun j => j.elim0⟩
  obtain ⟨T', hlk, ⟨e⟩⟩ := Trace.exists_tube_homeomorph_hollowBoundary (T := T) (d := univ)
    (c := c) (ε := ε) (f := f) (by rwa [image_univ]) (by simp)
    (fun i _ => ⟨hfr i, hT i⟩) fun i hi => absurd (mem_univ i) hi
  rw [image_univ] at e
  refine ⟨T', hlk, ⟨e.trans ?_⟩⟩
  set t := fun j => attachingMap T (f j)
  have hb : ∀ x : Trace t, Trace.ball t (Trace.emptyHomeomorph t x) = x := fun x =>
    (Trace.emptyHomeomorph t).injective (Trace.emptyHomeomorph_ball t _)
  refine
    { toFun := fun x => ⟨(Trace.emptyHomeomorph t x.1).1,
        (Trace.ball_mem_hollowBoundary_iff t _ _ _).1 ((hb x.1).symm ▸ x.2)⟩
      invFun := fun p => ⟨Trace.ball t ⟨p.1, mem_closedBall_zero_iff.2 p.2.1.1⟩,
        (Trace.ball_mem_hollowBoundary_iff t _ _ _).2 p.2⟩
      left_inv := fun x => Subtype.ext (hb x.1)
      right_inv := fun p => Subtype.ext (by simp [Trace.emptyHomeomorph_ball])
      continuous_toFun := (continuous_subtype_val.comp
        ((Trace.emptyHomeomorph t).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((Trace.continuous_ball t).comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

/-- The reflection `(z, w) ↦ (z̄, w)` of `ℝ⁴`. -/
private def conjFirst : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The reflection `(z, w) ↦ (z̄, w)` of the sphere. -/
private def conjFirstDiffeo : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv conjFirst
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjFirst).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjFirst.symm).of_le le_top

/-- A result of surgery on the circles with framings zero is one with the opposite orientation
too: the reflection of `z` reverses each circle and the sphere. -/
theorem IsSurgery.neg_of_dotCircles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] {o : Manifold.Orientation I N}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : ∀ i t, (L.toLink i t : EuclideanSpace ℝ (Fin 4)) =
      overDisc ((Circle.exp t : ℂ), c i))
    (hfr : ∀ i, L.framing i = 0) (h : IsSurgery L N o) : IsSurgery L N (-o) := by
  have hdet : LinearMap.det (conjFirst.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (conjFirst.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        Matrix.diagonal ![1, -1, 1, 1] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [conjFirst]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h,
      Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  refine IsSurgery.of_isotopicB (h.mapDiffeo_of_reverses conjFirstDiffeo
    ((Manifold.reverses_sphereEquiv_iff 3 conjFirst).2 hdet))
    ⟨Equiv.refl _, fun _ => true, Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_),
      fun j => by simp [hfr]⟩
  apply Subtype.ext
  change conjFirst (L.toLink i (-t) : EuclideanSpace ℝ (Fin 4)) =
    (L.toLink i t : EuclideanSpace ℝ (Fin 4))
  rw [hL, hL]
  ext k
  fin_cases k <;>
    simp [conjFirst, overDisc, Circle.coe_exp, Complex.exp_re, Complex.exp_im,
      Complex.normSq_eq_norm_sq]

end Kirby

end
