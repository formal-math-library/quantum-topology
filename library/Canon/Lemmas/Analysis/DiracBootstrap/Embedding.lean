/-
The critical embeddings in dimension four, in local norms.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local embeddings in dimension four

By the inequality of Gagliardo, Nirenberg and Sobolev one derivative in square mean controls the
norm of `L⁴` in dimension four.  Applied to the square of the norm, two derivatives control the
norm of `L⁸`.  With Hölder this gives the product rule that the bootstrap of a quadratic equation
needs: the product of two families bounded to order `k + 1` is bounded to order `k`.

## Main results

* `DiracSystem.exists_integral_pow_four_le`: the inequality for compact support.
* `DiracSystem.IsBddSobolev.isLocBdd_four`, `DiracSystem.IsBddSobolev.isLocBdd_eight`.
* `DiracSystem.IsBddSobolev.bilinear`: the product rule.
* `DiracSystem.isBddSobolev_one_bilinear_of_bound`: products of pointwise bounded families.
-/

open MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F F' G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : Type*} {ι : Type*} [Fintype ι] {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The square of the operator norm is bounded by the squares of the values on a basis. -/
theorem exists_norm_sq_le_sum (b : Module.Basis ι ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : E →L[ℝ] F, ‖A‖ ^ 2 ≤ C * ∑ i, ‖A (b i)‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := b.exists_opNorm_le (F := F)
  refine ⟨C ^ 2 * Fintype.card ι, by positivity, fun A => ?_⟩
  have hM : ∀ i, ‖A (b i)‖ ≤ ∑ j, ‖A (b j)‖ := fun i =>
    Finset.single_le_sum (f := fun j => ‖A (b j)‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h1 := hC (Finset.sum_nonneg fun j _ => norm_nonneg (A (b j))) hM
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖A (b j)‖)
  calc ‖A‖ ^ 2 ≤ (C * ∑ j, ‖A (b j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C ^ 2 * (∑ j, ‖A (b j)‖) ^ 2 := by ring
    _ ≤ C ^ 2 * ((Finset.univ : Finset ι).card * ∑ j, ‖A (b j)‖ ^ 2) := by gcongr
    _ = _ := by rw [Finset.card_univ]; ring

variable (μ) in
/-- In dimension four the fourth powers of a function with compact support are bounded by the
square of the integral of the squares of its first derivatives. -/
theorem exists_integral_pow_four_le (b : Module.Basis ι ℝ E) (hE : finrank ℝ E = 4) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ f : E → F, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, ‖f x‖ ^ 4 ∂μ ≤ S * (∑ i, ∫ x, ‖fderiv ℝ f x (b i)‖ ^ 2 ∂μ) ^ 2 := by
  obtain ⟨C, hC, hA⟩ := exists_norm_sq_le_sum (F := F) b
  set c : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst μ (2 : ℝ)
  refine ⟨(c : ℝ) ^ 4 * C ^ 2, by positivity, fun f hf hs => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hf hs (p := 2) (p' := 4) (by norm_num)
    (by omega) (by rw [hE]; push_cast; norm_num)
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  rw [(hf.continuous.memLp_of_hasCompactSupport hs).eLpNorm_eq_integral_rpow_norm
      (by norm_num) ENNReal.coe_ne_top,
    (hd.memLp_of_hasCompactSupport (hs.fderiv ℝ)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) ENNReal.coe_ne_top,
    ← ENNReal.ofReal_coe_nnreal (p := eLpNormLESNormFDerivOfEqInnerConst μ _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [ENNReal.coe_toReal, NNReal.coe_ofNat, Real.rpow_ofNat] at h
  set X := ∫ x, ‖f x‖ ^ 4 ∂μ
  set Y := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ
  have hX : 0 ≤ X := integral_nonneg fun x => by positivity
  have hY : 0 ≤ Y := integral_nonneg fun x => by positivity
  have hY' : Y ≤ C * ∑ i, ∫ x, ‖fderiv ℝ f x (b i)‖ ^ 2 ∂μ := by
    have hi : ∀ i, Integrable (fun x => ‖fderiv ℝ f x (b i)‖ ^ 2) μ := fun i =>
      ((hd.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hs fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])
    rw [← integral_finsetSum _ fun i _ => hi i, ← integral_const_mul]
    exact integral_mono ((hd.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hs fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]))
      ((integrable_finsetSum _ fun i _ => hi i).const_mul C) fun x => hA _
  calc X = (X ^ ((4 : ℝ)⁻¹)) ^ 4 := by
        rw [← Real.rpow_natCast (X ^ _) 4, ← Real.rpow_mul hX]; norm_num
    _ ≤ (c * Y ^ ((2 : ℝ)⁻¹)) ^ 4 := by gcongr
    _ = (c : ℝ) ^ 4 * Y ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ _) 4, ← Real.rpow_mul hY]; norm_num
    _ ≤ (c : ℝ) ^ 4 * (C * ∑ i, ∫ x, ‖fderiv ℝ f x (b i)‖ ^ 2 ∂μ) ^ 2 := by gcongr
    _ = _ := by ring

variable {b : Module.Basis ι ℝ E}

/-- One derivative in square mean gives boundedness in the norm of `L⁴`. -/
theorem IsBddSobolev.isLocBdd_four (hU : IsOpen U) (hE : finrank ℝ E = 4) {u : α → E → F}
    (hu : IsBddSobolev μ b U 1 u) : IsLocBdd μ 4 U u := by
  refine ⟨fun n => (hu.contDiffOn n).continuousOn, fun K hK hKU => ?_⟩
  obtain ⟨S, hS, hle⟩ := exists_integral_pow_four_le (F := F) μ b hE
  obtain ⟨χ, hχ, hχs, hχU, -, W, -, hKW, hW1⟩ := exists_cutoff hK hU hKU
  have hz : IsBddSobolev μ b U 1 fun n x => χ x • u n x :=
    (hu.clm_apply hU (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.contDiffOn.smul contDiffOn_const)).congr hU fun n x _ => by simp
  choose D hD using fun i => (hz.deriv i).isLocBdd.2 (tsupport χ) hχs hχU
  refine ⟨S * (∑ i, D i) ^ 2, fun n => ?_⟩
  have hsm : ContDiff ℝ ∞ fun x => χ x • u n x :=
    contDiff_smul_of_contDiffOn hU hχ hχU (hu.contDiffOn n)
  have hss : HasCompactSupport fun x => χ x • u n x := hχs.smul_right
  calc ∫ x in K, ‖u n x‖ ^ 4 ∂μ = ∫ x in K, ‖χ x • u n x‖ ^ 4 ∂μ :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by simp [hW1 x (hKW hx)]
    _ ≤ ∫ x, ‖χ x • u n x‖ ^ 4 ∂μ :=
        setIntegral_le_integral ((hsm.continuous.norm.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hss fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport (f := fun y => χ y • u n y) hx]))
          (ae_of_all _ fun x => by positivity)
    _ ≤ S * (∑ i, ∫ x, ‖fderiv ℝ (fun y => χ y • u n y) x (b i)‖ ^ 2 ∂μ) ^ 2 :=
        hle _ (hsm.of_le (by simp)) hss
    _ ≤ S * (∑ i, D i) ^ 2 := by
        gcongr with i
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [fderiv_of_notMem_tsupport ℝ fun h => hx (tsupport_smul_subset_left χ (u n) h)]
          simp]
        exact hD i n

/-- Two derivatives in square mean give boundedness in the norm of `L⁸`. -/
theorem IsBddSobolev.isLocBdd_eight (hU : IsOpen U) (hE : finrank ℝ E = 4) {u : α → E → F}
    (hu : IsBddSobolev μ b U 2 u) : IsLocBdd μ 8 U u := by
  have hu4 := hu.of_succ.isLocBdd_four hU hE
  have hd4 := fun i => (hu.deriv i).isLocBdd_four hU hE
  have hsq : IsBddSobolev μ b U 1 fun n x => ⟪u n x, u n x⟫ := by
    refine ⟨⟨fun n => (hu.contDiffOn n).inner ℝ (hu.contDiffOn n), ?_⟩,
      fun i => ⟨fun n => contDiffOn_fderiv_apply hU
        ((hu.contDiffOn n).inner ℝ (hu.contDiffOn n)) _, ?_⟩⟩
    · exact hu4.bilinear hu4 (b := fun _ => innerSL ℝ) continuousOn_const
    · refine IsLocBdd.congr ?_ fun n x hx => (fderiv_inner_apply ℝ
        (((hu.contDiffOn n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))
        (((hu.contDiffOn n).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))
        (b i)).symm
      exact (hu4.bilinear (hd4 i) (b := fun _ => innerSL ℝ) continuousOn_const).add
        ((hd4 i).bilinear hu4 (b := fun _ => innerSL ℝ) continuousOn_const)
  refine ⟨fun n => (hu.contDiffOn n).continuousOn, fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := (hsq.isLocBdd_four hU hE).2 K hK hKU
  refine ⟨C, fun n => le_of_eq_of_le ?_ (hC n)⟩
  congr 1
  ext x
  dsimp only
  rw [real_inner_self_eq_norm_sq, norm_pow, norm_norm]
  ring

/-- In dimension four the product of two families bounded to order `k + 1` is bounded to order
`k`. -/
theorem IsBddSobolev.bilinear (hU : IsOpen U) (hE : finrank ℝ E = 4) {k : ℕ}
    {u : α → E → F} {w : α → E → F'} (hu : IsBddSobolev μ b U (k + 1) u)
    (hw : IsBddSobolev μ b U (k + 1) w) {B : E → F →L[ℝ] F' →L[ℝ] G}
    (hB : ContDiffOn ℝ ∞ B U) : IsBddSobolev μ b U k fun n x => B x (u n x) (w n x) := by
  induction k generalizing u w B with
  | zero =>
    exact ⟨fun n => (hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n),
      (hu.isLocBdd_four hU hE).bilinear (hw.isLocBdd_four hU hE) hB.continuousOn⟩
  | succ k ih =>
    refine ⟨⟨fun n => (hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n),
      ((hu.mono (by omega)).isLocBdd_four hU hE).bilinear ((hw.mono (by omega)).isLocBdd_four hU hE)
        hB.continuousOn⟩, fun i => ?_⟩
    refine (((ih hu.of_succ hw.of_succ (contDiffOn_fderiv_apply hU hB (b i))).add hU
      (ih (hu.deriv i) hw.of_succ hB)).add hU (ih hu.of_succ (hw.deriv i) hB)).congr hU
      fun n x hx => ?_
    rw [fderiv_clm_apply_on hU (hB.clm_apply (hu.contDiffOn n)) (hw.contDiffOn n) hx,
      fderiv_clm_apply_on hU hB (hu.contDiffOn n) hx]
    simp [add_assoc]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Fintype ι] in
/-- The product of two pointwise bounded families with one derivative in square mean has one
derivative in square mean. -/
theorem isBddSobolev_one_bilinear_of_bound [IsFiniteMeasureOnCompacts μ] (hU : IsOpen U)
    {u : α → E → F} {w : α → E → F'} (hu : IsBddSobolev μ b U 1 u) (hw : IsBddSobolev μ b U 1 w)
    (hub : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖u n x‖ ≤ M)
    (hwb : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖w n x‖ ≤ M)
    {B : E → F →L[ℝ] F' →L[ℝ] G} (hB : ContDiffOn ℝ ∞ B U) :
    IsBddSobolev μ b U 1 fun n x => B x (u n x) (w n x) := by
  have hsm := fun n => (hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n)
  have hbd : ∀ {A : E → F →L[ℝ] F' →L[ℝ] G}, ContinuousOn A U →
      IsLocBdd μ 2 U fun n x => A x (u n x) (w n x) := fun {A} hA => by
    refine hw.isLocBdd.of_norm_le
      (fun n => (hA.clm_apply (hu.contDiffOn n).continuousOn).clm_apply
        (hw.contDiffOn n).continuousOn) fun K hK hKU => ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G) (hA.mono hKU)
    obtain ⟨N, hN⟩ := hub K hK hKU
    refine ⟨M * N, fun n x hx => ((A x).le_opNorm₂ _ _).trans ?_⟩
    gcongr
    · exact (norm_nonneg _).trans (hM x hx)
    · exact hM x hx
    · exact hN n x hx
  refine ⟨⟨hsm, hbd hB.continuousOn⟩, fun i => ⟨fun n => contDiffOn_fderiv_apply hU (hsm n) _,
    ((hbd (contDiffOn_fderiv_apply hU hB (b i)).continuousOn).add ?_).congr fun n x hx => by
      rw [fderiv_clm_apply_on hU (hB.clm_apply (hu.contDiffOn n)) (hw.contDiffOn n) hx,
        fderiv_clm_apply_on hU hB (hu.contDiffOn n) hx, add_apply, add_assoc]⟩⟩
  have h1 : IsLocBdd μ 2 U fun n x => B x (fderiv ℝ (u n) x (b i)) (w n x) := by
    refine (hu.deriv i).isLocBdd.of_norm_le (fun n => (hB.continuousOn.clm_apply
      ((hu.deriv i).contDiffOn n).continuousOn).clm_apply (hw.contDiffOn n).continuousOn)
      fun K hK hKU => ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G)
      (hB.continuousOn.mono hKU)
    obtain ⟨N, hN⟩ := hwb K hK hKU
    refine ⟨M * N, fun n x hx => ((B x).le_opNorm₂ _ _).trans ?_⟩
    have hM0 := (norm_nonneg _).trans (hM x hx)
    calc ‖B x‖ * ‖fderiv ℝ (u n) x (b i)‖ * ‖w n x‖ ≤ M * ‖fderiv ℝ (u n) x (b i)‖ * N := by
          gcongr
          · exact hM x hx
          · exact hN n x hx
      _ = _ := by ring
  have h2 : IsLocBdd μ 2 U fun n x => B x (u n x) (fderiv ℝ (w n) x (b i)) := by
    refine (hw.deriv i).isLocBdd.of_norm_le (fun n => (hB.continuousOn.clm_apply
      (hu.contDiffOn n).continuousOn).clm_apply ((hw.deriv i).contDiffOn n).continuousOn)
      fun K hK hKU => ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G)
      (hB.continuousOn.mono hKU)
    obtain ⟨N, hN⟩ := hub K hK hKU
    refine ⟨M * N, fun n x hx => ((B x).le_opNorm₂ _ _).trans ?_⟩
    gcongr
    · exact (norm_nonneg _).trans (hM x hx)
    · exact hM x hx
    · exact hN n x hx
  exact h1.add h2

end DiracSystem
