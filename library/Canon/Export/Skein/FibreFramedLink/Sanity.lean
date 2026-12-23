import Canon.Export.Skein.FibreFramedLink
import Canon.Skein.VerticalFraming
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests of the fibre framing

* A link with its vertical framing is fibre framed; conversely a fibre framed link of a thickened
  surface is isotopic to the link of its cores with its vertical framing
  (`exists_isVerticalFramingOf_isotopicB`).
* The round cylinder is an example.
* A link inside one level of the thickened surface is not fibre framed, and a band whose core
  runs along a fibre is not either.
* The projected cores are smooth closed curves with nonzero velocity.
-/

noncomputable section

namespace Export.FibreFramedLinkSanity

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A linear map from the line is injective when it does not vanish. -/
private theorem injective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {f : ℝ →L[ℝ] V} (hf : f ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => by_contra fun hne => hf ?_
  refine ContinuousLinearMap.ext_ring ?_
  have h1 : x • f 1 = 0 := by rw [← map_smul, smul_eq_mul, mul_one, hx]
  simpa using (smul_eq_zero.1 h1).resolve_left hne

/-- A link with its vertical framing is fibre framed, and its cores make up the link. -/
theorem exists_isFibreFramedOver_of_isVerticalFramingOf
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : Set (F × ℝ)}
    (h : L.IsVerticalFramingOf K) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), IsFibreFramedOver I Prod.fst L b ∧
      (⋃ i, range fun t => b i (t, 0)) = K := by
  obtain ⟨n, γ, g, r, hr, hb, hL, rfl⟩ := h
  refine ⟨n, _, ⟨contMDiff_fst, hb, hL, fun i t => ?_, fun i t => ?_⟩, ?_⟩
  · refine injective_of_ne_zero fun h0 => ?_
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) :=
      contMDiff_fst.comp ((hb.1 i).comp (contMDiff_iff_contDiff.2
        (contDiff_id.prodMk contDiff_const) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          fun t : ℝ => (t, (0 : ℝ))))
    have hg : Differentiable ℝ (g i) := by
      have e : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun t : ℝ => (Skein.verticalBand (γ i) (g i) r (t, 0)).2) :=
        contMDiff_snd.comp ((hb.1 i).comp (contMDiff_iff_contDiff.2
          (contDiff_id.prodMk contDiff_const) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
            fun t : ℝ => (t, (0 : ℝ))))
      simpa using (contMDiff_iff_contDiff.1 e).differentiable (by simp)
    have hinj := hb.2.2.1 i t 0 (by simp)
    rw [Skein.mfderiv_verticalBand r (hγ.mdifferentiableAt (by simp)) (hg _),
      show mfderiv 𝓘(ℝ, ℝ) I (γ i) t = 0 from h0] at hinj
    have hv : ((1 : ℝ), -deriv (g i) t / r) = ((0 : ℝ), (0 : ℝ)) := by
      refine hinj (Prod.ext rfl ?_)
      show deriv (g i) t * 1 + r * (-deriv (g i) t / r) = deriv (g i) t * 0 + r * 0
      field_simp
      ring
    exact one_ne_zero (congrArg Prod.fst hv)
  · exact mfderiv_const (c := γ i t)
  · simp [Skein.verticalBand]

/-- The projected cores of fibre framed bands are smooth closed curves with nonzero velocity. -/
theorem smooth_periodic_immersed {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {G : Type*}
    [TopologicalSpace G] [ChartedSpace H' G] {p : F → G} {n : ℕ} {L : Skein.FramedLink I F}
    {b : Fin n → ℝ × ℝ → F} (h : IsFibreFramedOver J p L b) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (fun t => p (b i (t, 0))) ∧
      Function.Periodic (fun t => p (b i (t, 0))) 1 ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) J (fun s => p (b i (s, 0))) t ≠ 0 := by
  obtain ⟨hp, hb, -, himm, -⟩ := h
  refine ⟨hp.comp ((hb.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))),
    fun t => congrArg p (hb.2.1 i t 0), fun t h0 => ?_⟩
  have := himm i t
  rw [h0] at this
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (this (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)

/-- A map into the thickened surface whose two coordinates have vanishing derivative has vanishing
derivative. -/
private theorem mfderiv_apply_eq_zero {f : ℝ × ℝ → F × ℝ} {q v : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f q)
    (h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun x => (f x).1) q v = 0)
    (h2 : fderiv ℝ (fun x => (f x).2) q v = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f q v = 0 := by
  rw [show f = fun x => ((f x).1, (f x).2) from rfl,
    MDifferentiableAt.mfderiv_prod hf.fst hf.snd, mfderiv_eq_fderiv]
  exact Prod.ext h1 h2

/-- **A fibre framed link of a thickened surface is isotopic to the link of its cores with its
vertical framing.** -/
theorem exists_isVerticalFramingOf_isotopicB [IsManifold I ∞ F] [T2Space F] {n : ℕ}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {b : Fin n → ℝ × ℝ → F × ℝ}
    (h : IsFibreFramedOver I Prod.fst L b) :
    ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      L'.IsVerticalFramingOf (⋃ i, range fun t => b i (t, 0)) ∧ L.IsotopicB L' := by
  obtain ⟨-, hb, hL, himm, hv⟩ := h
  set γ : Fin n → ℝ → F := fun i s => (b i (s, 0)).1
  set g : Fin n → ℝ → ℝ := fun i s => (b i (s, 0)).2
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := fun i =>
    contMDiff_fst.comp ((hb.1 i).comp hline)
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => (b i q).1 := fun i =>
    contMDiff_fst.comp (hb.1 i)
  have hY : ∀ i, ContDiff ℝ ∞ fun q => (b i q).2 := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hb.1 i))
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (hY i).comp (contDiff_id.prodMk contDiff_const)
  have hγp : ∀ i, Function.Periodic (γ i) 1 := fun i t => congrArg Prod.fst (hb.2.1 i t 0)
  have hgp : ∀ i, Function.Periodic (g i) 1 := fun i t => congrArg Prod.snd (hb.2.1 i t 0)
  -- the transverse direction is vertical, the velocity is not
  have hD01 : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, 0) ((0, 1) : ℝ × ℝ) = 0 := by
    intro i s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (s, u)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt
    have h2 := (((hG i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) h1).mfderiv
    exact (DFunLike.congr_fun h2.symm (1 : ℝ)).trans (DFunLike.congr_fun (hv i s) (1 : ℝ))
  have hD10 : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, 0) ((1, 0) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (γ i) s (1 : ℝ) := by
    intro i s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) s
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).hasMFDerivAt
    have h2 := (((hG i).mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1).mfderiv
    exact (DFunLike.congr_fun h2 (1 : ℝ)).symm
  set v : Fin n → ℝ → ℝ := fun i s => fderiv ℝ (fun q => (b i q).2) (s, 0) (0, 1)
  have hv0 : ∀ i s, v i s ≠ 0 := fun i s h0 => by
    have h4 := mfderiv_apply_eq_zero ((hb.1 i).mdifferentiableAt (by simp)) (hD01 i s) h0
    have h5 := hb.2.2.1 i s 0 (by simp) (h4.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h5 : (1 : ℝ) = 0)
  have hvc : ∀ i, Continuous (v i) := fun i =>
    (((hY i).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  -- the sign of the height along each transverse direction
  set σ : Fin n → ℝ := fun i => if 0 < v i 0 then 1 else -1
  have hσv : ∀ i s, 0 < σ i * v i s := by
    intro i s
    have hsame : 0 < v i 0 * v i s := by
      rcases lt_trichotomy (v i 0 * v i s) 0 with hlt | heq | hgt
      · have h0 : (0 : ℝ) ∈ uIcc (v i 0) (v i s) := by
          rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_uIcc_of_ge h2.le h1.le
          · exact mem_uIcc_of_le h1.le h2.le
        obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (hvc i).continuousOn h0
        exact absurd hc (hv0 i c)
      · exact absurd heq (mul_ne_zero (hv0 i 0) (hv0 i s))
      · exact hgt
    simp only [σ]
    split_ifs with hpos
    · simpa using pos_of_mul_pos_right hsame hpos.le
    · have := neg_of_mul_pos_right hsame (le_of_not_gt hpos)
      linarith
  have hσ : ∀ i, |σ i| = 1 ∧ σ i * σ i = 1 := fun i => by
    simp only [σ]
    split_ifs <;> simp
  -- short vertical segments at the cores form bands
  have hgerm : Skein.IsBandGerm (I.prod 𝓘(ℝ, ℝ))
      (fun i => Skein.verticalBand (γ i) (g i) 1) := by
    refine ⟨fun i => Skein.contMDiff_verticalBand (hγ i) (hg i) 1,
      fun i => Skein.verticalBand_add_period (hγp i) (hgp i) 1, fun i s => ?_,
      fun i j s s' he => ?_, fun i s => ?_⟩
    · exact Skein.mfderiv_verticalBand_injective one_ne_zero ((hγ i).mdifferentiableAt (by simp))
        ((hg i).differentiable (by simp) _) fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0)
          ((himm i s) ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm))
    · obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) (by
        simpa [Skein.verticalBand, γ, g] using he)
      exact ⟨hij, hk⟩
    · simpa [Skein.verticalBand, γ, g] using hb.2.2.2.2 i s 0 (by simp)
  obtain ⟨ε, hε, hfam⟩ := Skein.exists_pos_forall_isBandFamily_thinBand
    (Φ := fun _ i => Skein.verticalBand (γ i) (g i) 1)
    (fun i => (Skein.contMDiff_verticalBand (hγ i) (hg i) 1).comp (contMDiff_iff_contDiff.2 contDiff_snd)) fun _ _ => hgerm
  have hw := hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl
  have hthin : Skein.thinBand ε (fun i => Skein.verticalBand (γ i) (g i) 1) =
      fun i => Skein.verticalBand (γ i) (g i) ε := by
    funext i q
    rw [show q = (q.1, q.2) from rfl, Skein.thinBand_apply]
    simp [Skein.verticalBand]
  rw [hthin] at hw
  -- the deformation
  set Φ : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i q =>
    ((b i (q.1, (1 - u) * q.2)).1,
      (1 - u) * ((b i q).2 - g i q.1) + g i q.1 + u * (ε * σ i) * q.2)
  have hΦcore : ∀ u i s, Φ u i (s, 0) = b i (s, 0) := fun u i s => by
    simp [Φ, g]
  have hscale : ∀ u : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (1 - u) * q.2) := fun u =>
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hB : ∀ u i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - u) * ((b i q).2 - g i q.1) + g i q.1 + u * (ε * σ i) * q.2 := fun u i =>
    ((contDiff_const.mul ((hY i).sub ((hg i).comp contDiff_fst))).add
      ((hg i).comp contDiff_fst)).add (contDiff_const.mul contDiff_snd)
  have hΦsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun x : ℝ × ℝ × ℝ => Φ x.1 i x.2 := by
    intro i
    refine ContMDiff.prodMk ((hG i).comp ?_) (contMDiff_iff_contDiff.2 ?_)
    · exact contMDiff_iff_contDiff.2
        (contDiff_snd.fst.prodMk ((contDiff_const.sub contDiff_fst).mul contDiff_snd.snd))
    · exact (((contDiff_const.sub contDiff_fst).mul (((hY i).comp contDiff_snd).sub
        ((hg i).comp contDiff_snd.fst))).add ((hg i).comp contDiff_snd.fst)).add
        ((contDiff_fst.mul contDiff_const).mul contDiff_snd.snd)
  have hΦgerm : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsBandGerm (I.prod 𝓘(ℝ, ℝ)) (Φ u) := by
    intro u hu
    refine ⟨fun i => (hΦsm i).comp (contMDiff_const.prodMk_space contMDiff_id),
      fun i s t => ?_, fun i s => ?_, fun i j s s' he => ?_, fun i s => ?_⟩
    · simp only [Φ, hb.2.1, hgp i s]
    · have hA : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i (q.1, (1 - u) * q.2)).1) (s, 0)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, 0)).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              ((1 - u) • ContinuousLinearMap.snd ℝ ℝ ℝ))) := by
        have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, (1 - u) * q.2))
            (s, 0) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              ((1 - u) • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
          (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (1 - u))).hasMFDerivAt
        have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, (1 - u) * 0)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, 0)) := by
          rw [mul_zero]
          exact ((hG i).mdifferentiableAt (by simp)).hasMFDerivAt
        exact HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (g := fun q => (b i q).1) ((s, 0) : ℝ × ℝ)
          h2 h1
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      obtain ⟨x, y⟩ := q
      rw [show Φ u i = fun q => ((b i (q.1, (1 - u) * q.2)).1,
        (1 - u) * ((b i q).2 - g i q.1) + g i q.1 + u * (ε * σ i) * q.2) from rfl,
        MDifferentiableAt.mfderiv_prod hA.mdifferentiableAt
          ((hB u i).differentiable (by simp) _).mdifferentiableAt,
        mfderiv_eq_fderiv, hA.mfderiv] at hq
      have hq1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b i q).1) (s, 0)
          ((x, (1 - u) * y) : ℝ × ℝ) = 0 := congrArg Prod.fst hq
      have hq2 : fderiv ℝ (fun q : ℝ × ℝ =>
          (1 - u) * ((b i q).2 - g i q.1) + g i q.1 + u * (ε * σ i) * q.2) (s, 0) (x, y) = 0 :=
        congrArg Prod.snd hq
      have hsplit : ((x, (1 - u) * y) : ℝ × ℝ) =
          x • ((1, 0) : ℝ × ℝ) + ((1 - u) * y) • ((0, 1) : ℝ × ℝ) := by simp
      rw [hsplit] at hq1
      erw [map_add, map_smul, map_smul, hD01, hD10, smul_zero, add_zero] at hq1
      have hx : x = 0 := by
        refine (smul_eq_zero.1 hq1).resolve_right fun h1 => ?_
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (himm i s (h1.trans (map_zero _).symm))
      subst hx
      have hY' := ((hY i).differentiable (by simp) (s, 0)).hasFDerivAt
      have hg' := (((hg i).differentiable (by simp) s).hasFDerivAt).comp
        (((s, 0) : ℝ × ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ)))
      have hd := (((hY'.sub hg').const_mul (1 - u)).add hg').add
        (hasFDerivAt_snd.const_mul (u * (ε * σ i)))
      have hq3 := (DFunLike.congr_fun hd.fderiv ((0, y) : ℝ × ℝ)).symm.trans hq2
      have hsm : fderiv ℝ (fun q => (b i q).2) (s, 0) ((0, y) : ℝ × ℝ) = y * v i s := by
        rw [show ((0, y) : ℝ × ℝ) = y • ((0, 1) : ℝ × ℝ) by simp, map_smul, smul_eq_mul]
      simp [hsm] at hq3
      have hfac : σ i * ((1 - u) * v i s + u * (ε * σ i)) ≠ 0 := by
        have h1 : σ i * ((1 - u) * v i s + u * (ε * σ i)) = (1 - u) * (σ i * v i s) + u * ε := by
          linear_combination (u * ε) * (hσ i).2
        rw [h1]
        rcases hu.2.eq_or_lt with h | h
        · subst h
          simpa using hε.ne'
        · have := mul_pos (sub_pos.2 h) (hσv i s)
          have := mul_nonneg hu.1 hε.le
          linarith
      have hy : y * ((1 - u) * v i s + u * (ε * σ i)) = 0 := by linarith
      exact Prod.ext rfl ((mul_eq_zero.1 hy).resolve_right fun h => hfac (by simp [h]))
    · rw [hΦcore, hΦcore] at he
      obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) he
      exact ⟨hij, hk⟩
    · rw [hΦcore]
      exact hb.2.2.2.2 i s 0 (by simp)
  have hΦ0 : Φ 0 = b := by
    funext i q
    simp [Φ]
  have hΦ1 : Φ 1 = fun i => Skein.verticalBand (γ i) (g i) (ε * σ i) := by
    funext i q
    simp [Φ, γ, g, Skein.verticalBand]
  have hflip : ∀ i t, |t| ≤ 1 → |σ i * t| ≤ 1 := fun i t ht => by
    rw [abs_mul, (hσ i).1, one_mul]
    exact ht
  have hval : ∀ i s t, Skein.verticalBand (γ i) (g i) (ε * σ i) (s, t) =
      Skein.verticalBand (γ i) (g i) ε (s, σ i * t) := fun i s t => by
    simp [Skein.verticalBand, mul_assoc]
  have hset : Skein.bandSet (Φ 1) = Skein.bandSet fun i => Skein.verticalBand (γ i) (g i) ε := by
    rw [hΦ1]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, σ i * t, hflip i t ht, (hval i s t).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, σ i * t, hflip i t ht, ?_⟩
      show Skein.verticalBand (γ i) (g i) (ε * σ i) (s, σ i * t) = _
      rw [hval, ← mul_assoc, (hσ i).2, one_mul]
  have hfam1 : Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Φ 1) := by
    rw [hΦ1]
    refine ⟨fun i => Skein.contMDiff_verticalBand (hγ i) (hg i) _,
      fun i => Skein.verticalBand_add_period (hγp i) (hgp i) _, fun i s t _ => ?_,
      fun i j s t s' t' ht ht' he => ?_, fun i s t ht => ?_⟩
    · refine Skein.mfderiv_verticalBand_injective (mul_ne_zero hε.ne' fun h => ?_)
        ((hγ i).mdifferentiableAt (by simp)) ((hg i).differentiable (by simp) _) fun h0 =>
          (one_ne_zero : (1 : ℝ) ≠ 0) ((himm i s) ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm))
      simpa [h] using (hσ i).2
    · simp only [hval] at he
      obtain ⟨rfl, htt, hk⟩ := hw.2.2.2.1 i j s _ s' _ (hflip i t ht) (hflip j t' ht') he
      refine ⟨rfl, mul_left_cancel₀ (fun h => ?_) htt, hk⟩
      simpa [h] using (hσ i).2
    · simp only [hval]
      exact hw.2.2.2.2 i s _ (hflip i t ht)
  refine ⟨Skein.FramedLink.ofSet _ (Skein.bandSet fun i => Skein.verticalBand (γ i) (g i) ε),
    ⟨n, γ, g, ε, hε, hw, Skein.FramedLink.coe_ofSet_bandSet hw, ?_⟩, ?_⟩
  · simp [γ, g]
  · exact Skein.FramedLink.isotopic_of_isBandGerm_family hΦsm hΦgerm (hΦ0 ▸ hb) hfam1
      (hΦ0.symm ▸ hL) ((Skein.FramedLink.coe_ofSet_bandSet hw).trans hset.symm)

/-- **A link inside one level is not fibre framed**: the transverse directions of its bands would
be horizontal and killed by the projection, hence zero. -/
theorem not_isFibreFramedOver_of_level {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : ℝ}
    (hne : (L : Set (F × ℝ)).Nonempty) (hc : ∀ x ∈ (L : Set (F × ℝ)), x.2 = c) {n : ℕ}
    (b : Fin n → ℝ × ℝ → F × ℝ) : ¬ IsFibreFramedOver I Prod.fst L b := by
  rintro ⟨-, hb, hL, -, hv⟩
  obtain ⟨x, hx⟩ := hne
  rw [hL] at hx
  obtain ⟨i, s, t, -, -⟩ := hx
  set δ : ℝ → ℝ × ℝ := fun u => (s, u)
  have hδ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) δ 0 :=
    mdifferentiableAt_iff_differentiableAt.2
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i) (δ 0) :=
    (hb.1 i).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i ∘ δ) 0 := hbd.comp 0 hδ
  have h2 : (fun u => ((b i ∘ δ) u).2) =ᶠ[nhds 0] fun _ => c := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    exact hc _ (by rw [hL]; exact ⟨i, s, u, abs_le.2 ⟨hu.1.le, hu.2.le⟩, rfl⟩)
  have hzero : mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i ∘ δ) 0 = 0 := by
    rw [show (b i ∘ δ) = fun u => (((b i ∘ δ) u).1, ((b i ∘ δ) u).2) from rfl,
      MDifferentiableAt.mfderiv_prod hf.fst hf.snd, h2.mfderiv_eq, mfderiv_const,
      show (mfderiv 𝓘(ℝ, ℝ) I (fun u => ((b i ∘ δ) u).1) 0) = 0 from hv i s]
    ext <;> rfl
  have hδ' : fderiv ℝ δ 0 = (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_const (𝕜 := ℝ) s 0).prodMk (hasFDerivAt_id 0)).fderiv
  rw [mfderiv_comp 0 hbd hδ, mfderiv_eq_fderiv, hδ'] at hzero
  have h3 := DFunLike.congr_fun hzero (1 : ℝ)
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i) (s, 0) ((0 : ℝ), (1 : ℝ)) = 0 := h3
  have h5 := hb.2.2.1 i s 0 (by simp) (h4.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h5 : (1 : ℝ) = 0)

/-- The empty link is fibre framed by the empty family of bands. -/
theorem isFibreFramedOver_empty [IsManifold I ∞ F] [T2Space F]
    (b : Fin 0 → ℝ × ℝ → F × ℝ) :
    IsFibreFramedOver I (Prod.fst : F × ℝ → F)
      (∅ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) b :=
  ⟨contMDiff_fst, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, by ext x; simp [Skein.bandSet],
    fun i => i.elim0, fun i => i.elim0⟩

open Skein.CircleBand in
/-- **An example**: the round cylinder over the unit circle is fibre framed over the plane. -/
theorem exists_isFibreFramedOver_cylinder :
    ∃ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      IsFibreFramedOver 𝓘(ℝ, ℂ) Prod.fst L
        (fun _ : Fin 1 => Skein.verticalBand curve (fun _ => 0) 1) := by
  have hb : Skein.IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => Skein.verticalBand curve (fun _ => 0) 1) :=
    Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => curve) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => contMDiff_iff_contDiff.2 contDiff_curve)
      (fun _ => periodic_curve) (fun _ t => mfderiv_curve_ne_zero t)
      (fun _ t t' h => curve_eq_imp h) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
  exact ⟨Skein.FramedLink.ofSet _ _, contMDiff_fst, hb, Skein.FramedLink.coe_ofSet_bandSet hb,
    fun i t => injective_of_ne_zero (mfderiv_curve_ne_zero t),
    fun i t => mfderiv_const (c := curve t)⟩

open Skein.CircleBand in
/-- **A failure**: the flat annulus around the unit circle, at one height, is not fibre framed
over the plane, whatever bands present it. -/
theorem exists_flat_not_isFibreFramedOver :
    ∃ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} ×ˢ {0} ∧
        ∀ b : Fin 1 → ℝ × ℝ → ℂ × ℝ, ¬ IsFibreFramedOver 𝓘(ℝ, ℂ) Prod.fst L b := by
  have hb := Skein.isBandFamily_tilt isBandFamily_flat 0
  have hc : ((Skein.FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (Skein.bandSet fun i : Fin 1 => Skein.tilt ((fun _ : Fin 1 => flat) i) 0) :
        Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) : Set (ℂ × ℝ)) =
      Skein.bandSet (fun _ : Fin 1 => flat) ×ˢ {0} :=
    (Skein.FramedLink.coe_ofSet_bandSet hb).trans (Skein.bandSet_tilt_zero _)
  refine ⟨_, hc.trans (by rw [bandSet_flat]), fun b => ?_⟩
  refine not_isFibreFramedOver_of_level (c := 0) ?_ (fun p hp => ?_) b
  · rw [hc, bandSet_flat]
    exact ⟨((1 : ℂ), 0), by norm_num, rfl⟩
  · rw [hc] at hp
    exact hp.2

open Skein.CircleBand in
/-- **A core along the fibres is no immersion below**: over the map to a point the round cylinder
is not fibre framed, though every direction lies in the fibre. -/
theorem not_isFibreFramedOver_cylinder_const
    (L : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    ¬ IsFibreFramedOver 𝓘(ℝ, ℂ) (fun _ : ℂ × ℝ => (0 : ℂ)) L
      (fun _ : Fin 1 => Skein.verticalBand curve (fun _ => 0) 1) := by
  rintro ⟨-, -, -, himm, -⟩
  have h := himm 0 0
  rw [show (fun s : ℝ => (fun _ : ℂ × ℝ => (0 : ℂ))
    (Skein.verticalBand curve (fun _ => 0) 1 (s, 0))) = fun _ => (0 : ℂ) from rfl,
    mfderiv_const] at h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (h (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)

end Export.FibreFramedLinkSanity

end
