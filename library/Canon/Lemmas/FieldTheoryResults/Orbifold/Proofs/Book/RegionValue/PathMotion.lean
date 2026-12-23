/-
Paths of the plane as motions of the cube between two levels.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PathFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Recentring

/-!
# Paths of the plane as motions of the cube

Any two places of a path of embeddings of the plane are joined, near a compact set, by a motion
of the cube with compact support that keeps the heights and is the identity outside a band of
heights: at its end it carries the one place to the other at the middle levels of the band.

## Main results

* `FieldTheoryResults.Orbifold.IsPlanePath.exists_motion`: the motion.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- **The motion of a path between two of its times**, near a compact set and between two
levels. -/
theorem IsPlanePath.exists_motion (hP : IsPlanePath U P) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {lo lo' up' up : ℝ} (h₀ : 0 < lo) (h₁ : lo < lo') (h₂ : up' < up) (h₃ : up < 1) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧ S ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ S, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x v, (G t x).2.2 = x.2.2 ∧ (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
      (∀ t (x : ℝ × ℝ × ℝ), x.2.2 ∉ Ioo lo up → G t x = x) ∧
      ∀ᶠ q in 𝓝ˢ K, ∀ T ∈ Icc lo' up',
        G 1 ((P a q).1, (P a q).2, T) = ((P b q).1, (P b q).2, T) := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition t
  set c : ℝ → ℝ := fun t => a + σ t * (b - a)
  have hc : ContDiff ℝ ∞ c :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => by
    obtain ⟨h, h'⟩ := smoothTransition_mem t
    constructor <;> simp only [c, σ] <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hc0 : c 0 = a := by simp [c, σ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hc1 : c 1 = b := by simp [c, σ, Real.smoothTransition.one_of_one_le le_rfl]
  obtain ⟨Q, hQ, hQP⟩ := exists_pathOfFamily hP.isOpen (F := fun t q => P (c t) q)
    (hP.smooth.comp ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨mem_univ _, hz.2⟩)
    (fun t _ => hP.mem _ (hcI t)) (fun t _ => hP.injOn _ (hcI t))
    fun t _ q hq => hP.det_pos _ (hcI t) q hq
  simp only [hc0] at hQ hQP
  have hPa : ∀ q ∈ U, ContinuousAt (P a) q := fun q hq => (hP.contDiffAt a hq).continuousAt
  have hK' : IsCompact (P a '' K) :=
    hK.image_of_continuousOn fun q hq => (hPa q (hKU hq)).continuousWithinAt
  have hKD : P a '' K ⊆ P a '' U := image_mono hKU
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hnear⟩ :=
    Manifold.exists_supportedFamily_extending hK' hQ.isOpen hKD (f := Q) hQ.smooth hQ.zero
      (O := openSquare) (isOpen_Ioo.prod isOpen_Ioo) (V := ∅) isOpen_empty
      (fun _ y hy => hy.1.elim) (fun s hs => (hQ.injOn s hs).mono hKD)
      (fun s hs y hy => by
        have hi : Injective (fderiv ℝ (Q s) y).toLinearMap := by
          rw [← LinearMap.ker_eq_bot]
          by_contra hne
          exact (hQ.det_pos s hs y (hKD hy)).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
        exact ⟨hi, LinearMap.surjective_of_injective hi⟩)
      (fun s hs y hy => Or.inl (hQ.mem s hs y (hKD hy)))
  obtain ⟨hΘs, hΘ0, ⟨Θ', -, hΘi⟩, C, hC, hCO, hCid⟩ := id hΘ
  obtain ⟨χ, hχ, -, hχ1, B, hB, hBI, hB0⟩ :=
    Manifold.exists_contDiff_eq_one_near (E := ℝ) (isCompact_Icc (a := lo') (b := up'))
      (U := Ioo lo up) isOpen_Ioo fun T hT => ⟨h₁.trans_le hT.1, hT.2.trans_lt h₂⟩
  have hG : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => planeLift (Θ (z.1 * χ z.2.2.2)) z.2) := by
    have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => Θ (z.1 * χ z.2.2.2) (z.2.1, z.2.2.1)) :=
      hΘs.comp ((contDiff_fst.mul (hχ.comp contDiff_snd.snd.snd)).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
    exact h.fst.prodMk (h.snd.prodMk contDiff_snd.snd.snd)
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => planeLift (Θ (t * χ x.2.2)) x
  set S : Set (ℝ × ℝ × ℝ) := (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) '' (C ×ˢ B)
  have hid : ∀ t, ∀ x ∉ S, G t x = x := fun t x hx => by
    by_cases hxB : x.2.2 ∈ B
    · have hxC : (x.1, x.2.1) ∉ C := fun h => hx ⟨((x.1, x.2.1), x.2.2), ⟨h, hxB⟩, rfl⟩
      simp [G, planeLift, hCid _ _ hxC]
    · simp [G, planeLift, hB0 _ hxB, hΘ0]
  have hd : ∀ t, Differentiable ℝ (G t) := fun t =>
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hlev : ∀ t x, ∀ v : ℝ × ℝ × ℝ, (fderiv ℝ (G t) x v).2.2 = v.2.2 := fun t x v => by
    let π : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h : HasFDerivAt (⇑π ∘ G t) (π.comp (fderiv ℝ (G t) x)) x :=
      π.hasFDerivAt.comp x (hd t x).hasFDerivAt
    have h' : HasFDerivAt (⇑π ∘ G t) π x :=
      (π.hasFDerivAt (x := x)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
    exact DFunLike.congr_fun (h.unique h') v
  have hplane : ∀ t x (u : ℝ × ℝ), fderiv ℝ (G t) x (u.1, u.2, 0) =
      ((fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1) u).1,
        (fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1) u).2, 0) := fun t x u => by
    let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have hι : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2, x.2.2)) ι (x.1, x.2.1) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const x.2.2 _))
    have hΘd := ((hΘ.contDiff (t * χ x.2.2)).differentiable (by simp) (x.1, x.2.1)).hasFDerivAt
    have hl : HasFDerivAt (fun p : ℝ × ℝ => G t (p.1, p.2, x.2.2))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1))).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (fderiv ℝ (Θ (t * χ x.2.2)) (x.1, x.2.1))).prod 0)) (x.1, x.2.1) :=
      hΘd.fst.prodMk (hΘd.snd.prodMk (hasFDerivAt_const x.2.2 _))
    have hc : HasFDerivAt (G t ∘ fun p : ℝ × ℝ => (p.1, p.2, x.2.2))
        ((fderiv ℝ (G t) x).comp ι) (x.1, x.2.1) :=
      HasFDerivAt.comp (g := G t) (x.1, x.2.1) (hd t x).hasFDerivAt hι
    exact DFunLike.congr_fun (hc.unique hl) u
  refine ⟨G, S, hG, (hC.prod hB).image (by fun_prop), ?_, fun x => ?_, hid,
    fun t x y e => ?_, fun t x => ?_, fun t x v => ⟨rfl, hlev t x v⟩,
    fun t x hx => hid t x ?_, ?_⟩
  · rintro _ ⟨⟨p, T⟩, ⟨hp, hT⟩, rfl⟩
    exact ⟨hCO hp, h₀.trans (hBI hT).1, (hBI hT).2.trans h₃⟩
  · simp [G, planeLift, hΘ0]
  · simp only [G, planeLift, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    rw [← e₃] at e₁ e₂
    have e' := (hΘ.bijective (t * χ x.2.2)).1 (Prod.ext e₁ e₂)
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext e'.1 (Prod.ext e'.2 e₃)
  · have h := hΘ.det_fderiv_pos (t * χ x.2.2) (x.1, x.2.1)
    rw [det_eq_det₂] at h
    rw [show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (((1, 0) : ℝ × ℝ).1, ((1, 0) : ℝ × ℝ).2, 0) from rfl,
      show ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (((0, 1) : ℝ × ℝ).1, ((0, 1) : ℝ × ℝ).2, 0) from rfl,
      hplane, hplane, det3, hlev]
    simp only [det₂] at h
    linarith
  · rintro ⟨⟨p, T⟩, ⟨-, hT⟩, rfl⟩
    exact hx (hBI hT)
  · obtain ⟨V, hVo, hKV, hVn⟩ : ∃ V, IsOpen V ∧ P a '' K ⊆ V ∧
        ∀ y ∈ V, ∀ t, Θ t y = Q (τ t) y := by
      obtain ⟨V, h, h', h''⟩ := mem_nhdsSet_iff_exists.1 hnear
      exact ⟨V, h, h', fun y hy => h'' hy⟩
    have hW : U ∩ P a ⁻¹' V ∈ 𝓝ˢ K := by
      refine (ContinuousOn.isOpen_inter_preimage (fun q hq => (hPa q hq).continuousWithinAt)
        hP.isOpen hVo).mem_nhdsSet.2 fun q hq => ⟨hKU hq, hKV (mem_image_of_mem _ hq)⟩
    filter_upwards [hW] with q ⟨hqU, hqV⟩ T hT
    have hχT : χ T = 1 := hχ1.self_of_nhdsSet T hT
    simp only [G, planeLift, hχT, one_mul, hVn _ hqV 1, hτ1, (hQP 1 q hqU).1, hc1]

end FieldTheoryResults.Orbifold

end
