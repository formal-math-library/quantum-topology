/-
Curves on surfaces near the global curve of a structure.
-/
import Canon.Lemmas.Analysis.HalfPlaneInverse
import Canon.Lemmas.BareCurves.GlobalCurve
import Canon.Lemmas.BareCurves.NearlyHolomorphicZero

/-!
# Comparison with the global curve

For a structure on `H × ℂ²` that is standard near infinity there is a curve `V` near the first axis.
Here it is shown that every curve on a surface that is on the first axis where the first coordinate
is not small is a part of `V`.

## Main results

* `BareCurves.IsGlobalCurve.eq_of_curve`
-/

open Complex Filter HolderDbar Manifold Metric Set Topology
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The imaginary parts of a map near the first axis that is real on the real line. -/
theorem abs_im_sub_le {f : ℂ → Along} (hf : Differentiable ℝ f) {δ : ℝ}
    (hd : ∀ z, 0 ≤ z.im → ‖fderiv ℝ f z - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ)
    (hb : ∀ z, z.im = 0 → star (f z) = f z) {z : ℂ} (hz : 0 ≤ z.im) :
    |(f z).1.im - z.im| ≤ δ * z.im ∧ ∀ j, |((f z).2 j).im| ≤ δ * z.im := by
  have h1 : ‖f z - (z, 0) - (f z.re - ((z.re : ℂ), 0))‖ ≤ δ * ‖z - z.re‖ :=
    (convex_halfSpace_im_ge 0).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => f z - (z, 0)) (fun y _ => ((hf y).hasFDerivAt.sub
        (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy => hd y hy) (ofReal_im z.re).ge hz
  have h2 : ‖z - z.re‖ = z.im := by
    have h3 : z - z.re = z.im * I := by
      nth_rw 1 [← re_add_im z]
      ring
    rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hz]
  have h3 := hb z.re (ofReal_im _)
  rw [h2] at h1
  refine ⟨?_, fun j => ?_⟩
  · have h4 := (abs_im_le_norm _).trans ((norm_fst_le _).trans h1)
    have h5 : (f z.re).1.im = 0 := conj_eq_iff_im.1 (congrArg Prod.fst h3)
    simpa [h5] using h4
  · have h4 := (abs_im_le_norm _).trans ((norm_le_pi_norm _ j).trans ((norm_snd_le _).trans h1))
    have h5 : ((f z.re).2 j).im = 0 := conj_eq_iff_im.1 (congrFun (congrArg Prod.snd h3) j)
    simpa [h5] using h4

/-- The first coordinate of a map near the first axis has a smooth inverse. -/
theorem exists_fst_inverse {H : Set ℂ} (hH : IsHalf H) {V : ℂ → Along} (hV : ContDiff ℝ ∞ V)
    (hd : ∀ z ∈ H, ‖fderiv ℝ V z - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ 1 / 2)
    (hb : ∀ z ∈ frontier H, star (V z) = V z) :
    ∃ l : ℂ → ℂ, ContDiff ℝ ∞ l ∧ BijOn (fun z => (V z).1) H H ∧
      InvOn l (fun z => (V z).1) H H ∧ MapsTo l (frontier H) (frontier H) := by
  have hV1 : ContDiff ℝ ∞ fun z => (V z).1 := hV.fst
  have h1 (z : ℂ) (hz : z ∈ H) :
      ‖fderivWithin ℝ (fun z => (V z).1) H z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    have h2 : fderivWithin ℝ (fun z => (V z).1) H z - ContinuousLinearMap.id ℝ ℂ =
        (ContinuousLinearMap.fst ℝ ℂ (Fin 2 → ℂ)).comp
          (fderiv ℝ V z - .inl ℝ ℂ (Fin 2 → ℂ)) := by
      rw [fderivWithin_eq_fderiv (hH.uniqueDiffOn z hz) (hV1.differentiable (by simp) z),
        ((hV.differentiable (by simp) z).hasFDerivAt.fst).fderiv, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.fst_comp_inl]
    rw [h2]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..)).trans (hd z hz))
  have h2 : MapsTo (fun z => (V z).1) (frontier H) (frontier H) := fun z hz => by
    rcases hH with rfl | rfl
    · simp at hz
    · have h3 := congrArg Prod.fst (hb z hz)
      rw [frontier_setOfPred_le_im]
      exact conj_eq_iff_im.1 h3
  obtain ⟨l₀, hl₀, hl₁, hl₂⟩ := exists_inverse_of_near_id hH hV1.contDiffOn h1 h2
  obtain ⟨l, hl, h3⟩ := hH.exists_contDiff_eqOn isOpen_univ isClosed_univ subset_rfl
    (by rwa [inter_univ])
  rw [inter_univ] at h3
  have h4 : InvOn l (fun z => (V z).1) H H :=
    ⟨fun z hz => (h3 (hl₁.mapsTo hz)).trans (hl₂.1 hz), fun z hz => by
      rw [h3 hz]
      exact hl₂.2 hz⟩
  refine ⟨l, hl, hl₁, h4, fun z hz => ?_⟩
  have h5 := hH.isClosed.frontier_subset hz
  rcases hH with rfl | rfl
  · simp at hz
  · rw [frontier_setOfPred_le_im] at hz hb ⊢
    have h6 : 0 ≤ (l z).im := (hl₁.symm h4.symm).mapsTo h5
    have h7 := (abs_im_sub_le (hV.differentiable (by simp)) hd hb h6).1
    have h8 : (V (l z)).1 = z := h4.2 h5
    have h9 : z.im = 0 := hz
    rw [h8, h9, zero_sub, abs_neg, abs_of_nonneg h6] at h7
    exact le_antisymm (by linarith) h6

/-- The difference of two curves is nearly holomorphic, at a point. -/
theorem norm_sub_le_of_tangent {T : ℂ →L[ℝ] Along} {J₀ J₁ : Along →L[ℝ] Along} {δ m : ℝ}
    (hδ : δ ≤ 1 / 2) (hm : 0 ≤ m) (hT : ‖T - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ)
    (h0 : ∀ a, T (I * a) = J₀ (T a)) (h01 : ∀ v, ‖J₀ v - J₁ v‖ ≤ δ * m * ‖v‖)
    (h1 : ∀ v, ‖J₁ v - I • v‖ ≤ δ * ‖v‖) {a₀ a₁ : ℂ} {b₀ b₁ : Fin 2 → ℂ}
    (h : T a₀ + (0, b₀) = J₁ (T a₁ + (0, b₁))) :
    ‖a₀ - I * a₁‖ ≤ 4 * δ * (‖b₁‖ + m * ‖a₁‖) ∧
      ‖b₀ - I • b₁‖ ≤ 4 * δ * (‖b₁‖ + m * ‖a₁‖) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hT
  set u := a₀ - I * a₁ with hu
  set c := b₀ - I • b₁ with hc
  have h2 : T u + (0, c) = -(J₀ (T a₁) - J₁ (T a₁)) + (J₁ (0, b₁) - I • (0, b₁)) := by
    have h3 : ((0, c) : Along) = (0, b₀) - I • (0, b₁) := by
      refine Prod.ext ?_ ?_ <;> simp [hc]
    have h4 : T a₀ = J₁ (T a₁ + (0, b₁)) - (0, b₀) := eq_sub_of_add_eq h
    rw [h3, hu, map_sub, h0, h4, map_add]
    abel
  have h3 : ‖T a₁‖ ≤ 2 * ‖a₁‖ := by
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ hT a₁
    have h5 : ‖(ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) a₁‖ = ‖a₁‖ := by simp [Prod.norm_def]
    have h6 := norm_le_norm_sub_add (T a₁) ((ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) a₁)
    rw [sub_apply] at h4
    nlinarith [norm_nonneg a₁]
  have h4 : ‖T u + (0, c)‖ ≤ 2 * δ * (‖b₁‖ + m * ‖a₁‖) := by
    have h5 : ‖((0, b₁) : Along)‖ = ‖b₁‖ := by simp [Prod.norm_def]
    have h6 := h1 (0, b₁)
    rw [h5] at h6
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hδ0 hm)
    nlinarith [h01 (T a₁), mul_nonneg hδ0 (norm_nonneg b₁)]
  have h5 := ContinuousLinearMap.le_of_opNorm_le _ hT u
  have h6 : ‖u‖ ≤ ‖T u + (0, c)‖ + δ * ‖u‖ := by
    have h7 : u = (T u + (0, c)).1 - ((T - .inl ℝ ℂ (Fin 2 → ℂ)) u).1 := by simp
    nth_rw 1 [h7]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le _) ((norm_fst_le _).trans h5))
  have h7 : ‖c‖ ≤ ‖T u + (0, c)‖ + δ * ‖u‖ := by
    have h8 : c = (T u + (0, c)).2 - ((T - .inl ℝ ℂ (Fin 2 → ℂ)) u).2 := by simp
    nth_rw 1 [h8]
    exact (norm_sub_le _ _).trans (add_le_add (norm_snd_le _) ((norm_snd_le _).trans h5))
  have h8 : δ * ‖u‖ ≤ 1 / 2 * ‖u‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Linear maps near the inclusion of the first axis do not kill its vectors. -/
theorem eq_zero_of_fst {T : ℂ →L[ℝ] Along} {δ : ℝ} (hδ : δ < 1)
    (hT : ‖T - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ) {u : ℂ} (hu : (T u).1 = 0) : u = 0 := by
  have h1 := (norm_fst_le _).trans (ContinuousLinearMap.le_of_opNorm_le _ hT u)
  have h2 : ((T - .inl ℝ ℂ (Fin 2 → ℂ)) u).1 = -u := by simp [hu]
  rw [h2, norm_neg] at h1
  refine norm_le_zero_iff.1 ?_
  nlinarith [norm_nonneg u]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The derivatives of a pair of maps. -/
theorem partialDeriv_prodMk {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {s : S → V} {f : S → W} {p : S}
    (hs : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) s p) (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, W) f p)
    (j : Fin 2) :
    partialDeriv (fun p => (s p, f p)) j p = (partialDeriv s j p, partialDeriv f j p) := by
  have h3 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) differentiableAt_fst
    (hs.prodMk_space hf) j
  have h4 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) differentiableAt_snd
    (hs.prodMk_space hf) j
  rw [fderiv_fst] at h3
  rw [fderiv_snd] at h4
  exact Prod.ext h3.symm h4.symm

/-- The derivatives of a map in the coordinates along `V`. -/
theorem partialDeriv_eq_of_eventuallyEq {V : ℂ → Along} (hV : Differentiable ℝ V) {x : S → Along}
    {s : S → ℂ} {f : S → Fin 2 → ℂ} {p : S} (h : ∀ᶠ q in 𝓝 p, x q = V (s q) + (0, f q))
    (hs : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) s p)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) f p) (j : Fin 2) :
    partialDeriv x j p = fderiv ℝ V (s p) (partialDeriv s j p) + (0, partialDeriv f j p) := by
  have h1 : HasFDerivAt (fun y : Along => V y.1 + (0, y.2))
      ((fderiv ℝ V (s p)).comp (.fst ℝ ℂ (Fin 2 → ℂ)) +
        (ContinuousLinearMap.inr ℝ ℂ (Fin 2 → ℂ)).comp (.snd ℝ ℂ (Fin 2 → ℂ))) (s p, f p) :=
    ((hV (s p)).hasFDerivAt.comp (s p, f p) hasFDerivAt_fst).add
      ((ContinuousLinearMap.inr ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt.comp (s p, f p) hasFDerivAt_snd)
  have h2 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) h1.differentiableAt
    (hs.prodMk_space hf) j
  rw [h1.fderiv, partialDeriv_prodMk hs hf] at h2
  have h3 : partialDeriv x j p = partialDeriv (fun q => V (s q) + (0, f q)) j p := by
    rw [partialDeriv, Filter.EventuallyEq.mfderiv_eq h]
    rfl
  exact h3.trans h2

/-- **Comparison with the global curve.**  A curve on a surface that is on the first axis where its
first coordinate is not small is a part of the global curve. -/
theorem IsGlobalCurve.eq_of_curve [BorderedRiemannSurface S] [CompactSpace S] {H : Set ℂ}
    (hH : IsHalf H) {J : Along → Along →L[ℝ] Along} {U : Set Along} {δ : ℝ} (hδ : δ ≤ 1 / 400)
    (hJ : IsLocalised J H U δ) {V : ℂ → Along} {χ : ℂ → Fin 2 → ℂ} (hV : IsGlobalCurve J H δ V χ)
    {l : ℂ → ℂ} (hl : ContDiff ℝ ∞ l) (hlH : MapsTo l H H) (hlV : ∀ z ∈ H, (V (l z)).1 = z)
    (hlb : MapsTo l (frontier H) (frontier H)) {O : Set S} (hO : IsOpen O) {x : S → Along}
    (hx : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Along) ∞ x O)
    (h1 : ∀ p ∈ O, (x p).1 ∈ H ∧ ‖(x p).1‖ ≤ 7 / 8 ∧ ‖(x p).2‖ ≤ 1 / 2)
    (h2 : ∀ p ∈ O, partialDeriv x 0 p = J (x p) (partialDeriv x 1 p))
    (hb : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → H = {z | 0 ≤ z.im} ∧ star (x p) = x p)
    (hc : ∀ p ∈ O, ∃ q ∈ connectedComponent p, q ∈ O → x q ≠ x p)
    (h3 : ∀ p ∈ O, 1 / 2 < ‖(x p).1‖ → (x p).2 = 0) (hK : IsCompact {p ∈ O | ‖(x p).1‖ ≤ 13 / 16})
    (hn : ∃ p ∈ O, 41 / 64 < ‖(x p).1‖ ∧ ‖(x p).1‖ < 43 / 64 ∧ (partialDeriv x 1 p).1 ≠ 0) :
    ∀ p ∈ O, V (l (x p).1) = x p ∧ partialDeriv (fun p => l (x p).1) 0 p =
      I * partialDeriv (fun p => l (x p).1) 1 p := by
  set s : S → ℂ := fun p => l (x p).1 with hs
  set f : S → Fin 2 → ℂ := fun p => (x p).2 - (V (s p)).2 with hf
  have hsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ s O :=
    (hl.comp contDiff_fst).contMDiff.comp_contMDiffOn hx
  have hfm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ f O :=
    (contDiff_snd.sub (hV.contDiff.comp (hl.comp contDiff_fst)).snd).contMDiff.comp_contMDiffOn hx
  have hsH {p : S} (hp : p ∈ O) : s p ∈ H := hlH (h1 p hp).1
  have hxe {p : S} (hp : p ∈ O) : x p = V (s p) + (0, f p) := by
    refine Prod.ext ?_ ?_
    · simp [hs, hlV _ (h1 p hp).1]
    · simp [hf]
  have hsd {p : S} (hp : p ∈ O) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) s p :=
    (hsm.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfd {p : S} (hp : p ∈ O) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) f p :=
    (hfm.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hxd {p : S} (hp : p ∈ O) (j : Fin 2) := partialDeriv_eq_of_eventuallyEq
    (hV.contDiff.differentiable (by simp)) ((hO.eventually_mem hp).mono
      fun q hq => hxe hq) (hsd hp) (hfd hp) j
  have hs1 {p : S} (hp : p ∈ O) : ‖(x p).1 - s p‖ ≤ δ ∧ ‖(V (s p)).2‖ ≤ δ := by
    have h4 := hV.norm_sub_le _ (hsH hp)
    have h5 : (V (s p)).1 = (x p).1 := hlV _ (h1 p hp).1
    rw [← h5]
    exact ⟨(norm_fst_le _).trans h4, by simpa using (norm_snd_le _).trans h4⟩
  have key {p : S} (hp : p ∈ O) : ‖partialDeriv s 0 p - I * partialDeriv s 1 p‖ ≤
      1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖) ∧
      ‖partialDeriv f 0 p - I • partialDeriv f 1 p‖ ≤
        1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖) := by
    have h4 : 4 * δ * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖) ≤
        1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖) := by
      gcongr
      linarith
    refine (norm_sub_le_of_tangent (J₁ := J (x p)) (by linarith) (norm_nonneg (f p))
      (hV.norm_fderiv_sub_le _ (hsH hp)) (hV.fderiv_I_mul _ (hsH hp)) (fun v => ?_)
        (hJ.norm_sub_le _ (h1 p hp).1 (by linarith [(h1 p hp).2.2])) ?_).imp (le_trans · h4)
        (le_trans · h4)
    · have h5 := hJ.norm_sub_le_of_eq _ (hV.fst_mem _ (hsH hp)) (by linarith [hs1 hp]) (x p)
        (hlV _ (h1 p hp).1).symm (by linarith [(h1 p hp).2.2]) v
      rwa [norm_sub_rev _ (x p).2] at h5
    · rw [← hxd hp, ← hxd hp, h2 p hp]
  have hδ0 {p : S} (hp : p ∈ O) : 0 ≤ δ := (norm_nonneg _).trans (hs1 hp).1
  have h4 : ∀ p ∈ O, f p = 0 := by
    refine eq_zero_of_nearly_holomorphic hO hsm hfm (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp hpb => ?_) (fun p hp => (key hp).1) (fun p hp => (key hp).2) (fun p hp => ?_)
      (φ := fun w => -(w • χ w)) (χ := fun w => -χ w)
      (differentiableOn_id.smul hV.differentiableOn).neg hV.differentiableOn.neg (by simp)
      (fun h x _ => ?_) (fun p hp hp1 => ?_) ?_ ?_
    · linarith [hs1 hp, norm_sub_norm_le (s p) (x p).1, norm_sub_rev (s p) (x p).1, h1 p hp]
    · exact (_root_.norm_sub_le _ _).trans (by linarith [hs1 hp, h1 p hp])
    · obtain ⟨rfl, h4⟩ := hb p hp hpb
      have h5 : s p ∈ frontier {z : ℂ | 0 ≤ z.im} := hlb (by
        rw [frontier_setOfPred_le_im]
        exact conj_eq_iff_im.1 (congrArg Prod.fst h4))
      have h6 := hV.star_eq _ h5
      rw [frontier_setOfPred_le_im] at h5
      exact ⟨conj_eq_iff_im.2 h5, (star_sub _ _).trans (congrArg₂ (· - ·) (congrArg Prod.snd h4)
        (congrArg Prod.snd h6))⟩
    · obtain ⟨q, hq, hq1⟩ := hc p hp
      refine ⟨q, hq, fun hqO h => hq1 hqO ?_⟩
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      rw [hxe hqO, hxe hp, h4, h5]
    · obtain ⟨p, hp, hpb⟩ := h
      have h5 := hV.star_tail (by
        rw [(hb p hp hpb).1, frontier_setOfPred_le_im]
        exact ⟨0, rfl⟩) x
      rw [star_neg, star_neg, star_smul, h5]
      exact ⟨congrArg (-(· • χ x)) (conj_ofReal x), rfl⟩
    · have h5 : 1 / 2 < ‖(x p).1‖ := by
        linarith [hs1 hp, norm_sub_norm_le (s p) (x p).1, norm_sub_rev (s p) (x p).1]
      have h6 : f p = -((s p)⁻¹ • χ (s p)⁻¹) := by
        have h7 : s p ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [← hV.snd_eq _ (hsH hp) h7]
        simp only [hf]
        rw [h3 p hp h5, zero_sub]
      refine ⟨h6, ?_, ?_⟩
      · rw [h6, smul_neg, smul_inv_smul₀ (norm_pos_iff.1 (by linarith))]
      · have h7 := h2 p hp
        have h8 := hV.fderiv_I_mul _ (hsH hp) (partialDeriv s 1 p)
        rw [hJ.eq_smul _ h5.le, hxd hp, hxd hp] at h7
        rw [hJ.eq_smul _ (h5.le.trans_eq (congrArg _ (hlV _ (h1 p hp).1).symm))] at h8
        refine eq_of_sub_eq_zero
          (eq_zero_of_fst (by linarith) (hV.norm_fderiv_sub_le _ (hsH hp)) ?_)
        have h9 := congrArg Prod.fst h7
        rw [map_sub, h8]
        simp at h9 ⊢
        rw [h9, sub_self]
    · have h5 : {p | p ∈ O ∧ ‖s p‖ ≤ 3 / 4} =
          {p | p ∈ O ∧ ‖(x p).1‖ ≤ 13 / 16} ∩ s ⁻¹' closedBall 0 (3 / 4) := by
        ext p
        rw [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]
        exact ⟨fun h => ⟨⟨h.1, by linarith [hs1 h.1, norm_sub_norm_le (x p).1 (s p), h.2]⟩, h.2⟩,
          fun h => ⟨h.1.1, h.2⟩⟩
      rw [h5]
      exact hK.of_isClosed_subset ((hsm.continuousOn.mono
        fun p hp => hp.1).preimage_isClosed_of_isClosed hK.isClosed isClosed_closedBall)
          inter_subset_left
    · obtain ⟨p, hp, h5, h6, h7⟩ := hn
      refine ⟨p, hp, ?_, ?_, fun h8 => h7 ?_⟩
      · linarith [hs1 hp, norm_sub_norm_le (x p).1 (s p)]
      · linarith [hs1 hp, norm_sub_norm_le (s p) (x p).1, norm_sub_rev (s p) (x p).1]
      · rw [hxd hp, h8, map_zero]
        simp
  intro p hp
  have h5 := (key hp).1
  have h6 : partialDeriv f 1 p = 0 := by
    have h7 : f =ᶠ[𝓝 p] fun _ => 0 := (hO.eventually_mem hp).mono h4
    rw [partialDeriv, h7.mfderiv_eq, mfderiv_const]
    rfl
  rw [h6, h4 p hp, norm_zero, zero_mul, add_zero, mul_zero] at h5
  have h7 := hxe hp
  rw [h4 p hp, Prod.mk_zero_zero, add_zero] at h7
  exact ⟨h7.symm, eq_of_sub_eq_zero (norm_le_zero_iff.1 h5)⟩

end BareCurves
