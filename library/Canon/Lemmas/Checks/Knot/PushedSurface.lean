/-
Surfaces pushed into the 4-ball: pushes along the radii and all others.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Manifold.CloseImmersion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing the interior of a surface into the ball

A surface `F` in `ℝ³ ⊂ S³` with boundary a link `L` is pushed into the 4-ball by a family of
embeddings that starts at the inclusion, keeps `L` and moves the rest of `F` into the open ball.
`Knot.Link.IsPushedIn` uses the pushes along the radii.  Every other push ends in a surface that is
isotopic to those, through surfaces in the ball that meet the sphere transversely in `L`.

## Main results

* `Checks.PushedSurface.exists_isPush`: the surfaces pushed in along the radii are pushed in.
* `Checks.PushedSurface.IsPush.exists_isotopy`: two pushes end in isotopic surfaces.
* `Checks.PushedSurface.IsPush.exists_isotopy_isPushedIn`: so every push ends in a surface isotopic
  to those pushed in along the radii.
-/

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Checks.PushedSurface

open Knot

/-- Euclidean 3-space. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean 4-space. -/
abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {F : Set E₃} {F' : Set E₄}

/-- The smooth map `g` embeds the surface `F` in the 4-ball as a surface that meets the sphere
transversely in its boundary `L`, on which `g` is the inclusion. -/
structure IsProperEmbedding (L : Link (𝓡 3) E₃ n) (F : Set E₃) (g : E₃ → E₄) : Prop where
  injOn : InjOn g F
  immersion : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, fderiv ℝ g x w = 0 → w = 0
  link : ∀ x ∈ L.carrier, g x = stereoInv x
  interior : ∀ x ∈ F \ L.carrier, ‖g x‖ < 1
  transverse : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
    inner ℝ (stereoInv (L i t) : E₄) (fderiv ℝ g (L i t) w) < 0

/-- The smooth family `H` pushes the interior of the surface `F` with boundary `L` into the
4-ball: it starts at the inclusion and consists of embeddings in the ball that keep `L`. -/
structure IsPush (L : Link (𝓡 3) E₃ n) (F : Set E₃) (H : ℝ → E₃ → E₄) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry H)
  start : ∀ x, H 0 x = stereoInv x
  embedding : ∀ s ∈ Ioc (0 : ℝ) 1, IsProperEmbedding L F (H s)

/-- The push along the radii to the depth `f`. -/
def radial (f : E₃ → ℝ) (x : E₃) : E₄ := (1 - f x) • (stereoInv x : E₄)

/-- The derivative of the push along the radii. -/
theorem fderiv_radial {f : E₃ → ℝ} (hf : ContDiff ℝ ∞ f) (x w : E₃) :
    fderiv ℝ (radial f) x w =
      (1 - f x) • fderiv ℝ (fun x => (stereoInv x : E₄)) x w -
        fderiv ℝ f x w • (stereoInv x : E₄) := by
  have h : HasFDerivAt (radial f) _ x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.const_sub 1).smul
      (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  rw [h.fderiv]
  simp [sub_eq_add_neg]

/-- The push along the radii is an embedding in the ball. -/
theorem isProperEmbedding_radial {f : E₃ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ p ∈ L.carrier, f p = 0) (h1 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1)
    (hd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w) : IsProperEmbedding L F (radial f) := by
  have hlt : ∀ x ∈ F, 0 < 1 - f x := fun x hx => by
    by_cases h : x ∈ L.carrier
    · rw [h0 x h]; norm_num
    · linarith [(h1 x ⟨hx, h⟩).2]
  have hn : ∀ x ∈ F, ‖radial f x‖ = 1 - f x := fun x hx => by
    rw [radial, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos (hlt x hx)]
  refine ⟨fun x hx y hy h => ?_, fun x hx w _ h => ?_, fun x hx => by simp [radial, h0 x hx],
    fun x hx => by rw [hn x hx.1]; linarith [(h1 x hx).1], fun i t w hw hne => ?_⟩
  · have h' : 1 - f x = 1 - f y := by rw [← hn x hx, ← hn y hy, h]
    have h2 : (1 - f x) • (stereoInv x : E₄) = (1 - f x) • (stereoInv y : E₄) :=
      h.trans (by rw [radial, h'])
    exact stereoInv_injective (Subtype.ext (smul_right_injective _ (hlt x hx).ne' h2))
  · rw [fderiv_radial hf] at h
    have h2 := congrArg (inner ℝ (stereoInv x : E₄)) h
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_stereoInv_fderiv,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, inner_zero_right] at h2
    have h3 : fderiv ℝ f x w = 0 := by linarith
    rw [h3, zero_smul, sub_zero, smul_eq_zero] at h
    exact fderiv_coe_stereoInv_injective x
      ((h.resolve_left (hlt x hx).ne').trans (map_zero _).symm)
  · rw [fderiv_radial hf, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_stereoInv_fderiv, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    linarith [hd i t w hw hne]

/-- **The surfaces pushed in along the radii are pushed in.** -/
theorem exists_isPush (h : L.IsPushedIn F F') : ∃ H, IsPush L F H ∧ H 1 '' F = F' := by
  obtain ⟨f, hf, h0, h1, hd, rfl⟩ := h
  refine ⟨fun s => radial fun x => s * f x, ⟨?_, fun x => by simp [radial], fun s hs => ?_⟩,
    image_congr fun x _ => by simp [radial]⟩
  · exact (contDiff_const.sub (contDiff_fst.mul (hf.comp contDiff_snd))).smul
      (contDiff_coe_stereoInv.comp contDiff_snd)
  · refine isProperEmbedding_radial (contDiff_const.mul hf) (fun p hp => by simp [h0 p hp])
      (fun p hp => ⟨mul_pos hs.1 (h1 p hp).1, ?_⟩) fun i t w hw hne => ?_
    · nlinarith [h1 p hp, hs.2, hs.1]
    · rw [fderiv_const_mul (hf.differentiable (by simp) _)]
      exact mul_pos hs.1 (hd i t w hw hne)

/-- Convex combinations of two embeddings in the ball are embeddings in the ball if they are
injective immersions. -/
theorem IsProperEmbedding.combination {g g' : E₃ → E₄} (h : IsProperEmbedding L F g)
    (h' : IsProperEmbedding L F g') (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g') {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hinj : InjOn (fun x => (1 - r) • g x + r • g' x) F)
    (himm : ∀ x ∈ F, Injective (fderiv ℝ (fun x => (1 - r) • g x + r • g' x) x)) :
    IsProperEmbedding L F fun x => (1 - r) • g x + r • g' x := by
  have hD : ∀ x w, fderiv ℝ (fun x => (1 - r) • g x + r • g' x) x w =
      (1 - r) • fderiv ℝ g x w + r • fderiv ℝ g' x w := fun x w => by
    have h2 : HasFDerivAt (fun x => (1 - r) • g x + r • g' x) _ x :=
      ((hg x).hasFDerivAt.const_smul (1 - r)).add ((hg' x).hasFDerivAt.const_smul r)
    rw [h2.fderiv]
    rfl
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hconv : ∀ {a b c : ℝ}, a < c → b < c → (1 - r) * a + r * b < c := fun {a b c} ha hb => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left ha.le hr', mul_lt_mul_of_pos_left hb h]
  refine ⟨hinj, fun x hx w _ hw => himm x hx (hw.trans (map_zero _).symm), fun x hx => ?_,
    fun x hx => ?_, fun i t w hw hne => ?_⟩
  · rw [h.link x hx, h'.link x hx, ← add_smul, sub_add_cancel, one_smul]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr', Real.norm_of_nonneg hr.1]
    exact hconv (h.interior x hx) (h'.interior x hx)
  · rw [hD, inner_add_right, inner_smul_right, inner_smul_right]
    exact hconv (h.transverse i t w hw hne) (h'.transverse i t w hw hne)

/-- **Soon after the start two pushes are joined by embeddings.** -/
theorem IsPush.exists_pos_combination (hF : IsCompact F) {H H' : ℝ → E₃ → E₄} (hH : IsPush L F H)
    (hH' : IsPush L F H') : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      IsProperEmbedding L F fun x => (1 - r) • H ε x + r • H' ε x := by
  obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall 0
  have hB : IsCompact (closedBall (0 : E₃) R) := isCompact_closedBall 0 R
  obtain ⟨δ, hδ, hclose⟩ := Manifold.exists_pos_forall_injective_of_close (R := (id : E₄ → E₄))
    (convex_closedBall (0 : E₃) R) (contDiff_coe_stereoInv.of_le (by simp))
    (fun x _ => contDiffAt_id) (fun x _ => fderiv_coe_stereoInv_injective x) (hB.prod hB) Subset.rfl
    fun q _ h => stereoInv_injective (Subtype.ext h)
  -- the difference to the inclusion
  let p : ℝ × ℝ → E₃ → E₄ := fun q x => (1 - q.2) • H q.1 x + q.2 • H' q.1 x - (stereoInv x : E₄)
  have hp : ContDiff ℝ ∞ (uncurry p) := by
    have h1 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × E₃ => H y.1.1 y.2 :=
      hH.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × E₃ => H' y.1.1 y.2 :=
      hH'.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × E₃ => y.1.2 := contDiff_snd.comp contDiff_fst
    exact (((contDiff_const.sub h3).smul h1).add (h3.smul h2)).sub
      (contDiff_coe_stereoInv.comp contDiff_snd)
  have hp0 : ∀ r, p (0, r) = 0 := fun r => funext fun x => by
    simp only [p, hH.start, hH'.start, ← add_smul, sub_add_cancel, one_smul, sub_self,
      Pi.zero_apply]
  have hc : Continuous fun y : (ℝ × ℝ) × E₃ => fderiv ℝ (p y.1) y.2 :=
    (ContDiff.fderiv (n := 0) (m := ∞) (f := fun y : (ℝ × ℝ) × E₃ => p y.1)
      (hp.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  have hev : ∀ᶠ e : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E₃) R,
      ‖p (e, q.1) q.2‖ < δ ∧ ‖fderiv ℝ (p (e, q.1)) q.2‖ < δ := by
    refine (isCompact_Icc.prod hB).eventually_forall_of_forall_eventually fun q _ => ?_
    have hm : Continuous fun z : ℝ × ℝ × E₃ => ((z.1, z.2.1), z.2.2) := by fun_prop
    refine ((hp.continuous.comp hm).norm.continuousAt.eventually_lt continuousAt_const ?_).and
      ((hc.comp hm).norm.continuousAt.eventually_lt continuousAt_const ?_)
    · simpa [hp0] using hδ
    · simpa [hp0] using hδ
  obtain ⟨ε, hε, hε1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨ε, hε1, fun r hr => ?_⟩
  have hps : ContDiff ℝ ∞ (p (ε, r)) :=
    hp.comp (f := fun x : E₃ => (((ε, r) : ℝ × ℝ), x)) (contDiff_const.prodMk contDiff_id)
  have h := hclose (p (ε, r)) fun x hx => ⟨hps.differentiable (by simp) x,
    (hε (r, x) ⟨hr, hx⟩).1.le, (hε (r, x) ⟨hr, hx⟩).2.le⟩
  have heq : (fun x => (1 - r) • H ε x + r • H' ε x) =
      fun x => id ((stereoInv x : E₄) + p (ε, r) x) := funext fun x => (add_sub_cancel _ _).symm
  refine (hH.embedding ε hε1).combination (hH'.embedding ε hε1)
    ((hH.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    ((hH'.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) hr ?_ ?_
  · rw [heq]
    exact fun x hx y hy hxy => (h (x, y) ⟨hR hx, hR hy⟩).1 hxy
  · rw [heq]
    exact fun x hx => (h (x, x) ⟨hR hx, hR hx⟩).2 rfl

/-- **Two pushes end in isotopic surfaces**, joined by a smooth family of surfaces in the ball that
meet the sphere transversely in the link. -/
theorem IsPush.exists_isotopy (hF : IsCompact F) {H H' : ℝ → E₃ → E₄} (hH : IsPush L F H)
    (hH' : IsPush L F H') : ∃ K : ℝ → E₃ → E₄, ContDiff ℝ ∞ (uncurry K) ∧ K 0 = H 1 ∧ K 1 = H' 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsProperEmbedding L F (K s) := by
  obtain ⟨ε, hε, hε'⟩ := hH.exists_pos_combination hF hH'
  let σ := Real.smoothTransition
  let a : ℝ → ℝ := fun s => 1 - (1 - ε) * σ (3 * s)
  let r : ℝ → ℝ := fun s => σ (3 * s - 1)
  let b : ℝ → ℝ := fun s => ε + (1 - ε) * σ (3 * s - 2)
  have h0 : ∀ {x : ℝ}, x ≤ 0 → σ x = 0 := Real.smoothTransition.zero_of_nonpos
  have h1 : ∀ {x : ℝ}, 1 ≤ x → σ x = 1 := Real.smoothTransition.one_of_one_le
  have hσ : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hσs : ∀ c d : ℝ, ContDiff ℝ ∞ fun s => σ (c * s - d) := fun c d =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun s x => (1 - r s) • H (a s) x + r s • H' (b s) x, ?_, ?_, ?_, fun s hs => ?_⟩
  · have ha : ContDiff ℝ ∞ a := contDiff_const.sub (contDiff_const.mul (by simpa using hσs 3 0))
    have hb : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul (hσs 3 2))
    have hr : ContDiff ℝ ∞ r := hσs 3 1
    exact ((contDiff_const.sub (hr.comp contDiff_fst)).smul
      (hH.contDiff.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))).add
        ((hr.comp contDiff_fst).smul
          (hH'.contDiff.comp ((hb.comp contDiff_fst).prodMk contDiff_snd)))
  · funext x
    simp [a, r, h0]
  · funext x
    have e1 : b 1 = 1 := by simp only [b, h1 (x := 3 * 1 - 2) (by norm_num)]; ring
    have e2 : r 1 = 1 := h1 (by norm_num)
    simp only [e1, e2, sub_self, zero_smul, zero_add, one_smul]
  · have hpos : ∀ x, ε + (1 - ε) * σ x ∈ Ioc (0 : ℝ) 1 := fun x =>
      ⟨by nlinarith [hσ x, hε.1, hε.2], by nlinarith [hσ x, hε.1, hε.2]⟩
    rcases le_total (3 * s) 1 with h | h
    · have hr : r s = 0 := h0 (by linarith)
      have ha : a s ∈ Ioc (0 : ℝ) 1 :=
        ⟨by nlinarith [hσ (3 * s), hε.1, hε.2], by nlinarith [hσ (3 * s), hε.1, hε.2]⟩
      simpa only [hr, sub_zero, one_smul, zero_smul, add_zero] using hH.embedding _ ha
    · have ha : a s = ε := by simp only [a, h1 h]; ring
      rcases le_total (3 * s) 2 with h' | h'
      · have hb : b s = ε := by simp only [b, h0 (x := 3 * s - 2) (by linarith)]; ring
        simp only [ha, hb]
        exact hε' _ (hσ _)
      · have hr : r s = 1 := h1 (by linarith)
        simpa only [hr, sub_self, one_smul, zero_smul, zero_add] using hH'.embedding _ (hpos _)

/-- **Every push gives the surfaces pushed in along the radii, up to isotopy.**  Let the interior of
a compact surface `F` with boundary `L` be pushed into the ball by any family of embeddings `H`.
The surface in which it ends is joined to `F'`, pushed in along the radii, by a smooth family of
surfaces in the ball that meet the sphere transversely in the link. -/
theorem IsPush.exists_isotopy_isPushedIn (hF : IsCompact F) {H : ℝ → E₃ → E₄} (hH : IsPush L F H)
    (h : L.IsPushedIn F F') : ∃ K : ℝ → E₃ → E₄, ContDiff ℝ ∞ (uncurry K) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsProperEmbedding L F (K s)) ∧ K 0 '' F = H 1 '' F ∧ K 1 '' F = F' := by
  obtain ⟨H', hH', rfl⟩ := exists_isPush h
  obtain ⟨K, hK, h0, h1, hs⟩ := hH.exists_isotopy hF hH'
  exact ⟨K, hK, hs, by rw [h0], by rw [h1]⟩

end Checks.PushedSurface
