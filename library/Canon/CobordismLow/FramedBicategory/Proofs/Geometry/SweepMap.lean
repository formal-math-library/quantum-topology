import Canon.Lemmas.CobordismLow.Submanifold
import Canon.Other.Proofs.Lemmas.TQFT.Extended.TrackSurface

/-!
# Sweeping out a map of curves which moves points only in a bounded interval of times

A map of a curve in `ℝ × ℓ²` which fixes the points outside an interval of times and keeps those
inside it there is joined to the identity by an embedding of the product of the line of heights
with the curve. The embedding keeps heights, is the identity at low heights, the map at high
heights, and the identity outside a slightly larger interval of times at all heights.

## Main definitions

* `CobordismLow.Localised`: the hypothesis on the map, with the affine coordinate of time.
* `CobordismLow.sweepMap`: the embedding.
-/

open Set Filter Topology Real Function
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The affine change of time that carries `m` to zero and stretches by `l`. -/
def timeScale (l m : ℝ) (p : ℝ × Ambient) : ℝ × Ambient := (l * (p.1 - m), p.2)

/-- The rescaled sweep as a function of a height, a point and its image. -/
def sweepPair (l m E : ℝ) (x : ℝ × ((ℝ × Ambient) × (ℝ × Ambient))) : SurfaceSpace :=
  let y := Canon.trackPair 0 E (x.1, (timeScale l m x.2.1, timeScale l m x.2.2))
  (y.1, (y.2.1 / l + m, y.2.2))

/-- The sweep of a map of curves: the identity at low heights and the map at high heights. -/
def sweepMap (l m E : ℝ) (φ : ℝ × Ambient → ℝ × Ambient) (q : SurfaceSpace) : SurfaceSpace :=
  sweepPair l m E (q.1, (q.2, φ q.2))

/-- The points over a set of the product of time and position. -/
def heightCylinder (C : Set (ℝ × Ambient)) : Set SurfaceSpace := univ ×ˢ C

/-- In the rescaled time, `φ` fixes the points of `C` outside `[-E, E]` and keeps the others in
that interval. -/
structure Localised (l m E : ℝ) (C : Set (ℝ × Ambient)) (φ : ℝ × Ambient → ℝ × Ambient) : Prop where
  pos : 0 < l
  nonneg : 0 ≤ E
  injOn : InjOn φ C
  fixed : ∀ p ∈ C, E < |l * (p.1 - m)| → φ p = p
  moved : ∀ p ∈ C, |l * (p.1 - m)| ≤ E → |l * ((φ p).1 - m)| ≤ E

variable {l m E : ℝ} {C : Set (ℝ × Ambient)} {φ : ℝ × Ambient → ℝ × Ambient}

/-- The rescaled pair is smooth. -/
theorem contDiff_sweepPair (l m E : ℝ) : ContDiff ℝ ∞ (sweepPair l m E) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × Ambient ↦ timeScale l m x :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk contDiff_snd
  have h := (Canon.contDiff_trackPair 0 E).comp
    (contDiff_fst.prodMk ((h1.comp contDiff_snd.fst).prodMk (h1.comp contDiff_snd.snd)))
  exact h.fst.prodMk ((h.snd.fst.div_const _ |>.add contDiff_const).prodMk h.snd.snd)

/-- The sweep of a smooth map is smooth. -/
theorem contDiffOn_sweepMap (hφ : ContDiffOn ℝ ∞ φ C) :
    ContDiffOn ℝ ∞ (sweepMap l m E φ) (heightCylinder C) :=
  (contDiff_sweepPair l m E).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
    (contDiff_snd.contDiffOn.prodMk (hφ.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2)))

/-- At low heights the sweep is the identity. -/
theorem sweepMap_of_le (hl : l ≠ 0) {q : SurfaceSpace} (h : q.1 ≤ 0) :
    sweepMap l m E φ q = q := by
  have h8 := Canon.smoothPlateau_eq_zero (l := 0) (r := 8) (x := q.1) (Or.inl h)
  have h7 := Canon.smoothPlateau_eq_zero (l := 1) (r := 7) (x := q.1) (Or.inl (by linarith))
  have h6 := Canon.smoothPlateau_eq_zero (l := 2) (r := 6) (x := q.1) (Or.inl (by linarith))
  simp [sweepMap, sweepPair, timeScale, Canon.trackPair, Canon.trackTime, h8, h7, h6,
    Canon.interpPosition_zero, smoothTransition.zero_of_nonpos (show q.1 - 4 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show q.1 - 3 ≤ 0 by linarith), mul_div_cancel_left₀ _ hl]

/-- At high heights the sweep is the map. -/
theorem sweepMap_of_ge (hl : l ≠ 0) {q : SurfaceSpace} (h : 8 ≤ q.1) :
    sweepMap l m E φ q = (q.1, φ q.2) := by
  have h8 := Canon.smoothPlateau_eq_zero (l := 0) (r := 8) (x := q.1) (Or.inr h)
  have h7 := Canon.smoothPlateau_eq_zero (l := 1) (r := 7) (x := q.1) (Or.inr (by linarith))
  have h6 := Canon.smoothPlateau_eq_zero (l := 2) (r := 6) (x := q.1) (Or.inr (by linarith))
  simp [sweepMap, sweepPair, timeScale, Canon.trackPair, Canon.trackTime, h8, h7, h6,
    Canon.interpPosition_zero, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ q.1 - 4 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ q.1 - 3 by linarith), mul_div_cancel_left₀ _ hl]

/-- The rescaled time of the swept point. -/
theorem scaled_time_sweepMap (hl : l ≠ 0) (q : SurfaceSpace) :
    l * ((sweepMap l m E φ q).2.1 - m) =
      Canon.trackTime (q.1, (timeScale l m q.2, timeScale l m (φ q.2))) := by
  simp [sweepMap, sweepPair, Canon.trackPair, mul_div_cancel₀ _ hl]

namespace Localised

/-- Inside, the rescaled time of the swept point stays inside. -/
theorem abs_trackTime_le (h : Localised l m E C φ) {s : ℝ} {p : ℝ × Ambient} (hp : p ∈ C)
    (hE : |l * (p.1 - m)| ≤ E) :
    |Canon.trackTime (s, (timeScale l m p, timeScale l m (φ p)))| ≤ E := by
  have h₁ := abs_le.1 hE
  have h₂ := abs_le.1 (h.moved p hp hE)
  have := (convex_Icc (-E) E) (show l * (p.1 - m) ∈ Icc (-E) E from h₁)
    (show l * ((φ p).1 - m) ∈ Icc (-E) E from h₂)
    (sub_nonneg.2 (smoothTransition.le_one (s - 4))) (smoothTransition.nonneg _)
    (sub_add_cancel _ _)
  exact abs_le.2 this

/-- A point whose rescaled time is swept outside is fixed and keeps its time. -/
theorem fixed_of_lt (h : Localised l m E C φ) {s : ℝ} {p : ℝ × Ambient} (hp : p ∈ C)
    (hE : E < |Canon.trackTime (s, (timeScale l m p, timeScale l m (φ p)))|) :
    φ p = p ∧ E < |l * (p.1 - m)| := by
  have hp' : E < |l * (p.1 - m)| := lt_of_not_ge fun hle ↦
    absurd (h.abs_trackTime_le hp hle) (not_le.2 hE)
  exact ⟨h.fixed p hp hp', hp'⟩

/-- The alternatives in which the interpolation determines one of the two points. -/
theorem phase (h : Localised l m E C φ) (s : ℝ) {p : ℝ × Ambient} (hp : p ∈ C) :
    let τ := Canon.trackTime (s, (timeScale l m p, timeScale l m (φ p)))
    (smoothTransition (s - 3) = 0 ∧ smoothTransition (s - 4) = 0) ∨
      (smoothTransition (s - 3) = 1 ∧ smoothTransition (s - 4) = 1) ∨
      (Canon.smoothPlateau 1 7 s * Canon.smoothPlateau (-E - 2) (E + 2) τ = 1 ∧
        Canon.smoothPlateau 2 6 s * Canon.smoothPlateau (-E - 1) (E + 1) τ = 1 ∧
        (smoothTransition (s - 4) ≠ 0 → smoothTransition (s - 3) = 1)) ∨
      (E < |τ| ∧ φ p = p ∧ E < |l * (p.1 - m)| ∧
        (Canon.smoothPlateau 2 6 s * Canon.smoothPlateau (-E - 1) (E + 1) τ = 0 ∨
          Canon.smoothPlateau 1 7 s * Canon.smoothPlateau (-E - 2) (E + 2) τ = 1)) := by
  intro τ
  rcases le_or_gt s 3 with h3 | h3
  · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_or_gt 5 s with h5 | h5
  · exact Or.inr (Or.inl ⟨smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith)⟩)
  obtain ⟨-, hon, hor⟩ := Canon.trackCase (E := E) (τ := τ) h3 h5
  rcases le_or_gt |τ| E with hτ | hτ
  · refine Or.inr (Or.inr (Or.inl ⟨(hon hτ).1, (hon hτ).2, fun hne ↦ ?_⟩))
    refine smoothTransition.one_of_one_le ?_
    by_contra hlt
    exact hne (smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (Or.inr (Or.inr ⟨hτ, (h.fixed_of_lt hp hτ).1, (h.fixed_of_lt hp hτ).2, hor⟩))

/-- The sweep is injective. -/
theorem injOn_sweepMap (h : Localised l m E C φ) :
    InjOn (sweepMap l m E φ) (heightCylinder C) := by
  rintro ⟨s, p⟩ ⟨-, hp⟩ ⟨s', q⟩ ⟨-, hq⟩ he
  obtain rfl : s = s' := congrArg Prod.fst he
  have hτ : Canon.trackTime (s, (timeScale l m p, timeScale l m (φ p))) =
      Canon.trackTime (s, (timeScale l m q, timeScale l m (φ q))) := by
    have := congrArg (fun x : SurfaceSpace ↦ l * (x.2.1 - m)) he
    rwa [scaled_time_sweepMap h.pos.ne', scaled_time_sweepMap h.pos.ne'] at this
  have hU := congrArg (fun x : SurfaceSpace ↦ x.2.2) he
  simp only [sweepMap, sweepPair, Canon.trackPair] at hU
  rw [← hτ, ← sub_eq_zero, ← Canon.interpPosition_sub] at hU
  have ht0 : (1 - smoothTransition (s - 4)) * (timeScale l m p - timeScale l m q).1 +
      smoothTransition (s - 4) * (timeScale l m (φ p) - timeScale l m (φ q)).1 = 0 := by
    simp only [Canon.trackTime] at hτ
    simp only [Prod.fst_sub]
    linear_combination hτ
  have key := Canon.eq_zero_or_eq_zero_of_interpPosition ht0 hU (by
    rcases h.phase s hp with k | k | k | ⟨hlt, e₁, -, k⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr (Or.inl k))
    · obtain ⟨e₂, -⟩ := h.fixed_of_lt hq (hτ ▸ hlt)
      exact Or.inr (Or.inr (Or.inr ⟨by rw [e₁, e₂], k, fun _ ↦ by rw [e₁, e₂]⟩)))
  have hinj : Injective (timeScale l m) := fun a b hab ↦ by
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [timeScale, mul_eq_mul_left_iff, h.pos.ne', or_false, sub_left_inj] at h1
    exact Prod.ext h1 h2
  rcases key with k | k
  · rw [hinj (sub_eq_zero.1 k)]
  · exact congrArg (Prod.mk s) (h.injOn hp hq (hinj (sub_eq_zero.1 k)))

/-- A point far out in time is fixed by the sweep. -/
theorem sweepMap_of_far (h : Localised l m E C φ) {q : SurfaceSpace} (hq : q.2 ∈ C)
    (hfar : E + 2 ≤ |l * (q.2.1 - m)|) : sweepMap l m E φ q = q := by
  have hφ : φ q.2 = q.2 := h.fixed _ hq (by linarith)
  have hτ : Canon.trackTime (q.1, (timeScale l m q.2, timeScale l m (φ q.2))) =
      l * (q.2.1 - m) := by
    simp [hφ, Canon.trackTime, timeScale, ← add_mul]
  have hzero : ∀ L : ℝ, L ≤ E + 2 → Canon.smoothPlateau (-L) L (l * (q.2.1 - m)) = 0 :=
    fun L hL ↦ Canon.smoothPlateau_eq_zero (by
      rcases le_abs.1 hfar with k | k
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith))
  have h2 := hzero (E + 2) le_rfl
  have h1 := hzero (E + 1) (by linarith)
  rw [show -(E + 2) = -E - 2 by ring] at h2
  rw [show -(E + 1) = -E - 1 by ring] at h1
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show _ = q.2.1
    simp [sweepMap, sweepPair, Canon.trackPair, hτ, mul_div_cancel_left₀ _ h.pos.ne']
  · show _ = q.2.2
    simp only [sweepMap, sweepPair, Canon.trackPair, hτ, h1, h2, mul_zero,
      Canon.interpPosition_zero]
    rw [hφ]
    simp [timeScale, ← add_smul]

/-- Far out in time the image of the sweep is the cylinder. -/
theorem mem_image_iff_of_far (h : Localised l m E C φ) {q : SurfaceSpace}
    (hfar : E + 2 ≤ |l * (q.2.1 - m)|) :
    q ∈ sweepMap l m E φ '' heightCylinder C ↔ q.2 ∈ C := by
  refine ⟨?_, fun hq ↦ ⟨q, ⟨trivial, hq⟩, h.sweepMap_of_far hq hfar⟩⟩
  rintro ⟨p, ⟨-, hp⟩, rfl⟩
  rw [scaled_time_sweepMap h.pos.ne'] at hfar
  obtain ⟨hφ, -⟩ := h.fixed_of_lt hp (s := p.1) (by linarith)
  have hτ : Canon.trackTime (p.1, (timeScale l m p.2, timeScale l m (φ p.2))) =
      l * (p.2.1 - m) := by
    simp [hφ, Canon.trackTime, timeScale, ← add_mul]
  rw [hτ] at hfar
  rwa [h.sweepMap_of_far hp hfar]

/-- The times of the preimages of points swept into a bounded interval are bounded. -/
theorem abs_le_of_abs_sweepMap_le (h : Localised l m E C φ) {q : SurfaceSpace} (hq : q.2 ∈ C)
    {R : ℝ} (hR : |l * ((sweepMap l m E φ q).2.1 - m)| ≤ R) :
    |l * (q.2.1 - m)| ≤ max E R := by
  rcases le_or_gt |l * (q.2.1 - m)| E with k | k
  · exact le_max_of_le_left k
  · refine le_max_of_le_right ?_
    rw [scaled_time_sweepMap h.pos.ne'] at hR
    simpa [h.fixed _ hq k, Canon.trackTime, timeScale, ← add_mul] using hR

/-- The part of the cylinder over a box is compact. -/
theorem isCompact_box (hl : 0 < l) (hC : ∀ a b, IsCompact (C ∩ Icc a b ×ˢ univ)) (m a b R : ℝ) :
    IsCompact (Icc a b ×ˢ (C ∩ {p : ℝ × Ambient | |l * (p.1 - m)| ≤ R})) := by
  refine isCompact_Icc.prod ?_
  have : C ∩ {p : ℝ × Ambient | |l * (p.1 - m)| ≤ R} = C ∩ Icc (m - R / l) (m + R / l) ×ˢ univ := by
    ext p
    refine and_congr_right fun _ ↦ ?_
    simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_Icc, abs_mul, abs_of_pos hl,
      ← le_div_iff₀' hl, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [this]
  exact hC _ _

/-- The inverse of the sweep is continuous. -/
theorem continuousOn_inverse (h : Localised l m E C φ) (hφ : ContDiffOn ℝ ∞ φ C)
    (hC : ∀ a b, IsCompact (C ∩ Icc a b ×ˢ univ)) :
    ContinuousOn (invFunOn (sweepMap l m E φ) (heightCylinder C))
      (sweepMap l m E φ '' heightCylinder C) := by
  set f := sweepMap l m E φ
  set g := invFunOn f (heightCylinder C)
  have hgf : LeftInvOn g f (heightCylinder C) := h.injOn_sweepMap.leftInvOn_invFunOn
  refine Canon.continuousOn_of_leftInvOn_of_isCompact (s := heightCylinder C)
    (contDiffOn_sweepMap hφ).continuousOn h.injOn_sweepMap ?_ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rwa [hgf hp]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hgf hp]
  · intro y _
    set R := |l * (y.2.1 - m)| + 1
    refine ⟨Icc (y.1 - 1) (y.1 + 1) ×ˢ (C ∩ {p | |l * (p.1 - m)| ≤ max E R}),
      fun q hq ↦ ⟨trivial, hq.2.1⟩, isCompact_box h.pos hC _ _ _ _, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 y, z.1 ∈ Icc (y.1 - 1) (y.1 + 1) :=
      continuousAt_fst.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ z : SurfaceSpace in 𝓝 y, |l * (z.2.1 - m)| ≤ R :=
      (Continuous.continuousAt (f := fun z : SurfaceSpace ↦ |l * (z.2.1 - m)|)
        (by fun_prop)).eventually (eventually_le_nhds (lt_add_one _))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
    rintro _ ⟨p, hp, rfl⟩ hz1 hz2
    rw [hgf hp]
    exact ⟨hz1, hp.2, h.abs_le_of_abs_sweepMap_le hp.2 hz2⟩

/-- The image of the sweep is compact over compact parts of the plane. -/
theorem isCompact_image_inter (h : Localised l m E C φ) (hφ : ContDiffOn ℝ ∞ φ C)
    (hC : ∀ a b, IsCompact (C ∩ Icc a b ×ˢ univ)) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact (sweepMap l m E φ '' heightCylinder C ∩ heightTime ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : ℝ × ℝ ↦ l * (x.2 - m)) (by fun_prop)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ ↦ x.1) (by fun_prop)
  set Q := Icc (-B) B ×ˢ (C ∩ {p : ℝ × Ambient | |l * (p.1 - m)| ≤ max E R})
  have heq : sweepMap l m E φ '' heightCylinder C ∩ heightTime ⁻¹' K =
      sweepMap l m E φ '' Q ∩ heightTime ⁻¹' K := by
    refine Subset.antisymm ?_ (inter_subset_inter_left _ (image_mono fun q hq ↦ ⟨trivial, hq.2.1⟩))
    rintro _ ⟨⟨q, hq, rfl⟩, hqK⟩
    refine ⟨⟨q, ⟨abs_le.1 (hB _ hqK), hq.2, h.abs_le_of_abs_sweepMap_le hq.2 ?_⟩, rfl⟩, hqK⟩
    exact hR _ hqK
  rw [heq]
  refine ((isCompact_box h.pos hC _ _ _ _).image_of_continuousOn
    ((contDiffOn_sweepMap hφ).continuousOn.mono fun q hq ↦ ⟨trivial, hq.2.1⟩)).inter_right ?_
  exact hK.isClosed.preimage continuous_heightTime

/-- The sweep is injective on tangent vectors. -/
theorem eq_zero_of_fderivWithin (h : Localised l m E C φ) (hφ : ContDiffOn ℝ ∞ φ C)
    (hdφ : ∀ p ∈ C, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ C p),
      fderivWithin ℝ φ C p w = 0 → w = 0)
    {q : SurfaceSpace} (hq : q ∈ heightCylinder C) {w : SurfaceSpace}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ (heightCylinder C) q))
    (h0 : fderivWithin ℝ (sweepMap l m E φ) (heightCylinder C) q w = 0) : w = 0 := by
  obtain ⟨s, p⟩ := q
  obtain ⟨ds, dp⟩ := w
  have hp : p ∈ C := hq.2
  have hdp : dp ∈ Submodule.span ℝ (tangentConeAt ℝ C p) :=
    Canon.snd_mem_span (S := C) (q := (s, p)) (w := (ds, dp)) hw
  let P := ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)
  let Q := ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)
  have hJ : HasFDerivWithinAt (fun r : SurfaceSpace ↦ (r.1, (r.2, φ r.2)))
      (P.prod (Q.prod ((fderivWithin ℝ φ C p).comp Q))) (heightCylinder C) (s, p) :=
    hasFDerivWithinAt_fst.prodMk (hasFDerivWithinAt_snd.prodMk
      (((hφ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp (s, p)
        hasFDerivWithinAt_snd fun r hr ↦ hr.2))
  have hcomp := (((contDiff_sweepPair l m E).differentiable (by simp)
    (s, (p, φ p))).hasFDerivAt).comp_hasFDerivWithinAt (s, p) hJ
  have he : sweepMap l m E φ =
      sweepPair l m E ∘ fun r : SurfaceSpace ↦ (r.1, (r.2, φ r.2)) := rfl
  rw [he, fderivWithin_apply_of_mem_span hcomp hw] at h0
  set dp' := fderivWithin ℝ φ C p dp with hdp'
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    P, Q, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← hdp'] at h0
  -- read the vanishing in the rescaled coordinates
  have htr : fderiv ℝ (Canon.trackPair 0 E) (s, (timeScale l m p, timeScale l m (φ p)))
      (ds, ((l * dp.1, dp.2), (l * dp'.1, dp'.2))) = 0 := by
    set x : ℝ × ((ℝ × Ambient) × (ℝ × Ambient)) := (s, (p, φ p))
    set v : ℝ × ((ℝ × Ambient) × (ℝ × Ambient)) := (ds, (dp, dp'))
    have hline : HasDerivAt (fun r : ℝ ↦ sweepPair l m E (x + r • v)) 0 0 := by
      have := (((contDiff_sweepPair l m E).differentiable (by simp)
        x).hasFDerivAt).comp_hasDerivAt_of_eq
        (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp)
      exact this.congr_deriv (by simpa [v] using h0)
    have hT : HasDerivAt (fun r : ℝ ↦ Canon.trackPair 0 E
        (s + r * ds, (timeScale l m (p + r • dp), timeScale l m (φ p + r • dp')))) 0 0 := by
      have h21 : HasDerivAt (fun r : ℝ ↦ (sweepPair l m E (x + r • v)).2.1) 0 0 := by
        simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ)
          (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hline)
      have h22 : HasDerivAt (fun r : ℝ ↦ (sweepPair l m E (x + r • v)).2.2) 0 0 := by
        simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ)
          (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hline)
      have h11 : HasDerivAt (fun r : ℝ ↦ (sweepPair l m E (x + r • v)).1) 0 0 := by
        simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hline
      have h1 : HasDerivAt (fun r : ℝ ↦ ((sweepPair l m E (x + r • v)).1,
          (l * ((sweepPair l m E (x + r • v)).2.1 - m), (sweepPair l m E (x + r • v)).2.2)))
          ((0 : ℝ), (l * 0, (0 : Ambient))) 0 :=
        h11.prodMk (((h21.sub_const m).const_mul l).prodMk h22)
      have hfun : (fun r : ℝ ↦ Canon.trackPair 0 E
          (s + r * ds, (timeScale l m (p + r • dp), timeScale l m (φ p + r • dp')))) = fun r : ℝ ↦
          ((sweepPair l m E (x + r • v)).1, (l * ((sweepPair l m E (x + r • v)).2.1 - m),
            (sweepPair l m E (x + r • v)).2.2)) := by
        funext r
        simp [sweepPair, x, v, mul_div_cancel₀ _ h.pos.ne', Canon.trackPair]
      rw [hfun]
      exact h1.congr_deriv (by rw [mul_zero]; rfl)
    have hscale : ∀ a da : ℝ × Ambient, HasDerivAt (fun r : ℝ ↦ timeScale l m (a + r • da))
        (l * da.1, da.2) 0 := fun a da ↦ by
      have hl := ((hasDerivAt_id (0 : ℝ)).smul_const da).const_add a
      have hl1 : HasDerivAt (fun r : ℝ ↦ (a + r • da).1) da.1 0 := by
        simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hl
      have hl2 : HasDerivAt (fun r : ℝ ↦ (a + r • da).2) da.2 0 := by
        simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hl
      exact ((hl1.sub_const m).const_mul l).prodMk hl2
    have hin : HasDerivAt
        (fun r : ℝ ↦ (s + r * ds, (timeScale l m (p + r • dp), timeScale l m (φ p + r • dp'))))
        (ds, ((l * dp.1, dp.2), (l * dp'.1, dp'.2))) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s :
        HasDerivAt (fun r : ℝ ↦ s + r * ds) ds 0).prodMk ((hscale p dp).prodMk (hscale (φ p) dp'))
    exact ((((Canon.contDiff_trackPair 0 E).differentiable (by simp)
      _).hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) hin (by simp)).unique hT
  obtain ⟨rfl, hL, hU⟩ := Canon.TwoBordism.fderiv_trackPair_eq_zero htr
  have key := Canon.eq_zero_or_eq_zero_of_interpPosition (w := (l * dp.1, dp.2))
    (w' := (l * dp'.1, dp'.2)) hL hU (by
      rcases h.phase s hp with k | k | k | ⟨-, hfix, hfar, k⟩
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · have e : dp' = dp := by
          refine fderivWithin_apply_of_eventuallyEq_id ?_ hfix hdp
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            ((Continuous.continuousAt (f := fun x : ℝ × Ambient ↦ |l * (x.1 - m)|)
              (by fun_prop)).eventually (eventually_gt_nhds hfar))] with x hx hx'
          exact h.fixed x hx hx'
        exact Or.inr (Or.inr (Or.inr ⟨by rw [e], k, fun _ ↦ by rw [e]⟩)))
  have hzero : ∀ a : ℝ × Ambient, ((l * a.1, a.2) : ℝ × Ambient) = 0 → a = 0 := fun a ha ↦ by
    obtain ⟨ha1, ha2⟩ := Prod.mk_eq_zero.1 ha
    exact Prod.ext ((mul_eq_zero.1 ha1).resolve_left h.pos.ne') ha2
  rcases key with k | k
  · simp [hzero dp k]
  · simp [hdφ p hp dp hdp (hdp'.symm.trans (hzero dp' k))]

end Localised

end CobordismLow
