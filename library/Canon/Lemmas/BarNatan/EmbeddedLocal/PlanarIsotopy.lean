/-
Planar isotopies are isomorphisms of smoothings.
-/
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.Underlying.Functor
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Planar isotopies as isomorphisms

An isotopy of the disc that keeps the points of the circle carries a smoothing `S` to a smoothing
`S'`.  The surface that the moving curve sweeps out in the cylinder is an isomorphism from `S` to
`S'` in the category `Cob³(B)`, and the reversed isotopy gives its inverse.  When the embedding is
forgotten, this isomorphism renames the loops.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsDiscIsotopy Θ`: the family `Θ` moves the points inside the circle.
* `RefinedNotions.EmbeddedLocal.track Θ ρ S`: the surface with the curve `Θ (ρ t) '' S` at the level
  `t`.
* `RefinedNotions.EmbeddedLocal.trackIso`: the isomorphism.

## Main results

* `RefinedNotions.EmbeddedLocal.isCobordism_track`: the surface is a cobordism.
* `RefinedNotions.EmbeddedLocal.boundaryIsotopic_track`: it depends on the two ends of `ρ` only.
* `RefinedNotions.EmbeddedLocal.isUnderlying_transport_of_invOn`: homeomorphic surfaces have the same
  underlying cobordism, up to the names of the loops.
* `RefinedNotions.EmbeddedLocal.forget_map_trackIso`: the cobordism underlying a planar isotopy.
-/

open CategoryTheory Set Metric Function Topology Manifold BarNatan BarNatan.EmbeddedCob3
  CylinderCobordism Underlying FurtherNotions AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-! ### Isotopies of the disc -/

/-- The family `Θ` is an isotopy of the plane that keeps every point of the unit circle. -/
def IsDiscIsotopy (Θ : ℝ → ℂ → ℂ) : Prop :=
  IsSupportedFamily univ Θ ∧ ∀ t z, ‖z‖ = 1 → Θ t z = z

namespace IsDiscIsotopy

variable {Θ : ℝ → ℂ → ℂ} (h : IsDiscIsotopy Θ)
include h

/-- The inverse maps form an isotopy of the disc as well. -/
theorem exists_inverse :
    ∃ Θ', IsDiscIsotopy Θ' ∧ ∀ t z, Θ' t (Θ t z) = z ∧ Θ t (Θ' t z) = z := by
  obtain ⟨Θ', h1, h2⟩ := h.1.exists_inverse
  refine ⟨Θ', ⟨h1, fun t z hz => ?_⟩, h2⟩
  conv_lhs => rw [← h.2 t z hz]
  exact (h2 t z).1

/-- The isotopy starts at the identity. -/
theorem image_zero (X : Set ℂ) : Θ 0 '' X = X := by
  rw [image_congr fun x _ => h.1.2.1 x, image_id']

/-- Only points of the circle are moved to the circle, and they are kept. -/
theorem eq_of_norm_eq_one {t : ℝ} {z : ℂ} (hz : ‖Θ t z‖ = 1) : Θ t z = z :=
  (h.1.bijective t).1 (h.2 t _ hz)

/-- The disc is mapped into itself. -/
theorem norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) : ‖Θ t z‖ ≤ 1 := by
  by_contra! hlt
  have hc : Continuous fun s => ‖Θ s z‖ :=
    (h.1.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (0 : ℝ)) (mem_univ t)
    hc.continuousOn continuousOn_const (by rwa [h.1.2.1]) hlt.le
  have h1 : ‖z‖ = 1 := by rw [← h.eq_of_norm_eq_one hs, hs]
  rw [h.2 t z h1, h1] at hlt
  exact lt_irrefl _ hlt

/-- Vectors tangent to the circle are kept. -/
theorem fderiv_apply {z v : ℂ} (hz : ‖z‖ = 1) (hv : IsTangentToDisc z v) (t : ℝ) :
    fderiv ℝ (Θ t) z v = v := by
  have h1 : HasDerivAt (fun s : ℝ => z * Complex.exp (s * Complex.I)) (z * Complex.I) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul z
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => Θ t (z * Complex.exp (s * Complex.I)))
      (fderiv ℝ (Θ t) z (z * Complex.I)) 0 := by
    have h3 : HasFDerivAt (Θ t) (fderiv ℝ (Θ t) z) (z * Complex.exp ((0 : ℝ) * Complex.I)) := by
      simpa using ((h.1.contDiff t).differentiable (by simp) z).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun s : ℝ => Θ t (z * Complex.exp (s * Complex.I))) =
      fun s : ℝ => z * Complex.exp (s * Complex.I) := funext fun s =>
    h.2 t _ (by rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h4 : v = (z.re * v.im - z.im * v.re) • (z * Complex.I) := by
    have h5 := hv hz
    have h6 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    apply Complex.ext
    · simp
      linear_combination (-v.re) * h6 + z.re * h5
    · simp
      linear_combination (-v.im) * h6 + z.im * h5
  rw [h4, map_smul, h2.unique (h3 ▸ h1)]

/-- A regular equation of a curve in the disc is moved to a regular equation of the moved curve. -/
theorem exists_tangent {w : ℂ} {g : ℂ → ℝ} (hv : ∃ v, IsTangentToDisc w v ∧ fderiv ℝ g w v ≠ 0)
    (t : ℝ) : ∃ v, IsTangentToDisc (Θ t w) v ∧ ∀ F : ℂ → ℝ, DifferentiableAt ℝ F (Θ t w) →
      (∀ x, F (Θ t x) = g x) → fderiv ℝ F (Θ t w) v ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := hv
  refine ⟨fderiv ℝ (Θ t) w v, fun h1 => ?_, fun F hF hFg => ?_⟩
  · have e := h.eq_of_norm_eq_one h1
    rw [e] at h1 ⊢
    rw [h.fderiv_apply h1 hv]
    exact hv h1
  · rw [← funext hFg, show (fun x => F (Θ t x)) = F ∘ Θ t from rfl,
      fderiv_comp w hF ((h.1.contDiff t).differentiable (by simp) w)] at hne
    exact hne

end IsDiscIsotopy

/-! ### The surface swept out by a moving curve -/

/-- The surface in the cylinder that has the curve `Θ (ρ t) '' S` at the level `t`. -/
def track (Θ : ℝ → ℂ → ℂ) (ρ : ℝ → ℝ) (S : Set ℂ) : Set (ℂ × ℝ) :=
  {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 ∈ Θ (ρ q.2) '' S}

section Track

variable {Θ : ℝ → ℂ → ℂ} {B S T T' : Set ℂ} {ρ ρ' : ℝ → ℝ}

/-- A moved smoothing is a smoothing. -/
theorem isSmoothing_image (h : IsDiscIsotopy Θ) (hS : IsSmoothing B S) (t : ℝ) :
    IsSmoothing B (Θ t '' S) := by
  obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
  obtain ⟨hB, hc, hsub, hn, hSB⟩ := hS
  have hmem : ∀ q, q ∈ Θ t '' S ↔ Θ' t q ∈ S := fun q =>
    ⟨fun ⟨x, hx, e⟩ => e ▸ (hinv t x).1.symm ▸ hx, fun hq => ⟨_, hq, (hinv t q).2⟩⟩
  refine ⟨hB, hc.image (h.1.contDiff t).continuous, image_subset_iff.2 fun x hx =>
    mem_closedBall_zero_iff.2 (h.norm_le_one (mem_closedBall_zero_iff.1 (hsub hx)) t), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, g, hU, hxU, hg, hv, heq⟩ := hn x hx
    have hg' : ContDiff ℝ ∞ fun q => g (Θ' t q) := hg.comp (h'.1.contDiff t)
    refine ⟨Θ' t ⁻¹' U, fun q => g (Θ' t q), hU.preimage (h'.1.contDiff t).continuous,
      by rwa [mem_preimage, (hinv t x).1], hg', fun q hq => ?_, ?_⟩
    · obtain ⟨v, hv, hne⟩ := h.exists_tangent (hv _ hq) t
      rw [(hinv t q).2] at hv hne
      exact ⟨v, hv, hne _ (hg'.differentiable (by simp) q) fun y => by rw [(hinv t y).1]⟩
    · ext q
      have h1 := Set.ext_iff.1 heq (Θ' t q)
      have h2 : q ∈ closedBall (0 : ℂ) 1 ↔ Θ' t q ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
        exact ⟨fun h2 => h'.norm_le_one h2 t, fun h2 => (hinv t q).2 ▸ h.norm_le_one h2 t⟩
      rw [mem_inter_iff, hmem]
      exact h1.trans (and_congr_right fun _ => and_congr_left fun _ => h2.symm)
  · ext q
    rw [← hSB]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      have e := h.eq_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hq)
      rw [e] at hq ⊢
      exact ⟨hx, hq⟩
    · exact fun hq => ⟨⟨q, hq.1, h.2 t q (mem_sphere_zero_iff_norm.1 hq.2)⟩, hq.2⟩

/-- **The surface swept out by a moving smoothing** is a cobordism. -/
theorem isCobordism_track (h : IsDiscIsotopy Θ) (hS : IsSmoothing B S) (hρ : ContDiff ℝ ∞ ρ)
    (h0 : Θ (ρ 0) '' S = T) (h1 : Θ (ρ 1) '' S = T') : IsCobordism B T T' (track Θ ρ S) := by
  obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
  obtain ⟨hB, hc, hsub, hn, hSB⟩ := id hS
  have hmem : ∀ q, q ∈ track Θ ρ S ↔ q.2 ∈ Icc (0 : ℝ) 1 ∧ Θ' (ρ q.2) q.1 ∈ S := fun q =>
    and_congr_right fun _ => ⟨fun ⟨x, hx, e⟩ => e ▸ (hinv _ x).1.symm ▸ hx,
      fun hq => ⟨_, hq, (hinv _ _).2⟩⟩
  have hball : ∀ q : ℂ × ℝ, q.1 ∈ closedBall (0 : ℂ) 1 ↔ Θ' (ρ q.2) q.1 ∈ closedBall (0 : ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact ⟨fun h2 => h'.norm_le_one h2 _, fun h2 => (hinv _ q.1).2 ▸ h.norm_le_one h2 _⟩
  have hs : ContDiff ℝ ∞ fun q : ℂ × ℝ => Θ' (ρ q.2) q.1 :=
    h'.1.1.comp ((hρ.comp contDiff_snd).prodMk contDiff_fst)
  refine ⟨h0 ▸ isSmoothing_image h hS _, h1 ▸ isSmoothing_image h hS _, ?_,
    fun q hq => ⟨(hball q).2 (hsub ((hmem q).1 hq).2), hq.1⟩, fun p hp => ?_, fun z => ?_,
    fun z => ?_, fun z t hz => ?_⟩
  · have e : track Θ ρ S = (fun q : ℂ × ℝ => (Θ (ρ q.2) q.1, q.2)) '' S ×ˢ Icc (0 : ℝ) 1 := by
      ext q
      constructor
      · rintro ⟨ht, x, hx, e⟩
        exact ⟨(x, q.2), ⟨hx, ht⟩, Prod.ext e rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp.2, p.1, hp.1, rfl⟩
    rw [e]
    exact (hc.prod isCompact_Icc).image ((h.1.1.continuous.comp ((hρ.continuous.comp
      continuous_snd).prodMk continuous_fst)).prodMk continuous_snd)
  · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hn _ ((hmem p).1 hp).2
    have hg' : ContDiff ℝ ∞ fun q : ℂ × ℝ => g (Θ' (ρ q.2) q.1) := hg.comp hs
    refine ⟨(fun q : ℂ × ℝ => Θ' (ρ q.2) q.1) ⁻¹' U, _, hU.preimage hs.continuous, hpU, hg',
      fun q hq => ?_, ?_⟩
    · obtain ⟨v, hv, hne⟩ := h.exists_tangent (hv _ hq) (ρ q.2)
      rw [(hinv _ _).2] at hv hne
      refine ⟨(v, 0), ⟨hv, fun _ => rfl⟩, ?_⟩
      have h2 : HasFDerivAt (fun z : ℂ => g (Θ' (ρ q.2) z))
          ((fderiv ℝ (fun q : ℂ × ℝ => g (Θ' (ρ q.2) q.1)) q).comp
            (ContinuousLinearMap.inl ℝ ℂ ℝ)) q.1 :=
        HasFDerivAt.comp (f := fun z : ℂ => (z, q.2)) q.1
          (hg'.differentiable (by simp) q).hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
      have h3 := hne _ h2.differentiableAt fun y => by rw [(hinv _ y).1]
      rwa [h2.fderiv] at h3
    · ext q
      have h2 := Set.ext_iff.1 heq (Θ' (ρ q.2) q.1)
      constructor
      · rintro ⟨hq, hqU⟩
        have h3 := h2.1 ⟨((hmem q).1 hq).2, hqU⟩
        exact ⟨hqU, ⟨(hball q).2 h3.2.1, hq.1⟩, h3.2.2⟩
      · rintro ⟨hqU, hqc, hq0⟩
        exact ⟨(hmem q).2 ⟨hqc.2, (h2.2 ⟨hqU, (hball q).1 hqc.1, hq0⟩).1⟩, hqU⟩
  · rw [← h0]
    simp [track]
  · rw [← h1]
    simp [track]
  · rw [hmem, ← hSB, h'.2 _ z hz, and_comm, mem_inter_iff, mem_sphere_zero_iff_norm,
      and_iff_left hz]

/-- The surface is vertical near the two discs if the curve does not move there. -/
theorem isVertical_track (h0 : ∀ t ≤ 1 / 6, ρ t = ρ 0) (h1 : ∀ t ≥ 5 / 6, ρ t = ρ 1) :
    IsVertical (track Θ ρ S) := by
  refine ⟨1 / 6, by norm_num, fun z t => ⟨fun ht0 ht => ?_, fun ht ht1 => ?_⟩⟩
  · have h2 : t ≤ 1 := by linarith
    simp [track, h0 t ht.le, ht0, h2]
  · have h2 : 0 ≤ t := by linarith
    simp [track, h1 t (by linarith), ht1, h2]

/-- The surface depends, up to isotopy, only on the motion near the two discs. -/
theorem boundaryIsotopic_track (h : IsDiscIsotopy Θ) (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : ContDiff ℝ ∞ ρ') (heq : ∀ t, t ≤ 1 / 6 ∨ 5 / 6 ≤ t → ρ' t = ρ t) :
    BoundaryIsotopic (track Θ ρ S) (track Θ ρ' S) := by
  obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
  let σ : ℝ → ℝ → ℝ := fun s t => ρ t + s * (ρ' t - ρ t)
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => σ x.1 x.2.2 :=
    (hρ.comp contDiff_snd.snd).add
      (contDiff_fst.mul ((hρ'.comp contDiff_snd.snd).sub (hρ.comp contDiff_snd.snd)))
  have key : ∀ {Φ Ψ : ℝ → ℂ → ℂ}, IsDiscIsotopy Φ → IsDiscIsotopy Ψ →
      ∀ a b : ℝ → ℝ, ∀ p ∈ solidCylinder, (Φ (a p.2) (Ψ (b p.2) p.1), p.2) ∈ solidCylinder :=
    fun hΦ hΨ a b p hp => ⟨mem_closedBall_zero_iff.2 (hΦ.norm_le_one (hΨ.norm_le_one
      (mem_closedBall_zero_iff.1 hp.1) _) _), hp.2⟩
  refine ⟨fun s q => (Θ (σ s q.2) (Θ' (ρ q.2) q.1), q.2), 1 / 6, by norm_num, ?_, fun s _ => ?_,
    fun p _ => ?_, ?_⟩
  · exact ((h.1.1.comp (hσ.prodMk (h'.1.1.comp ((hρ.comp contDiff_snd.snd).prodMk
      contDiff_snd.fst)))).prodMk contDiff_snd.snd).contDiffOn
  · refine ⟨fun q => (Θ (ρ q.2) (Θ' (σ s q.2) q.1), q.2), ?_, fun p hp => key h h' (σ s) ρ p hp,
      fun p hp => key h h' ρ (σ s) p hp, fun p hp => ⟨?_, ?_, fun hp1 => ?_, fun ht => ?_⟩⟩
    · have hσs : ContDiff ℝ ∞ fun q : ℂ × ℝ => σ s q.2 :=
        hσ.comp (contDiff_const.prodMk contDiff_id)
      exact ((h.1.1.comp ((hρ.comp contDiff_snd).prodMk (h'.1.1.comp
        (hσs.prodMk contDiff_fst)))).prodMk contDiff_snd).contDiffOn
    · exact Prod.ext (by simp only [(hinv _ _).1, (hinv _ _).2]) rfl
    · exact Prod.ext (by simp only [(hinv _ _).1, (hinv _ _).2]) rfl
    · simp only [h'.2 _ _ hp1, h.2 _ _ hp1, and_self]
    · have h2 : σ s p.2 = ρ p.2 := by
        simp only [σ, heq p.2 (ht.imp le_of_lt fun h => by linarith), sub_self, mul_zero, add_zero]
      exact Prod.ext (by simp only [h2, (hinv _ _).2]) rfl
  · exact Prod.ext (by simp only [σ, zero_mul, add_zero, (hinv _ _).2]) rfl
  · have h1 : ∀ t, σ 1 t = ρ' t := fun t => by simp [σ]
    ext q
    constructor
    · rintro ⟨p, ⟨ht, x, hx, e⟩, rfl⟩
      exact ⟨ht, x, hx, by simp only [h1, ← e, (hinv _ _).1]⟩
    · rintro ⟨ht, x, hx, e⟩
      exact ⟨(Θ (ρ q.2) x, q.2), ⟨ht, x, hx, rfl⟩,
        Prod.ext (by simp only [h1, (hinv _ _).1, e]) rfl⟩

/-- Two motions one after the other. -/
theorem stack_track {ρ₀ ρ₁ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, ρ t = ρ₀ (2 * t))
    (h1 : ∀ t ≥ 1 / 2, ρ t = ρ₁ (2 * t - 1)) :
    stack (track Θ ρ₁ S) (track Θ ρ₀ S) = track Θ ρ S := by
  ext q
  constructor
  · rintro (⟨ht, hq⟩ | ⟨ht, hq⟩)
    · have h2 : q.2 ≤ 1 / 2 := by linarith [ht.2]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, by rwa [h0 _ h2]⟩
    · have h2 : q.2 ≥ 1 / 2 := by linarith [ht.1]
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, by rwa [h1 _ h2]⟩
  · rintro ⟨ht, hq⟩
    rcases le_total q.2 (1 / 2) with h2 | h2
    · exact Or.inl ⟨⟨by linarith [ht.1], by linarith⟩, by rwa [← h0 _ h2]⟩
    · exact Or.inr ⟨⟨by linarith, by linarith [ht.2]⟩, by rwa [← h1 _ h2]⟩

end Track

/-! ### The isomorphism -/

/-- A smooth function that grows from `0` to `1` between `1 / 3` and `2 / 3`. -/
def ramp (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - 1)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem ramp_of_le {t : ℝ} (ht : t ≤ 1 / 3) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section Iso

variable {Θ : ℝ → ℂ → ℂ} (h : IsDiscIsotopy Θ) {B : Set ℂ} {S S' : EmbeddedCob3 B}
  (hS : Θ 1 '' curve S = curve S')

/-- A curve that does not move sweeps out a curtain. -/
theorem track_const (a : ℝ) (X : Set ℂ) : track Θ (fun _ => a) X = curtain (Θ a '' X) :=
  Set.ext fun _ => and_comm

include h in
/-- The surface of an isotopy on top of that of the reversed isotopy is isotopic to a curtain. -/
theorem boundaryIsotopic_stack_track (X : Set ℂ) :
    BoundaryIsotopic (stack (track Θ (fun t => ramp (1 - t)) X) (track Θ ramp X)) (curtain X) := by
  have e : curtain X = track Θ (fun _ => 0) X := by rw [track_const, h.image_zero]
  rw [e, stack_track (ρ := fun t => ramp (2 * t) * ramp (2 - 2 * t))
    (fun t ht => by rw [ramp_of_ge (t := 2 - 2 * t) (by linarith), mul_one])
    fun t ht => by
      rw [ramp_of_ge (t := 2 * t) (by linarith), one_mul]
      ring_nf]
  refine boundaryIsotopic_track h ((contDiff_ramp.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_ramp.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))) contDiff_const
    fun t ht => ?_
  rcases ht with ht | ht
  · rw [ramp_of_le (t := 2 * t) (by linarith), zero_mul]
  · rw [ramp_of_le (t := 2 - 2 * t) (by linarith), mul_zero]

include h in
/-- The surface of the reversed isotopy on top of that of the isotopy is isotopic to a curtain. -/
theorem boundaryIsotopic_stack_track' (X : Set ℂ) :
    BoundaryIsotopic (stack (track Θ ramp X) (track Θ (fun t => ramp (1 - t)) X))
      (curtain (Θ 1 '' X)) := by
  rw [← track_const, stack_track (ρ := fun t => ramp (1 - 2 * t) + ramp (2 * t - 1))
    (fun t ht => by rw [ramp_of_le (t := 2 * t - 1) (by linarith), add_zero])
    fun t ht => by rw [ramp_of_le (t := 1 - 2 * t) (by linarith), zero_add]]
  refine boundaryIsotopic_track h ((contDiff_ramp.comp (contDiff_const.sub (contDiff_const.mul
    contDiff_id))).add (contDiff_ramp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    contDiff_const fun t ht => ?_
  rcases ht with ht | ht
  · rw [ramp_of_ge (t := 1 - 2 * t) (by linarith), ramp_of_le (t := 2 * t - 1) (by linarith),
      add_zero]
  · rw [ramp_of_le (t := 1 - 2 * t) (by linarith), ramp_of_ge (t := 2 * t - 1) (by linarith),
      zero_add]

include h hS in
/-- A curve that moves from the top to the bottom sweeps out a cobordism. -/
theorem isCobordism_track_ramp : IsCobordism B (curve S') (curve S)
    (track Θ (fun t => ramp (1 - t)) (curve S)) :=
  isCobordism_track h S.2 (contDiff_ramp.comp (contDiff_const.sub contDiff_id))
    (by rwa [ramp_of_ge (by norm_num)]) (by rw [ramp_of_le (by norm_num), h.image_zero])

/-- A curve that moves from the top to the bottom sweeps out a vertical surface near the ends. -/
theorem isVertical_track_ramp (X : Set ℂ) : IsVertical (track Θ (fun t => ramp (1 - t)) X) :=
  isVertical_track (fun t ht => by rw [ramp_of_ge (by linarith), ramp_of_ge (by norm_num)])
    fun t ht => by rw [ramp_of_le (by linarith), ramp_of_le (by norm_num)]

/-- **A planar isotopy is an isomorphism** of smoothings: the surface that the moving curve sweeps
out. -/
def trackIso : S ≅ S' where
  hom := homMk _ (isCobordism_track_ramp h hS) (isVertical_track_ramp _)
  inv := homMk (track Θ ramp (curve S))
    (isCobordism_track h S.2 contDiff_ramp (by rw [ramp_of_le (by norm_num), h.image_zero])
      (by rwa [ramp_of_ge (by norm_num)]))
    (isVertical_track (fun t ht => by rw [ramp_of_le (by linarith), ramp_of_le (by norm_num)])
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_of_ge (by norm_num)])
  hom_inv_id := Quotient.sound (boundaryIsotopic_stack_track h (curve S))
  inv_hom_id := Quotient.sound (show BoundaryIsotopic _ (curtain (curve S')) from
    hS ▸ boundaryIsotopic_stack_track' h (curve S))

end Iso

/-! ### The underlying cobordism -/

section Underlying

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {hb : StrictMono fun i => (b i).arg}
  {hS : IsSmoothing (range b) S} {hS' : IsSmoothing (range b) S'}

/-- A homeomorphism of the plane that keeps the points of the circle maps loops to loops. -/
theorem image_mem_pieces {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S') {K : Set ℂ}
    (hK : K ∈ pieces S ∧ Disjoint K (sphere 0 1)) :
    e '' K ∈ pieces S' ∧ Disjoint (e '' K) (sphere 0 1) := by
  refine ⟨heS ▸ pieces_image e ▸ mem_image_of_mem _ hK.1, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hez
  have h1 : e z = z := e.injective (he _ (mem_sphere_zero_iff_norm.1 hez))
  exact disjoint_left.1 hK.2 hz (h1 ▸ hez)

variable (hb hS hS') in
/-- **A homeomorphism of the plane that keeps the points of the circle** renames the loops of a
smoothing. -/
def isoOfHomeomorph (e : ℂ ≃ₜ ℂ) (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S') :
    (smoothing hb hS).Iso (smoothing hb hS') where
  pair_eq i := by
    have hinj := injective_of_strictMono_arg hb
    have h1 := (mem_component_iff hinj hS (i := i)).2 (Or.inr rfl)
    have h2 := e.image_connectedComponentIn (mem_of_isSmoothing hS i).1 ▸ mem_image_of_mem e h1
    rw [heS, he _ (mem_of_isSmoothing hS _).2, he _ (mem_of_isSmoothing hS _).2] at h2
    exact ((mem_component_iff hinj hS').1 h2).resolve_left (otherEnd_ne hinj hS i)
  loop :=
    { toFun := fun K => ⟨e '' K.1, image_mem_pieces he heS K.2⟩
      invFun := fun K => ⟨e.symm '' K.1, image_mem_pieces
        (fun z hz => e.symm_apply_eq.2 (he z hz).symm)
        (by rw [← heS, ← image_comp, e.symm_comp_self, image_id]) K.2⟩
      left_inv := fun K => Subtype.ext (e.toEquiv.symm_image_image K.1)
      right_inv := fun K => Subtype.ext (e.toEquiv.image_symm_image K.1) }

/-- Maps that carry every component to the same set carry the curve to the same set. -/
theorem image_eq_of_pieces {f g : ℂ → ℂ} (h : ∀ K ∈ pieces S, f '' K = g '' K) :
    f '' S = g '' S := by
  have key : ∀ {f g : ℂ → ℂ}, (∀ K ∈ pieces S, f '' K = g '' K) → f '' S ⊆ g '' S := by
    rintro f g hfg _ ⟨x, hx, rfl⟩
    exact image_mono (connectedComponentIn_subset S x) (hfg _ ⟨x, hx, rfl⟩ ▸
      mem_image_of_mem f (mem_connectedComponentIn hx))
  exact Subset.antisymm (key h) (key fun K hK => (h K hK).symm)

section Homeomorph

variable {T T' : Set ℂ} {hT : IsSmoothing (range b) T} {hT' : IsSmoothing (range b) T'}
  {C C' : Set (ℂ × ℝ)} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}

/-- **Homeomorphic surfaces** have the same underlying cobordism, up to the names of the loops, if
the homeomorphism respects the edges and the boundary. -/
theorem isUnderlying_transport_of_invOn (h : IsUnderlying hb hS hS' C X)
    (hC : IsCobordism (range b) S' S C) (hC' : IsCobordism (range b) T' T C')
    (a : (smoothing hb hS).Iso (smoothing hb hT)) (a' : (smoothing hb hS').Iso (smoothing hb hT'))
    {f g : ℂ × ℝ → ℂ × ℝ} (hf : ContinuousOn f C) (hg : ContinuousOn g C') (hm : MapsTo f C C')
    (hm' : MapsTo g C' C) (hi : InvOn g f C C')
    (he : ∀ x, ∃ p ∈ edge hb hS hS' x, f p ∈ edge hb hT hT' (portEquiv a a' x))
    (hin : ∀ p ∈ C, f p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsUnderlying hb hT hT' C' (X.transport a a') := by
  have hcomp : ∀ y, component C' (edge hb hT hT' y) =
      f '' component C (edge hb hS hS' ((portEquiv a a').symm y)) := by
    intro y
    obtain ⟨p, hp, hfp⟩ := he ((portEquiv a a').symm y)
    rw [Equiv.apply_symm_apply] at hfp
    rw [component_eq (isConnected_edge hb hS hS' _).isPreconnected (edge_subset hb hS hC _) hp,
      component_eq (isConnected_edge hb hT hT' y).isPreconnected (edge_subset hb hT hC' y) hfp,
      image_connectedComponentIn_of_invOn hf hg hm hi hm' (edge_subset hb hS hC _ hp)]
  have hsub : ∀ x, component C (edge hb hS hS' x) ⊆ C := fun x =>
    subset_of_mem_pieces (component_mem_pieces (isConnected_edge hb hS hS' x)
      (edge_subset hb hS hC x))
  have hinj : ∀ {P Q}, P ⊆ C → Q ⊆ C → (f '' P = f '' Q ↔ P = Q) := fun hP hQ =>
    hi.1.injOn.image_eq_image_iff hP hQ
  have hχ : ∀ {P}, P ⊆ C → eulerCharacteristic ↥(f '' P) = eulerCharacteristic P := fun hP => by
    obtain ⟨e⟩ := nonempty_homeomorph_image hf hg hm hi hP
    exact (eulerCharacteristic_eq_of_homeomorph e).symm
  refine ⟨fun x y => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hcomp, hcomp, hinj (hsub _) (hsub _), ← h.rel_iff]
    rfl
  · rw [hcomp, hχ (hsub _), h.euler_eq, Cobordism.transport_cls, circleCount_map]
    rfl
  have himg : {P ∈ closedPieces C' | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
      image f '' {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} := by
    ext P
    constructor
    · rintro ⟨⟨⟨y, hy, rfl⟩, hPi⟩, hP⟩
      have h1 := image_connectedComponentIn_of_invOn hf hg hm hi hm' (hm' hy)
      rw [hi.2 hy] at h1
      have h2 := connectedComponentIn_subset C (g y)
      refine ⟨_, ⟨⟨⟨g y, hm' hy, rfl⟩, fun p hp => (hin p (h2 hp)).1 (hPi ?_)⟩, ?_⟩, h1⟩
      · exact h1 ▸ mem_image_of_mem f hp
      · rw [← hχ h2, h1, hP]
    · rintro ⟨_, ⟨⟨⟨x, hx, rfl⟩, hPi⟩, hP⟩, rfl⟩
      have h2 := connectedComponentIn_subset C x
      refine ⟨⟨⟨f x, hm hx, (image_connectedComponentIn_of_invOn hf hg hm hi hm' hx).symm⟩, ?_⟩, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact (hin p (h2 hp)).2 (hPi hp)
      · rw [hχ h2, hP]
  rw [himg, InjOn.ncard_image fun P hP Q hQ => (hinj (subset_of_mem_pieces hP.1.1)
    (subset_of_mem_pieces hQ.1.1)).1, Cobordism.transport_closed, h.count_closed]

/-- **A homeomorphism that keeps the levels and the side wall** carries a surface to a surface with
the same underlying cobordism, up to the names of the loops at the two ends. -/
theorem isUnderlying_image (h : IsUnderlying hb hS hS' C X)
    (hC : IsCobordism (range b) S' S C) {E : ℝ → ℂ ≃ₜ ℂ}
    (hE : Continuous fun q : ℂ × ℝ => E q.2 q.1)
    (hE' : Continuous fun q : ℂ × ℝ => (E q.2).symm q.1) (hE1 : ∀ t z, ‖z‖ = 1 → E t z = z)
    (hC' : IsCobordism (range b) T' T ((fun q => (E q.2 q.1, q.2)) '' C)) (hST : E 1 '' S = T)
    (hST' : E 0 '' S' = T') :
    IsUnderlying hb hT hT' ((fun q => (E q.2 q.1, q.2)) '' C)
      (X.transport (isoOfHomeomorph hb hS hT (E 1) (hE1 1) hST)
        (isoOfHomeomorph hb hS' hT' (E 0) (hE1 0) hST')) := by
  have hfg : ∀ q : ℂ × ℝ, ((E q.2).symm (E q.2 q.1), q.2) = q := fun q =>
    Prod.ext ((E q.2).symm_apply_apply _) rfl
  refine isUnderlying_transport_of_invOn h hC hC' _ _ (g := fun q => ((E q.2).symm q.1, q.2))
    (hE.prodMk continuous_snd).continuousOn (hE'.prodMk continuous_snd).continuousOn
    (mapsTo_image _ _) ?_ ⟨fun q _ => hfg q, fun q _ => Prod.ext ((E q.2).apply_symm_apply _) rfl⟩
    (fun x => ?_) fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact mem_of_eq_of_mem (hfg q) hq
  · rcases x with i | K | K
    · exact ⟨(b i, 0), ⟨rfl, by simp⟩, hE1 _ _ (mem_of_isSmoothing hS i).2, by simp⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(z, 1), ⟨hz, rfl⟩, mem_image_of_mem _ hz, rfl⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(z, 0), ⟨hz, rfl⟩, mem_image_of_mem _ hz, rfl⟩
  · have h1 := mem_closedBall_zero_iff.1 (hC.2.2.2.1 hq).1
    have h2 := mem_closedBall_zero_iff.1 (hC'.2.2.2.1 (mem_image_of_mem _ hq)).1
    refine and_congr_left fun _ => ?_
    rw [mem_ball_zero_iff, mem_ball_zero_iff, h1.lt_iff_ne, h2.lt_iff_ne]
    refine not_congr ⟨fun h => ?_, fun h => (congrArg norm (hE1 _ _ h)).trans h⟩
    rwa [(E q.2).injective (hE1 q.2 _ h)] at h

end Homeomorph

/-- **The cobordism underlying a surface** whose levels are the positions of a curve that moves
continuously from the top to the bottom renames the loops. -/
theorem isUnderlying_of_levels {C : Set (ℂ × ℝ)} (hC : IsCobordism (range b) S' S C)
    {E : ℝ → ℂ ≃ₜ ℂ} (hE : Continuous fun q : ℂ × ℝ => E q.2 q.1)
    (hE' : Continuous fun q : ℂ × ℝ => (E q.2).symm q.1) (hE1 : ∀ t z, ‖z‖ = 1 → E t z = z)
    (h1 : ∀ z, E 1 z = z) (hlev : ∀ q, q ∈ C ↔ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 ∈ E q.2 '' S)
    {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S')
    (heE : ∀ K ∈ pieces S, E 0 '' K = e '' K) :
    IsUnderlying hb hS hS' C (Cobordism.ofIso (isoOfHomeomorph hb hS hS' e he heS)) := by
  have hCE : (fun q => (E q.2 q.1, q.2)) '' curtain S = C := by
    ext q
    rw [hlev]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.2, p.1, hp.1, rfl⟩
    · rintro ⟨ht, x, hx, h⟩
      exact ⟨(x, q.2), ⟨hx, ht⟩, Prod.ext h rfl⟩
  subst hCE
  have hid : ∀ K, E 1 '' K = K := fun K => (image_congr fun z _ => h1 z).trans (image_id' K)
  have e1 : .refl _ = isoOfHomeomorph hb hS hS (E 1) (hE1 1) (hid S) :=
    Smoothing.Iso.ext (Equiv.ext fun K => Subtype.ext (hid K.1).symm)
  have e2 : isoOfHomeomorph hb hS hS' e he heS =
      isoOfHomeomorph hb hS hS' (E 0) (hE1 0) ((image_eq_of_pieces heE).trans heS) :=
    Smoothing.Iso.ext (Equiv.ext fun K => Subtype.ext (heE K.1 K.2.1).symm)
  rw [Cobordism.ofIso, e1, e2]
  exact isUnderlying_image isUnderlying_curtain (isCobordism_curtain hS) hE hE' hE1 hC _ _

/-- The surface that an isotopy of the disc sweeps out from the top to the bottom renames the
loops. -/
theorem isUnderlying_track {Θ : ℝ → ℂ → ℂ} (h : IsDiscIsotopy Θ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h0 : ρ 0 = 1) (h1 : ρ 1 = 0) {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S')
    (heΘ : ∀ K ∈ pieces S, Θ 1 '' K = e '' K) :
    IsUnderlying hb hS hS' (track Θ ρ S)
      (Cobordism.ofIso (isoOfHomeomorph hb hS hS' e he heS)) := by
  obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
  have hc : ∀ {Θ}, IsDiscIsotopy Θ → Continuous fun q : ℂ × ℝ => Θ (ρ q.2) q.1 := fun h =>
    h.1.1.continuous.comp ((hρ.continuous.comp continuous_snd).prodMk continuous_fst)
  exact isUnderlying_of_levels
    (E := fun t => ⟨⟨Θ (ρ t), Θ' (ρ t), fun z => (hinv _ z).1, fun z => (hinv _ z).2⟩,
      (h.1.contDiff _).continuous, (h'.1.contDiff _).continuous⟩)
    (isCobordism_track h hS hρ (by rw [h0, image_eq_of_pieces heΘ, heS]) (by rw [h1, h.image_zero]))
    (hc h) (hc h') (fun t => h.2 _) (fun z => (congrArg (Θ · z) h1).trans (h.1.2.1 z))
    (fun q => Iff.rfl) he heS fun K hK => (congrArg (Θ · '' K) h0).trans (heΘ K hK)

/-- **Forgetting the embedding**, a planar isotopy renames the loops. -/
theorem forget_map_trackIso {B : Set ℂ} (hb : StrictMono fun i => (b i).arg) (hB : range b = B)
    {S S' : EmbeddedCob3 B} {Θ : ℝ → ℂ → ℂ} (h : IsDiscIsotopy Θ) (hS : Θ 1 '' curve S = curve S')
    {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' curve S = curve S')
    (heΘ : ∀ K ∈ pieces (curve S), Θ 1 '' K = e '' K) :
    (forget hb hB).map (trackIso h hS).hom = Cob3.homMk (Cobordism.ofIso (isoOfHomeomorph hb
      (isSmoothing_of_range_eq hB S) (isSmoothing_of_range_eq hB S') e he heS)) := by
  rw [trackIso, forget_map_homMk_eq_iff]
  exact isUnderlying_track h (contDiff_ramp.comp (contDiff_const.sub contDiff_id))
    (ramp_of_ge (by norm_num)) (ramp_of_le (by norm_num)) he heS heΘ

end Underlying

end RefinedNotions.EmbeddedLocal
