/-
Isotopic link cobordisms give isotopic surfaces in the four-ball.
-/
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Isotopies of cobordisms in the ball

A link cobordism to the empty link is a surface in the four-ball.  An isotopy of cobordisms that
fixes the ends is, after it is cut off far away, an isotopy of the ball that fixes the boundary
sphere.

## Main results

* `Checks.BallSurface.smoothlyIsotopicRelBoundary_of_isotopicB`
-/

open scoped Manifold ContDiff
open Metric Set Function Knot

noncomputable section

namespace Checks.BallSurface

/-- Space times time. -/
private abbrev Slab : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The space of the ball. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- **Isotopic cobordisms give isotopic surfaces.**  Two cobordisms from a link to the empty link
that are isotopic relative to their ends give surfaces in the ball that are smoothly isotopic
relative to the boundary. -/
theorem smoothlyIsotopicRelBoundary_of_isotopicB {C C' : LinkCobordism L E} (h : C.IsotopicB C') :
    SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface := by
  obtain ⟨ψ, hψ, h0, hfix, himg, -⟩ := h
  obtain ⟨A, hA, hSA⟩ := C.exists_isCompact_levels
  obtain ⟨χ, hχ, hχ0, hχfix, ⟨B, hB, hout⟩, heq⟩ := exists_family_eq_on_prod ψ hψ h0 hfix hA
  -- the motion on a copy of the space of the ball
  let e : E4 ≃L[ℝ] Slab := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let G : Set E4 := e ⁻¹' {q | q.2 < 2}
  have hsup : Manifold.IsSupportedFamily G fun u x => e.symm (χ u (e x)) := by
    refine ⟨e.symm.contDiff.comp (hχ.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
      fun x => by simp [hχ0], ⟨fun u x => e.symm ((χ u).symm (e x)), e.symm.contDiff.comp
        ((contDiff_symm_family χ hχ).comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
        fun u x => by simp⟩, e.symm '' (B ×ˢ Icc (0 : ℝ) 1),
      (hB.prod isCompact_Icc).image e.symm.continuous, ?_, fun u x hx => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      show (e (e.symm q)).2 < 2
      rw [e.apply_symm_apply]
      exact hq.2.2.trans_lt one_lt_two
    · have hm : ¬ ((e x).1 ∈ B ∧ (e x).2 ∈ Icc (0 : ℝ) 1) := fun hm =>
        hx ⟨e x, hm, e.symm_apply_apply x⟩
      refine e.symm_apply_eq.2 ?_
      rcases not_and_or.1 hm with hm | hm
      · exact hout u _ hm
      · exact hχfix u _ ((not_and_or.1 hm).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le)
  -- carried into the ball
  obtain ⟨Ξ, hΞ, hΞe⟩ := hsup.exists_conj (φ := slabToBall ∘ e)
    ((isOpen_lt continuous_snd continuous_const).preimage e.continuous)
    (contDiff_slabToBall.comp e.contDiff).contDiffOn
    (fun x hx y hy h => e.injective (injOn_slabToBall hx hy h)) fun x hx => by
      rw [fderiv_comp x (contDiff_slabToBall.differentiable (by simp) _) e.differentiableAt,
        e.fderiv]
      have hi := (injective_fderiv_slabToBall hx).comp e.injective
      exact ⟨hi, (LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ slabToBall (e x)).comp (e : E4 →L[ℝ] Slab)).toLinearMap)).1 hi⟩
  have happ : ∀ u (q : Slab), q.2 < 2 → Ξ u (slabToBall q) = slabToBall (χ u q) := fun u q hq => by
    simpa using hΞe u (e.symm q) (show (e (e.symm q)).2 < 2 by simpa using hq)
  have hnorm : ∀ q : Slab, q.2 < 2 → ‖slabToBall q‖ = 1 - q.2 / 2 := fun q hq => by
    rw [slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hsub : ∀ D : LinkCobordism L E, D.ballSurface ⊆ closedBall 0 1 := by
    rintro D _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, hnorm q (hq.2.2.trans_lt one_lt_two)]
    linarith [hq.2.1]
  -- it rests on the sphere and outside the ball, so it keeps the ball
  have hrest : ∀ u (x : E4), 1 ≤ ‖x‖ → Ξ u x = x := fun u x hx => by
    by_cases hm : x ∈ (slabToBall ∘ e) '' G
    · obtain ⟨y, hy, rfl⟩ := hm
      have hy' : (e y).2 < 2 := hy
      rw [comp_apply, hnorm _ hy'] at hx
      rw [comp_apply, happ u _ hy', hχfix u _ (.inl (by linarith))]
    · exact hΞ.eq_of_notMem u hm
  obtain ⟨Ξ', hΞ', hinv⟩ := hΞ.exists_inverse
  have hkeep : ∀ F F' : ℝ → E4 → E4, (∀ u x, F' u (F u x) = x) →
      (∀ u (x : E4), 1 ≤ ‖x‖ → F' u x = x) → ∀ u, MapsTo (F u) (closedBall 0 1) (closedBall 0 1) :=
    fun F F' hF hF' u x hx => by
      by_contra hn
      have h1 : 1 ≤ ‖F u x‖ := (not_le.1 fun h => hn (mem_closedBall_zero_iff.2 h)).le
      exact hn (((hF' u _ h1).symm.trans (hF u x)).symm ▸ hx)
  have hrest' : ∀ u (x : E4), 1 ≤ ‖x‖ → Ξ' u x = x := fun u x hx =>
    (congrArg (Ξ' u) (hrest u x hx)).symm.trans (hinv u x).1
  refine ⟨hsub C, hsub C', Ξ, ⟨hΞ.1.contDiffOn, fun x _ => hΞ.2.1 x,
    fun u => ⟨hkeep Ξ Ξ' (fun u x => (hinv u x).1) hrest' u, Ξ' u, (hΞ'.contDiff u).contDiffOn,
      hkeep Ξ' Ξ (fun u x => (hinv u x).2) hrest u, fun x _ => hinv u x⟩⟩,
    fun u x hx => hrest u x (mem_sphere_zero_iff_norm.1 hx).ge, ?_⟩
  -- the surfaces correspond
  have hslab : ∀ q : Slab, (ψ 1 q).2 ∈ Icc (0 : ℝ) 1 ↔ q.2 ∈ Icc (0 : ℝ) 1 := fun q => by
    have key : ∀ p : Slab, p.2 ∉ Icc (0 : ℝ) 1 → ψ 1 p = p := fun p hp =>
      hfix 1 p ((not_and_or.1 hp).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le)
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · refine iff_of_true (by_contra fun hn => hn ?_) hq
      have e1 : ψ 1 q = q := (ψ 1).injective (key _ hn)
      rwa [e1]
    · rw [key q hq]
  ext y
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [happ 1 q (hq.2.2.trans_lt one_lt_two), heq q (hSA q hq.1)]
    exact ⟨_, ⟨himg ▸ mem_image_of_mem _ hq.1, (hslab q).2 hq.2⟩, rfl⟩
  · rintro ⟨_, ⟨hq, hq'⟩, rfl⟩
    obtain ⟨q, hqC, rfl⟩ := himg.symm ▸ hq
    have hq2 := (hslab q).1 hq'
    exact ⟨_, ⟨q, ⟨hqC, hq2⟩, rfl⟩, by rw [happ 1 q (hq2.2.trans_lt one_lt_two), heq q (hSA q hqC)]⟩

end Checks.BallSurface

end
