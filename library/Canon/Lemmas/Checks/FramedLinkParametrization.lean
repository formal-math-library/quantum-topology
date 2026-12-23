/-
Parametrisations of an oriented framed link.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror

/-!
# Parametrisations of an oriented framed link

An oriented framed link is recorded by the set of its directions and the set of its framing vectors.
Every parametrisation of the link by circles gives the same two sets: neither the numbers of the
components nor the parameters matter, as long as the components keep their directions.  In the
3-sphere the link has no other parametrisations.

## Main definitions

* `Checks.FramedLinkParametrization.Parametrizes K ν L`: the curves `K` with the field `ν` along
  them are a parametrisation of the link `L`.
* `Checks.FramedLinkParametrization.IsReparametrized K ν K' ν'`: other numbers and parameters.

## Main results

* `Checks.FramedLinkParametrization.exists_parametrizes`: every link has a parametrisation.
* `Checks.FramedLinkParametrization.Parametrizes.reparametrized`: other numbers and parameters give
  a parametrisation of the same link.
* `Checks.FramedLinkParametrization.Parametrizes.iff_isReparametrized`: in the 3-sphere these are
  all parametrisations.
-/

open Lasagna
open scoped Manifold ContDiff

namespace Checks.FramedLinkParametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n n' : ℕ}

/-- The curves `K` with the nowhere tangent field `ν` along them parametrise the link `L`. -/
def Parametrizes (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M)
    (L : OrientedFramedLink I M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (ν i)) ∧
    (∀ i, Function.Periodic (ν i) (2 * Real.pi)) ∧
    (∀ i t, (ν i t).proj = K i t) ∧
    (∀ i t (c : ℝ), ν i t ≠ ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩) ∧
    L.tangents =
      {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩} ∧
    L.framing = {v | ∃ i t, v = ν i t}

/-- The curves `K` with the field `ν` along them are the curves `K'` with the field `ν'`, numbered
again by `e` and with new parameters `θ i` that keep the directions. -/
def IsReparametrized (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M)
    (K' : Knot.Link I M n') (ν' : Fin n' → ℝ → TangentBundle I M) : Prop :=
  ∃ (e : Fin n ≃ Fin n') (θ : Fin n → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (θ i) ∧
    (∀ t, 0 < deriv (θ i) t) ∧ (∀ t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
    ∀ t, K i t = K' (e i) (θ i t) ∧ ν i t = ν' (e i) (θ i t)

/-- Every oriented framed link has a parametrisation. -/
theorem exists_parametrizes (L : OrientedFramedLink I M) :
    ∃ (n : ℕ) (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M), Parametrizes K ν L :=
  L.exists_parametrization'

/-- **The two sets do not depend on the numbers and the parameters.**  Other numbers and parameters
give a parametrisation of the same link. -/
theorem Parametrizes.reparametrized {K : Knot.Link I M n} {ν : Fin n → ℝ → TangentBundle I M}
    {K' : Knot.Link I M n'} {ν' : Fin n' → ℝ → TangentBundle I M} {L : OrientedFramedLink I M}
    (h : Parametrizes K' ν' L) (hr : IsReparametrized K ν K' ν') : Parametrizes K ν L := by
  obtain ⟨e, θ, hθ⟩ := hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hν : ∀ i, ν i = ν' (e i) ∘ θ i := fun i => funext fun t => ((hθ i).2.2.2 t).2
  have hK : ∀ i, K i = K' (e i) ∘ θ i := fun i => funext fun t => ((hθ i).2.2.2 t).1
  have hsurj : ∀ i, Function.Surjective (θ i) := fun i =>
    GlTwo.surjective_of_add_two_pi (hθ i).1.continuous (hθ i).2.2.1
  have hvel : ∀ i t (c : ℝ), (⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩ : TangentBundle I M) =
      ⟨K' (e i) (θ i t),
        (c * deriv (θ i) t) • mfderiv 𝓘(ℝ, ℝ) I (K' (e i)) (θ i t) (1 : ℝ)⟩ := by
    intro i t c
    rw [hK i]
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    rw [mfderiv_comp t ((K'.contMDiff (e i)).mdifferentiableAt (by simp))
      ((hθ i).1.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, mul_smul]
    have hd : fderiv ℝ (θ i) t 1 = deriv (θ i) t • (1 : ℝ) := by simp
    exact congrArg (c • ·) ((congrArg (mfderiv 𝓘(ℝ, ℝ) I (K' (e i)) (θ i t)) hd).trans
      ((mfderiv 𝓘(ℝ, ℝ) I (K' (e i)) (θ i t)).map_smul _ _))
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t c => ?_, ?_, ?_⟩
  · rw [hν]
    exact (h1 _).comp (hθ i).1.contMDiff
  · intro t
    rw [hν, Function.comp_apply, (hθ i).2.2.1, h2 (e i), Function.comp_apply]
  · rw [hν, hK]
    exact h3 _ _
  · rw [hvel, hν]
    exact h4 _ _ _
  · rw [h5]
    ext v
    constructor
    · rintro ⟨j, s, a, ha, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨t, rfl⟩ := hsurj i s
      have hd := (hθ i).2.1 t
      refine ⟨i, t, a / deriv (θ i) t, div_pos ha hd, ?_⟩
      rw [hvel, div_mul_cancel₀ _ hd.ne']
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨e i, θ i t, a * deriv (θ i) t, mul_pos ha ((hθ i).2.1 t), hvel i t a⟩
  · rw [h6]
    ext v
    constructor
    · rintro ⟨j, s, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨t, rfl⟩ := hsurj i s
      exact ⟨i, t, ((hθ i).2.2.2 t).2.symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨e i, θ i t, ((hθ i).2.2.2 t).2⟩

/-- **In the 3-sphere** the parametrisations of one link are those with other numbers and
parameters. -/
theorem Parametrizes.iff_isReparametrized {K : Knot.Link (𝓡 3) GlTwo.S3 n}
    {ν : Fin n → ℝ → TangentBundle (𝓡 3) GlTwo.S3} {K' : Knot.Link (𝓡 3) GlTwo.S3 n'}
    {ν' : Fin n' → ℝ → TangentBundle (𝓡 3) GlTwo.S3} {L : SphereLink} (h : Parametrizes K' ν' L) :
    Parametrizes K ν L ↔ IsReparametrized K ν K' ν' := by
  refine ⟨fun hK => ?_, h.reparametrized⟩
  obtain ⟨-, -, h3, -, h5, h6⟩ := hK
  obtain ⟨-, h2', h3', -, h5', h6'⟩ := h
  have ht : GlTwo.RoundLink.tangents ⟨n, K⟩ = GlTwo.RoundLink.tangents ⟨n', K'⟩ := h5.symm.trans h5'
  obtain ⟨e, θ, hθ⟩ : GlTwo.RoundLink.IsImage (Diffeomorph.refl (𝓡 3) GlTwo.S3 ∞) ⟨n, K⟩
      ⟨n', K'⟩ := by
    refine GlTwo.RoundLink.isImage_of_tangents (fun v hv => ?_) ?_
    · rw [← ht]
      simpa [tangentMap_id] using hv
    · rw [← GlTwo.RoundLink.proj_image_tangents, ← ht, GlTwo.RoundLink.proj_image_tangents]
      simp
  refine ⟨e, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ⟨(hθ i).2.2.2 t, ?_⟩⟩⟩
  obtain ⟨j, s, hjs⟩ : ν i t ∈ {v | ∃ j s, v = ν' j s} := h6' ▸ h6.symm ▸ ⟨i, t, rfl⟩
  have hp := congrArg Bundle.TotalSpace.proj hjs
  rw [h3, h3', show K i t = K' (e i) (θ i t) from (hθ i).2.2.2 t] at hp
  obtain ⟨rfl, k, hk⟩ := K'.injective hp
  rw [hjs, show s = θ i t - k * (2 * Real.pi) by linarith, (h2' _).sub_int_mul_eq k]

end Checks.FramedLinkParametrization
