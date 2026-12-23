/-
The circles of zeros of an equivariant function, below.
-/
import Canon.Lemmas.CassonGordon.Bordism.ZeroTube
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Covering.Quotient

/-!
# The images of the zeros of an equivariant function

Let `E → N` be a covering of closed oriented 3-manifolds and `s`, `ψ` functions of `E` whose
quotient is invariant, without a common zero, `s` with regular zeros.  The images of the zeros of
`s` lie on finitely many circles with disjoint oriented tubes in `N`.

## Main results

* `Knot.CassonGordon.exists_circleTubes_image_zeros`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace Knot.CassonGordon

/-- **The tubes about the images of the zeros.** -/
theorem exists_circleTubes_image_zeros (N E : ClosedOrientedManifold 3) {G : Type} [Group G]
    [MulAction G E.carrier] (p : C(E.carrier, N.carrier)) (hp : IsQuotientCoveringMap p G)
    (hpd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) (s ψ : E.carrier → ℂ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ)
    (hinv : ∀ (g : G) e, s (g • e) / ψ (g • e) = s e / ψ e)
    (hzero : ∀ (g : G) e, ψ e = 0 → ψ (g • e) = 0)
    (hreg : ∀ e, s e = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s e))
    (hne : ∀ e, s e = 0 → ψ e ≠ 0)
    (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ∃ (n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin 2) × Circle → N.carrier),
      (∀ k k' q q', τ k q = τ k' q' → k = k' ∧ q = q') ∧
      (∀ k q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ k) q) ∧
      (∀ k q, (oV.prod Surface.circleOrientation).PreservesAt N.orientation (τ k) q) ∧
      ∀ e, s e = 0 → ∃ k θ, p e = τ k (0, θ) := by
  choose sec hsec using hp.surjective
  let g' : N.carrier → ℂ := fun x => s (sec x) / ψ (sec x)
  have hg' : ∀ e, g' (p e) = s e / ψ e := fun e => by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hsec (p e))
    show s (sec (p e)) / ψ (sec (p e)) = _
    rw [← hg]
    exact hinv g e
  let M₀ : TopologicalSpace.Opens N.carrier := ⟨(p '' {e | ψ e = 0})ᶜ,
    (((isClosed_eq hψ.continuous continuous_const).isCompact.image p.continuous).isClosed).isOpen_compl⟩
  have hM₀ : ∀ e, p e ∈ M₀ ↔ ψ e ≠ 0 := fun e => by
    refine ⟨fun h h0 => h ⟨e, h0, rfl⟩, fun h => ?_⟩
    rintro ⟨e', he', hee⟩
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hee.symm
    exact h (hzero g e' he')
  have hinvs : ∀ e, ψ e ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun e => (ψ e)⁻¹) e := fun e he =>
    ((contDiffAt_inv ℝ he).contMDiffAt).comp e (hψ e)
  have hquot : ∀ e, ψ e ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun e => s e / ψ e) e := fun e he => by
    simp only [div_eq_mul_inv]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp e
      ((hs e).prodMk_space (hinvs e he))
  have hg : ∀ x ∈ M₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g' x := fun x hx => by
    have hd := hpd (sec x)
    have h0 : ψ (sec x) ≠ 0 := (hM₀ _).1 (by rwa [hsec])
    have h1 : hd.localInverse (p (sec x)) = sec x :=
      hd.localInverse_left_inv hd.localInverse_mem_target
    rw [← hsec x]
    refine ContMDiffAt.congr_of_eventuallyEq (f := (fun e => s e / ψ e) ∘ hd.localInverse)
      (ContMDiffAt.comp _ (by rw [h1]; exact hquot _ h0)
        hd.localInverse_isLocalDiffeomorphAt.contMDiffAt) ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id] at hy ⊢
    rw [← hg', hy]
  let g : M₀ → ℂ := fun x => g' x
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g := fun x =>
    (hg x x.2).comp x contMDiff_subtype_val.contMDiffAt
  have hK : ∀ r : ℝ, IsCompact {x | ‖g x‖ ≤ r} := fun r => by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hc : IsCompact (p '' {e | ‖s e‖ ≤ r * ‖ψ e‖}) :=
      ((isClosed_le hs.continuous.norm (continuous_const.mul hψ.continuous.norm)).isCompact).image
        p.continuous
    convert hc using 1
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyr, rfl⟩
      refine ⟨sec y, ?_, hsec y⟩
      have h0 : ψ (sec y) ≠ 0 := (hM₀ _).1 (by rwa [hsec])
      have h1 : ‖s (sec y) / ψ (sec y)‖ ≤ r := hyr
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)] at h1
    · rintro ⟨e, he, rfl⟩
      have h0 : ψ e ≠ 0 := fun h => hne e (norm_le_zero_iff.1 (by
        have he' : ‖s e‖ ≤ r * ‖ψ e‖ := he
        rwa [h, norm_zero, mul_zero] at he')) h
      refine ⟨⟨p e, (hM₀ e).2 h0⟩, ?_, rfl⟩
      show ‖g' (p e)‖ ≤ r
      rw [hg', norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
      exact he
  have hregg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x) := by
    rintro ⟨x, hx⟩ h0 w
    let w' : ℂ := w
    obtain ⟨e, rfl⟩ := hp.surjective x
    have hψe := (hM₀ e).1 hx
    have hse : s e = 0 := by
      have h1 : g' (p e) = 0 := h0
      rw [hg', div_eq_zero_iff] at h1
      exact h1.resolve_right hψe
    have hd1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (g' ∘ p) e
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g' (p e)).comp (mfderiv (𝓡 3) (𝓡 3) p e)) :=
      ((hg _ hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp e
        ((hpd e).mdifferentiableAt (by simp)).hasMFDerivAt
    have hinvd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun e => (ψ e)⁻¹) e :=
      (hinvs e hψe).mdifferentiableAt (by simp)
    have hd2 := ((hs e).mdifferentiableAt (by simp)).hasMFDerivAt.mul hinvd.hasMFDerivAt
    have hfun : g' ∘ p = s * fun e => (ψ e)⁻¹ := funext fun e => by
      simp [hg', div_eq_mul_inv]
    rw [hfun] at hd1
    obtain ⟨v, hv⟩ := hreg e hse (ψ e * w')
    have hdd := congrArg (fun L => L v) (hasMFDerivAt_unique hd1 hd2)
    let u : TangentSpace (𝓡 3) (p e) := mfderiv (𝓡 3) (𝓡 3) p e v
    have hu : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g' (p e) u = w := by
      refine hdd.trans ?_
      let a : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun e => (ψ e)⁻¹) e v
      let b : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s e v
      have hb : b = ψ e * w' := hv
      show s e * a + (ψ e)⁻¹ * b = w'
      rw [hse, zero_mul, zero_add, hb, inv_mul_cancel_left₀ hψe]
    obtain ⟨z, hz⟩ := ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) M₀ ⟨p e, hx⟩
      ).bijective_mfderiv (n := ∞) (by simp)).2 u
    refine ⟨z, ?_⟩
    rw [show g = g' ∘ Subtype.val from rfl,
      mfderiv_comp (f := (Subtype.val : M₀ → N.carrier)) ⟨p e, hx⟩ ((hg _ hx).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val.contMDiffAt).mdifferentiableAt (n := 1) one_ne_zero)]
    exact (congrArg _ hz).trans hu
  obtain ⟨n, τ, hτi, hτd, hτo, hτz⟩ := exists_circleTubes N M₀ g hgs hK hregg oV
  refine ⟨n, τ, hτi, hτd, hτo, fun e he => ?_⟩
  obtain ⟨k, θ, h⟩ := (hτz ⟨p e, (hM₀ e).2 (hne e he)⟩).1 (by
    show g' (p e) = 0
    rw [hg', he, zero_div])
  exact ⟨k, θ, h.symm⟩

end Knot.CassonGordon
