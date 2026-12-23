/-
Diffeomorphisms of the sphere that permute the strands of a cable.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidStack

/-!
# Permuting the strands of a cable

A diffeomorphism of the 3-sphere that is near each strand of a cable a translation of the discs,
taking the strand to its image under a permutation, carries the cable to itself with its
orientation and framing.

## Main results

* `Lasagna.isMappedTo_cable_of_shift`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {c : (Fin m → ℕ) × (Fin m → ℕ)}
  {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {σ : CablePerm c}

/-- **A cable whose strands are permuted by translations of the discs** is carried to itself. -/
theorem isMappedTo_cable_of_shift
    (h : ∀ (a : Strand c) (t : ℝ), ∀ᶠ x : ℝ × ℂ in 𝓝 (t, a.point),
      g (T a.1 x) = T a.1 (x.1, x.2 + ((σ.onStrands a).point - a.point))) :
    (cable T c).IsMappedTo g (cable T c) := by
  have hcurve : ∀ a : Strand c, (g ∘ strandCurve T a : ℝ → S3) = strandCurve T (σ.onStrands a) :=
    fun a => funext fun t => by
      refine (h a (a.direction * t)).self_of_nhds.trans ?_
      rw [add_sub_cancel, strandCurve, CablePerm.direction_onStrands]
      rfl
  have key : ∀ (a : Strand c) (t r : ℝ), tangentMap (𝓡 3) (𝓡 3) g
      ⟨strandCurve T a t, r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t (1 : ℝ)⟩ =
      ⟨strandCurve T (σ.onStrands a) t,
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T (σ.onStrands a)) t (1 : ℝ)⟩ := by
    intro a t r
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t :=
      ((T.contMDiff a.1).mdifferentiable (by simp) _).comp t
        ((differentiableAt_id.const_mul a.direction).mdifferentiableAt.prodMk
            mdifferentiableAt_const)
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T (σ.onStrands a)) t =
        (mfderiv (𝓡 3) (𝓡 3) g (strandCurve T a t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t) := by
      rw [← hcurve a]
      exact mfderiv_comp t (g.mdifferentiable (by simp) _) hd
    refine Bundle.TotalSpace.ext (congrFun (hcurve a) t) (heq_of_eq ?_)
    rw [e]
    exact map_smul _ _ _
  have hfield : ∀ (a : Strand c) (t : ℝ),
      tangentMap (𝓡 3) (𝓡 3) g (T.parallelField a.point Complex.I a.1 t) =
        T.parallelField (σ.onStrands a).point Complex.I (σ.onStrands a).1 t := by
    intro a t
    set e : ℂ := (σ.onStrands a).point - a.point with he
    have hshift : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun x : ℝ × ℂ => (x.1, x.2 + e)) (t, a.point)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
      (hasMFDerivAt_fst (t, a.point)).prodMk
        ((hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id a.point).add_const e)).comp (t, a.point)
          (hasMFDerivAt_snd (t, a.point)))
    have hev : (g ∘ T a.1 : ℝ × ℂ → S3) =ᶠ[𝓝 (t, a.point)]
        T a.1 ∘ fun x : ℝ × ℂ => (x.1, x.2 + e) := h a t
    have hp : ((t, a.point + e) : ℝ × ℂ) = (t, (σ.onStrands a).point) := by
      rw [he, add_sub_cancel]
    rw [Knot.Tube.parallelField, Knot.Tube.parallelField,
      ← tangentMap_comp_at _ (g.mdifferentiable (by simp) _)
        ((T.contMDiff a.1).mdifferentiable (by simp) _)]
    refine Bundle.TotalSpace.ext (hev.self_of_nhds.trans (congrArg (T a.1) hp)) (heq_of_eq ?_)
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g ∘ T a.1) (t, a.point) =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T a.1) (t, a.point + e)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
      hev.mfderiv_eq.trans (HasMFDerivAt.comp (t, a.point)
        ((T.contMDiff a.1).mdifferentiable (by simp) _).hasMFDerivAt hshift).mfderiv
    refine (DFunLike.congr_fun h1 ((0 : ℝ), Complex.I)).trans ?_
    show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T a.1) (t, a.point + e) ((0 : ℝ), Complex.I) = _
    rw [hp]
    rfl
  constructor
  · ext v
    constructor
    · rintro ⟨_, ⟨a, t, r, hr, rfl⟩, rfl⟩
      exact ⟨σ.onStrands a, t, r, hr, key a t r⟩
    · rintro ⟨a, t, r, hr, rfl⟩
      obtain ⟨a, rfl⟩ := σ.onStrands.surjective a
      exact ⟨_, ⟨a, t, r, hr, rfl⟩, key a t r⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
      exact ⟨σ.onStrands a, t, hfield a t⟩
    · rintro ⟨a, t, rfl⟩
      obtain ⟨a, rfl⟩ := σ.onStrands.surjective a
      exact ⟨_, ⟨a, t, rfl⟩, hfield a t⟩

end Lasagna

end
