/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.Tangle.RigidCollar
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Changes of parameters away from a closed set

A change of parameters of a link is the end of an isotopy of space whose stages are the identity
on a given closed set off the link, inner points included.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_isotopy_reparam_fixing`: the isotopy.
-/

open Set Function
open IsotopyExtension
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- **A change of parameters is an isotopy that rests on a closed set.**  For increasing changes
of parameters `φ c` an isotopy of space that fixes every point of a closed set `B` off the link
`L` carries `L c (φ c t)` to `L c t`. -/
theorem exists_isotopy_reparam_fixing {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsClosed B) (hoff : ∀ c t, L c t ∉ B)
    {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ c, ContDiff ℝ ∞ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧
      ∀ t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ H ∧
      (∀ y ∈ B, H 1 y = y) ∧ ∀ c t, H 1 (L c (φ c t)) = L c t := by
  let τ : ℝ → ℝ := Real.smoothTransition
  let ρ : Fin m → ℝ → ℝ → ℝ := fun c u t => τ u * t + (1 - τ u) * φ c t
  have hτ : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hρ : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ c x.1 x.2 := fun c =>
    (hτ.mul contDiff_snd).add ((contDiff_const.sub hτ).mul ((hφ c).1.comp contDiff_snd))
  have hρd : ∀ c u t, HasDerivAt (ρ c u) (τ u + (1 - τ u) * deriv (φ c) t) t := fun c u t =>
    (((hasDerivAt_id' t).const_mul _).add
      ((((hφ c).1.differentiable (by simp)) t).hasDerivAt.const_mul _)).congr_deriv (by ring)
  have hpos : ∀ c u t, 0 < τ u + (1 - τ u) * deriv (φ c) t := fun c u t => by
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · simp only [τ, ← h]; linarith [(hφ c).2.1 t]
    · simp only [τ]
      nlinarith [(hφ c).2.1 t, Real.smoothTransition.le_one u]
  have hmono : ∀ c u, StrictMono (ρ c u) := fun c u =>
    strictMono_of_deriv_pos fun t => by rw [(hρd c u t).deriv]; exact hpos c u t
  have hshift : ∀ c u t, ρ c u (t + 2 * Real.pi) = ρ c u t + 2 * Real.pi := fun c u t => by
    simp only [ρ, (hφ c).2.2]
    ring
  have hsm : ∀ c, ContDiff ℝ ∞ (L c) := fun c => (L.contMDiff c).contDiff
  have hper : ∀ c u, Periodic (fun t => L c (ρ c u t)) (2 * Real.pi) := fun c u t => by
    simp only [hshift, L.periodic c _]
  have hcont : ∀ c u, Continuous fun t => L c (ρ c u t) := fun c u =>
    (((hsm c).comp (hρ c)).comp (f := fun t : ℝ => (u, t))
      (contDiff_const.prodMk contDiff_id)).continuous
  -- a cut-off that vanishes on `B` and is `1` on the link
  obtain ⟨lam, hl, -, hlL, hlB⟩ := _root_.exists_contDiff_one_nhds_of_subset_interior
    (isCompact_iUnion fun c => (L.periodic c).compact_of_continuous Real.two_pi_pos.ne'
      (hsm c).continuous).isClosed (t := Bᶜ) (by
        rw [hB.isOpen_compl.interior_eq]
        exact iUnion_subset fun c => range_subset_iff.2 fun t => hoff c t)
  obtain ⟨H, hH, hHB, hH1⟩ := exists_isAmbientIsotopyRel_of_family_of_cutoff
    (fun _ : Fin m => univ) (fun c u t => L c (ρ c u t)) (fun c => (hsm c).comp (hρ c))
    (fun u => isCompact_iUnion fun c => by
      rw [image_univ]
      exact (hper c u).compact_of_continuous Real.two_pi_pos.ne' (hcont c u))
    (fun u i t₁ _ ε hε => by
      obtain ⟨U, hU, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => hcont j u) (fun j => hper j u) (fun i j s t e => by
          obtain ⟨rfl, k, hk⟩ := L.injective e
          refine ⟨rfl, k, ?_⟩
          have h : ρ i u s = ρ i u (t + k * (2 * Real.pi)) := by
            rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (hshift i u)]
            linarith
          linarith [(hmono i u).injective h]) i t₁ hε
      refine ⟨U, hU, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hper j u').sub_int_mul_eq k).symm⟩)
    (fun u c t _ => by
      have h := (((hsm c).differentiable (by simp)) (ρ c u t)).hasDerivAt.scomp t (hρd c u t)
      show deriv (L c ∘ ρ c u) t ≠ 0
      rw [h.deriv]
      refine smul_ne_zero (hpos c u t).ne' fun h0 => L.mfderiv_ne_zero c (ρ c u t) ?_
      rw [mfderiv_eq_fderiv, show fderiv ℝ (fun t => L c t) (ρ c u t) = 0 from
        ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h0]; rfl)]
      rfl)
    hl fun u c t _ hne _ => absurd
      (hlL.self_of_nhdsSet _ (mem_iUnion.2 ⟨c, mem_range_self (ρ c u t)⟩)) hne
  refine ⟨H, hH, fun y hy => hHB 1 y (hlB y (fun h => h hy)), fun c t => ?_⟩
  simpa [ρ, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using hH1 c t (mem_univ t)

end FieldTheoryResults.SurgeryHQFT

end
