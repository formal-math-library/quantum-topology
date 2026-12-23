/-
Lemmas only: boundary links of embedded surfaces in a vector space, by explicit curves.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Tube.Tori
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop

/-!
# Boundary links by explicit curves

Closed curves in an open part of a vector space, which run once along the boundary of an embedded
surface, give its boundary link.

## Main results

* `BareCurves.isBoundaryLink_of_forall`: explicit curves along the boundary.
-/

open Homfly hiding thickening
open Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Opens V}
  {F : Set ℂ} {i : thickening F → U} {f : ∀ m : thickening F, TangentSpace (𝓡 3) m}

/-- **Explicit curves along the boundary** of an embedded surface. -/
theorem isBoundaryLink_of_forall {v : BareMap (range i)} (hv : IsClean V v) {L : ClosedLink F}
    {z : Fin L.1.2.1 → ℝ → V} (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (hz1 : ∀ j, Function.Periodic (z j) 1)
    (hinj : ∀ j j', ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, z j s = z j' s' → j = j' ∧ s = s')
    (h1 : ∀ j s, ∃ m, (i m : V) = z j s ∧ (L.1.2.2.2 j).1 s = m ∧ (L.1.2.2.2 j).2 s = f m)
    (h2 : ∀ j s, ∃ p, (v.toFun p : V) = z j s)
    (h3 : ∀ p ∈ (𝓡∂ 2).boundary v.carrier, ∃ j s, (v.toFun p : V) = z j s)
    (h4 : ∀ j s, ∀ p ∈ (𝓡∂ 2).boundary v.carrier, (v.toFun p : V) = z j s → ∃ c : ℝ, 0 < c ∧
      deriv (z j) s = c • curveDeriv (E := V) v.toFun p (EuclideanSpace.single 1 1)) :
    IsBoundaryLink i f v.toFun L := by
  choose γ hγ using h2
  have hb (j s) : γ j s ∈ (𝓡∂ 2).boundary v.carrier := by
    by_contra h
    obtain ⟨m, hm, -⟩ := h1 j s
    rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at h
    exact hv.2.2.2 (γ j s) h ⟨m, Subtype.ext (hm.trans (hγ j s).symm)⟩
  have hc (j) : Continuous (γ j) :=
    (v.continuous_toFun.isClosedEmbedding hv.2.1).isEmbedding.isInducing.continuous_iff.2
      (continuous_induced_rng.2 ((hz j).continuous.congr fun s => (hγ j s).symm))
  have hd (p) : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, V) (fun p => (v.toFun p : V)) p
      (curveDeriv (E := V) v.toFun p) :=
    (hasMFDerivAt_comp_val (A := id) differentiableAt_id
      (hv.1.mdifferentiableAt (by simp))).congr_mfderiv (by rw [fderiv_id]; rfl)
  have hs (j) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) := fun s =>
    contMDiffAt_of_comp_eq_of_injective_mfderiv (j' := fun p => (v.toFun p : V))
      (contMDiff_subtype_val.comp hv.1) (hz j).contMDiff (hc j) (hγ j) (by
        rw [(hd _).mfderiv]
        exact hv.2.2.1 _)
  refine ⟨γ, fun j => ⟨hs j, fun s => ?_⟩, fun j s => ⟨hb j s, ?_⟩, fun p hp => ?_, fun j s => ?_⟩
  · exact hv.2.1 (Subtype.ext ((hγ _ _).trans ((hz1 j s).trans (hγ _ _).symm)))
  · obtain ⟨c, hc, h⟩ := h4 j s _ (hb j s) (hγ j s)
    have h5 := (hs j s).mdifferentiableAt (by simp)
    have h6 : deriv (z j) s = BorderedRiemannSurface.boundarySpeed (γ j) univ s •
        curveDeriv (E := V) v.toFun (γ j s) (EuclideanSpace.single 1 1) := by
      have h7 := ((hd _).comp s h5.hasMFDerivAt).mfderiv
      rw [show (fun p => (v.toFun p : V)) ∘ γ j = z j from funext (hγ j), mfderiv_eq_fderiv] at h7
      rw [← fderiv_apply_one_eq_deriv, h7, ← map_smul]
      exact congrArg (curveDeriv (E := V) v.toFun (γ j s))
        (mfderiv_eq_boundarySpeed_smul h5 (hb j s))
    have h7 : curveDeriv (E := V) v.toFun (γ j s) (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
      have h8 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 :=
        hv.2.2.1 (γ j s) (h.trans (map_zero _).symm)
      simp at h8
    rwa [smul_left_injective ℝ h7 (h6.symm.trans h)]
  · obtain ⟨j, s, h⟩ := h3 p hp
    have h5 : z j (Int.fract s) = z j s := by
      have h6 := (hz1 j).sub_zsmul_eq (x := s) ⌊s⌋
      rwa [zsmul_one] at h6
    refine ⟨(j, Int.fract s), ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
      hv.2.1 (Subtype.ext ((hγ _ _).trans (h5.trans h.symm)))⟩, ?_⟩
    rintro ⟨j', s'⟩ ⟨hs', h'⟩
    obtain ⟨rfl, rfl⟩ := hinj j' j s' hs' _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ((hγ _ _).symm.trans ((congrArg (fun p => (v.toFun p : V)) h').trans (h.trans h5.symm)))
    rfl
  · obtain ⟨m, hm, h⟩ := h1 j s
    exact ⟨m, Subtype.ext (hm.trans (hγ j s).symm), h⟩

end BareCurves
