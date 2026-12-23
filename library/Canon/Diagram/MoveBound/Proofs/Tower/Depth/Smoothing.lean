/-
A bicollared side in space is moved onto a smooth side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SurfaceAtlas
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Straightening a bicollared side

A compact set of space whose frontier is a surface with a bicollar is carried onto a smooth side by
a homeomorphism of space supported in a compact part of a given neighbourhood of the frontier: the
product structure of the bicollar is straightened into the structure of space.

## Main results

* `LowDimensionalTopology.Tower.exists_straightened_side`

This file contains auxiliary lemmas only.
-/

open Set Filter Topology TopologicalSpace
open Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- **Straightening a side.** -/
theorem exists_straightened_side {X : Set E₃} (hX : IsCompact X)
    (hF : HasPlaneCharts (frontier X)) {c : frontier X × Ioo (-1 : ℝ) 1 → E₃}
    (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, ⟨0, by simp⟩) = x)
    (hside : ∀ p, c p ∈ X ↔ (0 : ℝ) ≤ p.2) {U : Set E₃} (hU : IsOpen U) (hFU : frontier X ⊆ U) :
    ∃ φ : E₃ ≃ₜ E₃, (∃ S, IsCompact S ∧ S ⊆ U ∧ EqOn φ id Sᶜ) ∧
      ∃ h : E₃ → ℝ, IsCompactSide h ∧ {x | 0 ≤ h x} = φ '' X := by
  classical
  have hFc : IsCompact (frontier X) :=
    hX.of_isClosed_subset isClosed_frontier hX.isClosed.frontier_subset
  have := isCompact_iff_compactSpace.1 hFc
  let τ : E₃ → ℝ := Function.extend c (fun p => (p.2 : ℝ)) fun _ => 0
  have hτ : ∀ p, τ (c p) = p.2 := hc.injective.extend_apply _ _
  obtain ⟨P, cs, hPm, hKP, hPc, hτs, hτd⟩ :=
    exists_smooth_product hF hc hτ (isCompact_univ : IsCompact (univ : Set (frontier X)))
  have hFP : frontier X ⊆ P := fun x hx =>
    hKP ⟨(⟨x, hx⟩, ⟨0, by simp⟩), ⟨mem_univ _, mem_univ _⟩, hc0 ⟨x, hx⟩⟩
  -- the same set with the structure of space
  let Q : Opens E₃ := P ⊓ P
  have hQP : (P : Set E₃) = Q := (inter_self _).symm
  let f : P ≃ₜ Q := Homeomorph.setCongr hQP
  obtain ⟨φ₀, hiso, ⟨S, hS, hSU, hφS⟩, hreg⟩ :=
    Smoothing.exists_isIsotopicToIdRel_regular (M := P) (N := Q) f
      (C := Subtype.val ⁻¹' frontier X) (K := ∅) (U := Subtype.val ⁻¹' U)
      ((IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
        (hFP.trans Subtype.range_coe.superset)).2 hFc) isClosed_empty (empty_subset _)
      (hU.preimage continuous_subtype_val) fun x hx => hFU hx
  obtain ⟨φ, hφj, hφout⟩ := exists_homeomorph_extend P.isOpen.isOpenEmbedding_subtypeVal φ₀ hS hφS
  refine ⟨φ, ⟨Subtype.val '' S, hS.image continuous_subtype_val,
    image_subset_iff.2 fun x hx => (hSU hx).1, fun x hx => hφout x hx⟩, ?_⟩
  refine exists_isCompactSide_of_locally (hX.image φ.continuous) ?_
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyF : y ∈ frontier X
  swap
  · refine ⟨φ '' interior X, fun _ => 1, φ.isOpenMap _ isOpen_interior, mem_image_of_mem φ ?_,
      contMDiffOn_const, fun z hz => iff_of_true zero_le_one (image_mono interior_subset hz),
      fun z _ h => absurd h one_ne_zero⟩
    rw [← self_sdiff_frontier]
    exact ⟨hy, hyF⟩
  -- near the frontier the straightened map has a smooth inverse
  set v : P := ⟨y, hFP hyF⟩
  have hld : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ₀.trans f) v := hreg (.inl hyF)
  set L := hld.localInverse
  have hv : ((φ₀.trans f) v : E₃) = φ y := (hφj v).symm
  refine ⟨(Subtype.val : Q → E₃) '' L.source, fun z => τ (φ.symm z),
    Q.isOpen.isOpenMap_subtype_val _ hld.localInverse_open_source,
    ⟨_, hld.localInverse_mem_source, hv⟩, ?_, ?_, ?_⟩
  all_goals
    have hkey : ∀ w ∈ L.source, φ.symm (w : E₃) = (L w : E₃) := fun w hw => by
      rw [φ.symm_apply_eq, hφj]
      exact congrArg Subtype.val (hld.localInverse_right_inv hw).symm
  · rintro _ ⟨w, hw, rfl⟩
    have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ ((fun z : P => τ z) ∘ L) w :=
      (hτs _).comp w (hld.contmdiffOn_localInverse.contMDiffAt
        (hld.localInverse_open_source.mem_nhds hw))
    refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (U := Q)
      (f := fun z => τ (φ.symm z)) (x := w)).1 (hcomp.congr_of_eventuallyEq ?_))
    filter_upwards [hld.localInverse_open_source.mem_nhds hw] with z hz
    exact congrArg τ (hkey z hz)
  · rintro _ ⟨w, hw, rfl⟩
    show 0 ≤ τ (φ.symm w) ↔ (w : E₃) ∈ φ '' X
    rw [φ.image_eq_preimage_symm, mem_preimage, hkey w hw]
    obtain ⟨p, hp⟩ := hPc (L w).2
    rw [← hp, hτ, hside]
  · rintro _ ⟨w, hw, rfl⟩ h0 hd
    obtain ⟨v', hv', rfl⟩ : ∃ v' ∈ L.target, (φ₀.trans f) v' = w :=
      ⟨L w, L.map_source hw, hld.localInverse_right_inv hw⟩
    refine hτd v' ?_
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => τ (φ.symm z))
        (((φ₀.trans f) v' : Q) : E₃) := by
      have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ ((fun z : P => τ z) ∘ L) ((φ₀.trans f) v') :=
        (hτs _).comp _ (hld.contmdiffOn_localInverse.contMDiffAt
          (hld.localInverse_open_source.mem_nhds hw))
      refine ((contMDiffAt_subtype_iff (U := Q) (f := fun z => τ (φ.symm z))).1
        (hcomp.congr_of_eventuallyEq ?_)).mdifferentiableAt (by simp)
      filter_upwards [hld.localInverse_open_source.mem_nhds hw] with z hz
      exact congrArg τ (hkey z hz)
    have hG : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ₀.trans f) v' :=
      hld.choose.contMDiffOn_toFun.contMDiffAt (hld.choose.open_source.mem_nhds hv')
        |>.congr_of_eventuallyEq (eventually_of_mem (hld.choose.open_source.mem_nhds hv')
          fun z hz => hld.choose_spec.2 hz)
    have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (fun z : P => ((φ₀.trans f) z : E₃)) v' :=
      ((contMDiff_subtype_val (n := ∞)).contMDiffAt.comp v' hG).mdifferentiableAt (by simp)
    rw [show (fun z : P => τ z) = (fun z => τ (φ.symm z)) ∘ fun z : P => ((φ₀.trans f) z : E₃) from
      funext fun z => by
        show τ z = τ (φ.symm (φ₀ z : E₃))
        rw [← hφj, φ.symm_apply_apply],
      mfderiv_comp v' hg hval, hd]
    rfl

end LowDimensionalTopology.Tower
