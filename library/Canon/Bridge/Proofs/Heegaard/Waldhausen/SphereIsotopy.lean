import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.SphereReflection
import Canon.Manifold.CompactIsotopy
import Canon.Skein.AmbientIsotopyB
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Diffeomorphisms of the three-sphere and ambient isotopy of subsets

A diffeomorphism `h` of the three-sphere carries every set that has a chosen open set inside it or
outside it to an image that is the end of an isotopy of that set or of its mirror image. The disc
theorem makes `h`, up to the reflection, the identity near one point. A motion that squeezes the
rest of the sphere into the chosen open set then conjugates `h` to a map that fixes all these sets.

## Main results

* `Manifold3.exists_motion_image_eq_or`: the dichotomy for every such set at once.
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1


local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  Manifold.fact_finrank_euclideanSpace_succ 3

/-- The inverse stereographic projection read in a local inverse: the chart expression of a
smooth self-map of the sphere is smooth where the value is not the pole. -/
theorem contDiffAt_stereoProj_comp {k : S3 → S3} (hk : ContMDiff (𝓡 3) (𝓡 3) ∞ k) {x : E3}
    (hx : (k (Knot.stereoInv x) : E4) 3 ≠ 1) :
    ContDiffAt ℝ ∞ (fun y => Knot.stereoProj (k (Knot.stereoInv y) : E4)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : E3 => (k (Knot.stereoInv y) : E4)) x :=
    ((contMDiff_coe_sphere.comp (hk.comp Knot.contMDiff_stereoInv)).contDiff).contDiffAt
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun y : E3 => (k (Knot.stereoInv y) : E4) j) x :=
    fun j => contDiffAt_euclidean.1 h1 j
  refine ((contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 hx.symm)).smul ?_
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2

/-- The reflection of space in the plane `z = 0` has negative determinant. -/
theorem det_mirrorMap_neg : LinearMap.det (Knot.mirrorMap : E3 →L[ℝ] E3).toLinearMap < 0 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Knot.mirrorMap : E3 →L[ℝ] E3).toLinearMap =
      Matrix.diagonal ![1, 1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Knot.mirrorMap_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- The chart expression at the origin of a diffeomorphism of the sphere that fixes the antipode of
the pole has nonzero Jacobian. -/
theorem det_fderiv_stereoProj_comp_ne_zero (k : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hk : k (Knot.stereoInv 0) = Knot.stereoInv 0) :
    LinearMap.det (fderiv ℝ (fun y => Knot.stereoProj (k (Knot.stereoInv y) : E4)) 0).toLinearMap
      ≠ 0 := by
  set f := fun y => Knot.stereoProj (k (Knot.stereoInv y) : E4)
  set g := fun y => Knot.stereoProj (k.symm (Knot.stereoInv y) : E4)
  have hk' : k.symm (Knot.stereoInv 0) = Knot.stereoInv 0 := by
    conv_lhs => rw [← hk]
    exact k.symm_apply_apply _
  have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_stereoProj_comp k.contMDiff_toFun
    (by simpa [hk] using Knot.stereoInv_apply_three_ne_one 0)
  have hg : ContDiffAt ℝ ∞ g 0 := contDiffAt_stereoProj_comp k.symm.contMDiff_toFun
    (by simpa [hk'] using Knot.stereoInv_apply_three_ne_one 0)
  have hf0 : f 0 = 0 := by simp [f, hk, Knot.stereoProj_stereoInv]
  have hgf : g ∘ f =ᶠ[𝓝 0] id := by
    have hev : ∀ᶠ y in 𝓝 (0 : E3), k (Knot.stereoInv y) ∈ range Knot.stereoInv :=
      (k.continuous.comp Knot.continuous_stereoInv).continuousAt.preimage_mem_nhds
        (Knot.isOpenEmbedding_stereoInv.isOpen_range.mem_nhds ⟨0, by simp [hk]⟩)
    filter_upwards [hev] with y hy
    obtain ⟨z, hz⟩ := hy
    simp [f, g, ← hz, Knot.stereoProj_stereoInv]
    simp [hz, Knot.stereoProj_stereoInv]
  have hcomp : (fderiv ℝ g 0).comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ E3 := by
    have h := fderiv_comp (0 : E3) (g := g) (f := f)
      (by rw [hf0]; exact hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))
    rw [hgf.fderiv_eq, fderiv_id, hf0] at h
    exact h.symm
  intro hzero
  have h := congrArg (fun A : E3 →L[ℝ] E3 => LinearMap.det A.toLinearMap) hcomp
  rw [show LinearMap.det (((fderiv ℝ g 0).comp (fderiv ℝ f 0)).toLinearMap) =
      LinearMap.det (fderiv ℝ g 0).toLinearMap * LinearMap.det (fderiv ℝ f 0).toLinearMap from
        LinearMap.det_comp _ _, hzero, mul_zero] at h
  exact zero_ne_one (h.trans LinearMap.det_id)

/-- A motion of the sphere as a compactly supported isotopy. -/
theorem exists_isotopy_of_motion (T : Canon.LinkMotion (𝓡 3) S3) :
    ∃ ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      ∀ s x, ψ s x = T.toFun s x :=
  ⟨fun s => { toEquiv := ⟨T.toFun s, T.invFun s, T.left_inv s, T.right_inv s⟩
              contMDiff_toFun := T.contMDiff_toFun_apply s
              contMDiff_invFun := T.contMDiff_invFun_apply s },
    ⟨T.contMDiff_toFun, Diffeomorph.ext T.zero, univ, isCompact_univ,
      fun _ x hx => absurd (mem_univ x) hx⟩, fun _ _ => rfl⟩

/-- A motion of the sphere moves every set to an ambient isotopic one. -/
theorem ambientIsotopic_image_motion (T : Canon.LinkMotion (𝓡 3) S3) (A : Set S3) :
    Skein.AmbientIsotopic (𝓡 3) A (T.toFun 1 '' A) :=
  ⟨{ toEquiv := ⟨fun p => (p.1, T.toFun p.1 p.2), fun p => (p.1, T.invFun p.1 p.2),
        fun p => Prod.ext rfl (T.left_inv p.1 p.2), fun p => Prod.ext rfl (T.right_inv p.1 p.2)⟩
     contMDiff_toFun := contMDiff_fst.prodMk T.contMDiff_toFun
     contMDiff_invFun := contMDiff_fst.prodMk T.contMDiff_invFun },
    fun _ => rfl, fun x => Prod.ext rfl (T.zero x),
    ⟨univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩, rfl⟩

/-- A diffeomorphism of the sphere that is the identity near the antipode of the pole carries
every set that has a given neighbourhood of the pole inside or outside it to the end of an isotopy
of the set. -/
theorem exists_motion_image_eq_of_eventuallyEq_id (k : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hk : ∀ᶠ x in 𝓝 (Knot.stereoInv 0), k x = x) {U : Set S3}
    (hU : U ∈ 𝓝 ((Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ (E := E4)))
      (Knot.stereoInv 0))) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3, ∀ A, (U ⊆ A ∨ Disjoint U A) → T.toFun 1 '' A = k '' A := by
  let ν : S3 ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ S3 := Manifold.sphereDiffeomorph (LinearIsometryEquiv.neg ℝ)
  let d : E3 → S3 := ν ∘ Knot.stereoInv
  have hd : ContMDiff (𝓡 3) (𝓡 3) ∞ d :=
    (ν.contMDiff_toFun.of_le le_top).comp Knot.contMDiff_stereoInv
  have hde : Topology.IsOpenEmbedding d :=
    ν.toHomeomorph.isOpenEmbedding.comp Knot.isOpenEmbedding_stereoInv
  have hdb : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) d q) := fun q => by
    rw [show d = ν ∘ Knot.stereoInv from rfl,
      mfderiv_comp q (ν.mdifferentiable (by simp) _)
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))]
    exact (((ν.mfderivToContinuousLinearEquiv (by simp) _).bijective).comp
      (Knot.mfderiv_stereoInv_bijective q))
  -- outside a neighbourhood of the fixed point everything lies in a ball of the chart at the pole
  obtain ⟨W, hWk, hW, hpW⟩ := _root_.eventually_nhds_iff.1 hk
  have hrange : Wᶜ ⊆ range d := by
    intro x hx
    have hne : x ≠ Knot.stereoInv 0 := fun h => hx (h ▸ hpW)
    have h3 : ((ν x : S3) : E4) 3 ≠ 1 := by
      intro h
      apply hne
      have hx3 : (x : E4) 3 = -1 := by
        have : -((x : E4) 3) = 1 := by simpa [ν] using h
        exact le_antisymm (le_neg.2 this.ge) (neg_le.2 this.le)
      have hn : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = 1 := by
        rw [← Knot.norm_sq_eq_sum_four, norm_eq_of_mem_sphere, one_pow]
      refine Subtype.ext ?_
      rw [Knot.stereoInv_zero]
      ext i
      fin_cases i
      · simp; nlinarith [sq_nonneg ((x : E4) 1), sq_nonneg ((x : E4) 2), sq_nonneg ((x : E4) 0)]
      · simp; nlinarith [sq_nonneg ((x : E4) 1), sq_nonneg ((x : E4) 2), sq_nonneg ((x : E4) 0)]
      · simp; nlinarith [sq_nonneg ((x : E4) 1), sq_nonneg ((x : E4) 2), sq_nonneg ((x : E4) 0)]
      · simpa using hx3
    obtain ⟨z, hz⟩ : ν x ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]; exact h3
    refine ⟨z, ?_⟩
    show ν (Knot.stereoInv z) = x
    rw [hz]
    exact Subtype.ext (by simp [ν])
  obtain ⟨R₀, hR⟩ := (hde.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact
    hrange).isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR0 : 0 < R := lt_max_of_lt_right one_pos
  obtain ⟨lam, hlam, hlamU⟩ := nhds_basis_closedBall.mem_iff.1
    (hd.continuous.continuousAt.preimage_mem_nhds (x := (0 : E3)) hU)
  -- the motion that squeezes it into the given neighbourhood
  have hpos : 0 < LinearMap.det ((lam / R) • (1 : E3 →L[ℝ] E3)).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos (div_pos hlam hR0) _) (by simp [ContinuousLinearMap.one_def])
  obtain ⟨G, hG, hGe⟩ := Canon.LocalDiffeotopy.mem_extendableMaps_of_det_pos hpos R
  obtain ⟨S, hS, -⟩ := Canon.exists_motion_of_isSupportedDiffeotopic hd hde hdb hG
  have hfix : ∀ x ∉ U, k (S.invFun 1 x) = S.invFun 1 x := by
    intro x hx
    by_contra hne
    have hW' : S.invFun 1 x ∈ Wᶜ := fun h => hne (hWk _ h)
    obtain ⟨z, hz⟩ := hrange hW'
    have hzR : z ∈ closedBall (0 : E3) R :=
      closedBall_subset_closedBall (le_max_left _ _) (hR (by simpa [hz] using hW'))
    apply hx
    rw [← S.right_inv 1 x, ← hz, hS, hGe z hzR]
    refine hlamU (mem_closedBall_zero_iff.2 ?_)
    rw [mem_closedBall_zero_iff] at hzR
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hlam hR0)]
    calc lam / R * ‖z‖ ≤ lam / R * R :=
          mul_le_mul_of_nonneg_left hzR (div_pos hlam hR0).le
      _ = lam := by field_simp
  let T : Canon.LinkMotion (𝓡 3) S3 :=
    { toFun := fun s x => k (S.toFun s (k.symm (S.invFun s x)))
      invFun := fun s x => S.toFun s (k (S.invFun s (k.symm x)))
      contMDiff_toFun := k.contMDiff_toFun.comp (S.contMDiff_toFun.comp (contMDiff_fst.prodMk
        (k.symm.contMDiff_toFun.comp S.contMDiff_invFun)))
      contMDiff_invFun := S.contMDiff_toFun.comp (contMDiff_fst.prodMk (k.contMDiff_toFun.comp
        (S.contMDiff_invFun.comp (contMDiff_fst.prodMk
          (k.symm.contMDiff_toFun.comp contMDiff_snd)))))
      left_inv := fun s x => by simp [S.left_inv, S.right_inv]
      right_inv := fun s x => by simp [S.left_inv, S.right_inv]
      zero := fun x => by
        have h0 : ∀ y, S.invFun 0 y = y := fun y => by
          conv_lhs => rw [← S.zero y]
          exact S.left_inv 0 y
        simp [S.zero, h0]
      boundary := fun s x hx => absurd (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx) }
  refine ⟨T, fun A hA => ?_⟩
  let c : S3 → S3 := fun x => S.toFun 1 (k.symm (S.invFun 1 x))
  have hc : ∀ x ∉ U, c x = x := fun x hx => by
    have h := congrArg k.symm (hfix x hx)
    rw [k.symm_apply_apply] at h
    simp [c, ← h, S.right_inv]
  let c' : S3 → S3 := fun x => S.toFun 1 (k (S.invFun 1 x))
  have hc' : ∀ x ∉ U, c' x = x := fun x hx => by simp [c', hfix x hx, S.right_inv]
  have hcc' : ∀ x, c (c' x) = x := fun x => by simp [c, c', S.left_inv, S.right_inv]
  have hc'c : ∀ x, c' (c x) = x := fun x => by simp [c, c', S.left_inv, S.right_inv]
  have hmemU : ∀ x ∈ U, c x ∈ U ∧ c' x ∈ U := fun x hx => by
    constructor
    · by_contra h
      exact h (by have := hc' _ h; rw [hc'c] at this; exact this ▸ hx)
    · by_contra h
      exact h (by have := hc _ h; rw [hcc'] at this; exact this ▸ hx)
  have hcA : c '' A = A := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ U
      · rcases hA with h | h
        · exact h (hmemU x hxU).1
        · exact absurd hx (disjoint_left.1 h hxU)
      · rwa [hc x hxU]
    · refine ⟨c' x, ?_, hcc' x⟩
      by_cases hxU : x ∈ U
      · rcases hA with h | h
        · exact h (hmemU x hxU).2
        · exact absurd hx (disjoint_left.1 h hxU)
      · rwa [hc' x hxU]
  calc T.toFun 1 '' A = k '' (c '' A) := by rw [image_image]
    _ = k '' A := by rw [hcA]

/-- A diffeomorphism of the sphere with positive Jacobian at the fixed antipode of the pole
becomes the identity near that point after a motion. -/
theorem exists_motion_eventuallyEq (k : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hk : k (Knot.stereoInv 0) = Knot.stereoInv 0)
    (hdet : 0 < LinearMap.det
      (fderiv ℝ (fun y => Knot.stereoProj (k (Knot.stereoInv y) : E4)) 0).toLinearMap) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3,
      ∀ᶠ x in 𝓝 (Knot.stereoInv 0), T.invFun 1 (k x) = x := by
  set f := fun y => Knot.stereoProj (k (Knot.stereoInv y) : E4) with hfdef
  let V : Set E3 := (fun y => k (Knot.stereoInv y)) ⁻¹' range Knot.stereoInv
  have hV : IsOpen V := Knot.isOpenEmbedding_stereoInv.isOpen_range.preimage
    (k.continuous.comp Knot.continuous_stereoInv)
  have h0V : (0 : E3) ∈ V := ⟨0, by simp [hk]⟩
  have hf : ContDiffOn ℝ ∞ f V := fun y hy => by
    refine (contDiffAt_stereoProj_comp k.contMDiff_toFun ?_).contDiffWithinAt
    obtain ⟨z, hz⟩ := hy
    show ((k (Knot.stereoInv y) : S3) : E4) 3 ≠ 1
    rw [show k (Knot.stereoInv y) = Knot.stereoInv z from hz.symm]
    exact Knot.stereoInv_apply_three_ne_one z
  have hf0 : f 0 = 0 := by simp [hfdef, hk, Knot.stereoProj_stereoInv]
  obtain ⟨δ, hδ, G, hG, hGe⟩ := (((Canon.LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hV h0V hf hf0 hdet
    one_pos).and self_mem_nhdsWithin).mono fun δ h => (⟨h.2, h.1⟩ : 0 < δ ∧ _)).exists
  have hpos : 0 < LinearMap.det (δ⁻¹ • (1 : E3 →L[ℝ] E3)).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos (inv_pos.2 hδ) _) (by simp [ContinuousLinearMap.one_def])
  obtain ⟨L, hL, hLe⟩ := Canon.LocalDiffeotopy.mem_extendableMaps_of_det_pos hpos δ
  obtain ⟨T, hT, -⟩ := Canon.exists_motion_of_isSupportedDiffeotopic Knot.contMDiff_stereoInv
    Knot.isOpenEmbedding_stereoInv Knot.mfderiv_stereoInv_bijective (hG.comp hL)
  refine ⟨T, ?_⟩
  rw [← Knot.isOpenEmbedding_stereoInv.map_nhds_eq, eventually_map]
  filter_upwards [closedBall_mem_nhds (0 : E3) hδ, hV.mem_nhds h0V] with y hy hyV
  obtain ⟨z, hz⟩ := hyV
  have hval : T.toFun 1 (Knot.stereoInv y) = k (Knot.stereoInv y) := by
    rw [hT, comp_apply, hLe y hy, hGe]
    · simp [hfdef, smul_smul, hδ.ne', ← hz, Knot.stereoProj_stereoInv]
    · rw [mem_closedBall_zero_iff] at hy ⊢
      simp [norm_smul, abs_of_pos hδ]
      rw [inv_mul_le_iff₀ hδ]
      simpa using hy
  rw [← hval, T.left_inv]

/-- Every diffeomorphism `h` of the sphere agrees on all sets that have a given neighbourhood of
the pole inside or outside them either with the end of one isotopy, or with the end of one
isotopy after the reflection. -/
theorem exists_motion_image_eq_or (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) {U : Set S3}
    (hU : U ∈ 𝓝 ((Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ (E := E4)))
      (Knot.stereoInv 0))) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3,
      (∀ A, (U ⊆ A ∨ Disjoint U A) → T.toFun 1 '' A = h '' A) ∨
        ∀ A, (U ⊆ A ∨ Disjoint U A) →
          T.toFun 1 '' A = h '' (Braid.reflectDiffeomorph '' A) := by
  -- move the image of the fixed point back
  have hconn : IsPreconnected (univ : Set S3) := by
    have : PreconnectedSpace S3 := Subtype.preconnectedSpace
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
    exact isPreconnected_univ
  obtain ⟨T₀, -, hT₀⟩ := Canon.exists_motion_apply_eq (J := 𝓡 3) isOpen_univ hconn
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ (h (Knot.stereoInv 0)))
    (mem_univ (Knot.stereoInv 0))
  let D₀ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := ⟨T₀.toFun 1, T₀.invFun 1, T₀.left_inv 1, T₀.right_inv 1⟩
      contMDiff_toFun := T₀.contMDiff_toFun_apply 1
      contMDiff_invFun := T₀.contMDiff_invFun_apply 1 }
  have hρ : ∀ y, Braid.reflectDiffeomorph (Knot.stereoInv y) = Knot.stereoInv (Knot.mirrorMap y) :=
    Knot.sphereReflect_stereoInv
  -- one of the two maps has positive Jacobian
  have key : ∀ g : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, (D₀ (g (Knot.stereoInv 0)) = Knot.stereoInv 0) →
      0 < LinearMap.det (fderiv ℝ (fun y =>
        Knot.stereoProj (D₀ (g (Knot.stereoInv y)) : E4)) 0).toLinearMap →
      ∃ T : Canon.LinkMotion (𝓡 3) S3,
        ∀ A, (U ⊆ A ∨ Disjoint U A) → T.toFun 1 '' A = g '' A := by
    intro g hg hdet
    obtain ⟨T₁, hT₁⟩ := exists_motion_eventuallyEq (g.trans D₀) hg hdet
    let D₁ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
      { toEquiv := ⟨T₁.invFun 1, T₁.toFun 1, T₁.right_inv 1, T₁.left_inv 1⟩
        contMDiff_toFun := T₁.contMDiff_invFun_apply 1
        contMDiff_invFun := T₁.contMDiff_toFun_apply 1 }
    obtain ⟨T₂, hT₂⟩ := exists_motion_image_eq_of_eventuallyEq_id ((g.trans D₀).trans D₁) hT₁ hU
    refine ⟨(T₂.trans T₁).trans T₀.symm, fun A hA => ?_⟩
    calc ((T₂.trans T₁).trans T₀.symm).toFun 1 '' A
        = T₀.invFun 1 '' (T₁.toFun 1 '' (T₂.toFun 1 '' A)) := by
          rw [image_image, image_image]; rfl
      _ = g '' A := by
          rw [hT₂ A hA, image_image, image_image]
          refine image_congr fun x _ => ?_
          show T₀.invFun 1 (T₁.toFun 1 (T₁.invFun 1 (T₀.toFun 1 (g x)))) = g x
          rw [T₁.right_inv, T₀.left_inv]
  rcases (det_fderiv_stereoProj_comp_ne_zero (h.trans D₀) hT₀).lt_or_gt with hneg | hpos
  · have hfix : Braid.reflectDiffeomorph (Knot.stereoInv 0) = Knot.stereoInv 0 := by
      rw [hρ, map_zero]
    have hfun : (fun y => Knot.stereoProj
        (D₀ ((Braid.reflectDiffeomorph.trans h) (Knot.stereoInv y)) : E4)) =
        (fun y => Knot.stereoProj ((h.trans D₀) (Knot.stereoInv y) : E4)) ∘
          (Knot.mirrorMap : E3 →L[ℝ] E3) := by
      funext y
      simp [hρ]
    have hd : DifferentiableAt ℝ
        (fun y => Knot.stereoProj ((h.trans D₀) (Knot.stereoInv y) : E4))
        ((Knot.mirrorMap : E3 →L[ℝ] E3) 0) := by
      rw [map_zero]
      refine (contDiffAt_stereoProj_comp (h.trans D₀).contMDiff_toFun ?_).differentiableAt (by simp)
      show ((T₀.toFun 1 (h (Knot.stereoInv 0)) : S3) : E4) 3 ≠ 1
      rw [hT₀]
      exact Knot.stereoInv_apply_three_ne_one 0
    obtain ⟨T, hT⟩ := key (Braid.reflectDiffeomorph.trans h)
      (by show D₀ (h (Braid.reflectDiffeomorph _)) = _; rw [hfix]; exact hT₀) (by
      rw [hfun, fderiv_comp _ hd (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, map_zero]
      exact (mul_pos_of_neg_of_neg hneg det_mirrorMap_neg).trans_eq (LinearMap.det_comp _ _).symm)
    exact ⟨T, .inr fun A hA => by rw [hT A hA, image_image]; rfl⟩
  · obtain ⟨T, hT⟩ := key h hT₀ hpos
    exact ⟨T, .inl hT⟩

end Manifold3
