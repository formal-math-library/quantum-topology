/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Surface.IdealRealization.InteriorEuler
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.IdealTriangulation.OneTriangle
import Canon.Lemmas.Surface.IdealTriangulation.PuncturedBordered
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The surfaces with boundary without ideal triangulation

A connected punctured bordered surface with boundary has a smooth ideal triangulation unless it
is a monogon or a bigon: the closed half-plane, or the closed half-plane without a point of its
boundary line.  Indeed, the compact surface with one kept point on every boundary circle and the
interior punctures has a triangulation unless it is the monogon, that is, the closed half-plane;
and the half-plane without two points of its boundary line is the ideal triangle.

## Main statements

* `Surface.isOfType_interior_halfPlane`: the open half-plane is a sphere without a point.
* `Surface.exists_diffeomorph_halfPlane_compl`: a compact surface without finitely many points
  whose interior is a sphere without a point is the half-plane without boundary points.
* `Surface.exists_idealTriangulation_isSmooth_halfPlane_compl`: the half-plane without two or
  more boundary points has a smooth ideal triangulation.
* `Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_or_halfPlane`: the trichotomy.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Topology Module

universe u

noncomputable section

namespace Surface

/-- The open half-plane is a sphere without a point: the logarithm of the first coordinate
identifies it with the plane. -/
theorem isOfType_interior_halfPlane :
    IsOfType ↥((𝓡∂ 2).interior (EuclideanHalfSpace 2)) 0 0 1 := by
  have hpos : ∀ z : ↥((𝓡∂ 2).interior (EuclideanHalfSpace 2)), 0 < z.1.1 0 := fun z => by
    have h : z.1 ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
      rw [← ModelWithCorners.compl_interior]
      exact fun h => h z.2
    rw [HalfSpace.mem_boundary_iff] at h
    exact lt_of_le_of_ne z.1.2 (Ne.symm h)
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 2),
      (⟨!₂[Real.exp (v 0), v 1], by simpa using (Real.exp_pos (v 0)).le⟩ :
        EuclideanHalfSpace 2) ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := fun v => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, HalfSpace.mem_boundary_iff]
    simp [Real.exp_ne_zero]
  refine isOfType_plane.of_homeomorph (Homeomorph.symm
    { toFun := fun z => !₂[Real.log (z.1.1 0), z.1.1 1]
      invFun := fun v => ⟨_, hmem v⟩
      left_inv := fun z => by
        refine Subtype.ext (Subtype.ext ?_)
        ext i
        fin_cases i <;> simp [Real.exp_log (hpos z)]
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := ?_
      continuous_invFun := ?_ })
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).log fun z => (hpos z).ne'
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_exp.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- The closed half-plane is the closed disc without a point of its boundary circle, with an
orientation of the disc which agrees with a given one of the half-plane. -/
theorem exists_diffeomorph_halfPlane_closedBall
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ∃ (oB : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (p : Manifold.ClosedBall 2)
      (U : Opens (Manifold.ClosedBall 2))
      (e : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U),
      (U : Set (Manifold.ClosedBall 2)) = {p}ᶜ ∧
        p ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) ∧
        IsPreconnected ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)) ∧
        o.Preserves oB fun y => (e y : Manifold.ClosedBall 2) := by
  let c := Manifold.ClosedBall.chart (n := 2) (LinearIsometryEquiv.refl ℝ _)
  let p : Manifold.ClosedBall 2 :=
    Manifold.ClosedBall.mk (Manifold.ClosedBall.pole 2) Manifold.ClosedBall.norm_pole.le
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (Manifold.ClosedBall 2) :=
    Manifold.ClosedBall.chart_mem_maximalAtlas (n := 2) (LinearIsometryEquiv.refl ℝ _)
  have hsrc : c.source = {p}ᶜ := by
    ext x
    have h : x ∈ c.sourceᶜ ↔ x.val = Manifold.ClosedBall.pole 2 := by simp [c]
    rw [mem_compl_singleton_iff]
    constructor
    · intro hx he
      exact h.2 (by rw [he]; rfl) hx
    · intro hx
      by_contra hn
      exact hx (Manifold.ClosedBall.ext (h.1 hn))
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c.symm := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas hc
    rwa [Manifold.ClosedBall.chart_target, contMDiffOn_univ] at h
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.symm y) := fun y =>
    (mdifferentiable_of_mem_atlas
      (show c ∈ atlas (EuclideanHalfSpace 2) (Manifold.ClosedBall 2) by
        rw [Manifold.ClosedBall.atlas_eq]; exact Or.inl rfl)).symm.mfderiv_bijective
      (by rw [OpenPartialHomeomorph.symm_source, Manifold.ClosedBall.chart_target]; trivial)
  have hsm1 : ∀ y ∈ (univ : Set (EuclideanHalfSpace 2)),
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 c.symm y := fun y _ => (hsm.of_le (by simp)).contMDiffAt
  have : PreconnectedSpace (EuclideanHalfSpace 2) :=
    ⟨by
      have h : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := fun x hx y hy a b ha hb _ => by
        change 0 ≤ a * x 0 + b * y 0
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      exact (isPreconnected_iff_preconnectedSpace.1 h.isPreconnected).isPreconnected_univ⟩
  obtain ⟨oB, hoB⟩ : ∃ oB : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2),
      o.Preserves oB c.symm := by
    rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.ClosedBall.orientation 2)
      (hbij (0 : EuclideanHalfSpace 2)) with h | h
    · exact ⟨_, fun x => h.of_isPreconnected isPreconnected_univ hsm1 (fun y _ => hbij y)
        (mem_univ _) (mem_univ x)⟩
    · exact ⟨_, fun x => h.of_isPreconnected isPreconnected_univ hsm1 (fun y _ => hbij y)
        (mem_univ _) (mem_univ x)⟩
  refine ⟨oB, p, ⟨c.source, c.open_source⟩,
    { toFun := fun y => ⟨c.symm y, c.map_target (mem_univ y)⟩
      invFun := fun x => c x
      left_inv := fun y => c.right_inv (mem_univ y)
      right_inv := fun x => Subtype.ext (c.left_inv x.2)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff
        (⟨c.source, c.open_source⟩ : Opens (Manifold.ClosedBall 2)) _).1 hsm
      contMDiff_invFun := fun x => contMDiffAt_subtype_iff.2
        ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds x.2)) },
    hsrc, ?_, ?_, hoB⟩
  · rw [Manifold.ClosedBall.boundary_eq]
    exact Manifold.ClosedBall.norm_pole
  · rw [Manifold.ClosedBall.boundary_eq,
      ← Manifold.ClosedBall.isEmbedding_val.isInducing.isPreconnected_image]
    have himg : Manifold.ClosedBall.val '' {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hv
        have hv' : ‖v‖ = 1 := by simpa using hv
        exact ⟨Manifold.ClosedBall.mk v hv'.le, hv', rfl⟩
    rw [himg]
    refine isPreconnected_sphere (lt_rank_of_lt_finrank ?_) _ _
    rw [finrank_euclideanSpace_fin]
    norm_num

/-- The interior of a surface minus a set which has the same interior points as a subset. -/
theorem interior_diff_eq_of_subset {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] {P B : Set K} (hBP : B ⊆ P)
    (hPB : P ∩ (𝓡∂ 2).interior K ⊆ B) : (𝓡∂ 2).interior K \ B = (𝓡∂ 2).interior K \ P := by
  ext x
  exact ⟨fun h => ⟨h.1, fun hP => h.2 (hPB ⟨hP, h.1⟩)⟩, fun h => ⟨h.1, fun hB => h.2 (hBP hB)⟩⟩

/-- **The discs with marked points.**  Let `K` be a compact connected surface with non-empty
boundary and `P` a finite set of points on every boundary circle, such that the interior without
`P` is a sphere without a point.  Then `K ∖ P` is the closed half-plane without `|P| - 1` points
of its boundary line. -/
theorem exists_diffeomorph_halfPlane_compl {K : Type u} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] (oK : Manifold.Orientation (𝓡∂ 2) K)
    (oH : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) {P : Set K} (hfin : P.Finite)
    (hbd : ((𝓡∂ 2).boundary K).Nonempty)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty)
    (htype : IsOfType ↥((𝓡∂ 2).interior K \ P) 0 0 1) (U : Opens K) (hU : (U : Set K) = Pᶜ) :
    ∃ (Z : Set (EuclideanHalfSpace 2)) (V : Opens (EuclideanHalfSpace 2))
      (Φ : U ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V),
      Z.Finite ∧ Z ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧ Z.ncard + 1 = P.ncard ∧
        (V : Set (EuclideanHalfSpace 2)) = Zᶜ ∧
        (oK.restrictOpens U).Preserves (oH.restrictOpens V) Φ := by
  obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hP
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hBfin : B.Finite := hfin.subset hBP
  rw [← interior_diff_eq_of_subset hBP hPB] at htype
  -- one kept point, on the boundary
  obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked oK hBfin hB
  have hg0 : g = 0 := hg.genus_unique htype
  subst hg0
  have hcard : B.ncard = 1 := by
    have h1 := hg.eulerCharacteristic_eq_of_punctured
    rw [htype.eulerCharacteristic_eq_of_punctured] at h1
    push_cast at h1
    omega
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.1 hcard
  have hbb : b ∈ (𝓡∂ 2).boundary K := by
    obtain ⟨y, hy⟩ := hbd
    obtain ⟨x, ⟨hxy, rfl⟩, -⟩ := hB y hy
    exact connectedComponentIn_subset _ _ hxy
  have hbi : b ∉ (𝓡∂ 2).interior K :=
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint b).1 hbb
  -- the closed disc
  obtain ⟨oB, p, W, e, hW, hp, hpre, he⟩ := exists_diffeomorph_halfPlane_closedBall oH
  have hpi : p ∉ (𝓡∂ 2).interior (Manifold.ClosedBall 2) :=
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p).1 hp
  have : ConnectedSpace (Manifold.ClosedBall 2) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have : CompactSpace (Manifold.ClosedBall 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨ψ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e hW
  obtain ⟨Ψ, hΨ, hΨb⟩ := exists_diffeomorph_image_eq_of_marked oK oB (finite_singleton b)
    (finite_singleton p) hB
    (fun y hy => ⟨p, ⟨by rw [hpre.connectedComponentIn hy]; exact hp, rfl⟩, fun x hx => hx.2⟩)
    (by rw [singleton_inter_eq_empty.2 hbi, singleton_inter_eq_empty.2 hpi, ncard_empty,
      ncard_empty])
    (nonempty_homeomorph_of_isOfType htype (isOfType_interior_halfPlane.of_homeomorph ψ))
  have hΨp : Ψ b = p := by simpa using hΨb
  -- back to the half-plane
  let j : EuclideanHalfSpace 2 → K := fun y => Ψ.symm (e y : Manifold.ClosedBall 2)
  have hej : ∀ y, (e y : Manifold.ClosedBall 2) ≠ p := fun y => by
    have h : (e y : Manifold.ClosedBall 2) ∈ ({p}ᶜ : Set (Manifold.ClosedBall 2)) := by
      rw [← hW]
      exact (e y).2
    exact h
  have hjinj : Function.Injective j :=
    (Ψ.symm.injective.comp Subtype.val_injective).comp e.injective
  have hjr : range j = {b}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ (h : j y = b)
      refine hej y ?_
      rw [← hΨp, ← h]
      exact (Ψ.apply_symm_apply _).symm
    · intro hx
      have h1 : Ψ x ∈ (W : Set (Manifold.ClosedBall 2)) := by
        rw [hW]
        exact fun h => hx (Ψ.injective (h.trans hΨp.symm))
      exact ⟨e.symm ⟨Ψ x, h1⟩, by simp [j]⟩
  have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j := fun y =>
    ((e.isLocalDiffeomorph y).comp (𝓡∂ 2) _ (Manifold.isLocalDiffeomorph_subtype_val W (e y))).comp
      (𝓡∂ 2) K (Ψ.symm.isLocalDiffeomorph _)
  have hjo : oH.Preserves oK j := fun y =>
    Manifold.Orientation.PreservesAt.comp
      ((hΨ.of_inverse Ψ.apply_symm_apply (Ψ.contMDiff.mdifferentiable (by simp))
        (Ψ.symm.contMDiff.mdifferentiable (by simp))) _) (he y)
      (Ψ.symm.contMDiff.mdifferentiableAt (by simp))
      (((e.isLocalDiffeomorph y).comp (𝓡∂ 2) _
        (Manifold.isLocalDiffeomorph_subtype_val W (e y))).mdifferentiableAt (by simp))
  -- the other points of `P`
  have hfin' : (j ⁻¹' P).Finite := hfin.preimage hjinj.injOn
  let V : Opens (EuclideanHalfSpace 2) := ⟨(j ⁻¹' P)ᶜ, hfin'.isClosed.isOpen_compl⟩
  have himgP : j '' (j ⁻¹' P) = P \ {b} := by
    rw [image_preimage_eq_inter_range, hjr, Set.sdiff_eq]
  have himg : j '' (V : Set (EuclideanHalfSpace 2)) = U := by
    rw [hU]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have h1 : x ∈ range j := by
        rw [hjr]
        exact fun h => hx (hBP h)
      obtain ⟨y, rfl⟩ := h1
      exact ⟨y, hx, rfl⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (V := V) (U := U) (fun y _ => hj y)
    hjinj.injOn himg
  have hΦo : (oH.restrictOpens V).Preserves (oK.restrictOpens U) Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.contMDiff.mdifferentiableAt (by simp))
      (fun y _ => (hj y).mdifferentiableAt (by simp)) fun y _ => hjo y
  refine ⟨j ⁻¹' P, V, Φ.symm, hfin', fun y hy => ?_, ?_, rfl,
    hΦo.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
      (Φ.symm.contMDiff.mdifferentiable (by simp))⟩
  · rw [← hj.preimage_boundary (by simp), mem_preimage]
    by_contra h
    have hi : j y ∈ (𝓡∂ 2).interior K := by
      rw [← ModelWithCorners.compl_boundary]
      exact h
    have h1 : j y ∈ range j := mem_range_self y
    rw [hjr] at h1
    exact h1 (hPB ⟨hy, hi⟩)
  · rw [← Set.ncard_image_of_injective _ hjinj, himgP]
    exact Set.ncard_sdiff_singleton_add_one (hBP rfl) hfin

/-- An affine map `x ↦ a • x + t e₁` with `a > 0` is an orientation preserving diffeomorphism of
the closed half-plane, whose constant orientation is given. -/
theorem exists_diffeomorph_halfPlane_affine
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∃ A : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves
          (Manifold.Orientation.ofModel (𝓡∂ 2) w) A ∧
        ∀ x, (A x).1 = a • x.1 + EuclideanSpace.single 1 t := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addRight (EuclideanSpace.single 1 t))
  have hL : ∀ y, L y = a • y + EuclideanSpace.single 1 t := fun _ => rfl
  have hL' : (L.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun y => a⁻¹ • (y - EuclideanSpace.single 1 t) := by
    funext y
    refine L.symm_apply_eq.2 ?_
    rw [hL, smul_inv_smul₀ ha.ne', sub_add_cancel]
  have h : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 ↔ 0 ≤ (L y) 0 := fun y => by
    rw [hL]
    simp [ha]
  have hLd : ∀ y, HasFDerivAt (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y := fun y =>
    ((hasFDerivAt_id y).const_smul a).add_const _
  refine ⟨{ toEquiv := (HalfSpace.restrict L h).toEquiv
            contMDiff_toFun := HalfSpace.contMDiff_restrict L h (by
              change ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
                a • y + EuclideanSpace.single 1 t
              fun_prop)
            contMDiff_invFun := ?_ }, ?_, fun x => rfl⟩
  · have hs : ((HalfSpace.restrict L h).symm : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) =
        HalfSpace.restrict L.symm fun y => by
          simpa using (h (L.symm y)).symm := by
      funext x
      exact Subtype.ext rfl
    change ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (HalfSpace.restrict L h).symm
    rw [hs]
    exact HalfSpace.contMDiff_restrict _ _ (by rw [hL']; fun_prop)
  · refine (HalfSpace.preserves_restrict_iff L h w fun y => (hLd y).differentiableAt).2
      fun x => ?_
    rw [(hLd x.1).fderiv]
    simpa using pow_pos ha 2

/-- An affine map of the boundary line with positive slope carries a pair of distinct boundary
points of the half-plane onto another one. -/
theorem exists_diffeomorph_halfPlane_pair
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {c d c' d' : EuclideanHalfSpace 2}
    (hc : c.1 0 = 0) (hd : d.1 0 = 0) (hc' : c'.1 0 = 0) (hd' : d'.1 0 = 0)
    (h : c.1 1 < d.1 1) (h' : c'.1 1 < d'.1 1) :
    ∃ A : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves
          (Manifold.Orientation.ofModel (𝓡∂ 2) w) A ∧ A '' {c, d} = {c', d'} := by
  set a := (d'.1 1 - c'.1 1) / (d.1 1 - c.1 1) with ha
  have ha0 : 0 < a := div_pos (sub_pos.2 h') (sub_pos.2 h)
  obtain ⟨A, hA, hAx⟩ := exists_diffeomorph_halfPlane_affine w ha0 (c'.1 1 - a * c.1 1)
  refine ⟨A, hA, ?_⟩
  have hab : a * (d.1 1 - c.1 1) = d'.1 1 - c'.1 1 := div_mul_cancel₀ _ (sub_pos.2 h).ne'
  have h1 : A c = c' := by
    apply Subtype.ext
    rw [hAx]
    ext i
    fin_cases i <;> simp [hc, hc']
  have h2 : A d = d' := by
    apply Subtype.ext
    rw [hAx]
    ext i
    fin_cases i
    · simp [hd, hd']
    · simp; linear_combination hab
  rw [image_pair, h1, h2]

/-- The half-plane without some pair of boundary points has a smooth ideal triangulation: it is
the ideal triangle. -/
theorem exists_pair_idealTriangulation_isSmooth
    (oH : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ∃ (Z : Set (EuclideanHalfSpace 2)) (V : Opens (EuclideanHalfSpace 2)),
      Z ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧ Z.ncard = 2 ∧
        (V : Set (EuclideanHalfSpace 2)) = Zᶜ ∧
        ∃ (F E : Type) (lam : IdealTriangulation V F E),
          lam.IsSmooth (𝓡∂ 2) (oH.restrictOpens V) := by
  let side : Unit → Fin 3 → Fin 3 := fun _ k => k
  have : Fact (SideLeTwo side) := ⟨IdealTriangulation.oneTriangle.side_le_two⟩
  have hsurj : ∀ e, ∃ f k, side f k = e := fun e => ⟨(), e, rfl⟩
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, -, hb, hU, ho⟩ :=
    IdealRealization.isPuncturedBordered_of_sideLeTwo (side := side)
  have : ConnectedSpace U := e.surjective.connectedSpace e.continuous
  have : ConnectedSpace K := connectedSpace_of_opens_eq_compl_finite hP hU
  have hr : range (fun x => (e x : K)) = Pᶜ := by
    rw [← hU]
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (e x).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hcard : P.ncard = 3 := by
    rw [IdealRealization.ncard_eq_card_quot_cornerGlued (side := side)
      (IdealTriangulation.oneTriangle.side_le_two) hP
      (U.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding) hr]
    have hno : ∀ p q : Unit × Fin 3, CornerGlued side p q → p = q :=
      fun p q hpq =>
        absurd (Prod.ext (Subsingleton.elim (α := Unit) _ _) (show p.2 = q.2 + 2 from hpq.2)) hpq.1
    rw [Nat.card_congr (Equiv.ofBijective (Quot.mk (CornerGlued side))
      ⟨fun p q hpq => ?_, Quot.mk_surjective⟩).symm]
    · simp
    · exact congrArg (Quot.lift id fun a b hab => hno a b hab) hpq
  have hbdK : ((𝓡∂ 2).boundary K).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked oK (P := P) hP
      (fun y hy => absurd hy (hne ▸ notMem_empty y))
    obtain ⟨ψ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e hU
    have h1 := IdealRealization.two_mul_add_card_of_isOfType_interior hsurj
      (hg.of_homeomorph ψ.symm)
    rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_unit] at h1
    omega
  have htype : IsOfType ↥((𝓡∂ 2).interior K \ P) 0 0 1 := by
    obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hb
    obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked oK (hP.subset hBP) hB
    rw [interior_diff_eq_of_subset hBP hPB] at hg
    obtain ⟨ψ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e hU
    have h1 := IdealRealization.two_mul_add_card_of_isOfType_interior hsurj
      (hg.of_homeomorph ψ.symm)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_unit] at h1
    obtain ⟨y, hy⟩ := hbdK
    obtain ⟨x, ⟨-, hxB⟩, -⟩ := hB y hy
    have h2 : 0 < B.ncard := (Set.ncard_pos (hP.subset hBP)).2 ⟨x, hxB⟩
    rwa [show g = 0 by omega, show B.ncard = 1 by omega] at hg
  obtain ⟨Z, V, Φ, -, hZ, hZ2, hV, hΦ⟩ :=
    exists_diffeomorph_halfPlane_compl oK oH hP hbdK hb htype U hU
  have hlam := ((IdealTriangulation.isSmooth_ofSideEquiv (ε := Equiv.refl Unit) inferInstance
    hsurj).congr_diffeomorph e (Manifold.Orientation.Preserves.of_subtype_val_comp
      (e.contMDiff.mdifferentiable (by simp)) ho)).congr_diffeomorph Φ hΦ
  exact ⟨Z, V, hZ, by omega, hV, _, _, _, hlam⟩

/-- **Polygons.**  The half-plane without a finite set of at least two boundary points has a
smooth ideal triangulation: without two of them it is the ideal triangle, and the others are
removed by subdividing triangles. -/
theorem exists_idealTriangulation_isSmooth_halfPlane_compl
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {Z : Set (EuclideanHalfSpace 2)}
    (hZ : Z.Finite) (hZb : Z ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h2 : 2 ≤ Z.ncard)
    (V : Opens (EuclideanHalfSpace 2)) (hV : (V : Set (EuclideanHalfSpace 2)) = Zᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation V F E),
      lam.IsSmooth (𝓡∂ 2) ((Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens V) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨Z₀, V₀, hZ₀, hZ₀2, hV₀, F, E, lam₀, hlam₀⟩ :=
    exists_pair_idealTriangulation_isSmooth (Manifold.Orientation.ofModel (𝓡∂ 2) w)
  have hord : ∀ {W : Set (EuclideanHalfSpace 2)}, W ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      2 ≤ W.ncard → ∃ c d, c ∈ W ∧ d ∈ W ∧ c.1 0 = 0 ∧ d.1 0 = 0 ∧ c.1 1 < d.1 1 := by
    intro W hW hW2
    have hWfin : W.Finite := Set.finite_of_ncard_pos (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hWfin).1 hW2
    have hx0 := (HalfSpace.mem_boundary_iff x).1 (hW hx)
    have hy0 := (HalfSpace.mem_boundary_iff y).1 (hW hy)
    rcases lt_trichotomy (x.1 1) (y.1 1) with h | h | h
    · exact ⟨x, y, hx, hy, hx0, hy0, h⟩
    · refine absurd (Subtype.ext ?_) hxy
      ext i
      fin_cases i <;> simp [hx0, hy0, h]
    · exact ⟨y, x, hy, hx, hy0, hx0, h⟩
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := hord hZ₀ hZ₀2.ge
  obtain ⟨c, d, hc, hd, hc0, hd0, hcd⟩ := hord hZb h2
  obtain rfl : Z₀ = {a, b} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_pos (by omega))).symm
    · exact insert_subset ha (singleton_subset_iff.2 hb)
    · rw [hZ₀2, Set.ncard_pair fun h => hab.ne (by rw [h])]
  obtain ⟨A, hA, hAab⟩ := exists_diffeomorph_halfPlane_pair w ha0 hb0 hc0 hd0 hab hcd
  let V₁ : Opens (EuclideanHalfSpace 2) :=
    ⟨({c, d} : Set (EuclideanHalfSpace 2))ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩
  have himg : A '' (V₀ : Set (EuclideanHalfSpace 2)) = V₁ := by
    have hbij : Function.Bijective (A : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) := A.bijective
    rw [hV₀, Set.image_compl_eq hbij, hAab]
    rfl
  obtain ⟨lam₁, hlam₁⟩ := (IdealTriangulation.exists_isSmooth_iff_of_image_eq
    (fun x _ => A.isLocalDiffeomorph x) A.injective.injOn himg fun x _ => hA x).1 ⟨lam₀, hlam₀⟩
  have hZ₁ : (Subtype.val ⁻¹' Z : Set V₁).Finite := hZ.preimage Subtype.val_injective.injOn
  let W : Opens V₁ := ⟨(Subtype.val ⁻¹' Z)ᶜ, hZ₁.isClosed.isOpen_compl⟩
  obtain ⟨F', E', lam, hlam⟩ := hlam₁.exists_isSmooth_compl_finite hZ₁ (fun z hz => by
    rw [ModelWithCorners.boundary_open]
    exact hZb hz) W rfl
  have himg' : Subtype.val '' (W : Set V₁) = V := by
    rw [hV]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      rintro (rfl | rfl)
      · exact hx hc
      · exact hx hd
  obtain ⟨lam', hlam'⟩ := (IdealTriangulation.exists_isSmooth_iff_of_image_eq
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val V₁ x) Subtype.val_injective.injOn himg'
    fun x _ => (Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens_preserves V₁ x).1
      ⟨lam, hlam⟩
  exact ⟨F', E', lam', hlam'⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Triangulable, monogon or bigon.**  A connected punctured bordered surface with boundary has
a smooth ideal triangulation, or it is diffeomorphic, preserving the orientations, to the closed
half-plane or to the closed half-plane without the origin, with a given constant orientation. -/
theorem IsPuncturedBordered.exists_idealTriangulation_isSmooth_or_halfPlane
    (hS : IsPuncturedBordered o) [ConnectedSpace S] (hbd : ((𝓡∂ 2).boundary S).Nonempty)
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (∃ (F E : Type) (lam : IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o) ∨
      (∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
        o.Preserves (Manifold.Orientation.ofModel (𝓡∂ 2) w) Φ) ∨
      ∃ (V : Opens (EuclideanHalfSpace 2)) (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V),
        (V : Set (EuclideanHalfSpace 2)) = {0}ᶜ ∧
          o.Preserves ((Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens V) Φ := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, -, hb, hU, ho⟩ := hS
  have : ConnectedSpace U := e.surjective.connectedSpace e.continuous
  have : ConnectedSpace K := connectedSpace_of_opens_eq_compl_finite hP hU
  have hbdK : ((𝓡∂ 2).boundary K).Nonempty := by
    obtain ⟨x, hx⟩ := hbd
    have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : S => (e x : K) := fun x =>
      (e.isLocalDiffeomorph x).comp (𝓡∂ 2) K (Manifold.isLocalDiffeomorph_subtype_val U (e x))
    rw [← hj.preimage_boundary (by simp)] at hx
    exact ⟨_, hx⟩
  have heU : o.Preserves (oK.restrictOpens U) e :=
    Manifold.Orientation.Preserves.of_subtype_val_comp
    (e.contMDiff.mdifferentiable (by simp)) ho
  have heU' : (oK.restrictOpens U).Preserves o e.symm :=
    heU.of_inverse e.apply_symm_apply (e.contMDiff.mdifferentiable (by simp))
      (e.symm.contMDiff.mdifferentiable (by simp))
  by_cases h : IsOfType ↥((𝓡∂ 2).interior K \ P) 0 0 1
  · obtain ⟨Z, V, Φ, hZ, hZb, -, hV, hΦ⟩ :=
      exists_diffeomorph_halfPlane_compl oK (Manifold.Orientation.ofModel (𝓡∂ 2) w) hP hbdK hb
        h U hU
    have hSV : o.Preserves ((Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens V)
        (e.trans Φ) := heU.diffeomorph_trans hΦ
    rcases lt_or_ge Z.ncard 2 with h2 | h2
    · -- no point, or one point, removed from the half-plane
      have hsub : Z.Subsingleton := fun x hx y hy =>
        (Set.ncard_le_one hZ).1 (by omega) x hx y hy
      rcases hsub.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
      · refine Or.inr (Or.inl ?_)
        have hV' : Function.Bijective (Subtype.val : V → EuclideanHalfSpace 2) :=
          ⟨Subtype.val_injective, fun x => ⟨⟨x, by
            rw [← SetLike.mem_coe, hV, compl_empty]
            trivial⟩, rfl⟩⟩
        let ι := (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
          V).diffeomorphOfBijective hV'
        exact ⟨(e.trans Φ).trans ι, hSV.diffeomorph_trans
          ((Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens_preserves V)⟩
      · refine Or.inr (Or.inr ?_)
        have hz0 : z.1 0 = 0 := (HalfSpace.mem_boundary_iff z).1 (hZb rfl)
        obtain ⟨A, hA, hAx⟩ := exists_diffeomorph_halfPlane_affine w one_pos (-z.1 1)
        have hAz : A z = 0 := by
          apply Subtype.ext
          rw [hAx, one_smul]
          ext i
          rw [show (0 : EuclideanHalfSpace 2).1 i = 0 from rfl]
          fin_cases i <;> simp [hz0]
        let V₀ : Opens (EuclideanHalfSpace 2) :=
          ⟨({0} : Set (EuclideanHalfSpace 2))ᶜ, isClosed_singleton.isOpen_compl⟩
        have himg : A '' (V : Set (EuclideanHalfSpace 2)) = V₀ := by
          have hbij : Function.Bijective (A : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) :=
            A.bijective
          rw [hV, Set.image_compl_eq hbij, image_singleton, hAz]
          rfl
        obtain ⟨Ψ, hΨ⟩ := Manifold.exists_diffeomorph_opens
          (fun x _ => A.isLocalDiffeomorph x) A.injective.injOn himg
        exact ⟨V₀, (e.trans Φ).trans Ψ, rfl, hSV.diffeomorph_trans
          (Manifold.Orientation.preserves_restrictOpens_of_comp hΨ
            (fun v => Ψ.contMDiff.mdifferentiableAt (by simp))
            (fun x _ => A.contMDiff.mdifferentiableAt (by simp)) fun x _ => hA x)⟩
    · obtain ⟨F, E, lam, hlam⟩ :=
        exists_idealTriangulation_isSmooth_halfPlane_compl w hZ hZb h2 V hV
      have hback : ((Manifold.Orientation.ofModel (𝓡∂ 2) w).restrictOpens V).Preserves o
          (e.trans Φ).symm :=
        hSV.of_inverse (e.trans Φ).apply_symm_apply
          ((e.trans Φ).contMDiff.mdifferentiable (by simp))
          ((e.trans Φ).symm.contMDiff.mdifferentiable (by simp))
      exact Or.inl ⟨F, E, _, hlam.congr_diffeomorph _ hback⟩
  · obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hb
    obtain ⟨F, E, lam, hlam⟩ := exists_idealTriangulation_isSmooth_compl_of_marked_subset oK hP
      hbdK hBP hPB hB (by rwa [interior_diff_eq_of_subset hBP hPB]) U hU
    exact Or.inl ⟨F, E, _, hlam.congr_diffeomorph e.symm heU'⟩

end Surface
