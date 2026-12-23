/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.SphereFilling
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.Topology.SimplexBall.Basic
import Canon.Lemmas.Topology.SphereCone
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# The handlebody of genus zero as one tetrahedron

The handlebody of genus zero is star-shaped about the origin, so it is a ball with the surface as
its sphere.  A homeomorphism of the sides of the tetrahedron onto the surface is coned to one of
the whole tetrahedron onto the handlebody, and a diffeomorphism carries the triangulation of the
round sphere by the sides of the tetrahedron to the surface.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_homeomorph_bordism_closedBall`: the handlebody is a ball.
* `FieldTheoryResults.SurgeryHQFT.exists_simplex_homeomorph_extending`: homeomorphisms of the sides extend.
* `FieldTheoryResults.SurgeryHQFT.nonempty_diffeomorph_sphere_surface`: the surface is the round sphere.
-/

open Set Function Metric Topology SkeinStructure.GraphBasis
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The handlebody of genus `0` contains the segments to the origin. -/
theorem smul_mem_solid {p : ℝ × ℝ × ℝ} {s : ℝ} (hp : p ∈ Model.solid 0) (h₀ : 0 ≤ s)
    (h₁ : s ≤ 1) : s • p ∈ Model.solid 0 := by
  rw [mem_solid_iff] at hp ⊢
  have hs : s ^ 2 ≤ 1 := pow_le_one₀ h₀ h₁
  refine le_trans ?_ (hp.trans (sheetProfile_zero_antitone (q := ((s • p).1, (s • p).2.1))
    (q' := (p.1, p.2.1)) ?_))
  · simp only [Prod.smul_snd, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hs)
      (mul_le_of_le_one_left (sq_nonneg _) hs)

/-- From a point of the handlebody of genus `0` the surface is farther from the origin. -/
theorem one_le_of_smul_mem_surface {p : ℝ × ℝ × ℝ} {t : ℝ} (hp : p ∈ Model.solid 0)
    (ht : 0 < t) (h : t • p ∈ surfaceInSpace 0) : 1 ≤ t := by
  by_contra hlt
  push Not at hlt
  rw [mem_solid_iff] at hp
  have h' : (t * p.2.2) ^ 2 = sheetProfile 0 (t * p.1, t * p.2.1) := h
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hle := sheetProfile_zero_antitone (q := (t * p.1, t * p.2.1)) (q' := (p.1, p.2.1)) (by
    simp only [mul_pow]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
  rcases eq_or_ne p.2.2 0 with hz | hz
  · rw [hz, mul_zero, zero_pow two_ne_zero, eq_comm, sheetProfile_zero_eq_zero_iff] at h'
    rw [hz, zero_pow two_ne_zero] at hp
    have hd := ((sheetProfile_nonneg_iff 0).1 hp).1
    simp only [mul_pow] at h'
    have hpos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := by nlinarith [discSq_pos 0]
    nlinarith
  · have : 0 < p.2.2 ^ 2 := by positivity
    nlinarith [mul_pow t p.2.2 2]

/-- **The handlebody of genus `0` is a ball**, the surface going to the sphere. -/
theorem exists_homeomorph_bordism_closedBall :
    ∃ h : (Model.bordism 0).carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w, w ∈ range (Model.bordism 0).outEnd ↔ ‖(h w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  classical
  obtain ⟨k₀⟩ := exists_homeomorph_surface_sphere
  let k := k₀.symm
  have hk : ∀ u, (k u : ℝ × ℝ × ℝ) ∈ Model.solid 0 := fun u =>
    (mem_solid_iff 0).2 (k u).2.le
  have hk₀ : ∀ u, (k u : ℝ × ℝ × ℝ) ≠ 0 := fun u e => zero_notMem_surface (e ▸ (k u).2)
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ × ℝ × ℝ := fun u =>
    if hu : (u : EuclideanSpace ℝ (Fin 3)) = 0 then 0
    else ‖(u : EuclideanSpace ℝ (Fin 3))‖ • (k (Homeomorph.SphereCone.dir u.1 hu) : ℝ × ℝ × ℝ)
  have hF₀ : ∀ u, F u = 0 ↔ (u : EuclideanSpace ℝ (Fin 3)) = 0 := fun u => by
    by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) = 0
    · simp [F, hu]
    · simp only [F, dif_neg hu, smul_eq_zero, norm_eq_zero, hk₀, or_false]
  have hFs : ∀ u, F u ∈ Model.solid 0 := fun u => by
    by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) = 0
    · rw [(hF₀ u).2 hu]
      simpa using smul_mem_solid (hk ⟨EuclideanSpace.single 0 1, by simp⟩) le_rfl zero_le_one
    · simp only [F, dif_neg hu]
      exact smul_mem_solid (hk _) (norm_nonneg _) (mem_closedBall_zero_iff.1 u.2)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_range (continuous_subtype_val.comp k.continuous)).isBounded
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) = 0
    · rw [ContinuousAt, (hF₀ u).2 hu]
      refine squeeze_zero_norm (a := fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        C * ‖(v : EuclideanSpace ℝ (Fin 3))‖) (fun v => ?_) ?_
      · by_cases hv : (v : EuclideanSpace ℝ (Fin 3)) = 0
        · rw [(hF₀ v).2 hv, hv, norm_zero, norm_zero, mul_zero]
        · simp only [F, dif_neg hv, norm_smul, norm_norm]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hC _ ⟨_, rfl⟩) (norm_nonneg _)
      · have hc : Continuous fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
            C * ‖(v : EuclideanSpace ℝ (Fin 3))‖ := by fun_prop
        exact hc.tendsto' u 0 (by rw [hu, norm_zero, mul_zero])
    · have hU : IsOpen {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          (v : EuclideanSpace ℝ (Fin 3)) ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hu)
      rw [continuousOn_iff_continuous_domRestrict]
      have hd : Continuous fun v : {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          (v : EuclideanSpace ℝ (Fin 3)) ≠ 0} => Homeomorph.SphereCone.dir v.1.1 v.2 := by
        refine continuous_induced_rng.2 ?_
        exact ((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
          fun v => norm_ne_zero_iff.2 v.2).smul (continuous_subtype_val.comp continuous_subtype_val)
      refine ((continuous_subtype_val.comp continuous_subtype_val).norm.smul
        (continuous_subtype_val.comp (k.continuous.comp hd))).congr fun v => ?_
      simp only [Set.domRestrict_apply, F, Pi.smul_apply', comp_apply]
      rw [dif_neg v.2]
  have hFi : Injective F := by
    intro u v e
    by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) = 0
    · exact Subtype.ext (hu.trans ((hF₀ v).1 (e ▸ (hF₀ u).2 hu)).symm)
    have hv : (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun hv =>
      hu ((hF₀ u).1 (e.trans ((hF₀ v).2 hv)))
    simp only [F, dif_neg hu, dif_neg hv] at e
    set a := ‖(u : EuclideanSpace ℝ (Fin 3))‖
    set b := ‖(v : EuclideanSpace ℝ (Fin 3))‖
    have ha : 0 < a := norm_pos_iff.2 hu
    have hb : 0 < b := norm_pos_iff.2 hv
    have hab : a = b := by
      rcases le_total b a with h | h
      · have h' : (a / b) • (k (Homeomorph.SphereCone.dir u.1 hu) : ℝ × ℝ × ℝ) ∈
            surfaceInSpace 0 := by
          rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hb.ne']
          exact (k _).2
        exact (div_eq_one_iff_eq hb.ne').1
          (eq_one_of_smul_mem_surface (k _).2 ((one_le_div hb).2 h) h')
      · have h' : (b / a) • (k (Homeomorph.SphereCone.dir v.1 hv) : ℝ × ℝ × ℝ) ∈
            surfaceInSpace 0 := by
          rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ ha.ne']
          exact (k _).2
        exact ((div_eq_one_iff_eq ha.ne').1
          (eq_one_of_smul_mem_surface (k _).2 ((one_le_div ha).2 h) h')).symm
    rw [← hab] at e
    have hd := k.injective (Subtype.ext (smul_right_injective _ ha.ne' e))
    have hd' : a⁻¹ • (u : EuclideanSpace ℝ (Fin 3)) = b⁻¹ • (v : EuclideanSpace ℝ (Fin 3)) :=
      congrArg Subtype.val hd
    rw [← hab] at hd'
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero ha.ne') hd')
  let Φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → (Model.bordism 0).carrier :=
    fun u => Model.ofSpace 0 (F u)
  have hΦ : ∀ u, Model.toSpace 0 (Φ u) = F u := fun u => Model.toSpace_ofSpace 0 (hFs u)
  have hΦc : Continuous Φ := (Model.isEmbedding_toSpace 0).continuous_iff.2
    (hFc.congr fun u => (hΦ u).symm)
  have hΦb : Bijective Φ := by
    refine ⟨fun u v e => hFi (by rw [← hΦ, e, hΦ]), fun w => ?_⟩
    have hw : Model.toSpace 0 w ∈ Model.solid 0 := Model.range_toSpace 0 ▸ mem_range_self w
    rcases eq_or_ne (Model.toSpace 0 w) 0 with hw₀ | hw₀
    · exact ⟨⟨0, by simp⟩, Model.injective_toSpace 0 (by rw [hΦ, hw₀]; exact (hF₀ _).2 rfl)⟩
    obtain ⟨t, ht, hts⟩ := exists_smul_mem_surface hw₀
    have h1 : 1 ≤ t := one_le_of_smul_mem_surface hw ht hts
    set z := k₀ ⟨_, hts⟩
    have hn : ‖t⁻¹ • (z : EuclideanSpace ℝ (Fin 3))‖ = t⁻¹ := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    refine ⟨⟨t⁻¹ • (z : EuclideanSpace ℝ (Fin 3)), by
      rw [mem_closedBall_zero_iff, hn]
      exact inv_le_one_of_one_le₀ h1⟩, Model.injective_toSpace 0 ?_⟩
    have hne : t⁻¹ • (z : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun e => by
      rw [e, norm_zero] at hn
      exact (inv_ne_zero ht.ne') hn.symm
    rw [hΦ]
    simp only [F, dif_neg hne, hn]
    have hd : Homeomorph.SphereCone.dir _ hne = z := Subtype.ext (by
      show ‖t⁻¹ • (z : EuclideanSpace ℝ (Fin 3))‖⁻¹ • t⁻¹ • (z : EuclideanSpace ℝ (Fin 3)) = z
      rw [hn, inv_inv, smul_inv_smul₀ ht.ne'])
    rw [hd]
    show t⁻¹ • (k₀.symm (k₀ ⟨_, hts⟩) : ℝ × ℝ × ℝ) = _
    rw [k₀.symm_apply_apply, inv_smul_smul₀ ht.ne']
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦc).symm, fun w => ?_⟩
  obtain ⟨u, rfl⟩ := hΦb.2 w
  rw [show (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦc).symm (Φ u) = u
    from Homeomorph.symm_apply_apply _ u]
  constructor
  · rintro ⟨m, hm⟩
    have hs : F u ∈ surfaceInSpace 0 := hΦ u ▸ hm ▸ toSpace_outEnd_mem 0 m
    have hu : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun e =>
      zero_notMem_surface ((hF₀ u).2 e ▸ hs)
    simp only [F, dif_neg hu] at hs
    have hle : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
    exact le_antisymm hle (one_le_of_smul_mem_surface (hk _) (norm_pos_iff.2 hu) hs)
  · intro hu
    have hne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun e => by simp [e] at hu
    obtain ⟨m, hm⟩ := exists_outEnd_eq 0 (k (Homeomorph.SphereCone.dir u.1 hne)).2
    exact ⟨m, Model.injective_toSpace 0
      (hm.trans ((one_smul ℝ _).symm.trans (by rw [hΦ]; simp only [F, dif_neg hne, hu])))⟩

/-- **A homeomorphism of the sides of the tetrahedron onto the sphere of a ball is coned** to one
of the tetrahedron onto the ball. -/
theorem exists_simplex_homeomorph_extending {W Y : Type} [TopologicalSpace W]
    [TopologicalSpace Y] (h : W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (ι : Y → W)
    (hι : Continuous ι) (hιi : Injective ι)
    (hr : ∀ w, w ∈ range ι ↔ ‖(h w : EuclideanSpace ℝ (Fin 3))‖ = 1)
    (T : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ Y) :
    ∃ e : stdSimplex ℝ (Fin 4) ≃ₜ W,
      (∀ y, e ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ = ι (T y)) ∧
      ∀ y, e y ∈ range ι ↔ ∃ j, y j = 0 := by
  obtain ⟨φ, hc, hi, hR, hb⟩ := SimplexBall.exists_map_closedBall 3
  let a₀ : stdSimplex ℝ (Fin 4) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun y => ⟨φ y, hR ▸ mem_range_self y⟩
  have ha₀ : Bijective a₀ := ⟨fun u v e => hi (congrArg Subtype.val e), fun p => by
    obtain ⟨y, hy⟩ : (p : EuclideanSpace ℝ (Fin 3)) ∈ range φ := by rw [hR]; exact p.2
    exact ⟨y, Subtype.ext hy⟩⟩
  let a := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a₀ ha₀) (hc.subtype_mk _)
  have ha : ∀ y, (a y : EuclideanSpace ℝ (Fin 3)) = φ y := fun _ => rfl
  let R := (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization
  let b₁ : R → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
    ⟨φ ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩,
      mem_sphere_zero_iff_norm.2
        ((hb _).2 (Manifold.mem_realization_simplexBoundary_iff.1 y.2).2)⟩
  let b₂ : R → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
    ⟨h (ι (T y)), mem_sphere_zero_iff_norm.2 ((hr _).1 (mem_range_self _))⟩
  have hb₁ : Bijective b₁ := by
    refine ⟨fun u v e => Subtype.ext (congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ))
        (hi (congrArg Subtype.val e))),
      fun p => ?_⟩
    obtain ⟨y, hy⟩ : (p : EuclideanSpace ℝ (Fin 3)) ∈ range φ := by
      rw [hR]; exact sphere_subset_closedBall p.2
    exact ⟨⟨y.1, Manifold.mem_realization_simplexBoundary_iff.2
      ⟨y.2, (hb y).1 (hy ▸ mem_sphere_zero_iff_norm.1 p.2)⟩⟩, Subtype.ext hy⟩
  have hb₂ : Bijective b₂ := by
    refine ⟨fun u v e => T.injective (hιi (h.injective (Subtype.ext (congrArg Subtype.val e :)))),
      fun p => ?_⟩
    obtain ⟨q, hq⟩ := (hr (h.symm ⟨p, sphere_subset_closedBall p.2⟩)).2
      (by rw [h.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 p.2)
    exact ⟨T.symm q, Subtype.ext (by
      show (h (ι (T (T.symm q))) : EuclideanSpace ℝ (Fin 3)) = p
      rw [T.apply_symm_apply, hq, h.apply_symm_apply])⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 <| by
    rw [show R = stdSimplex ℝ (Fin 4) ∩ ⋃ j, {y : Fin 4 → ℝ | y j = 0} from Set.ext fun y =>
      Manifold.mem_realization_simplexBoundary_iff.trans (by simp)]
    exact (isCompact_stdSimplex ℝ _).inter_right
      (isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_apply j) continuous_const)
  let c₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b₁ hb₁)
    ((hc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  let c₂ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b₂ hb₂)
    ((continuous_subtype_val.comp (h.continuous.comp (hι.comp T.continuous))).subtype_mk _)
  let cone := Homeomorph.SphereCone.coneHomeomorph (c₁.symm.trans c₂)
  refine ⟨(a.trans cone).trans h.symm, fun y => h.injective (Subtype.ext ?_), fun y => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h.apply_symm_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply,
      Homeomorph.SphereCone.cone_of_norm_eq_one _
        (show ‖(a _ : EuclideanSpace ℝ (Fin 3))‖ = 1 from mem_sphere_zero_iff_norm.1 (b₁ y).2)]
    show (c₂ (c₁.symm (c₁ y)) : EuclideanSpace ℝ (Fin 3)) = _
    rw [c₁.symm_apply_apply]
    rfl
  · rw [hr, Homeomorph.trans_apply, Homeomorph.trans_apply, h.apply_symm_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone, ha, hb]
    rfl

/-- **The surface of genus `0` is diffeomorphic to the round sphere.** -/
theorem nonempty_diffeomorph_sphere_surface :
    Nonempty
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Model.surface 0).carrier) := by
  obtain ⟨h⟩ := exists_homeomorph_surface_sphere
  let j : Canon.HandlebodyProfile.Surface 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (surfaceHomeomorph 0).trans h
  let S := (BordismB.ClosedOrientedManifold.sphere 2).toOther
  have : ConnectedSpace S.carrier := j.surjective.connectedSpace j.continuous
  have : ConnectedSpace (Canon.DoubleModel.boundarySurface 0).reverse.carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface 0))
  obtain ⟨e, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := S) (S' := (Canon.DoubleModel.boundarySurface 0).reverse)
    ((Canon.StandardSurface.hasEulerChar_surface 0).of_homeomorph j)
    (Canon.StandardSurface.hasEulerChar_surface 0)
  exact ⟨e⟩

end FieldTheoryResults.SurgeryHQFT

end
