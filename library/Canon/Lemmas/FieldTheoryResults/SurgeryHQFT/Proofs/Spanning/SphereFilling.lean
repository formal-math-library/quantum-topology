/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopFilling
import Canon.Topology.EilenbergMacLane
import Mathlib.Topology.TietzeExtension

/-!
# Fillings of the X-spheres by the ball

The standard handlebody of genus `0` is star-shaped about the origin, so its surface is a sphere
in space.  A map of this surface into a space with trivial second homotopy groups extends over
the handlebody, which thus fills an X-sphere with the empty graph.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_sphere_extension`: the extension.
* `FieldTheoryResults.SurgeryHQFT.exists_sphereFilling`: the filling.
-/

open Set Function CategoryTheory TensorCat DefectTQFT SkeinStructure.GraphBasis
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- In genus `0` the profile depends on the distance to the origin and does not grow with it. -/
theorem sheetProfile_zero_antitone {q q' : ℝ × ℝ} (h : q.1 ^ 2 + q.2 ^ 2 ≤ q'.1 ^ 2 + q'.2 ^ 2) :
    sheetProfile 0 q' ≤ sheetProfile 0 q := by
  simp only [sheetProfile, Canon.HandlebodyProfile.profile, Fintype.sum_option,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_le_sub_iff_right]
  refine sub_le_sub_left (Canon.HandlebodyProfile.monotone_bump ?_) _
  simp only [Canon.HandlebodyProfile.factor, Matrix.cons_val]
  linarith

/-- The rim in genus `0`. -/
theorem sheetProfile_zero_eq_zero_iff {q : ℝ × ℝ} :
    sheetProfile 0 q = 0 ↔ q.1 ^ 2 + q.2 ^ 2 = discSq 0 := by
  have h₁ := sheetProfile_nonneg_iff 0 (q := q)
  have h₂ := sheetProfile_pos_iff 0 (q := q)
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true] at h₁ h₂
  constructor
  · exact fun h => le_antisymm (h₁.1 h.ge) (not_lt.1 fun hlt => (h₂.2 hlt).ne' h)
  · exact fun h => le_antisymm (not_lt.1 fun hlt => (h₂.1 hlt).ne h) (h₁.2 h.le)

/-- The origin is over the flat part in genus `0`. -/
theorem zero_mem_flat : ((0 : ℝ), (0 : ℝ)) ∈ Model.flat 0 :=
  (mem_flat_iff 0).2 ⟨by norm_num, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- The origin is not on the surface. -/
theorem zero_notMem_surface : (0 : ℝ × ℝ × ℝ) ∉ surfaceInSpace 0 := fun h => by
  have h' : (0 : ℝ) ^ 2 = sheetProfile 0 (0, 0) := h
  rw [sheetProfile_of_mem_flat 0 zero_mem_flat, zero_pow two_ne_zero] at h'
  exact (pow_pos (sheetHeight_pos 0) 2).ne h'

/-- A ray meets the surface once. -/
theorem eq_one_of_smul_mem_surface {p : ℝ × ℝ × ℝ} {t : ℝ} (hp : p ∈ surfaceInSpace 0)
    (ht : 1 ≤ t) (h : t • p ∈ surfaceInSpace 0) : t = 1 := by
  by_contra hne
  have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm hne)
  have h0 : p.2.2 ^ 2 = sheetProfile 0 (p.1, p.2.1) := hp
  have h1 : (t * p.2.2) ^ 2 = sheetProfile 0 (t * p.1, t * p.2.1) := h
  have hle := sheetProfile_zero_antitone (q := (p.1, p.2.1)) (q' := (t * p.1, t * p.2.1))
    (by
      simp only
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, mul_le_mul ht ht zero_le_one (by linarith)])
  have htt : 1 < t ^ 2 := by nlinarith
  rcases eq_or_ne p.2.2 0 with hz | hz
  · rw [hz, mul_zero, zero_pow two_ne_zero, eq_comm, sheetProfile_zero_eq_zero_iff] at h1
    rw [hz, zero_pow two_ne_zero, eq_comm, sheetProfile_zero_eq_zero_iff] at h0
    simp only [mul_pow] at h0 h1
    have hpos : 0 < discSq 0 := discSq_pos 0
    nlinarith
  · have : 0 < p.2.2 ^ 2 := by positivity
    nlinarith [mul_pow t p.2.2 2]

/-- Every ray meets the surface. -/
theorem exists_smul_mem_surface {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • p ∈ surfaceInSpace 0 := by
  let f : ℝ → ℝ := fun t => (t * p.2.2) ^ 2 - sheetProfile 0 (t * p.1, t * p.2.1)
  have hf : Continuous f := by
    have := continuous_sheetProfile 0
    fun_prop
  have hH := sheetHeight_pos 0
  have hf0 : f 0 < 0 := by
    simp only [f, zero_mul, zero_pow two_ne_zero, zero_sub,
      sheetProfile_of_mem_flat 0 zero_mem_flat]
    have := pow_pos hH 2
    linarith
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ 0 ≤ f T := by
    rcases eq_or_ne p.2.2 0 with hz | hz
    · have hq : 0 < p.1 ^ 2 + p.2.1 ^ 2 := by
        rcases eq_or_ne p.1 0 with h1 | h1
        · have h2 : p.2.1 ≠ 0 := fun h2 => hp (Prod.ext h1 (Prod.ext h2 hz))
          positivity
        · positivity
      refine ⟨√(discSq 0 / (p.1 ^ 2 + p.2.1 ^ 2)), Real.sqrt_nonneg _, ?_⟩
      simp only [f, hz, mul_zero, zero_pow two_ne_zero, zero_sub, neg_nonneg]
      refine (sheetProfile_zero_eq_zero_iff.2 ?_).le
      rw [mul_pow, mul_pow, ← mul_add, Real.sq_sqrt (div_nonneg (discSq_pos 0).le hq.le),
        div_mul_cancel₀ _ hq.ne']
    · refine ⟨sheetHeight 0 / |p.2.2|, by positivity, sub_nonneg.2 ?_⟩
      refine (sheetProfile_zero_antitone (q := ((0 : ℝ), (0 : ℝ))) (by simp; positivity)).trans ?_
      rw [sheetProfile_of_mem_flat 0 zero_mem_flat, mul_pow, div_pow, sq_abs,
        div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
  obtain ⟨t, ⟨ht₀, -⟩, ht⟩ := intermediate_value_Icc hT0 hf.continuousOn ⟨hf0.le, hT⟩
  refine ⟨t, ht₀.lt_of_ne fun e => hf0.ne (e ▸ ht), ?_⟩
  exact sub_eq_zero.1 ht

/-- The radial projection of the surface is bijective onto the unit sphere. -/
theorem exists_homeomorph_surface_sphere :
    Nonempty (surfaceInSpace 0 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hL : ∀ p, Knot.coords3 (L p) = p := Skein.coords3_ofCoords3
  have hne : ∀ p : surfaceInSpace 0, L p.1 ≠ 0 := fun p h => zero_notMem_surface (by
    have hp := congrArg Knot.coords3 h
    rw [hL, map_zero] at hp
    exact hp ▸ p.2)
  let F : surfaceInSpace 0 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    ⟨‖L p.1‖⁻¹ • L p.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne p))⟩
  have hFc : Continuous F := by
    have hc : Continuous fun p : surfaceInSpace 0 => L p.1 :=
      Skein.ofCoords3.continuous.comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hc).subtype_mk _
  have : CompactSpace (surfaceInSpace 0) :=
    (surfaceHomeomorph 0).compactSpace
  refine ⟨(Equiv.ofBijective F ⟨fun p p' h => ?_, fun u => ?_⟩
    ).toHomeomorphOfContinuousClosed hFc hFc.isClosedMap⟩
  · wlog hle : ‖L p.1‖ ≤ ‖L p'.1‖ generalizing p p' with H
    · exact (H p' p h.symm (le_of_not_ge hle)).symm
    have hn : 0 < ‖L p.1‖ := norm_pos_iff.2 (hne p)
    have hn' : 0 < ‖L p'.1‖ := norm_pos_iff.2 (hne p')
    have h' := congrArg Subtype.val h
    simp only [F] at h'
    have he' : L ((‖L p'.1‖ / ‖L p.1‖) • p.1) = L p'.1 := by
      rw [map_smul, div_eq_mul_inv, mul_smul, h', smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
    have he : (‖L p'.1‖ / ‖L p.1‖) • p.1 = p'.1 := by
      have := congrArg Knot.coords3 he'
      rwa [hL, hL] at this
    have ht := eq_one_of_smul_mem_surface p.2 ((one_le_div hn).2 hle) (by rw [he]; exact p'.2)
    rw [ht, one_smul] at he
    exact Subtype.ext he
  · have hu : Knot.coords3 u.1 ≠ 0 := fun h => by
      have h1 := mem_sphere_zero_iff_norm.1 u.2
      rw [← Skein.ofCoords3_coords3 u.1, h, map_zero, norm_zero] at h1
      norm_num at h1
    obtain ⟨t, ht, hmem⟩ := exists_smul_mem_surface hu
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show ‖L (t • Knot.coords3 u.1)‖⁻¹ • L (t • Knot.coords3 u.1) = u.1
    rw [map_smul, show L (Knot.coords3 u.1) = u.1 from Skein.ofCoords3_coords3 u.1, norm_smul,
      mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg ht.le, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]

variable {X : Type v'} [TopologicalSpace X]

/-- **A map of the surface of genus `0` extends over the handlebody** when the second homotopy
groups of the target are trivial. -/
theorem exists_sphere_extension (hπ : ∀ y : X, Subsingleton (HomotopyGroup (Fin 2) X y))
    (f : C((Model.surface 0).carrier, X)) :
    ∃ F : C((Model.bordism 0).carrier, X), ∀ m, F ((Model.bordism 0).outEnd m) = f m := by
  obtain ⟨h⟩ := exists_homeomorph_surface_sphere
  let e := (surfaceHomeomorph 0).trans h
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic
    (ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup two_pos hπ
      (f.comp ⟨e.symm, e.symm.continuous⟩))
  obtain ⟨r, hr⟩ := ContinuousMap.exists_extension (Y := EuclideanSpace ℝ (Fin 3))
    ((Model.bordism 0).outEnd.continuous.isClosedEmbedding fun a b hab =>
      congrArg Prod.snd ((Model.bordism 0).injective_outCollar hab))
    ⟨fun m => (e m : EuclideanSpace ℝ (Fin 3)), continuous_subtype_val.comp e.continuous⟩
  have hball : ∀ w, (max 1 ‖r w‖)⁻¹ • r w ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_max_of_le_left zero_le_one), inv_mul_le_iff₀
        (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  let r' : C((Model.bordism 0).carrier, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun w => ⟨(max 1 ‖r w‖)⁻¹ • r w, hball w⟩,
      Continuous.subtype_mk (((continuous_const.max r.continuous.norm).inv₀ fun w =>
        (lt_max_of_lt_left one_pos).ne').smul r.continuous) hball⟩
  refine ⟨g.comp r', fun m => ?_⟩
  have hm : r' ((Model.bordism 0).outEnd m) = ⟨e m, Metric.sphere_subset_closedBall (e m).2⟩ := by
    refine Subtype.ext ?_
    have hrm : r ((Model.bordism 0).outEnd m) = (e m : EuclideanSpace ℝ (Fin 3)) :=
      congrFun (congrArg DFunLike.coe hr) m
    show (max 1 ‖r _‖)⁻¹ • r _ = _
    rw [hrm, mem_sphere_zero_iff_norm.1 (e m).2, max_self, inv_one, one_smul]
  show g (r' _) = _
  rw [hm]
  exact (hg (e m)).trans (congrArg f (e.symm_apply_apply m))

variable {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The ball fills every X-sphere**, with the empty graph. -/
theorem exists_sphereFilling (hX : IsEilenbergMacLaneOneB G X) (M : HQFT.XManifold.{0} X x 2)
    (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface 0).carrier)
    (he : M.orientation.IsPreserving
      (SphereCobordism.ofOrientation (Model.surface 0).orientation) e)
    {p : M.M} (hp : p ∈ M.basepoints) (hB : M.basepoints = {p}) :
    ∃ P : Filling S φ, P.bare = modelBare 0 (e p) ∧ P.graph.coupons = 0 ∧
      Nonempty (P.surface.XHomeomorph M) := by
  obtain ⟨F, hF⟩ := exists_sphere_extension (fun y => (hX.2 y).2 2 le_rfl) (modelCharMap M e)
  let P : Filling S φ :=
    { bare := modelBare 0 (e p)
      isEmpty₀ := inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
      graph := emptyGraph _
      map := F.comp ⟨Subtype.val, continuous_subtype_val⟩
      map_basepoint := fun q hq _ =>
        ((hF q).trans (congrArg (modelCharMap M e) hq)).trans (modelCharMap_basepoint M e hp)
      colouring := emptyColouring S φ _ }
  let f : HQFT.XManifold.XHomeomorph M P.surface :=
    { toDiffeomorph := e
      isPreserving := he
      image_basepoints := by
        rw [hB, image_singleton]
        rfl
      charMap_comp := fun m => (hF (e m)).trans (congrArg M.charMap (e.symm_apply_apply m)) }
  exact ⟨P, rfl, rfl, ⟨f.symm⟩⟩

end FieldTheoryResults.SurgeryHQFT

end
