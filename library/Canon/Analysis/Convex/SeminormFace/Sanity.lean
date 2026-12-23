/-
Tests for faces of seminorm balls and the open cones over them.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Lemmas.Convexity.ExposedFace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for `Seminorm.IsUnitBallFace`, `Seminorm.IsTopDimensionalFace`, `Seminorm.openConeOver`

* General properties: the definition by a hyperplane normalised to level `1` is the definition by
  supporting affine hyperplanes; a face lies on the unit sphere and misses `0`; its negative is a
  face; the zero seminorm has none; over the usual topology the open cone is formed with the usual
  relative interior.
* The square, the unit ball of the sup norm of `ℝ²`: the edge `x = 1` is a top-dimensional face
  and the open cone over it is `|y| < x`; the corner `(1, 1)` is a face that is not
  top-dimensional, with the open diagonal ray as cone; the point `(1, 0)`, the chord `x = 1/2`
  and the square are no faces.
* The strip, the ball of `|x|`: the line `x = 1` is a top-dimensional face, with the half-plane
  as cone.
* Negation carries top-dimensional faces to such faces and cones to cones.
-/

namespace Seminorm.SeminormFaceSanity

open Set

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Seminorm ℝ V} {F : Set V}

/-- Property.  A face lies in the unit ball. -/
theorem face_subset_closedBall (h : p.IsUnitBallFace F) : F ⊆ p.closedBall 0 1 := by
  obtain ⟨-, ℓ, -, rfl⟩ := h
  exact inter_subset_left

/-- Property.  A face lies on the unit sphere. -/
theorem eq_one_of_mem_face (h : p.IsUnitBallFace F) {v : V} (hv : v ∈ F) : p v = 1 := by
  obtain ⟨-, ℓ, hℓ, rfl⟩ := h
  obtain ⟨hball, h1⟩ := hv
  have hle : p v ≤ 1 := p.mem_closedBall_zero.1 hball
  refine hle.antisymm (le_of_not_gt fun hlt => ?_)
  have hh : 0 < (p v + 1) / 2 := by linarith [apply_nonneg p v]
  have hm : ((p v + 1) / 2)⁻¹ • v ∈ p.closedBall 0 1 := by
    rw [mem_closedBall_zero, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hh.le),
      inv_mul_le_iff₀ hh]
    linarith
  have := hℓ _ hm
  rw [map_smul, show ℓ v = 1 from h1, smul_eq_mul, mul_one, inv_le_one₀ hh] at this
  linarith

/-- Property.  No face contains `0`, so the ball is not a face of itself. -/
theorem not_isUnitBallFace_closedBall : ¬ p.IsUnitBallFace (p.closedBall 0 1) := fun h => by
  have := eq_one_of_mem_face h (v := 0) (by simp)
  simp at this

/-- Property.  The negative of a face is a face. -/
theorem isUnitBallFace_neg (h : p.IsUnitBallFace F) : p.IsUnitBallFace (-F) := by
  obtain ⟨hne, ℓ, hℓ, rfl⟩ := h
  refine ⟨hne.neg, -ℓ, fun v hv => ?_, ?_⟩
  · simpa using hℓ (-v) (by simpa [mem_closedBall_zero] using hv)
  · ext v
    simp

/-- Non-example.  The zero seminorm, whose ball is the whole space, has no faces. -/
theorem not_isUnitBallFace_zero : ¬ (0 : Seminorm ℝ V).IsUnitBallFace F := fun h => by
  obtain ⟨v, hv⟩ := h.1
  simpa using eq_one_of_mem_face h hv

/-- Link.  A face is a nonempty intersection of the ball with an affine hyperplane that has the
ball on one side. -/
theorem isUnitBallFace_iff_supporting :
    p.IsUnitBallFace F ↔ F.Nonempty ∧ ∃ (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧
      (∀ v ∈ p.closedBall 0 1, ℓ v ≤ c) ∧ F = p.closedBall 0 1 ∩ {v | ℓ v = c} := by
  constructor
  · rintro ⟨hne, ℓ, hℓ, rfl⟩
    refine ⟨hne, ℓ, 1, ?_, hℓ, rfl⟩
    rintro rfl
    obtain ⟨v, -, hv⟩ := hne
    simp at hv
  · rintro ⟨hne, ℓ, c, hℓ0, hℓ, rfl⟩
    have hc0 : 0 ≤ c := by simpa using hℓ 0 (by simp)
    have hc : 0 < c := by
      refine hc0.lt_of_ne fun h0 => hℓ0 (LinearMap.ext fun v => ?_)
      have hs : 0 < p v + 1 := by linarith [apply_nonneg p v]
      have key : ∀ w : V, p w = p v → ℓ w ≤ 0 := fun w hw => by
        have hm : (p v + 1)⁻¹ • w ∈ p.closedBall 0 1 := by
          rw [mem_closedBall_zero, map_smul_eq_mul, hw, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
            inv_mul_le_iff₀ hs]
          linarith
        have := hℓ _ hm
        rw [map_smul, smul_eq_mul, ← h0] at this
        exact nonpos_of_mul_nonpos_right this (inv_pos.2 hs)
      have h1 := key v rfl
      have h2 := key (-v) (map_neg_eq_map p v)
      rw [map_neg] at h2
      simp only [LinearMap.zero_apply]
      linarith
    refine ⟨hne, c⁻¹ • ℓ, fun v hv => ?_, ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc, mul_one]
      exact hℓ v hv
    · ext v
      simp [inv_mul_eq_iff_eq_mul₀ hc.ne']

/-- Property.  A top-dimensional face is a face of dimension `n - 1`, for `n = dim V`. -/
theorem finrank_of_isTopDimensionalFace (h : p.IsTopDimensionalFace F) :
    Module.finrank ℝ (affineSpan ℝ F).direction = Module.finrank ℝ V - 1 := by
  obtain ⟨-, h⟩ := h
  omega

end General

/-- Link.  On a finite-dimensional normed space the open cone is formed with the relative interior
for the norm topology. -/
theorem openConeOver_eq_intrinsicInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Set E) :
    openConeOver F = {w | ∃ t : ℝ, 0 < t ∧ ∃ v ∈ intrinsicInterior ℝ F, w = t • v} := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  unfold openConeOver
  rw [← eq_moduleTopology ℝ E]

/-- The square: the sup norm of the plane. -/
noncomputable def square : Seminorm ℝ (ℝ × ℝ) := normSeminorm ℝ (ℝ × ℝ)

/-- The unit ball of the sup norm is the square. -/
theorem mem_square (v : ℝ × ℝ) : v ∈ square.closedBall 0 1 ↔ |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
  simp [square, Prod.norm_def]

/-- The edge `x = 1` of the square. -/
def edge : Set (ℝ × ℝ) := {(1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1

/-- The edge is cut out of the square by the first coordinate. -/
theorem edge_eq : edge = square.closedBall 0 1 ∩ {v | v.1 = 1} := by
  ext v
  simp only [edge, mem_prod, mem_singleton_iff, mem_Icc, mem_inter_iff, mem_square, mem_ofPred_eq,
    abs_le]
  constructor
  · rintro ⟨h, h'⟩
    rw [h]
    exact ⟨⟨⟨by norm_num, le_rfl⟩, h'⟩, rfl⟩
  · rintro ⟨⟨-, h'⟩, h⟩
    exact ⟨h, h'⟩

/-- Example.  The edge `x = 1` is a face of the square. -/
theorem isUnitBallFace_edge : square.IsUnitBallFace edge :=
  ⟨⟨(1, 0), by simp [edge]⟩, LinearMap.fst ℝ ℝ ℝ,
    fun v hv => (le_abs_self _).trans ((mem_square v).1 hv).1, edge_eq⟩

/-- The direction of the affine span of the edge is the vertical line. -/
theorem direction_edge :
    (affineSpan ℝ edge).direction = LinearMap.range (LinearMap.inr ℝ ℝ ℝ) := by
  rw [direction_affineSpan]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro v ⟨a, ha, b, hb, rfl⟩
    refine ⟨a.2 - b.2, ?_⟩
    simp only [edge, mem_prod, mem_singleton_iff] at ha hb
    ext <;> simp [ha.1, hb.1]
  · rintro v ⟨y, rfl⟩
    have h : ((1 : ℝ), (1 : ℝ)) -ᵥ ((1 : ℝ), (0 : ℝ)) ∈ vectorSpan ℝ edge :=
      vsub_mem_vectorSpan ℝ (by simp [edge]) (by simp [edge])
    have := Submodule.smul_mem _ y h
    simpa using this

/-- Example.  The edge is a top-dimensional face. -/
theorem isTopDimensionalFace_edge : square.IsTopDimensionalFace edge := by
  refine ⟨isUnitBallFace_edge, ?_⟩
  rw [direction_edge, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_prod,
    Module.finrank_self]

/-- Example.  The corner `(1, 1)` is a face. -/
theorem isUnitBallFace_corner : square.IsUnitBallFace {((1 : ℝ), (1 : ℝ))} := by
  refine ⟨singleton_nonempty _, (1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ),
    fun v hv => ?_, ?_⟩
  · have h := (mem_square v).1 hv
    have h1 := le_abs_self v.1
    have h2 := le_abs_self v.2
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    linarith [h.1, h.2]
  · ext v
    simp only [mem_singleton_iff, mem_inter_iff, mem_square, mem_ofPred_eq, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    constructor
    · rintro rfl
      norm_num
    · rintro ⟨⟨h1, h2⟩, h⟩
      have h1' := (abs_le.1 h1).2
      have h2' := (abs_le.1 h2).2
      ext <;> linarith

/-- Non-example.  The corner is not a top-dimensional face. -/
theorem not_isTopDimensionalFace_corner :
    ¬ square.IsTopDimensionalFace {((1 : ℝ), (1 : ℝ))} := by
  rintro ⟨-, h⟩
  rw [direction_affineSpan, vectorSpan_singleton] at h
  simp [Module.finrank_prod, Module.finrank_self] at h

/-- Non-example.  The middle point of an edge is not a face. -/
theorem not_isUnitBallFace_midpoint : ¬ square.IsUnitBallFace {((1 : ℝ), (0 : ℝ))} := by
  rintro ⟨-, ℓ, hℓ, hF⟩
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ square.closedBall 0 1 ∩ {v | ℓ v = 1} := hF ▸ mem_singleton _
  have e1 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
  have e2 : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by simp
  have h1 := hℓ (1, 1) ((mem_square _).2 (by norm_num))
  have h2 := hℓ (1, -1) ((mem_square _).2 (by norm_num))
  rw [e1, map_add, hmem.2] at h1
  rw [e2, map_sub, hmem.2] at h2
  have h3 : ((1 : ℝ), (1 : ℝ)) ∈ square.closedBall 0 1 ∩ {v | ℓ v = 1} := by
    refine ⟨(mem_square _).2 (by norm_num), ?_⟩
    show ℓ (1, 1) = 1
    rw [e1, map_add, hmem.2]
    linarith
  rw [← hF] at h3
  simp at h3

/-- The relative interior of `[-1, 1]` is `(-1, 1)`. -/
theorem intrinsicInterior_Icc : intrinsicInterior ℝ (Icc (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 := by
  refine subset_antisymm ?_ (interior_Icc.symm.subset.trans interior_subset_intrinsicInterior)
  have htop : affineSpan ℝ (Icc (-1 : ℝ) 1) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨0, by simp [(convex_Icc (-1 : ℝ) 1).convexHull_eq]⟩
  rintro _ ⟨y, hy, rfl⟩
  let g : ℝ → affineSpan ℝ (Icc (-1 : ℝ) 1) := fun t => ⟨t, by rw [htop]; trivial⟩
  have hg : Continuous g := continuous_id.subtype_mk _
  have h := preimage_interior_subset_interior_preimage hg (show (y : ℝ) ∈ g ⁻¹' interior _ from hy)
  rw [← interior_Icc]
  exact h

/-- Value.  The open cone over the edge `x = 1` is the quadrant `|y| < x`. -/
theorem openConeOver_edge : openConeOver edge = {w : ℝ × ℝ | |w.2| < w.1} := by
  rw [openConeOver_eq_intrinsicInterior, edge, intrinsicInterior_prod_eq,
    intrinsicInterior_singleton, intrinsicInterior_Icc]
  ext w
  simp only [mem_prod, mem_singleton_iff, mem_Ioo, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, ht, a, b, ⟨rfl, hb⟩, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, abs_mul, abs_of_pos ht]
    exact mul_lt_of_lt_one_right ht (abs_lt.2 hb)
  · intro hw
    have h1 : 0 < w.1 := (abs_nonneg w.2).trans_lt hw
    refine ⟨w.1, h1, 1, w.2 / w.1, ⟨rfl, abs_lt.1 ?_⟩, ?_⟩
    · rwa [abs_div, abs_of_pos h1, div_lt_one h1]
    · ext
      · simp
      · simp [mul_div_cancel₀ _ h1.ne']

/-- Value.  The open cone over the corner is the open diagonal ray. -/
theorem openConeOver_corner :
    openConeOver {((1 : ℝ), (1 : ℝ))} = {w : ℝ × ℝ | 0 < w.1 ∧ w.1 = w.2} := by
  rw [openConeOver_eq_intrinsicInterior, intrinsicInterior_singleton]
  ext w
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h, h'⟩
    refine ⟨w.1, h, ?_⟩
    ext <;> simp [← h']

/-- Property.  The open cone over a set does not depend on points of its relative boundary: the
end points of the edge are not in the cone. -/
theorem corner_not_mem_openConeOver_edge : ((1 : ℝ), (1 : ℝ)) ∉ openConeOver edge := by
  simp [openConeOver_edge]

/-! ### Negation -/

/-- Property.  The open cone over the negative of a set is the negative of the open cone. -/
theorem openConeOver_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (F : Set V) :
    openConeOver (-F) = -openConeOver F := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : IsTopologicalAddGroup V := IsModuleTopology.topologicalAddGroup ℝ V
  let e : V ≃L[ℝ] V :=
    { LinearEquiv.neg ℝ with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (LinearEquiv.neg ℝ).toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap (LinearEquiv.neg ℝ).symm.toLinearMap }
  have he : ∀ S : Set V, e.toContinuousAffineEquiv '' S = -S :=
    fun S => Set.image_neg_eq_neg
  have h : intrinsicInterior ℝ (-F) = -intrinsicInterior ℝ F := by
    rw [← he, ← he]
    exact ContinuousAffineEquiv.intrinsicInterior_image e.toContinuousAffineEquiv F
  ext w
  simp only [openConeOver, h, mem_neg, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    exact ⟨t, ht, -v, hv, by simp⟩
  · rintro ⟨t, ht, v, hv, hw⟩
    exact ⟨t, ht, -v, by simpa using hv, by rw [smul_neg, ← hw, neg_neg]⟩

/-- Property.  The negative of a top-dimensional face is top-dimensional. -/
theorem isTopDimensionalFace_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Seminorm ℝ V}
    {F : Set V} (h : p.IsTopDimensionalFace F) : p.IsTopDimensionalFace (-F) := by
  refine ⟨isUnitBallFace_neg h.1, ?_⟩
  have he : -F = (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V).toLinearMap.toAffineMap '' F :=
    Set.image_neg_eq_neg.symm
  rw [he, ← AffineSubspace.map_span, AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
    LinearEquiv.finrank_map_eq]
  exact h.2

/-- Non-example.  The chord `x = 1/2` of the square is not a face: the square is on both sides of
its line. -/
theorem not_isUnitBallFace_chord : ¬ square.IsUnitBallFace ({(1 / 2 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) :=
  fun h => by
    have h1 := eq_one_of_mem_face h (v := ((1 / 2 : ℝ), (0 : ℝ))) (by simp)
    simp [square, Prod.norm_def] at h1

/-- The degenerate seminorm `|x|` of the plane, whose ball is a strip. -/
noncomputable def strip : Seminorm ℝ (ℝ × ℝ) :=
  (normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)

/-- The unit ball of `|x|` is the strip `|x| ≤ 1`. -/
theorem mem_strip (v : ℝ × ℝ) : v ∈ strip.closedBall 0 1 ↔ |v.1| ≤ 1 := by
  simp [strip, Seminorm.comp_apply]

/-- Example.  For a degenerate seminorm a top-dimensional face may be a whole line. -/
theorem isTopDimensionalFace_line :
    strip.IsTopDimensionalFace ({(1 : ℝ)} ×ˢ (univ : Set ℝ)) := by
  refine ⟨⟨⟨(1, 0), by simp⟩, LinearMap.fst ℝ ℝ ℝ,
    fun v hv => (le_abs_self _).trans ((mem_strip v).1 hv), ?_⟩, ?_⟩
  · ext v
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, mem_inter_iff, mem_strip,
      mem_ofPred_eq, LinearMap.fst_apply]
    exact ⟨fun h => ⟨by rw [h, abs_one], h⟩, fun h => h.2⟩
  · have h : (affineSpan ℝ ({(1 : ℝ)} ×ˢ (univ : Set ℝ))).direction =
        LinearMap.range (LinearMap.inr ℝ ℝ ℝ) := by
      rw [direction_affineSpan]
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro v ⟨a, ha, b, hb, rfl⟩
        simp only [mem_prod, mem_singleton_iff, mem_univ, and_true] at ha hb
        exact ⟨a.2 - b.2, by ext <;> simp [ha, hb]⟩
      · rintro v ⟨y, rfl⟩
        have := vsub_mem_vectorSpan ℝ (s := ({(1 : ℝ)} ×ˢ (univ : Set ℝ)))
          (p₁ := ((1 : ℝ), y)) (p₂ := ((1 : ℝ), (0 : ℝ))) (by simp) (by simp)
        simpa using this
    rw [h, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_prod,
      Module.finrank_self]

/-- Value.  The open cone over this line is the half-plane `x > 0`. -/
theorem openConeOver_line :
    openConeOver ({(1 : ℝ)} ×ˢ (univ : Set ℝ)) = {w : ℝ × ℝ | 0 < w.1} := by
  have hu : intrinsicInterior ℝ (univ : Set ℝ) = univ :=
    eq_univ_of_univ_subset (interior_univ.symm.subset.trans interior_subset_intrinsicInterior)
  rw [openConeOver_eq_intrinsicInterior, intrinsicInterior_prod_eq, intrinsicInterior_singleton,
    hu]
  ext w
  simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, ht, a, b, rfl, rfl⟩
    simpa using ht
  · intro hw
    refine ⟨w.1, hw, 1, w.2 / w.1, rfl, ?_⟩
    ext
    · simp
    · simp [mul_div_cancel₀ _ hw.ne']

/-- Link.  A face of the ball is a nonempty exposed subset of it, in the sense of `IsExposed`, other than the ball itself. -/
theorem isUnitBallFace_iff_isExposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} {F : Set E} :
    p.IsUnitBallFace F ↔
      F.Nonempty ∧ F ≠ p.closedBall 0 1 ∧ IsExposed ℝ (p.closedBall 0 1) F :=
  Seminorm.isUnitBallFace_iff_isExposed

end Seminorm.SeminormFaceSanity
