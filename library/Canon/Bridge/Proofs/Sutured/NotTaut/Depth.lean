/-
The depth below the boundary of a manifold with a collar.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The depth in a collar

A collar of the boundary of a compact three-manifold gives a smooth depth: the coordinate of the
collar up to one, and more than one elsewhere.  The part of depth at least `a` is a copy of the
whole manifold, by a push that fixes the points below a depth `b`.

## Main definitions

* `Sutured.NotTaut.IsCollar c`: a smooth collar of the boundary.
* `Sutured.NotTaut.depth c`: the depth.

## Main results

* `Sutured.NotTaut.IsCollar.exists_deepHomeomorph`: the push onto the deep part.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth collar of the boundary. -/
structure IsCollar (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c
  isOpenEmbedding : Topology.IsOpenEmbedding c
  apply_zero : ∀ y, c (halfLineMk 0, y) = y

/-- The depth less two along the half line: it is zero from two on. -/
def depthProfile (t : ℝ) : ℝ := (t - 2) * (1 - Real.smoothTransition (t - 1))

/-- The depth: the coordinate of the collar, up to one. -/
def depth (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (x : M) : ℝ :=
  2 + extend c (fun p => depthProfile (halfLineCoord p.1)) 0 x

theorem depthProfile_of_le {t : ℝ} (h : t ≤ 1) : depthProfile t = t - 2 := by
  rw [depthProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem depthProfile_of_ge {t : ℝ} (h : 2 ≤ t) : depthProfile t = 0 := by
  rw [depthProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

theorem one_lt_two_add_depthProfile {t : ℝ} (h : 1 < t) : 1 < 2 + depthProfile t := by
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 : 0 < Real.smoothTransition (t - 1) := Real.smoothTransition.pos_of_pos (sub_pos.2 h)
  have h2 := Real.smoothTransition.le_one (t - 1)
  rw [depthProfile]
  rcases le_or_gt 2 t with h3 | h3
  · nlinarith
  · nlinarith

variable [CompactSpace M] [T2Space M] {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

/-- A compact manifold has a collar. -/
theorem exists_isCollar (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] :
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M, IsCollar c := by
  obtain ⟨c, hc, hco, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  exact ⟨c, hc, hco, hc0⟩

omit [T2Space M] in
/-- The boundary is compact. -/
theorem compactSpace_boundary : CompactSpace ((𝓡∂ 3).boundary M) :=
  isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact

namespace IsCollar

variable (hc : IsCollar c)
include hc

omit [CompactSpace M] [T2Space M]

/-- Near the boundary the depth is the coordinate of the collar. -/
theorem depth_apply {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (h : halfLineCoord q.1 ≤ 1) :
    depth c (c q) = halfLineCoord q.1 := by
  rw [depth, hc.isOpenEmbedding.injective.extend_apply, depthProfile_of_le h]
  ring

/-- A depth at most one is the coordinate of a point of the collar. -/
theorem exists_eq_of_depth_le {x : M} (h : depth c x ≤ 1) :
    ∃ q, c q = x ∧ halfLineCoord q.1 = depth c x := by
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rcases le_or_gt (halfLineCoord q.1) 1 with hq | hq
    · exact ⟨q, rfl, (hc.depth_apply hq).symm⟩
    · rw [depth, hc.isOpenEmbedding.injective.extend_apply] at h
      exact absurd h (one_lt_two_add_depthProfile hq).not_ge
  · rw [depth, extend_apply' _ _ _ hx] at h
    norm_num at h

/-- The depth is not negative. -/
theorem depth_nonneg (x : M) : 0 ≤ depth c x := by
  rcases le_or_gt (depth c x) 1 with h | h
  · obtain ⟨q, -, hq⟩ := hc.exists_eq_of_depth_le h
    exact hq ▸ halfLineCoord_nonneg _
  · linarith

/-- The depth is zero exactly on the boundary. -/
theorem depth_eq_zero_iff (x : M) : depth c x = 0 ↔ x ∈ (𝓡∂ 3).boundary M := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨r, y⟩, rfl, hq⟩ := hc.exists_eq_of_depth_le (h.le.trans zero_le_one)
    obtain rfl : r = halfLineMk 0 := halfLine_ext (by simpa [h] using hq)
    rw [hc.apply_zero]
    exact y.2
  · conv_lhs => rw [show x = c (halfLineMk 0, ⟨x, h⟩) from (hc.apply_zero ⟨x, h⟩).symm]
    rw [hc.depth_apply (by simp)]
    simp

/-- Positive depth means an interior point. -/
theorem depth_pos_iff (x : M) : 0 < depth c x ↔ x ∈ (𝓡∂ 3).interior M := by
  rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff, ← hc.depth_eq_zero_iff,
    lt_iff_le_and_ne, and_iff_right (hc.depth_nonneg x), ne_comm]

/-- A point is at small depth exactly when it is in that part of the collar. -/
theorem depth_lt_iff {a : ℝ} (ha : a ≤ 1) (x : M) :
    depth c x < a ↔ ∃ q, c q = x ∧ halfLineCoord q.1 < a := by
  refine ⟨fun h => ?_, fun ⟨q, hq, hqa⟩ => hq ▸ ?_⟩
  · obtain ⟨q, hq, hqd⟩ := hc.exists_eq_of_depth_le (h.le.trans ha)
    exact ⟨q, hq, hqd ▸ h⟩
  · rwa [hc.depth_apply (hqa.le.trans ha)]

variable [CompactSpace M] [T2Space M]

/-- The depth is smooth. -/
theorem contMDiff_depth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (depth c) := by
  have := compactSpace_boundary (M := M)
  refine contMDiff_const.add (Manifold.contMDiff_extend_zero hc.isLocalDiffeomorph
    hc.isOpenEmbedding.injective ?_ ((isCompact_halfLineCoord_le 2).prod isCompact_univ)
    fun q hq => depthProfile_of_ge (le_of_lt (not_le.1 fun h => hq ⟨h, mem_univ _⟩)))
  exact (((contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff).comp
      (contMDiff_halfLineCoord.comp contMDiff_fst)

/-- The whole manifold is pushed onto the part of depth at least `a`, the points below depth `b`
staying in place. -/
theorem exists_deepHomeomorph {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ (φ : ℝ → ℝ) (e : M ≃ₜ {x | a ≤ depth c x}),
      (∀ x, b ≤ depth c x → (e x : M) = x) ∧
      (∀ q, (e (c q) : M) = c (halfLineMap φ q.1, q.2)) ∧
      ∀ t ∈ Ico 0 b, φ t ∈ Ico a b := by
  have := compactSpace_boundary (M := M)
  have hb0 : 0 < b := ha.trans_lt hab
  set φ : ℝ → ℝ := fun t => max t (a + (b - a) / b * t)
  have hk : 0 < (b - a) / b := div_pos (sub_pos.2 hab) hb0
  have hkb : a + (b - a) / b * b = b := by field_simp; ring
  have hge : ∀ t, b ≤ t → φ t = t := fun t ht => max_eq_left (by
    have : (b - a) / b ≤ 1 := (div_le_one hb0).2 (by linarith)
    nlinarith)
  have hle : ∀ t, t ≤ b → φ t = a + (b - a) / b * t := fun t ht => max_eq_right (by
    have : (b - a) / b ≤ 1 := (div_le_one hb0).2 (by linarith)
    nlinarith)
  have hφ0 : φ 0 = a := by rw [hle 0 hb0.le, mul_zero, add_zero]
  have hmono : StrictMono φ := fun s t hst =>
    max_lt (hst.trans_le (le_max_left _ _)) (lt_of_lt_of_le (by nlinarith) (le_max_right _ _))
  have hcont : Continuous φ := continuous_id.max (continuous_const.add
    (continuous_const.mul continuous_id))
  have hTc : Continuous (collarTwist c φ) :=
    (continuous_collarTwist_family (T := Unit) (φ := fun _ => φ) hc.isOpenEmbedding
      (hcont.comp continuous_snd) fun _ => hge).comp (continuous_const (y := ()).prodMk
        continuous_id)
  have hnn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => ht.trans (le_max_left _ _)
  have hTi : Injective (collarTwist c φ) :=
    injective_collarTwist hc.isOpenEmbedding.injective hnn hmono.injective.injOn
  have hrange : range (collarTwist c φ) = {x | a ≤ depth c x} := by
    rw [range_collarTwist hc.isOpenEmbedding.injective (hnn 0 le_rfl)
      (fun t ht => hmono.monotone ht) fun s hs => ?_, hφ0]
    · ext x
      rw [mem_compl_iff, mem_ofPred_eq, ← not_lt, hc.depth_lt_iff (hab.le.trans hb)]
      exact ⟨fun h ⟨q, hq, hqa⟩ => h ⟨q, hqa, hq⟩, fun h ⟨q, hqa, hq⟩ => h ⟨q, hq, hqa⟩⟩
    · rw [hφ0] at hs
      rcases le_or_gt b s with h | h
      · exact ⟨s, hb0.le.trans h, hge s h⟩
      · refine ⟨(s - a) / ((b - a) / b), div_nonneg (by linarith) hk.le, ?_⟩
        rw [hle _ ((div_le_iff₀ hk).2 (by linarith [hkb])), mul_div_cancel₀ _ hk.ne']
        ring
  let e₀ : M ≃ₜ range (collarTwist c φ) :=
    (hTc.isClosedEmbedding hTi).isEmbedding.toHomeomorph
  refine ⟨φ, e₀.trans (Homeomorph.setCongr hrange), fun x hx => ?_,
    fun q => collarTwist_apply hc.isOpenEmbedding.injective φ q, fun t ht => ?_⟩
  · show collarTwist c φ x = x
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      refine collarTwist_apply_of_eq hc.isOpenEmbedding.injective (hge _ ?_)
      rcases le_or_gt (halfLineCoord q.1) 1 with hq | hq
      · rwa [hc.depth_apply hq] at hx
      · exact hb.trans hq.le
    · exact collarTwist_of_notMem_range h φ
  · exact ⟨hφ0 ▸ hmono.monotone ht.1, (hmono ht.2).trans_eq (hge b le_rfl)⟩

end IsCollar

end Sutured.NotTaut
