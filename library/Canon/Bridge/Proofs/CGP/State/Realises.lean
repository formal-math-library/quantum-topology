/-
Band vectors that lie on the side of a normal, and changes of charts of space.
-/
import Canon.Bridge.Proofs.CGP.Graph.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Mathlib.LinearAlgebra.Orientation

/-!
# When a band vector represents a drawn framing

A ribbon drawn with velocity `T` and normal `ν` is read as a band by a vector `v` for which `T`,
`v`, `ν` form a positive basis, or which is the normal itself up to a positive factor and a
multiple of the velocity.  These vectors form a convex set of vectors independent of the velocity,
which depends on `T` and `ν` only through what a figure remembers of them, and which linear maps
of positive determinant respect.  So two bands that represent one drawn framing are joined by
segments that avoid the velocity, as `CGP.isCarriedBy_id_of_segments` asks.

## Main definitions

* `CGP.InCone T v ν`: the vector `v` represents the normal `ν` of a ribbon of velocity `T`.

## Main results

* `CGP.InCone.map`, `CGP.InCone.change`: invariance.
* `CGP.InCone.linearIndependent_segment`: the segment between two representatives.
* `CGP.exists_sameDirection_of_eventually`: representatives along the normal have such a limit.
* `CGP.exists_positive_change`: two oriented charts of space differ by a linear map of positive
  determinant.
-/

noncomputable section

open Set Filter Module
open scoped Manifold Topology
open RibbonGraphB (det3 cross3 dot3)

namespace CGP

/-- The vector `v` is on the positive side of the plane of `T` and `ν`, or in it and on the side
of `ν` of the line of `T`. -/
def InCone (T v ν : ℝ × ℝ × ℝ) : Prop :=
  0 < det3 T v ν ∨ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, v = b • ν + c • T

/-- The normal represents itself. -/
theorem inCone_self (T ν : ℝ × ℝ × ℝ) : InCone T ν ν :=
  Or.inr ⟨1, one_pos, 0, by simp⟩

/-- The determinant is linear in its middle argument. -/
theorem det3_combination_middle (T v w ν : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 T (x • v + y • w) ν = x * det3 T v ν + y * det3 T w ν := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant vanishes on combinations of its outer arguments. -/
theorem det3_middle_eq_zero (T ν : ℝ × ℝ × ℝ) (b c : ℝ) :
    det3 T (b • ν + c • T) ν = 0 := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

namespace InCone

variable {T v v' ν : ℝ × ℝ × ℝ}

/-- A linear map of positive determinant respects representatives. -/
theorem map (h : InCone T v ν) (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (hA : 0 < det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1))) : InCone (A T) (A v) (A ν) := by
  rcases h with h | ⟨b, hb, c, rfl⟩
  · exact Or.inl ((RibbonGraphB.det3_map A T v ν).symm ▸ mul_pos hA h)
  · exact Or.inr ⟨b, hb, c, by simp⟩

/-- Representatives depend on the direction of the velocity and the class of the normal. -/
theorem change (h : InCone T v ν) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    InCone (a • T) v (b • ν + c • T) := by
  rcases h with h | ⟨b', hb', c', rfl⟩
  · refine Or.inl ?_
    have e : det3 (a • T) v (b • ν + c • T) = a * b * det3 T v ν := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    positivity
  · refine Or.inr ⟨b' / b, div_pos hb' hb, (c' - b' / b * c) / a, ?_⟩
    match_scalars <;> field_simp; ring

/-- A representative is independent of the velocity. -/
theorem linearIndependent (h : InCone T v ν) (hi : LinearIndependent ℝ ![T, ν]) :
    LinearIndependent ℝ ![T, v] := by
  have hi' := LinearIndependent.pair_iff.1 hi
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  rcases h with h | ⟨b, hb, c, rfl⟩
  · have e' : y * det3 T v ν = 0 := by
      have := det3_combination_middle T T v ν x y
      rw [e, show det3 T T ν = 0 by simp only [det3]; ring, mul_zero, zero_add] at this
      exact this.symm.trans (by simp [det3])
    have hy : y = 0 := (mul_eq_zero.1 e').resolve_right h.ne'
    subst hy
    exact ⟨(hi' x 0 (by simpa using e)).1, rfl⟩
  · rw [smul_add, smul_smul, smul_smul, add_left_comm, ← add_smul, add_comm] at e
    obtain ⟨h1, h2⟩ := hi' _ _ e
    have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
    subst hy
    exact ⟨by simpa using h1, rfl⟩

/-- Representatives form a convex set. -/
theorem segment (h : InCone T v ν) (h' : InCone T v' ν) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InCone T ((1 - u) • v + u • v') ν := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using h
  rcases hu.2.eq_or_lt with rfl | hu1
  · simpa using h'
  rcases h with h | ⟨b, hb, c, rfl⟩ <;> rcases h' with h' | ⟨b', hb', c', rfl⟩
  · refine Or.inl ?_
    rw [det3_combination_middle]
    have := sub_pos.2 hu1
    positivity
  · refine Or.inl ?_
    rw [det3_combination_middle, det3_middle_eq_zero, mul_zero, add_zero]
    exact mul_pos (sub_pos.2 hu1) h
  · refine Or.inl ?_
    rw [det3_combination_middle, det3_middle_eq_zero, mul_zero, zero_add]
    exact mul_pos hu0 h'
  · refine Or.inr ⟨(1 - u) * b + u * b', ?_, (1 - u) * c + u * c', by module⟩
    have := sub_pos.2 hu1
    positivity

/-- The segment between two representatives avoids the line of the velocity. -/
theorem linearIndependent_segment (h : InCone T v ν) (h' : InCone T v' ν)
    (hi : LinearIndependent ℝ ![T, ν]) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![T, (1 - u) • v + u • v'] :=
  (h.segment h' hu).linearIndependent hi

end InCone

/-- **Representatives along the normal have such a limit.**  If a continuous vector is, near a
point, the normal up to a positive factor and a multiple of the velocity, so it is at the point,
unless it is there a multiple of the velocity. -/
theorem exists_sameDirection_of_eventually {X : Type*} [TopologicalSpace X] {l : Filter X}
    [l.NeBot] {x₀ : X} (hl : l ≤ 𝓝 x₀) {T N B : X → ℝ × ℝ × ℝ} (hT : ContinuousAt T x₀)
    (hN : ContinuousAt N x₀) (hB : ContinuousAt B x₀)
    (hind : LinearIndependent ℝ ![T x₀, N x₀]) (hB₀ : LinearIndependent ℝ ![T x₀, B x₀])
    (h : ∀ᶠ x in l, ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, B x = b • N x + c • T x) :
    ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, B x₀ = b • N x₀ + c • T x₀ := by
  let G : X → ℝ := fun x => det3 (T x) (cross3 (N x) (T x)) (N x)
  let Y : X → ℝ := fun x =>
    dot3 (B x) (N x) * dot3 (T x) (T x) - dot3 (B x) (T x) * dot3 (T x) (N x)
  let Z : X → ℝ := fun x => det3 (T x) (B x) (N x)
  have hG : ∀ x, G x = dot3 (N x) (N x) * dot3 (T x) (T x) - dot3 (T x) (N x) ^ 2 := fun x => by
    simp only [G, det3, cross3, dot3]
    ring
  have hlim : ∀ f : X → ℝ, ContinuousAt f x₀ → Tendsto f l (𝓝 (f x₀)) := fun f hf =>
    hf.mono_left hl
  have hGc : ContinuousAt G x₀ := by
    simp only [G, det3, cross3]
    fun_prop
  have hYc : ContinuousAt Y x₀ := by
    simp only [Y, dot3]
    fun_prop
  have hZc : ContinuousAt Z x₀ := by
    simp only [Z, det3]
    fun_prop
  have hpos : 0 < G x₀ := RibbonGraphB.det3_cross3_middle_pos hind
  have hGev : ∀ᶠ x in l, 0 < G x := (hlim G hGc).eventually (eventually_gt_nhds hpos)
  have hyz : ∀ᶠ x in l, 0 ≤ Y x / G x ∧ Z x = 0 := by
    filter_upwards [h, hGev] with x ⟨b, hb, c, e⟩ hx
    have hY : Y x = b * G x := by
      rw [hG]
      simp only [Y, e, dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact ⟨by rw [hY, mul_div_assoc, div_self hx.ne', mul_one]; exact hb.le,
      by rw [show Z x = det3 (T x) (b • N x + c • T x) (N x) by rw [← e]]
         exact det3_middle_eq_zero _ _ _ _⟩
  have hy : 0 ≤ Y x₀ / G x₀ :=
    ge_of_tendsto (hlim _ (hYc.div hGc hpos.ne')) (hyz.mono fun x hx => hx.1)
  have hz : Z x₀ = 0 :=
    tendsto_nhds_unique (hlim _ hZc) (tendsto_const_nhds.congr' (hyz.mono fun x hx => hx.2.symm))
  have e := RibbonGraphB.eq_frame_combination hind (B x₀)
  rw [show det3 (T x₀) (B x₀) (N x₀) = 0 from hz, zero_div, zero_smul, add_zero] at e
  refine ⟨Y x₀ / G x₀, lt_of_le_of_ne hy fun h0 => ?_, _, e.symm.trans (add_comm _ _)⟩
  rw [show _ / det3 (T x₀) (cross3 (N x₀) (T x₀)) (N x₀) = Y x₀ / G x₀ from rfl, ← h0, zero_smul,
    add_zero] at e
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, B x₀ = κ • T x₀ := ⟨_, e.symm⟩
  rw [hκ] at hB₀
  exact one_ne_zero (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hB₀ κ (-1) (by module)).2)

/-- The determinant of a linear map of space is the determinant of the images of the basis. -/
theorem det_eq_det3 (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :
    LinearMap.det A = det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) := by
  have h := (Basis.ofEquivFun RibbonGraphB.spaceCoord).det_comp A
    (Basis.ofEquivFun RibbonGraphB.spaceCoord)
  rw [Basis.det_self, mul_one] at h
  rw [← h, RibbonGraphB.det_spaceBasis]
  simp [Basis.coe_ofEquivFun, RibbonGraphB.spaceCoord, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]

/-- **Two oriented charts of space at one point differ by a positive linear map.** -/
theorem exists_positive_change {o : Manifold.Orientation I W} {φ ψ : ℝ × ℝ × ℝ → W}
    {p q : ℝ × ℝ × ℝ}
    (hφ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      o φ p)
    (hψ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      o ψ q) (h : φ p = ψ q) :
    ∃ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, 0 < det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) ∧
      ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ q (A v) : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ p v := by
  have key : ∀ (x y : W) (_ : x = y) (D D' : (ℝ × ℝ × ℝ) → E)
      (L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] TangentSpace I x) (L' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] TangentSpace I y),
      (∀ v, (L v : E) = D v) → (∀ v, (L' v : E) = D' v) →
      (Orientation.reindex ℝ (TangentSpace I x) (finCongr L.finrank_eq)
        (Orientation.map _ L RibbonGraphB.spaceOrientation) = o.toFun x) →
      (Orientation.reindex ℝ (TangentSpace I y) (finCongr L'.finrank_eq)
        (Orientation.map _ L' RibbonGraphB.spaceOrientation) = o.toFun y) →
      ∃ A : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ, Orientation.map _ A RibbonGraphB.spaceOrientation =
        RibbonGraphB.spaceOrientation ∧ ∀ v, D' (A v) = D v := by
    rintro x _ rfl D D' L L' hD hD' hL hL'
    refine ⟨L.trans L'.symm, ?_, fun v => by rw [← hD', ← hD]; simp; rfl⟩
    have e := (Orientation.reindex ℝ (TangentSpace I x) (finCongr L'.finrank_eq)).injective
      (hL.trans hL'.symm)
    apply (Orientation.map _ L').injective
    refine Eq.trans ?_ e
    induction RibbonGraphB.spaceOrientation using Module.Ray.ind with | h v hv =>
    simp only [Orientation.map_apply]
    congr 1
    ext w
    simp
  obtain ⟨L, hL, hLo⟩ := hφ
  obtain ⟨L', hL', hLo'⟩ := hψ
  obtain ⟨A, hA, hAD⟩ := key _ _ h _ _ L L' hL hL' hLo hLo'
  refine ⟨A.toLinearMap.toContinuousLinearMap, ?_, hAD⟩
  have := (Orientation.map_eq_iff_det_pos RibbonGraphB.spaceOrientation A
    (Fintype.card_fin _)).1 hA
  rw [det_eq_det3] at this
  exact this

end CGP

end
