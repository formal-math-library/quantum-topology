/-
Curves in the resolved conifold that stay where the structure is flat.
-/
import Canon.Lemmas.BareCurves.Path.FlatBall
import Canon.Lemmas.BareCurves.Path.FlatMap
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Curves in the flat part of the resolved conifold

A part of the resolved conifold is the cotangent bundle of three-space, without its zero section.
When the almost complex structure is flat there, with a small slope, and the Lagrangian lies in this
part, a curve of bounded area with boundary on the Lagrangian stays there.

## Main results

* `BareCurves.exists_forall_mem_flat`
-/

open ConifoldTransition Function KnotContact Manifold Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The cotangent bundle of three-space as a part of `X`, with its inverse. -/
theorem exists_flatInverse {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) : ∃ (φ : Phase → X) (ψ : X → Phase),
      ContinuousOn φ {q | q.2 ≠ 0} ∧ (∀ O, IsOpen O → O ⊆ {q | q.2 ≠ 0} → IsOpen (φ '' O)) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ ψ (φ '' {q | q.2 ≠ 0}) ∧
      ∀ q, q.2 ≠ 0 → ψ (φ q) = q ∧ e (φ q) = flatPoint q := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_flatMap he hr
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  refine ⟨φ, invFunOn φ {q | q.2 ≠ 0}, h2.continuousOn, h4, ?_,
    fun q hq => ⟨h3.leftInvOn_invFunOn hq, h1 q hq⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (isLocalDiffeomorphAt_invFunOn hO h3 hq (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' q) (Filter.eventually_of_mem (hO.mem_nhds hq) fun q hq =>
      (h2 q hq).contMDiffAt (hO.mem_nhds hq)) (h5 q hq))).contMDiffAt.contMDiffWithinAt

variable (E X) in
/-- **Curves stay in the flat part** of the resolved conifold, for a small slope. -/
theorem exists_forall_mem_flat : ∃ c > 0, ∀ {A r₁ h κ R : ℝ}, 0 < h → 0 < κ → A * κ ≤ c * h →
    r₁ + 2 / κ ≤ R →
    ∀ (e : X → Coord) (J : EndoField E X) (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e → range e = resolvedConifold →
      (∀ x ∈ L, ∃ q : Phase, ‖q.1‖ ≤ r₁ ∧ 4 * h ≤ ‖q.2‖ ∧ e x = flatPoint q) →
      IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖} → IsAlmostComplexStructure J → σ.IsTamed J →
      (∀ q : Phase, ‖q.1‖ ≤ R → h ≤ ‖q.2‖ → ∀ x, e x = flatPoint q → ∀ v v',
        |σ.toFun x ![v, v'] - coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v']| ≤
          1 / 10 * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) →
      ∀ (u : BareMap L) (J' : u.carrier → EndoField E X),
        (∀ p, IsWithin σ J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → (∀ p, 0 ≤ areaDensity σ u p) → area u σ ≤ A →
        ∀ p, (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty →
          ∃ q : Phase, ‖q.1‖ < r₁ + 1 / κ ∧ 2 * h < ‖q.2‖ ∧ e (u.toFun p) = flatPoint q := by
  obtain ⟨c, hc, hcE⟩ := exists_forall_mul_norm_le_area E X
  refine ⟨c, hc, fun {A r₁ h κ R} hh hκ hA hR e J σ L he hr hL hJf hJ ht hσ u J' hw hu hd huA => ?_⟩
  obtain ⟨φ, ψ, hφ, hφo, hψ, hφψ⟩ := exists_flatInverse he hr
  have : T2Space X := he.isEmbedding.t2Space
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h1κ : 0 < 1 / κ := by positivity
  have h2κ : 1 / (2 * κ) = 1 / κ / 2 := by
    field_simp
  have h2κ' : 2 / κ = 2 * (1 / κ) := by ring
  -- no point at the edge of the flat part
  have key (p : u.carrier) (q : Phase) (hq : u.toFun p = φ q) (h1 : ‖q.1‖ ≤ r₁ + 1 / κ)
      (h2 : 2 * h ≤ ‖q.2‖) : ‖q.1‖ ≠ r₁ + 1 / κ ∧ ‖q.2‖ ≠ 2 * h := by
    by_contra hne
    have hq0 : q.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    let Q : Set Phase := {z | ‖z.1 - q.1‖ < 1 / (2 * κ) ∧ ‖z.2 - q.2‖ < ‖q.2‖ / 2}
    have hQ (z) (hz : z ∈ Q) : ‖z.1‖ ≤ R ∧ h < ‖z.2‖ := by
      have h3 := norm_sub_norm_le z.1 q.1
      have h4 := norm_sub_norm_le q.2 z.2
      rw [norm_sub_rev] at h4
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hQ0 (z) (hz : z ∈ Q) : z.2 ≠ 0 := norm_pos_iff.1 (hh.trans (hQ z hz).2)
    have hQo : IsOpen Q :=
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
    have h3 := hcE σ J L u J' (φ '' Q) ψ κ p
    rw [show ψ (u.toFun p) = q by rw [hq, (hφψ q hq0).1]] at h3
    have h4 := h3 hκ (hφo Q hQo hQ0) ⟨q, ⟨by simpa using hκ, by simpa using hq0⟩, hq.symm⟩
      (hψ.mono (image_mono hQ0)) ?_ hq0 ?_ ?_ ?_ hu hd ?_ fun q _ => hw q
    · have h5 : κ * area u σ ≤ c * h :=
        (mul_le_mul_of_nonneg_left huA hκ.le).trans (by rwa [mul_comm])
      have h6 := mul_le_mul_of_nonneg_left h2 hc.le
      nlinarith
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h5
      rw [(hφψ z (hQ0 z hz)).1, (hφψ z' (hQ0 z' hz')).1] at h5
      rw [h5]
    · have h5 : IsCompact {z : Phase | ‖z.1 - q.1‖ ≤ 1 / (4 * κ) ∧ ‖z.2 - q.2‖ ≤ ‖q.2‖ / 4} := by
        convert (isCompact_closedBall q.1 (1 / (4 * κ))).prod (isCompact_closedBall q.2 (‖q.2‖ / 4))
        ext z
        rw [mem_prod, mem_closedBall_iff_norm, mem_closedBall_iff_norm]
        rfl
      have h6 (z : Phase) (hz : ‖z.1 - q.1‖ ≤ 1 / (4 * κ) ∧ ‖z.2 - q.2‖ ≤ ‖q.2‖ / 4) : z ∈ Q :=
        ⟨hz.1.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith)),
          hz.2.trans_lt (by linarith)⟩
      convert (h5.image_of_continuousOn (hφ.mono fun z hz => hQ0 z (h6 z hz))).isClosed
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h7⟩
        rw [(hφψ z (hQ0 z hz)).1] at h7
        exact ⟨z, h7, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, h6 z hz, rfl⟩, ?_⟩
        rwa [(hφψ z (hQ0 z (h6 z hz))).1]
    · rintro _ ⟨z, hz, rfl⟩
      rwa [(hφψ z (hQ0 z hz)).1]
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hzL
      obtain ⟨z', hz1, hz2, hz3⟩ := hL _ hzL
      obtain rfl : z = z' := injOn_flatPoint (hQ0 z hz) (norm_pos_iff.1 (by linarith))
        ((hφψ z (hQ0 z hz)).2.symm.trans hz3)
      rcases not_and_or.1 hne with h5 | h5
      · have h6 := norm_sub_norm_le q.1 z.1
        rw [norm_sub_rev] at h6
        linarith [hz.1, not_not.1 h5]
      · have h6 := norm_sub_norm_le z.2 q.2
        linarith [hz.2, not_not.1 h5]
    · rintro _ ⟨z, hz, rfl⟩
      have hz0 := hQ0 z hz
      have h5 : e =ᶠ[𝓝 (φ z)] flatPoint ∘ ψ := by
        filter_upwards [(hφo _ hO subset_rfl).mem_nhds (mem_image_of_mem φ hz0)]
        rintro _ ⟨z', hz', rfl⟩
        rw [comp_apply, (hφψ z' hz').1, (hφψ z' hz').2]
      let D : E →L[ℝ] Phase := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (φ z)
      have h6 (v : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (φ z) v : Coord) =
          fderiv ℝ flatPoint z (D v) := by
        have h7 : HasFDerivAt flatPoint (fderiv ℝ flatPoint z) (ψ (φ z)) := by
          rw [(hφψ z hz0).1]
          exact ((contDiffOn_flatPoint.contDiffAt (hO.mem_nhds hz0)).differentiableAt
            (by simp)).hasFDerivAt
        have h8 := ((hψ.contMDiffAt ((hφo _ hO subset_rfl).mem_nhds
          (mem_image_of_mem φ hz0))).mdifferentiableAt (by simp)).hasMFDerivAt
        rw [h5.mfderiv_eq]
        exact DFunLike.congr_fun (h7.hasMFDerivAt.comp (φ z) h8).mfderiv v
      have h7 (v v' : E) : phaseForm ![D v, D v'] = coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (φ z)
          v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (φ z) v'] := by
        rw [← coneForm_flatPoint hz0, ← h6, ← h6]
      rw [(hφψ z hz0).1]
      exact ⟨fun v => DFunLike.congr_fun (hJ.comp_self (φ z)) v, apply_nonneg_of_isTamed σ ht _,
        fun v => injective_fderiv_flatPoint hz0 ((h6 _).symm.trans
          (hJf z ⟨(hQ z hz).1, (hQ z hz).2.le⟩ _ (hφψ z hz0).2 (D v) v (h6 v))),
        fun v v' => (congrArg (fun a => |σ.toFun (φ z) ![v, v'] - a|) (h7 v v')).trans_le
          (hσ z (hQ z hz).1 (hQ z hz).2.le _ (hφψ z hz0).2 v v')⟩
  -- the flat part of the curve is closed
  obtain ⟨M, hM⟩ : ∃ M, ∀ p, level (e (u.toFun p)) ≤ M := by
    have h3 : Continuous fun p => level (e (u.toFun p)) := by
      have h4 := continuous_snd.comp (he.isEmbedding.continuous.comp u.continuous_toFun)
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
        fun j _ => Complex.continuous_normSq.comp ((continuous_apply j).comp
          ((continuous_apply i).comp h4)))
    obtain ⟨M, hM⟩ := (isCompact_range h3).bddAbove
    exact ⟨M, fun p => hM (mem_range_self p)⟩
  have hne {q : Phase} (hq : 2 * h ≤ ‖q.2‖) : q.2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hD : IsClopen {p | u.toFun p ∈ φ '' {q | ‖q.1‖ < r₁ + 1 / κ ∧ 2 * h < ‖q.2‖}} := by
    refine ⟨?_, (hφo _ ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_const continuous_snd.norm)) fun q hq => hne (le_of_lt hq.2)).preimage
        u.continuous_toFun⟩
    have h3 : IsCompact (Metric.closedBall (0 : Space) (r₁ + 1 / κ) ×ˢ
        Metric.closedBall (0 : Space) M ∩ {q : Phase | 2 * h ≤ ‖q.2‖}) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
        (isClosed_le continuous_const continuous_snd.norm)
    have h4 : {p | u.toFun p ∈ φ '' {q | ‖q.1‖ < r₁ + 1 / κ ∧ 2 * h < ‖q.2‖}} = u.toFun ⁻¹' (φ ''
        (Metric.closedBall (0 : Space) (r₁ + 1 / κ) ×ˢ Metric.closedBall (0 : Space) M ∩
          {q : Phase | 2 * h ≤ ‖q.2‖})) := by
      ext p
      constructor
      · rintro ⟨q, hq, hp⟩
        refine ⟨q, ⟨⟨mem_closedBall_zero_iff.2 hq.1.le, mem_closedBall_zero_iff.2 ?_⟩, hq.2.le⟩, hp⟩
        have h5 := hM p
        rw [← hp, (hφψ q (hne hq.2.le)).2, level_flatPoint (hne hq.2.le)] at h5
        nlinarith [norm_nonneg q.2, sq_nonneg ‖q.1‖]
      · rintro ⟨q, hq, hp⟩
        have h5 := mem_closedBall_zero_iff.1 hq.1.1
        obtain ⟨h6, h7⟩ := key p q hp.symm h5 hq.2
        exact ⟨q, ⟨lt_of_le_of_ne h5 h6, lt_of_le_of_ne hq.2 h7.symm⟩, hp⟩
    rw [h4]
    exact (h3.image_of_continuousOn (hφ.mono fun q hq => hne hq.2)).isClosed.preimage
      u.continuous_toFun
  intro p ⟨b, hb, hbb⟩
  obtain ⟨q, hq1, hq2, hq⟩ := hL _ (u.mapsTo_boundary hbb)
  have hq0 : q.2 ≠ 0 := hne (by linarith)
  have hb' : u.toFun b ∈ φ '' {q | ‖q.1‖ < r₁ + 1 / κ ∧ 2 * h < ‖q.2‖} :=
    ⟨q, ⟨by linarith, by linarith⟩, he.isEmbedding.injective ((hφψ q hq0).2.trans hq.symm)⟩
  obtain ⟨q, hq, hp⟩ := hD.connectedComponent_subset hb'
    (connectedComponent_eq hb ▸ mem_connectedComponent : p ∈ connectedComponent b)
  exact ⟨q, hq.1, hq.2, by rw [← hp, (hφψ q (hne hq.2.le)).2]⟩

end BareCurves
