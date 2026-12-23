/-
Separating the points of a link over the circle at depth one.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Twist
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition

/-!
# Separating the points over a circle

Finitely many points of a link over the circle at depth one of a collar get distinct shadows when
the collar is turned by a small multiple of the height.

## Main results

* `Skein.MarkedBridge.exists_isIsotopic_injective_innerCircle`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- A smooth function of the line with prescribed constant values near finitely many points. -/
lemma exists_contDiff_eventuallyEq_const {H : Set ℝ} (hH : H.Finite) (v : ℝ → ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ h ∈ H, ∀ᶠ u in 𝓝 h, ρ u = v h := by
  induction H, hH using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, contDiff_const, fun h hh => hh.elim⟩
  | @insert a H ha hH ih =>
    obtain ⟨ρ, hρ, hρv⟩ := ih
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hH.isClosed.isOpen_compl.mem_nhds ha)
    let b : ContDiffBump a := ⟨r / 2, r, by linarith, by linarith⟩
    refine ⟨fun u => (1 - b u) * ρ u + b u * v a,
      ((contDiff_const.sub b.contDiff).mul hρ).add (b.contDiff.mul contDiff_const),
      fun h hh => ?_⟩
    rcases hh with rfl | hh
    · filter_upwards [b.eventuallyEq_one] with u hu
      simp [show b u = 1 from hu]
    · have hfar : h ∉ Metric.closedBall a r := fun hc => hball hc hh
      filter_upwards [hρv h hh, Metric.isClosed_closedBall.isOpen_compl.mem_nhds hfar] with u hu hu'
      have : b u = 0 := b.zero_of_le_dist (le_of_lt (not_le.1 hu'))
      simp [this, hu]

/-- A real number that is no whole number stays so under a small change. -/
lemma eventually_forall_ne_int {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) (k : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ n : ℤ, x + ε * k ≠ n := by
  have hopen : IsOpen (range ((↑) : ℤ → ℝ))ᶜ :=
      Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
  filter_upwards [(show Continuous fun ε : ℝ => x + ε * k by fun_prop).continuousAt.eventually_mem
    (hopen.mem_nhds (x := x + 0 * k) (by simpa using fun n hn => hx n hn.symm))] with ε hε n e
  exact hε ⟨n, e.symm⟩

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- **Points over the circle at depth one are separated.** A tangle with finitely many points
over the circle, met only by arcs with immersed shadow there, is isotopic with the same ends to one
with as many points over the circle, no two over one point. -/
theorem exists_isIsotopic_injective_innerCircle (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    (α : StatedTangle S.punctured)
    (hfin : {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π}.Finite)
    (hloop : ∀ i t, ((α.loop i t).proj.1 : S.carrier) ∉ innerCircle π)
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((α.arc i t).proj.1 : S.carrier) ∈ innerCircle π →
      shadowVelocity (fun u => (α.arc i u).proj.1) t ≠ 0) :
    ∃ β : StatedTangle S.punctured, α.IsIsotopic β ∧ β.statedEnds = α.statedEnds ∧
      InjOn Prod.fst {y ∈ β.image | (y.1 : S.carrier) ∈ innerCircle π} ∧
      {y ∈ β.image | (y.1 : S.carrier) ∈ innerCircle π}.Finite ∧
      {y ∈ β.image | (y.1 : S.carrier) ∈ innerCircle π}.ncard =
        {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π}.ncard ∧
      (∀ i t, ((β.loop i t).proj.1 : S.carrier) ∉ innerCircle π) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((β.arc i t).proj.1 : S.carrier) ∈ innerCircle π →
        shadowVelocity (fun u => (β.arc i u).proj.1) t ≠ 0 := by
  obtain ⟨Φ, hΦ, hΦ0, hΦb, hΦC, hΦθ⟩ := exists_collarTwist hπ hb
  set Y := {y ∈ α.image | (y.1 : S.carrier) ∈ innerCircle π}
  have hθ : ∀ y : S.punctured × ℝ, ∃ θ : ℝ, y ∈ Y → (y.1 : S.carrier) = π (θ, 1) := fun y => by
    by_cases hy : y ∈ Y
    · obtain ⟨⟨θ, r⟩, ⟨-, rfl : r = 1⟩, e⟩ := hy.2
      exact ⟨θ, fun _ => e.symm⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose θ hθ using hθ
  have hline : ∀ a b : ℝ, π (a, 1) = π (b, 1) ↔ ∃ n : ℤ, b = a + n := fun a b => by
    rw [hπ.eq_iff (a, 1) ⟨trivial, zero_le_one, one_lt_two⟩ (b, 1)
      ⟨trivial, zero_le_one, one_lt_two⟩]
    simp
  -- a small amount of turning per height separates the points
  have hpair : ∀ y ∈ Y, ∀ z ∈ Y, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      y ≠ z → ∀ n : ℤ, (θ z - θ y) + ε * (z.2 - y.2) ≠ n := by
    intro y hy z hz
    by_cases he : ∃ m : ℤ, θ z - θ y = m
    · obtain ⟨m, hm⟩ := he
      have hsm : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε * (z.2 - y.2)| < 1 :=
        (show Continuous fun ε : ℝ => |ε * (z.2 - y.2)|
            by fun_prop).continuousAt.eventually_lt_const
          (by simp)
      filter_upwards [hsm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0 hne n e
      have hfst : y.1 = z.1 := Subtype.ext <| by
        rw [hθ y hy, hθ z hz, hline]
        exact ⟨m, by linarith⟩
      have hh : z.2 - y.2 ≠ 0 := sub_ne_zero.2 fun e => hne (Prod.ext hfst e.symm)
      have h0 : ε * (z.2 - y.2) = ((n - m : ℤ) : ℝ) := by push_cast; linarith
      rw [h0] at hε
      have hnm : n - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hε)
      rw [hnm, Int.cast_zero, mul_eq_zero] at h0
      exact h0.elim (ne_of_gt hε0) hh
    · push Not at he
      exact (eventually_forall_ne_int he _).filter_mono nhdsWithin_le_nhds |>.mono
        fun ε h _ => h
  obtain ⟨ε, hε⟩ :=
    ((hfin.eventually_all).2 fun y hy => (hfin.eventually_all).2 fun z hz => hpair y hy z hz).exists
  obtain ⟨ρ, hρ, hρY⟩ := exists_contDiff_eventuallyEq_const (hfin.image Prod.snd) (fun h => ε * h)
  have hT : ∀ p : α.End, IsLayerPoint Φ ρ (α.endPoint p).proj := fun p =>
    .inr (hΦb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (α.isTangleBand.end_boundary p.1 p.2)))
  set β : StatedTangle S.punctured := ⟨layerTangle hΦ hρ hΦ0 α.toTangle hT, α.state⟩
  have himage : β.image = layerMap Φ ρ '' α.image := by
    show Bundle.TotalSpace.proj '' Tangle.support _ = _
    simp only [β, Tangle.image, Tangle.support, layerTangle, image_union, image_iUnion, ←
        range_comp,
      image_image]
    rfl
  have hmap : {y ∈ β.image | (y.1 : S.carrier) ∈ innerCircle π} = layerMap Φ ρ '' Y := by
    rw [himage]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, (hΦC _ _).1 hy⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, (hΦC _ _).2 hz.2⟩
  have hval : ∀ y ∈ Y, (((layerMap Φ ρ y).1 : S.punctured) : S.carrier) =
      π (θ y + ε * y.2, 1) := fun y hy => by
    show (Φ (ρ y.2) y.1 : S.carrier) = _
    rw [(hρY _ (mem_image_of_mem _ hy)).self_of_nhds]
    exact hΦθ _ _ _ (hθ y hy)
  refine ⟨β, isIsotopic_layerTangle hΦ hρ hΦ0 α.toTangle hT α.state, ?_, ?_,
    hmap ▸ hfin.image _, ?_, fun i t h => hloop i t ((hΦC _ _).1 h), fun i t ht h => ?_⟩
  · refine congrArg range (funext fun p : α.End => Prod.ext ?_ rfl)
    show layerMap Φ ρ (α.endPoint p).proj = (α.endPoint p).proj
    exact Prod.ext ((hΦb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (α.isTangleBand.end_boundary p.1 p.2))).self_of_nhds _) rfl
  · rw [hmap]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
    by_contra hne
    have e' := congrArg Subtype.val e
    rw [hval y hy, hval z hz, hline] at e'
    obtain ⟨n, hn⟩ := e'
    exact hε y hy z hz (fun h => hne (h ▸ rfl)) n (by linarith)
  · rw [hmap, ncard_image_of_injective _ injective_layerMap]
  · have hY : (α.arc i t).proj ∈ Y :=
      ⟨⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩, (hΦC _ _).1 h⟩
    set hgt : ℝ → ℝ := fun u => (α.arc i u).proj.2
    have hhd : ContinuousWithinAt hgt (Icc 0 1) t :=
      (continuous_snd.comp_continuousOn
        (α.toTangle.contMDiffOn_arcCurve i).continuousOn) t ht
    have hconst : (fun u => ρ (hgt u)) =ᶠ[𝓝[Icc 0 1] t] fun _ => ε * hgt t :=
      hhd.eventually (hρY (hgt t) (mem_image_of_mem Prod.snd hY))
    have hd : HasDerivWithinAt (fun u => ρ (hgt u)) 0 (Icc 0 1) t :=
      (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (ε * hgt t)).congr_of_eventuallyEq hconst
        (hρY (hgt t) (mem_image_of_mem Prod.snd hY)).self_of_nhds
    refine mfderivWithin_family_ne_zero (v := fun u => ρ (hgt u))
      (x := fun u => (α.arc i u).proj.1) hΦ (uniqueDiffOn_Icc zero_lt_one t ht)
      hd.differentiableWithinAt
      ((α.toTangle.contMDiffOn_arcShadow i t ht).mdifferentiableWithinAt (by simp)) ?_
      (himm i t ht ((hΦC _ _).1 h))
    exact (congrArg _ (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))).trans (map_zero _)

end Skein.MarkedBridge
