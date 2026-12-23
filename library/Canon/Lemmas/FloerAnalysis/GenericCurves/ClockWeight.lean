/-
The points of the tuples near a disc that a clock sees.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripClock

/-!
# The weight of a clock

A clock of a disc is read off by a function of the surface which is linear near one point of the
tuples and zero near the others. Summed over the points of any tuple near the disc it gives the
position of one point.

## Main result

* `FloerAnalysis.GenericCurves.exists_forall_sum_eq_inner`: the clock sees one point.
-/

open Metric Set SymmetricProductSpace Topology
open scoped RealInnerProductSpace

namespace FloerAnalysis.GenericCurves

/-- The function of a clock adds nothing but the position of one point of the tuple. -/
theorem exists_forall_sum_eq_inner {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {q : ℂ → SymmetricProductSpace S g} {J : Set S}
    {φ : OpenPartialHomeomorph S ℂ} {c e : ℂ} {r : ℝ} {α β : ℝ → ℝ}
    (hc : IsStripClock q J φ c r α β)
    (hq : ContinuousOn q {ζ | ζ.re ∈ tsupport α ∧ ζ.im ∈ tsupport β}) {k : S → ℝ}
    (hk : Function.support k ⊆ φ.symm '' ball c r)
    (hke : ∀ ζ : ℂ, ζ.re ∈ tsupport α → ζ.im ∈ tsupport β →
      ∀ᶠ s in 𝓝 (φ.symm (c + coordinate φ c r (q ζ))), k s = ⟪e, φ s⟫) :
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ ζ : ℂ, ζ.re ∈ tsupport α →
      ζ.im ∈ tsupport β → ∀ w, (w, q ζ) ∈ O → w ∈ onePoint φ c r g ∧
        ((points w).map k).sum = ⟪e, c + coordinate φ c r w⟫ := by
  let P : Set (SymmetricProductSpace S g) :=
    {w | w ∈ onePoint φ c r g ∧ ((points w).map k).sum = ⟪e, c + coordinate φ c r w⟫}
  have h1 (ζ : ℂ) (hα : ζ.re ∈ tsupport α) (hβ : ζ.im ∈ tsupport β) : q ζ ∈ interior P := by
    have h2 := hc.mem_onePoint ζ hα hβ
    have h3 := (isOpen_onePoint hc.closedBall_subset).mem_nhds h2
    have h6 : ContinuousAt (fun w => φ.symm (c + coordinate φ c r w)) (q ζ) := by
      refine ContinuousAt.comp (f := fun w => c + coordinate φ c r w) (φ.continuousAt_symm ?_)
        (continuousAt_const.add ((contMDiffOn_coordinate hc.mem_maximalAtlas
          hc.closedBall_subset).continuousOn.continuousAt h3))
      obtain ⟨p, t, hpt, hp, hp', ht⟩ := h2
      rw [coordinate_eq hpt hp hp' ht, add_sub_cancel]
      exact φ.map_source hp
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h3, h6.eventually (hke ζ hα hβ)] with w hw hkw
    obtain ⟨t, h7, h8, h9, h10⟩ := exists_points_eq_cons_coordinate hw rfl
    refine ⟨hw, ?_⟩
    rw [h7, Multiset.map_cons, Multiset.sum_cons, hkw,
      ← add_eq_of_eq_sub' (coordinate_eq h7 h8 h9 h10), add_eq_left]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    by_contra h12
    obtain ⟨z, hz, rfl⟩ := hk h12
    have h13 := hc.closedBall_subset (ball_subset_closedBall hz)
    have h14 := h10 _ hp (φ.map_target h13)
    rw [φ.right_inv h13] at h14
    exact h14.not_gt (mem_ball_iff_norm.1 hz)
  have h2 : IsCompact {ζ : ℂ | ζ.re ∈ tsupport α ∧ ζ.im ∈ tsupport β} :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport α)
      (hc.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm hc.hasCompactSupport
  have h3 := (h2.image_of_continuousOn hq).isClosed.isOpen_compl
  refine ⟨Prod.fst ⁻¹' interior P ∪ Prod.snd ⁻¹' _, ((isOpen_interior.preimage
    continuous_fst).union (h3.preimage continuous_snd)).mem_nhdsSet.2 ?_, fun ζ hα hβ w hw =>
      interior_subset (s := P) (hw.resolve_right fun h => h ⟨ζ, ⟨hα, hβ⟩, rfl⟩)⟩
  rintro ⟨w, w'⟩ (rfl : w = w')
  by_cases h : w ∈ q '' {ζ : ℂ | ζ.re ∈ tsupport α ∧ ζ.im ∈ tsupport β}
  · obtain ⟨ζ, hζ, rfl⟩ := h
    exact .inl (h1 ζ hζ.1 hζ.2)
  · exact .inr h

end FloerAnalysis.GenericCurves
