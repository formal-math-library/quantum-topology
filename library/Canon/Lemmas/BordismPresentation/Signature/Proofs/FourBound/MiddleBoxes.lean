/-
The boxes of the band between the levels of a handle order.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandOrbits
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Exists

/-!
# The band between the levels of a handle order

When the descending orbits of the saddles of index two pass the lower level, boxes at these
saddles describe the points which go below the upper level but not below the lower one: they are
the cocores, every orbit of the lower level reaches the upper one or ends in a box, and every
cocore reaches the upper one.

## Main results

* `BordismPresentation.Signature.sublevelOrbits_eq_of_index`: orbits by the index of their origin.
* `BordismPresentation.Signature.exists_middle_boxes`: the boxes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Canon hiding ClosedOrientedManifold
open Canon.FlowHandle

noncomputable section

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [CompactSpace X] {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → X → X} {a b : ℝ}

/-- The orbits going below a value are those from the zeros of index at most `k`, when these are
the zeros below it. -/
theorem sublevelOrbits_eq_of_index (h : IsHandleOrder f V φ a b) {r : ℝ} {k : ℕ}
    (hlo : ∀ q i, i ≤ k → IsLinearZero V q i → f q < r)
    (hhi : ∀ q i, k < i → IsLinearZero V q i → r ≤ f q) :
    sublevelOrbits f φ r =
      {x | ∃ q i, i ≤ k ∧ IsLinearZero V q i ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} := by
  ext x
  have hfc : Continuous f := h.isMorse.1.continuous
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨q, hq, hlim⟩ := h.isGradientLike.exists_tendsto_atBot h.isFlow h.isMorse x
    obtain ⟨i, hi⟩ := h.isGradientLike.exists_isLinearZero hq
    have hle : f q ≤ f (φ t x) :=
      (h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x).le_of_tendsto
        ((hfc.tendsto q).comp hlim) t
    exact ⟨q, i, le_of_not_gt fun hik => (hhi q i hik hi).not_gt (hle.trans_lt ht), hi, hlim⟩
  · rintro ⟨q, i, hik, hi, hlim⟩
    exact (((hfc.tendsto q).comp hlim).eventually_lt_const (hlo q i hik hi)).exists

/-- **The boxes of the middle band**: boxes at the saddles of index two whose cocores are the
points going below the upper level but not below the lower one. -/
theorem exists_middle_boxes (h : IsHandleOrder f V φ a b) (o : ManifoldOrientation (𝓡 4) X)
    (hdesc : ∀ p, IsLinearZero V p 2 → DescendsOff f φ a ∅ p)
    {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
    (hr : range κ = f ⁻¹' {a}) (hr' : range κ' = f ⁻¹' {b}) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → X),
      IsFlowBand φ (sublevelOrbits f φ a) (sublevelOrbits f φ b) κ κ' c := by
  obtain ⟨n, c, hc, hdisj, hc2, -, hsides, honce, hcocore, hunion⟩ :=
    h.exists_boxes o isClosed_empty hdesc
  have hF := h.isFlow
  have hG := h.isGradientLike
  have hlow := sublevelOrbits_eq_of_index h (r := a) (k := 1)
    (fun q i hi hq => h.index_low q i hq hi) fun q i hi hq => by
      obtain rfl | h3 : i = 2 ∨ 3 ≤ i := by omega
      exacts [(h.index_middle q hq).1.le, h.lt.le.trans (h.index_high q i hq h3).le]
  have hmid : sublevelOrbits f φ b = (highOrbits V φ)ᶜ := by
    rw [h.compl_highOrbits]
    refine sublevelOrbits_eq_of_index h (fun q i hi hq => ?_)
      fun q i hi hq => (h.index_high q i hq hi).le
    obtain h1 | rfl : i ≤ 1 ∨ i = 2 := by omega
    exacts [(h.index_low q i hq h1).trans h.lt, (h.index_middle q hq).2]
  have hzero : ∀ i, IsLinearZero V (c i 0) 2 := fun i => (hc2 _).2 ⟨i, rfl⟩
  have hall : ∀ p, IsLinearZero V p 2 → ∃ i, c i 0 = p := fun p => (hc2 p).1
  refine ⟨n, c, hc, hdisj, fun x ⟨t, ht⟩ => ⟨t, ht.trans h.lt⟩, ?_, fun i u w hu hw => ?_,
    fun i j p p' hu hw hu' hw' t he => ?_, fun y => ?_, fun i u hu => ?_⟩
  · rw [hmid, ← hunion, ← hlow, union_sdiff_left]
    ext x
    refine ⟨fun ⟨⟨i, y, hy⟩, _⟩ => mem_iUnion.2 ⟨i, y, hy⟩, fun hx => ?_⟩
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hx
    refine ⟨⟨i, y, rfl⟩, fun hl => ?_⟩
    have hm : ((0 : ℂ), y) ∈ boxOrbits := by simp [boxOrbits]
    refine hcocore i (boxFlow (-boxShift ((0 : ℂ), y)) ((0 : ℂ), y)).2
      (boxFlow_boxShift_mem hm).2 (boxShift ((0 : ℂ), y)) ?_
    simpa [boxExtend, hlow] using hl
  · obtain ⟨t, ht, -⟩ := hsides i u w hu hw.le
    obtain ⟨y, hy⟩ := hr.superset ht
    exact ⟨-t, y, by rw [hy, hF.neg_apply]⟩
  · exact honce i j p (mem_closedSide.2 ⟨hu, hw.trans one_le_two⟩) p'
      (mem_closedSide.2 ⟨hu', hw'.trans one_le_two⟩) t he
  · have hya : f (κ y) = a := hr.subset (mem_range_self y)
    obtain ⟨p, -, hbot⟩ := hG.exists_tendsto_atBot hF h.isMorse (κ y)
    obtain ⟨q, hqc, htop⟩ := hG.exists_tendsto_atTop hF h.isMorse (κ y)
    obtain ⟨hp, hq⟩ := h.limits_of_mem_levelReach (.inl rfl)
      ⟨0, by rwa [hF.map_zero]⟩ hbot htop
    rcases (h.ne_high hqc).lt_or_gt with hlt | hgt
    · obtain ⟨i, rfl⟩ := hall q (h.isLinearZero_two hqc hq.le hlt.le)
      obtain ⟨t, u, hu, he⟩ := (hc i).exists_flow_eq_fst hF htop
      have hu0 : u ≠ 0 := by
        rintro rfl
        have hci : ∀ s, φ s (c i 0) = c i 0 := fun s =>
          hG.flow_eq_self hF (hG.isCriticalPoint_of_field_eq_zero (hzero i).field_eq_zero) s
        have hy0 : κ y = c i 0 := by
          rw [← hF.neg_apply t (κ y), he, show ((0, 0) : ℂ × ℂ) = 0 from rfl, hci]
        rw [← hy0, hya] at hq
        exact lt_irrefl _ hq
      have hn : ‖Real.exp (-Real.log ‖u‖) • u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
          Real.exp_log (norm_pos_iff.2 hu0), inv_mul_cancel₀ (norm_pos_iff.2 hu0).ne']
      refine .inr ⟨i, _, hn, Real.log ‖u‖ + t, ?_⟩
      rw [hF.map_add, he, (hc i).flow_eq (u, 0) ⟨hu, by simp⟩ (Real.log ‖u‖)
        ⟨hn.trans_lt one_lt_two, by simp⟩]
      simp
    · obtain ⟨t, ht⟩ := h.mem_levelReach_of_limits hbot htop (hp.trans h.lt) hgt
      obtain ⟨z, hz⟩ := hr'.superset ht
      exact .inl ⟨t, z, hz.symm⟩
  · obtain ⟨t, ht⟩ : c i (0, u) ∈ levelReach f φ b := by
      rw [h.levelReach_high_eq hc hzero hall fun p x hp hne hl =>
        let ⟨t, ht, _⟩ := hdesc p hp x hne hl; ⟨t, ht⟩]
      exact .inr (mem_iUnion.2 ⟨i, c i (0, u),
        ⟨u, norm_ne_zero_iff.1 (hu ▸ one_ne_zero), hu.trans_lt one_lt_two, rfl⟩, 0,
        hF.map_zero _⟩)
    obtain ⟨z, hz⟩ := hr'.superset ht
    exact ⟨t, z, hz.symm⟩

end BordismPresentation.Signature

end
