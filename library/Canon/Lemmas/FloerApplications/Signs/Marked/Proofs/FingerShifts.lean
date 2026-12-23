/-
Lemmas only: the crossings of a small finger shift along the bands and have windows.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.FarPoints
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerMove

/-!
# The shifts of a small finger

The far points of a finger, with the two kinds of marked points among them, are the windows of a
small finger.  The translates can be kept in any neighbourhoods of the crossings with the cores, so
in thin slices of the bands: they shift along them as little as wished.

## Main results

* `FarFloer.Signs.hasFingerShifts`: the windows and shifts of small fingers.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- **Small fingers have windows and short shifts.** -/
theorem hasFingerShifts : HasFingerShifts := by
  intro D z hR G a i₀ u₀ q ρ hG W δ hδ
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  -- the cores as a curve family
  have hsys := isCircleSystem_core hG
  set b : Fin D.d → Circle → D.Surface := fun i => Manifold.circleDescent fun θ => G i (θ, 0)
  have hb : CurveFamily.IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding
    hsys.isSmoothEmbedding_circleDescent fun i j hij => by
      simp only [b, Manifold.range_circleDescent (hsys.periodic _)]
      exact hsys.disjoint hij
  have hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0) := fun i =>
    Manifold.circleDescent_exp (hsys.periodic i)
  have hα : IsCircleSystem (∅ : Set D.Surface) fun j => D.lower j ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  have hw : range D.w ∪ (z : Set D.Surface) ⊆ univ \ (circleSet D.lower ∪ circleSet b) := by
    refine fun x hx => ⟨mem_univ _, fun hm => hm.elim (fun hm => ?_) fun hm => ?_⟩
    · rcases hx with ⟨i, rfl⟩ | hx
      · exact D.w_notMem i (Or.inl hm)
      · exact notMem_circleSet_of_vanishesOnPeriodic hR.vanishes hx (Or.inl hm)
    · obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨u, rfl⟩ := Circle.exp_surjective v
      exact hG.notMem i (u, 0) (by simp) (hGb i u ▸ hx)
  -- thin slices of the bands
  have hcore : ∀ x ∈ circleSet b, ∃ i u, G i (u, 0) = x := fun x hx => by
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective v
    exact ⟨i, u, (hGb i u).symm⟩
  obtain ⟨V, hV, hshort⟩ := exists_slices hG hcore hδ
  filter_upwards [W.eventually_farPoints hG D.isCurveFamily_lower hα.contMDiff hb hGb
    ((finite_range _).union z.finite_toSet) hw fun p hp => hV p hp.2, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / |a| by positivity)]
    with c hc hc0 hc1 hX hY hxX hxY hRX hRY s hs t ht hqs hqt hne
  have hsmall : |c * a| + |(0 : ℝ)| < 1 := by
    rw [abs_zero, add_zero, abs_mul, abs_of_pos hc0]
    exact (lt_div_iff₀ (abs_pos.2 ha)).1 hc1.2
  have hwave : ∀ k : ℝ, |k * a| + |(0 : ℝ)| < 1 → ∀ i, range (bandCurve G (k * a, 0) i) =
      range (bandGraph G (fun _ u => a * Real.sin u) k i) := fun k hk i => by
    rw [hG.range_bandCurve]
    exact congrArg range (funext fun u => by simp [bandGraph, wave, mul_assoc])
  obtain ⟨s', hs', t', ht', hqs', hqt', hne', hne₂, -, k₀, lo₀, hi₀, Q, K, circ, lo, hi, ch, qq, T,
    side, hfar, hwQ, hcK, hK₀, hbirth, hshift, hside⟩ := hc _ _
    (withCircles (isDiagramFamily_lower D) hX hxX).isCurveFamily_upper
    (withCircles (isDiagramFamily_lower D) hY hxY).isCurveFamily_upper hxX
    (fun i => by simpa only [neg_mul] using hwave (-c) (by rwa [neg_mul, abs_neg]) i)
    (hwave c hsmall)
  obtain rfl : s' = s := by
    rcases lt_trichotomy s' s with h | h | h
    · exact absurd hqs (hne' s ⟨h, hs.2.trans ht'.1⟩)
    · exact h
    · exact absurd hqs' (hne s' ⟨h, hs'.2.trans ht.1⟩)
  obtain rfl : t' = t := by
    rcases lt_trichotomy t' t with h | h | h
    · exact absurd hqt' (hne t' ⟨hs.2.trans ht'.1, h⟩)
    · exact h
    · exact absurd hqt (hne' t ⟨hs'.2.trans ht.1, h⟩)
  obtain ⟨hcr, hW⟩ := hbirth _ _ hne₂ rfl
  refine ⟨T, fun x hx => ⟨?_, ?_⟩, k₀, _, Q, K, circ, lo, hi, ch, qq, lo₀, hi₀, side, hcr, hfar,
    hwQ, hcK, hK₀, hside, hW⟩
  · exact sdiff_subset (hcr.bijOn.mapsTo hx)
  · obtain ⟨p, -, hxV, hTV⟩ := hshift x hx
    exact hshort p x hxV (T x) hTV

end FarFloer.Signs

end
