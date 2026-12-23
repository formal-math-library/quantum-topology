/-
The three kinds of circles of a winding frame in the strips over its bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# The edges in the strips of a winding frame

Over a band the lower circles are radii at isolated angles, the cores are the line `t = 0`, the
translate is the graph of its height and the winding curve consists of the periods of the graph
`s = winding level of t`.  So along a connected piece of the edge of a disc lifted to the strip
the angle, respectively the difference from the winding level, is constant.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.windingLevel`: the angle of the winding curve at a height.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.fst_eq_of_lower`: an edge on the lower circles.
* `FloerAnalysis.Surgery.WindingFrame.snd_eq_zero_of_core`: an edge on the cores.
* `FloerAnalysis.Surgery.WindingFrame.snd_eq_of_winding`: an edge on a translate.
* `FloerAnalysis.Surgery.WindingFrame.fst_eq_of_winding`: an edge on the winding curve.
* `FloerAnalysis.Surgery.WindingFrame.windingLevel_eq_iff`: one height at each level.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand mem_bandStrip)

/-- The profile increases. -/
theorem IsMiddle.monotone_windingTurns {δ ε : ℝ} (h : IsMiddle δ ε) (a b : ℕ) :
    Monotone (windingTurns δ ε a b) := by
  have := h.pos
  have := h.lt
  exact (((Real.monotone_smoothStep (show -δ < -ε by linarith)).const_mul (Nat.cast_nonneg a)).add
    (Real.monotone_smoothStep (show -δ < δ by linarith))).add
      ((Real.monotone_smoothStep (show ε < δ by linarith)).const_mul (Nat.cast_nonneg b))

/-- A continuous function on a connected set with values in a countable set is constant. -/
theorem eq_of_mem_countable {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) {C : Set ℝ} (hC : C.Countable) (hfC : MapsTo f s C)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  by_contra hne
  wlog hlt : f x < f y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have := ((hs.image f hf).Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
    hfC.image_subset
  exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlt)
    ((hC.mono this).mono Ioo_subset_Icc_self)

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The angle at the height `t` of the winding curve, lifted from the radius of the longitude. -/
def windingLevel (a b : ℕ) (t : ℝ) : ℝ :=
  F.s₀ + windingShift (1 / 2) (1 / 4) a b t

/-- It is smooth. -/
theorem differentiable_windingLevel (a b : ℕ) : Differentiable ℝ (F.windingLevel a b) :=
  (((contDiff_windingTurns _ _ a b).differentiable (by simp)).const_mul (2 * π)).neg.const_add
    F.s₀

/-- It decreases. -/
theorem antitone_windingLevel (a b : ℕ) : Antitone (F.windingLevel a b) := fun x y h => by
  simp only [windingLevel, windingShift]
  nlinarith [isMiddle.monotone_windingTurns a b h, Real.two_pi_pos]

/-- The middle of the band is at `s₀` less `a` and a half turns. -/
theorem windingLevel_zero (a b : ℕ) : F.windingLevel a b 0 = F.s₀ - 2 * π * (a + 1 / 2) := by
  rw [windingLevel, windingShift, windingTurns_zero]
  ring

/-- The level of a crossing in the band is taken at its angle only, with negative slope. -/
theorem windingLevel_eq_iff (a b : ℕ) {L : ℝ}
    (hL : L ∈ Ioo (F.s₀ - 2 * π * (a + b + 1)) F.s₀) :
    |bandAngle (1 / 2) (1 / 4) a b F.s₀ L| < 1 / 2 ∧
      (∀ t, F.windingLevel a b t = L ↔ t = bandAngle (1 / 2) (1 / 4) a b F.s₀ L) ∧
      deriv (F.windingLevel a b) (bandAngle (1 / 2) (1 / 4) a b F.s₀ L) < 0 := by
  obtain ⟨hθ, he⟩ := isMiddle.bandAngle_spec (a := a) (b := b) hL
  refine ⟨abs_lt.2 hθ, fun t => ⟨fun ht => ?_, fun ht => ht ▸ he⟩, ?_⟩
  · have hmem : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      refine ⟨?_, ?_⟩ <;> by_contra hle <;> rw [not_lt] at hle <;>
        rw [windingLevel, windingShift] at ht
      · rw [isMiddle.windingTurns_of_le a b hle] at ht
        linarith [hL.2]
      · rw [isMiddle.windingTurns_of_ge a b hle] at ht
        linarith [hL.1]
    rw [← ht]
    exact (isMiddle.bandAngle_eq hmem).symm
  · have hd := (((contDiff_windingTurns (1 / 2) (1 / 4) a b).differentiable (by simp))
      (bandAngle (1 / 2) (1 / 4) a b F.s₀ L)).hasDerivAt
    rw [show deriv (F.windingLevel a b) (bandAngle (1 / 2) (1 / 4) a b F.s₀ L) =
      -(2 * π * deriv (windingTurns (1 / 2) (1 / 4) a b)
        (bandAngle (1 / 2) (1 / 4) a b F.s₀ L)) from
      ((hd.const_mul (2 * π)).neg.const_add F.s₀).deriv]
    nlinarith [isMiddle.deriv_windingTurns_pos a b hθ, Real.two_pi_pos]

/-- The angles of the radii of a band are countable. -/
theorem countable_levels (j : Fin d) : (⋃ i, F.level j i).Countable := by
  refine countable_iUnion fun i => ?_
  have : DiscreteTopology (F.level j i) := discreteTopology_subtype_iff'.2 fun x hx => by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((F.isRadial j).discrete i x hx)
    exact ⟨U, hUo, Subset.antisymm (fun y hy => hU y hy.1 hy.2) (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  exact countable_coe_iff.1
    (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

variable {X : Type*} [TopologicalSpace X] {s : Set X} {w : X → ℝ × ℝ}

/-- **An edge on the lower circles** keeps its angle. -/
theorem fst_eq_of_lower (j : Fin d) (hs : IsPreconnected s) (hw : ContinuousOn w s)
    (hws : MapsTo w s bandStrip) (he : ∀ z ∈ s, F.band j (w z) ∈ circleSet F.lower)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : (w x).1 = (w y).1 :=
  eq_of_mem_countable hs (continuous_fst.comp_continuousOn hw) (F.countable_levels j)
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (he z hz)
      exact mem_iUnion.2 ⟨i, ((F.isRadial j).mem_iff i (w z)
        (mem_bandStrip.1 (hws hz))).1 hi⟩) hx hy

/-- **An edge on the cores** is at height zero. -/
theorem snd_eq_zero_of_core (j : Fin d) {p : ℝ × ℝ} (hp : p ∈ bandStrip)
    (he : F.band j p ∈ circleSet F.core) : p.2 = 0 := by
  rw [mem_bandStrip] at hp
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  obtain ⟨r, -, hr⟩ := F.exists_core_eq i u
  rw [hr] at hu
  obtain rfl := F.band_disjoint i j _ _ (by simp) hp hu
  exact ((F.isBand i).injective (r, 0) p (by simp) hp hu).1.symm

/-- **An edge on a translate** is on its graph. -/
theorem snd_eq_of_winding (a b : ℕ) {j : Fin d} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : p ∈ bandStrip)
    (he : F.band j p ∈ circleSet (F.winding a b)) : p.2 = translateHeight p.1 := by
  rw [mem_bandStrip] at hp
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  rcases F.winding_cases a b i u with ⟨-, r, -, hr⟩ | ⟨hi, θ, hθ, -, hr⟩ | ⟨hi, -, hr⟩ <;>
    rw [hr] at hu
  · have hsm : |translateHeight r| < 1 := (translateHeight_spec.2.2 r).trans_lt (by norm_num)
    obtain rfl := F.band_disjoint i j _ _ hsm hp hu
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (r, _) p hsm hp hu
    have h2' : translateHeight r = p.2 := h2
    rw [← h2', show r = p.1 + k * (2 * π) from eq_add_of_sub_eq' hk,
      (translateHeight_spec.2.1.int_mul k) p.1]
  · exact absurd (F.band_disjoint F.μ j _ _ (hθ.trans (by norm_num)) hp hu).symm hj
  · exact absurd hu (F.long_notMem_band j p u hj hp)

/-- A point of the winding family in the band of the meridian is on a period of the winding
level. -/
theorem exists_of_winding (a b : ℕ) {p : ℝ × ℝ} (hp : p ∈ bandStrip)
    (he : F.band F.μ p ∈ circleSet (F.winding a b)) :
    ∃ k : ℤ, p.1 - F.windingLevel a b p.2 = k * (2 * π) := by
  rw [mem_bandStrip] at hp
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  rcases F.winding_cases a b i u with ⟨hi, r, -, hr⟩ | ⟨-, θ, hθ, -, hr⟩ | ⟨-, hne, hr⟩ <;>
    rw [hr] at hu
  · exact absurd (F.band_disjoint i F.μ _ _
      ((translateHeight_spec.2.2 r).trans_lt (by norm_num)) hp hu) hi
  · obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) p (hθ.trans (by norm_num)) hp hu
    obtain rfl : θ = p.2 := h2
    refine ⟨-k, ?_⟩
    rw [windingLevel]
    push_cast
    linarith
  · obtain ⟨rfl, k, hk⟩ := F.eq_of_long_eq hp hu
    have ht : 1 / 2 ≤ |p.2| := not_lt.1 fun h => hne p.2 h rfl
    obtain ⟨n, hn⟩ := (isMiddle.isShift (δ := 1 / 2) (ε := 1 / 4) (by norm_num) a b).period p.2 ht
    refine ⟨k - n, ?_⟩
    rw [windingLevel, hn]
    push_cast
    linarith

/-- **An edge on the winding curve** stays on one period of it. -/
theorem fst_eq_of_winding (a b : ℕ) (hs : IsPreconnected s) (hw : ContinuousOn w s)
    (hws : MapsTo w s bandStrip) (he : ∀ z ∈ s, F.band F.μ (w z) ∈ circleSet (F.winding a b))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (w x).1 - F.windingLevel a b (w x).2 = (w y).1 - F.windingLevel a b (w y).2 :=
  eq_of_mem_countable hs (C := range fun k : ℤ => (k : ℝ) * (2 * π))
    ((continuous_fst.comp_continuousOn hw).sub
      ((F.differentiable_windingLevel a b).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn hw))) (countable_range _)
    (fun z hz => (F.exists_of_winding a b (hws hz) (he z hz)).imp fun _ h => h.symm) hx hy

end WindingFrame

end FloerAnalysis.Surgery
