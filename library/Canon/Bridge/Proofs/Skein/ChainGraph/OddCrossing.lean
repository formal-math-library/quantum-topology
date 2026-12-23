/-
A diagram that crosses another oddly is a non-separating curve.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingParity

/-!
# Odd crossings and non-separating curves

The map to the circle dual to a separating curve lifts to the line, so it winds evenly along
every loop.  Hence a connected crossingless diagram of a band graph which crosses another
diagram an odd number of times has the skein of a curve with connected complement.

## Main results

* `Canon.SimpleClosedCurve.AreSides.exists_lift_dualMap`: the lift;
* `Canon.Skein.BandModel.IsBandGraph.exists_nonseparating_of_odd_crossings`: the criterion.
-/

noncomputable section

open Set Function Filter Real Canon.ChordCalculus
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The dual map of a band about a separating curve has a continuous angle. -/
theorem SimpleClosedCurve.AreSides.exists_lift_dualMap {γ : SimpleClosedCurve (𝓡 2) M}
    {e : ℝ × ℝ → M} {U V : Set M} (h : γ.AreSides e U V) :
    ∃ θ : M → ℝ, Continuous θ ∧ ∀ x, Circle.exp (θ x) = IsAnnularBand.dualMap e x := by
  classical
  have he := h.isAnnularBand
  have hfac : FactorsThrough (fun q : ℝ × ℝ => 2 * π * Band.step q.2) e := fun p q hpq => by
    simp only [(he.injective_mod p q hpq).1]
  let θ : M → ℝ := extend e (fun q => 2 * π * Band.step q.2) fun x => if x ∈ U then 2 * π else 0
  have hin : ∀ q, θ (e q) = 2 * π * Band.step q.2 := fun q => hfac.extend_apply _ q
  set K := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
  -- outside the middle of the band the angle tells the two sides
  have hout : ∀ x ∉ K, θ x = if x ∈ U then 2 * π else 0 := by
    intro x hx
    by_cases hxr : x ∈ Set.range e
    · obtain ⟨⟨u, s⟩, rfl⟩ := hxr
      rw [hin]
      have hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hs => hx ⟨(Int.fract u, s),
        ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩,
        by rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · have hV : e (u, s) ∈ V := h.neg_subset ⟨(u, s), ⟨trivial, show s < 0 by linarith⟩, rfl⟩
        have hU : e (u, s) ∉ U := fun h' => h.disjoint.le_bot ⟨h', hV⟩
        rw [if_neg hU, Band.step, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      · rw [if_pos (h.pos_subset ⟨(u, s), ⟨trivial, show 0 < s by linarith⟩, rfl⟩),
          Band.step, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    · exact extend_apply' _ _ _ hxr
  refine ⟨θ, continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hxr : x ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hxr
      obtain ⟨Φ, hq, heq⟩ := he.isLocalDiffeomorph q
      have hmem : e q ∈ Φ.target := by rw [heq hq]; exact Φ.map_source' hq
      refine ((continuous_const.mul (Band.contDiff_step.continuous.comp continuous_snd)
        ).continuousAt.comp (Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hmem))).congr (f := fun y => 2 * π * Band.step (Φ.invFun y).2) ?_
      filter_upwards [Φ.open_target.mem_nhds hmem] with y hy
      conv_rhs => rw [← Φ.right_inv' hy]
      rw [← heq (Φ.map_target' hy), hin]
    · have hxK : x ∉ K := fun hx => hxr (image_subset_range _ _ hx)
      have hxγ : x ∈ U ∪ V := by
        rw [h.union_eq]
        rintro ⟨t, rfl⟩
        exact hxr ⟨(t, 0), h.core t⟩
      have hev : ∀ᶠ y in 𝓝 x, (y ∈ U ↔ x ∈ U) := by
        rcases hxγ with hx | hx
        · filter_upwards [h.isOpen_left.mem_nhds hx] with y hy using iff_of_true hy hx
        · filter_upwards [h.isOpen_right.mem_nhds hx] with y hy using iff_of_false
            (fun h' => h.disjoint.le_bot ⟨h', hy⟩) fun h' => h.disjoint.le_bot ⟨h', hx⟩
      refine continuousAt_const.congr (f := fun _ => θ x) ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK, hev] with y hy hy'
      rw [hout y hy, hout x hxK]
      simp only [hy']
  · by_cases hxr : x ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hxr
      rw [hin, he.dualMap_apply]
      rfl
    · rw [hout x fun hx => hxr (image_subset_range _ _ hx), IsAnnularBand.dualMap,
        extend_apply' _ _ _ hxr]
      split_ifs <;> simp

namespace Skein.BandModel

open BandData

variable {o : ManifoldOrientation (𝓡 2) M} {G : BandData M}
  {k m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

open Classical in
/-- **Odd crossings.** A connected crossingless diagram crossing a diagram beside it an odd
number of times has the skein of a curve with connected complement. -/
theorem IsBandGraph.exists_nonseparating_of_odd_crossings [ConnectedSpace M]
    (hG : IsBandGraph o G) (R : Type*) [CommRing R] (a : Rˣ)
    (hk : IsState G.sideDisc k) (hc : IsConnected G.sideDisc k)
    (hcl : IsCrossingless G.sidePos k) (hm : IsState G.sideDisc m)
    (hkm : IsState G.sideDisc (k ++ m))
    (hodd : Odd ((k ×ˢ m).countP fun z => Cross G.sidePos z.1 z.2)) :
    ∃ γ : SimpleClosedCurve (𝓡 2) M, IsPreconnected γ.rangeᶜ ∧
      diagramSkein o R a G k = SkeinAlgebra.mk o R a γ.flatLift := by
  have hΛ := hG.isAdmissible_rankLayout hkm
  set Λ := G.rankLayout (k ++ m) with hΛdef
  have hΛk := hΛ.sublist (List.sublist_append_left k m)
  have hΛm := hΛ.sublist (List.sublist_append_right k m)
  obtain ⟨L, hL⟩ := exists_link (I := 𝓡 2) hG hk hΛk
  obtain ⟨N, hN⟩ := exists_link (I := 𝓡 2) hG hm hΛm
  have h1 := numComponents_eq_one_of_isConnected hG hΛk hk hL hc
  obtain ⟨c, hc', hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed
    (hΛk.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hΛk hk hL hcl)
  set i₀ : Fin L.numComponents := Fin.cast h1.symm 0
  refine ⟨c i₀, ?_, ?_⟩
  swap
  · rw [diagramSkein_eq o R a hG hk hΛk hL,
      SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R a (hΛk.isVerticallyFramed hL) c hc' hd,
      List.ofFn_congr h1]
    simp [i₀]
  by_contra hsep
  obtain ⟨e, U, V, hs⟩ := (c i₀).exists_areSides o hsep
  obtain ⟨θ, hθ, hexp⟩ := hs.exists_lift_dualMap
  set q := IsAnnularBand.dualMap e
  have he := hs.isAnnularBand
  have hrange : ∀ x, x ∈ (c i₀).range ↔
      ∃ P ∈ G.supportSet (𝓡 2) Λ k, P.proj.1 = x := fun x => by
    rw [← hL]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨L.band i₀ t, mem_iUnion.2 ⟨i₀, t, rfl⟩, (hc' i₀ t).symm⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
      obtain rfl : i = i₀ := Fin.ext (by have := i.isLt; have := i₀.isLt; omega)
      exact ⟨t, hc' _ t⟩
  have hqc : ∀ x, q x = Circle.exp π ↔ x ∈ (c i₀).range := fun x => by
    rw [he.dualMap_eq_exp_pi_iff]
    exact exists_congr fun t => by rw [hs.core]
  have hdq : ∀ x, q x = Circle.exp π → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) x ≠ 0 := by
    intro x hx
    obtain ⟨u, rfl⟩ := he.dualMap_eq_exp_pi_iff.1 hx
    exact he.mfderiv_dualMap_ne_zero u
  obtain ⟨A, hA, hAm, hAp⟩ := hkm.exists_starts
  have hw := hG.windingSign_eq_neg_one_pow_crossings hk hcl hm hkm hΛ
    (q := q) (he.contMDiff_dualMap.mdifferentiable (by simp))
    (fun x => (hqc x).trans (hrange x)) hdq hA hAm hAp hN
  have hone : N.windingSign (fun x => q x.1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [loopSign_eq_negOnePow (hasLogShift_of_angle (θ := fun t => θ (N.curve i t).1) (k := 0)
      (hθ.comp (continuous_fst.comp (N.continuous_curve i))) (fun t => (hexp _))
      fun t => by simp [N.periodic_curve i t])]
    simp
  rw [hone, ncard_crossing_starts hkm hAm] at hw
  rw [hodd.neg_one_pow] at hw
  exact absurd hw (by decide)

end Skein.BandModel

end Canon
