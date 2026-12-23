/-
A chart of a small arc of a knot below a segment of a surface, and the finger pushed past it.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ColumnPush

/-!
# Fingers past a small arc

A finger chart of an arc of a knot in a side `U` is a parametrisation of an open set by space
which reads `U` as the lower half space and the surface near the segment `[-1, 1]` of the first
axis as the disc `χ` near `[-1, 0]`, and in which the knot below the surface is that arc, over
the segment and above depth five.  The push of the column moves the side to one of which the arc
is outside, and which meets the knot below the old surface in the rest of it only.

## Main definitions and results

* `FloerAnalysis.BP.IsFingerChart K U e χ θ θ' r ψ`: finger charts.
* `FloerAnalysis.BP.IsFingerChart.mem_image_closure_iff`: what is left of the knot below the
  moved surface.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon

variable {M : ClosedOrientedManifold 3} {S : Type*}

/-- The parametrisation `ψ` is a finger chart of the arc of `K` over `[θ, θ']` in the side `U`:
it reads `U` as the lower half space, over `(-1 - r, 1 + r) × (-r, r)` the surface is the disc
`χ` about `[-1, 0]`, and below the surface the knot is that arc, over the segment. -/
structure IsFingerChart (K : Circle → M.carrier) (U : Set M.carrier) (e : S → M.carrier)
    (χ : ℂ → S) (θ θ' r : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ
  /-- The chart covers an open set. -/
  isOpen_range : IsOpen (range ψ)
  /-- The chart has a smooth inverse. -/
  exists_leftInverse : ∃ g : M.carrier → EuclideanSpace ℝ (Fin 3), (∀ q, g (ψ q) = q) ∧
    ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x
  /-- The rectangle has positive width. -/
  r_pos : 0 < r
  /-- The rectangle is thin. -/
  r_le : r ≤ 1 / 2
  /-- The side is the open lower half space. -/
  mem_iff : ∀ q, ψ q ∈ U ↔ q 2 < 0
  /-- The closed side is the closed lower half space. -/
  mem_closure_iff : ∀ q, ψ q ∈ closure U ↔ q 2 ≤ 0
  /-- Over the rectangle the surface is the disc about the segment. -/
  eq_surface : ∀ x y : ℝ, |x| < 1 + r → |y| < r →
    ψ (spacePoint x y 0) = e (χ ⟨(x - 1) / 2, y / 2⟩)
  /-- The arc lies over the segment. -/
  arc : ∀ s ∈ Icc θ θ', ∃ q, ψ q = K (Circle.exp s) ∧ q 2 ≤ 0
  /-- Below the surface the knot is the arc alone. -/
  only_arc : ∀ q, q 2 ≤ 0 → ψ q ∈ range K → q 1 = 0 ∧ |q 0| ≤ 1 ∧ -5 ≤ q 2 ∧
    ∃ s ∈ Icc θ θ', K (Circle.exp s) = ψ q

/-- The part of the disc over which the column of width `r` stands. -/
def footprint (r : ℝ) : Set ℂ :=
  {z | |2 * z.re + 1| < 1 + r ∧ |2 * z.im| < r}

namespace IsFingerChart

variable {K : Circle → M.carrier} {U : Set M.carrier} {e : S → M.carrier} {χ : ℂ → S}
  {θ θ' r : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
  {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The chart is injective. -/
theorem injective (hc : IsFingerChart K U e χ θ θ' r ψ) : Injective ψ :=
  let ⟨_, hg, _⟩ := hc.exists_leftInverse
  HasLeftInverse.injective ⟨_, hg⟩

/-- A point of the surface moved by the push lies over the footprint. -/
theorem mem_footprint (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h)
    (he : Injective e) (hU : ∀ x, e x ∈ closure U \ U) {x : S} (hx : h (e x) ≠ e x) :
    x ∈ χ '' footprint r := by
  obtain ⟨C, -, hC, hfix⟩ := hh.exists_support
  obtain ⟨q, hq, hqx⟩ := not_imp_comm.1 (hfix (e x)) hx
  have h2 : q 2 = 0 := le_antisymm ((hc.mem_closure_iff q).1 (hqx ▸ (hU x).1))
    (not_lt.1 fun hlt => (hU x).2 (hqx ▸ (hc.mem_iff q).2 hlt))
  obtain ⟨h0, h1⟩ := hC q hq
  refine ⟨⟨(q 0 - 1) / 2, q 1 / 2⟩, ⟨?_, ?_⟩, he ?_⟩
  · simpa [mul_div_cancel₀] using h0
  · simpa [mul_div_cancel₀] using h1
  · rw [← hc.eq_surface _ _ h0 h1, ← h2, spacePoint_eta, hqx]

/-- The pushed side lies in the side. -/
theorem image_subset (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h) :
    h '' U ⊆ U := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨C, -, -, hfix⟩ := hh.exists_support
  by_cases hxC : x ∈ ψ '' C
  · obtain ⟨q, -, rfl⟩ := hxC
    obtain ⟨τ, hτ, hhq⟩ := hh.vertical q
    rw [hhq, hc.mem_iff, spacePoint_two]
    linarith [hτ.1, (hc.mem_iff q).1 hx]
  · rwa [hfix x hxC]

/-- The closure of the pushed side lies in that of the side. -/
theorem image_closure_subset (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h) :
    h '' closure U ⊆ closure U := by
  have hi : h '' closure U = closure (h '' U) := h.toHomeomorph.image_closure U
  rw [hi]
  exact closure_mono (hc.image_subset hh)

/-- The points of the arc are not pushed from the closed side. -/
theorem notMem_image_of_arc (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h)
    {x : M.carrier} (hx : x ∈ closure U) {q : EuclideanSpace ℝ (Fin 3)} (h1 : q 1 = 0)
    (h0 : |q 0| ≤ 1) (h5 : -5 ≤ q 2) (hhx : h x = ψ q) : False := by
  obtain ⟨C, -, -, hfix⟩ := hh.exists_support
  obtain ⟨p, rfl⟩ : x ∈ range ψ := by
    by_contra hxr
    exact hxr ⟨q, (hfix x fun h' => hxr (image_subset_range _ _ h')).symm.trans hhx |>.symm⟩
  obtain ⟨τ, hτ, hhp⟩ := hh.vertical p
  have hq := hc.injective (hhx.symm.trans hhp)
  have hq0 : q 0 = p 0 := by rw [hq, spacePoint_zero]
  have hq1 : q 1 = p 1 := by rw [hq, spacePoint_one]
  have hq2 : q 2 = p 2 - τ := by rw [hq, spacePoint_two]
  have hp2 : p 2 ≤ 0 := (hc.mem_closure_iff p).1 hx
  -- along the vertical through the point the push is continuous and injective
  choose T hT hTv using hh.vertical
  set f : ℝ → ℝ := fun z => z - T (spacePoint (p 0) 0 z)
  have hval : ∀ z, h (ψ (spacePoint (p 0) 0 z)) = ψ (spacePoint (p 0) 0 (f z)) := fun z => by
    rw [hTv]
    simp [f]
  obtain ⟨g, hg, hgs⟩ := hc.exists_leftInverse
  have hfg : f = fun z => g (h (ψ (spacePoint (p 0) 0 z))) 2 := funext fun z => by
    rw [hval, hg, spacePoint_two]
  have hfc : Continuous f := by
    rw [hfg]
    refine (PiLp.continuous_apply 2 _ 2).comp ?_
    refine ContinuousOn.comp_continuous (s := range ψ)
      (fun y hy => (hgs y hy).continuousAt.continuousWithinAt)
      (h.continuous.comp (hc.contMDiff.continuous.comp
        (continuous_spacePoint continuous_const continuous_const continuous_id))) fun z => ?_
    rw [hval]
    exact mem_range_self _
  have hp1 : p 1 = 0 := hq1.symm.trans h1
  have hpz : spacePoint (p 0) 0 (p 2) = p := by rw [← hp1, spacePoint_eta]
  have hfp : f (p 2) = q 2 := by
    have h' := hval (p 2)
    rw [hpz, hhx] at h'
    rw [hc.injective h', spacePoint_two]
  have hf0 : f 0 = -8 := by
    have h' := hval 0
    rw [hh.segment (p 0) (abs_le.1 (hq0 ▸ h0))] at h'
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hc.injective h')
    simpa using this.symm
  obtain ⟨z, hz, hfz⟩ : (-8 : ℝ) ∈ f '' Icc (-8) (p 2) := by
    have hle : f (-8) ≤ -8 := by
      show (-8 : ℝ) - T _ ≤ -8
      linarith [(hT (spacePoint (p 0) 0 (-8))).1]
    exact intermediate_value_Icc (by linarith [hτ.1]) hfc.continuousOn
      ⟨hle, by rw [hfp]; linarith⟩
  have hinj : z = 0 := by
    have h' : h (ψ (spacePoint (p 0) 0 z)) = h (ψ (spacePoint (p 0) 0 0)) := by
      rw [hval, hval, hfz, hf0]
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (hc.injective (h.injective h'))
  have : p 2 = 0 := le_antisymm hp2 (hinj ▸ hz.2)
  rw [this, hf0] at hfp
  linarith

/-- **The knot below the pushed surface**: the pushed closed side meets the knot in the points
of the closed side off the chart, which are not pushed. -/
theorem mem_image_closure_iff (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h)
    {x : M.carrier} (hx : x ∈ range K) :
    x ∈ h '' closure U ↔ x ∈ closure U ∧ x ∉ range ψ := by
  obtain ⟨C, -, -, hfix⟩ := hh.exists_support
  refine ⟨fun hm => ⟨hc.image_closure_subset hh hm, ?_⟩, fun ⟨hU, hr⟩ =>
    ⟨x, hU, hfix x fun h' => hr (image_subset_range _ _ h')⟩⟩
  rintro ⟨q, rfl⟩
  obtain ⟨h1, h0, h5, -⟩ := hc.only_arc q
    ((hc.mem_closure_iff q).1 (hc.image_closure_subset hh hm)) hx
  obtain ⟨y, hy, hyq⟩ := hm
  exact hc.notMem_image_of_arc hh hy h1 h0 h5 hyq

/-- A point moved off the knot in the closed side stays off it. -/
theorem apply_notMem_range (hc : IsFingerChart K U e χ θ θ' r ψ) (hh : IsColumnPush ψ r h)
    {x : M.carrier} (hx : x ∈ closure U) (hK : x ∉ range K) : h x ∉ range K := fun hm => by
  obtain ⟨hU, hr⟩ := (hc.mem_image_closure_iff hh hm).1 (mem_image_of_mem h hx)
  obtain ⟨C, -, -, hfix⟩ := hh.exists_support
  exact hK (h.injective (hfix (h x) fun h' => hr (image_subset_range _ _ h')) ▸ hm)

end IsFingerChart

end FloerAnalysis.BP

end
