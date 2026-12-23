/-
Manifolds cut out of a manifold by a function that increases in some direction at its zeros.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Canon.TopManifold.Orientation

/-!
# Superlevel sets

Let a continuous function on a space be such that every point has a chart, in which, near each
zero, the function strictly increases along some vector.  Then the set of its non-negative values
is a topological manifold, whose boundary is the zero set, and an orientation of the space gives
one of this set.

## Main results

* `Checks.Superlevel.isTopologicalManifold`, `Checks.Superlevel.boundary_eq`,
  `Checks.Superlevel.nonempty_orientation`.
-/

open Set Metric Topology AlgebraicTopology TopManifold

noncomputable section

namespace Checks.Superlevel

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → ℝ}

/-- The function `f` has a chart into `E` at the point `x` in which, if `x` is a zero, it
increases along some vector. -/
def HasRisingChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → ℝ) (x : X) :
    Prop :=
  ∃ G : OpenPartialHomeomorph X E, x ∈ G.source ∧ (f x = 0 → ∃ v : E, v ≠ 0 ∧ ∃ U : Set E,
    IsOpen U ∧ G x ∈ U ∧ U ⊆ G.target ∧ ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U →
      f (G.symm q) < f (G.symm (q + t • v)))

omit [NormedSpace ℝ E] in
/-- A chart carries its part of the superlevel set onto a subset of the model. -/
theorem exists_transfer (G : OpenPartialHomeomorph X E) {x : {x | 0 ≤ f x}}
    (hx : x.1 ∈ G.source) :
    ∃ (p : {z : E | z ∈ G.target ∧ 0 ≤ f (G.symm z)})
      (Φ : OpenPartialHomeomorph {x | 0 ≤ f x} {z : E | z ∈ G.target ∧ 0 ≤ f (G.symm z)}),
      x ∈ Φ.source ∧ Φ x = p ∧ p.1 = G x.1 := by
  let p : {z : E | z ∈ G.target ∧ 0 ≤ f (G.symm z)} :=
    ⟨G x.1, G.map_source hx, by rw [G.left_inv hx]; exact x.2⟩
  refine ⟨p, subtypeChart (p := fun z => z ∈ {x | 0 ≤ f x})
    (q := fun z => z ∈ {z : E | z ∈ G.target ∧ 0 ≤ f (G.symm z)}) G G.symm G.source
    G.target x p G.open_source G.open_target
    (fun z hz hzs => ⟨⟨G.map_source hzs, by rw [G.left_inv hzs]; exact hz⟩, G.map_source hzs⟩)
    (fun z hz hzt => ⟨hz.2, G.map_target hzt⟩) (fun z _ hzs => G.left_inv hzs)
    (fun z _ hzt => G.right_inv hzt) (G.continuousOn.mono inter_subset_right)
    (G.symm.continuousOn.mono inter_subset_right), hx, ?_, rfl⟩
  exact Subtype.ext (subtypeChart_apply hx)

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- Where the function is positive the superlevel set has Euclidean charts. -/
theorem exists_chart (hn : Module.finrank ℝ E = n) (hf : Continuous f) {x : {x | 0 ≤ f x}}
    (h : HasRisingChart E f x.1) (hx : 0 < f x.1) :
    ∃ Φ : OpenPartialHomeomorph {x | 0 ≤ f x} (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source := by
  obtain ⟨G, hG, -⟩ := h
  obtain ⟨p, Φ, hΦ, hΦx, hp⟩ := exists_transfer G hG
  have hpn : {z : E | z ∈ G.target ∧ 0 ≤ f (G.symm z)} ∈ 𝓝 (p : E) := by
    refine Filter.mem_of_superset (((hf.comp_continuousOn
      G.symm.continuousOn).isOpen_inter_preimage G.open_target isOpen_Ioi).mem_nhds
      (show (p : E) ∈ G.target ∩ _ ⁻¹' Ioi (0 : ℝ) from ⟨p.2.1, ?_⟩)) fun z hz =>
        ⟨hz.1, le_of_lt (show (0 : ℝ) < _ from hz.2)⟩
    show 0 < f (G.symm p.1)
    rw [hp, G.left_inv hG]
    exact hx
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_mem_nhds hn hpn
  exact ⟨Φ.trans Ψ, hΦ, show Φ x ∈ Ψ.source by rw [hΦx]; exact hΨ⟩

/-- Where the function vanishes the superlevel set has half-space charts. -/
theorem exists_boundaryChart [NeZero n] (hn : Module.finrank ℝ E = n) (hf : Continuous f)
    {x : {x | 0 ≤ f x}} (h : HasRisingChart E f x.1) (hx : f x.1 = 0) :
    ∃ Φ : OpenPartialHomeomorph {x | 0 ≤ f x} (EuclideanHalfSpace n),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 := by
  obtain ⟨G, hG, hmono⟩ := h
  obtain ⟨v, hv, U, hU, hxU, hUt, hinc⟩ := hmono hx
  obtain ⟨p, Φ, hΦ, hΦx, hp⟩ := exists_transfer G hG
  -- the function in the coordinates, extended continuously from a ball
  have hc : ContinuousOn (fun z => f (G.symm z)) G.target :=
    hf.comp_continuousOn G.symm.continuousOn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
  let π : E → E := fun z => G x.1 + (r / 2 / max (r / 2) ‖z - G x.1‖) • (z - G x.1)
  have hpos : ∀ z : E, 0 < max (r / 2) ‖z - G x.1‖ := fun z => lt_max_of_lt_left (half_pos hr)
  have hπc : Continuous π := continuous_const.add ((continuous_const.div (by fun_prop)
    fun z => (hpos z).ne').smul (by fun_prop))
  have hπU : ∀ z, π z ∈ U := fun z => by
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg (half_pos hr).le (hpos z).le), div_mul_eq_mul_div,
      div_lt_iff₀ (hpos z)]
    nlinarith [le_max_right (r / 2) ‖z - G x.1‖, hpos z]
  have hπ : ∀ z ∈ ball (G x.1) (r / 2), π z = z := fun z hz => by
    show G x.1 + (r / 2 / max (r / 2) ‖z - G x.1‖) • (z - G x.1) = z
    rw [max_eq_left (mem_ball_iff_norm.1 hz).le, div_self (half_pos hr).ne', one_smul,
      add_sub_cancel]
  have hsub : ball (G x.1) (r / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hball
  obtain ⟨Ψ, hΨ, h0⟩ := exists_halfSpaceChart_of_increasing (S := {z : E | z ∈ G.target ∧
      0 ≤ f (G.symm z)}) (p := p) hn hv (h := fun z => f (G.symm (π z)))
    (hc.comp_continuous hπc fun z => hUt (hπU z)) (U := ball (G x.1) (r / 2)) isOpen_ball
    (hp ▸ mem_ball_self (half_pos hr))
    (fun q hq t ht hqt => by
      rw [hπ q hq, hπ _ hqt]
      exact hinc q (hsub hq) t ht (hsub hqt))
    (fun q hq => by
      rw [hπ q hq]
      exact ⟨fun h => h.2, fun h => ⟨hUt (hsub hq), h⟩⟩)
    (by rw [hp, hπ _ (mem_ball_self (half_pos hr)), G.left_inv hG, hx])
  refine ⟨Φ.trans Ψ, ⟨hΦ, show Φ x ∈ Ψ.source by rw [hΦx]; exact hΨ⟩, ?_⟩
  show (Ψ (Φ x)).1 0 = 0
  rw [hΦx]
  exact h0

omit [TopologicalSpace X] in
/-- A point of the superlevel set has a positive value, or is a zero. -/
theorem pos_or_eq_zero (x : {x | 0 ≤ f x}) : 0 < f x.1 ∨ f x.1 = 0 :=
  (lt_or_eq_of_le x.2).imp id Eq.symm

variable [NeZero n] (hn : Module.finrank ℝ E = n) (hf : Continuous f)
  (h : ∀ x, HasRisingChart E f x)
include hn hf h

/-- **The superlevel set is a manifold.** -/
theorem isTopologicalManifold [T2Space X] [SecondCountableTopology X] :
    IsTopologicalManifold n {x | 0 ≤ f x} := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases pos_or_eq_zero x with hx | hx
  · exact Or.inl (exists_chart hn hf (h _) hx)
  · obtain ⟨Φ, hΦ, h0⟩ := exists_boundaryChart hn hf (h _) hx
    exact Or.inr ⟨inferInstance, Φ, hΦ, h0⟩

/-- **Its boundary is the zero set.** -/
theorem boundary_eq : boundary n {x | 0 ≤ f x} = {x | f x.1 = 0} := by
  ext x
  refine ⟨fun hb => ?_, fun hx => exists_boundaryChart hn hf (h _) hx⟩
  rcases pos_or_eq_zero x with hx | hx
  · obtain ⟨Φ, hΦ⟩ := exists_chart hn hf (h _) hx
    exact absurd hb (notMem_boundary_of_mem_source Φ hΦ)
  · exact hx

/-- **An orientation of the space gives one of the superlevel set.** -/
theorem nonempty_orientation [T3Space X] (ν : ROrientation ℤ n X) :
    Nonempty (Orientation n {x | 0 ≤ f x}) := by
  let g : ↥(manifoldInterior n {x | 0 ≤ f x}) → X := fun x => x.1.1
  have hb := boundary_eq hn hf h
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range g = {p | 0 < f p} := by
      ext p
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨x, rfl⟩
        exact lt_of_le_of_ne x.1.2 fun h0 => x.2 (hb.symm ▸ h0.symm :
          x.1 ∈ boundary n {x | 0 ≤ f x})
      · refine ⟨⟨⟨p, (show 0 < f p from hp).le⟩, ?_⟩, rfl⟩
        intro _ h0
        rw [hb] at h0
        exact (show 0 < f p from hp).ne' h0
    rw [this]
    exact isOpen_lt continuous_const hf
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  have hchart : ∀ x : ↥(manifoldInterior n {x | 0 ≤ f x}),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n {x | 0 ≤ f x})
        (EuclideanSpace ℝ (Fin n)), x ∈ e.source := fun x => by
    obtain ⟨G, hG, -⟩ := h (g x)
    have : Nonempty ↥(manifoldInterior n {x | 0 ≤ f x}) := ⟨x⟩
    obtain ⟨e₄⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hn])⟩
    refine ⟨((hg.toOpenPartialHomeomorph g).trans G).transHomeomorph e₄.toHomeomorph, ?_⟩
    simpa using hG
  refine ⟨⟨ρ.toFun, fun x => ?_⟩⟩
  obtain ⟨e₀, hx₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun x => (ρ.toFun x).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

end Checks.Superlevel

end
