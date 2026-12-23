/-
A diagram has an outer dart.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.OuterDart
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# An outer dart

The highest point of a diagram is no crossing, and the ray above it avoids the diagram; so the arc
through it has the unbounded region on one side.

## Main results

* `LowDimensionalTopology.isOuterSide_of_forall_le`: the highest point has an outer side.
* `LowDimensionalTopology.isOuterDart_of_max`: an arc through a highest point has an outer dart.
* `LowDimensionalTopology.exists_isOuterDart`: a diagram with a crossing on every curve has an outer dart.
-/

open Set Filter Metric Diagram Diagram.PlaneDiagram Diagram.PD
open scoped Topology

noncomputable section

namespace LowDimensionalTopology

variable {k : ℕ} {D : PlaneDiagram k} {i : Fin k} {s σ : ℝ}

/-- The velocity at a highest point of a diagram is horizontal. -/
private theorem deriv_apply_one_of_forall_le (hmax : ∀ t, D i t 1 ≤ D i s 1) :
    deriv (D i) s 1 = 0 := by
  have hd : HasDerivAt (fun t => D i t 1) (deriv (D i) s 1) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
      ((D.contDiff i).differentiable (by simp) s).hasDerivAt
  exact IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hd

/-- A highest point of a diagram is no crossing. -/
theorem notMem_crossings_of_forall_le (hmax : ∀ j t, D j t 1 ≤ D i s 1) :
    D i s ∉ D.crossings := by
  rintro ⟨a, b, u, w, hu, hw, hne⟩
  have h0 : deriv (D a) u 1 = 0 :=
    deriv_apply_one_of_forall_le fun t => by rw [hu]; exact hmax a t
  have h1 : deriv (D b) w 1 = 0 :=
    deriv_apply_one_of_forall_le fun t => by rw [hw]; exact hmax b t
  exact D.planeDet_deriv_ne_zero (hu.trans hw.symm) hne (by simp [planeDet, h0, h1])

/-- The side above a highest point is outer. -/
theorem isOuterSide_of_forall_le (hmax : ∀ j t, D j t 1 ≤ D i s 1)
    (hσ : σ * deriv (D i) s 0 < 0) : IsOuterSide D i s σ := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
  refine ⟨notMem_crossings_of_forall_le hmax, e, ?_, ?_⟩
  · simpa [planeDet, e] using hσ
  refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => fun hb => ?_
  have hray : IsPreconnected ((fun r : ℝ => D i s + r • e) '' Ioi 0) :=
    isPreconnected_Ioi.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hsub : (fun r : ℝ => D i s + r • e) '' Ioi 0 ⊆
      connectedComponentIn (traceSet D)ᶜ (D i s + ε • e) := by
    refine hray.subset_connectedComponentIn ⟨ε, hε, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩ ⟨j, t, hjt⟩
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hjt
    have h2 := hmax j t
    simp [e] at h1
    linarith [show (0 : ℝ) < r from hr]
  obtain ⟨R, hR⟩ := (hb.subset hsub).exists_norm_le
  have h1 := hR _ ⟨|R - D i s 1| + 1, show (0 : ℝ) < _ by positivity, rfl⟩
  have h2 := PiLp.norm_apply_le (D i s + (|R - D i s 1| + 1) • e) 1
  simp [e] at h2
  linarith [le_abs_self (R - D i s 1), le_abs_self (D i s 1 + (|R - D i s 1| + 1))]

/-- **An outer dart exists.**  A marked diagram with a component, whose curves all pass a
crossing, has an outer dart. -/
theorem exists_isOuterDart {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (hk : 0 < k)
    (hall : ∀ i, ∃ t, D i t ∈ D.crossings) : ∃ d, IsOuterDart o D comp par d := by
  have hne : (traceSet D).Nonempty := ⟨_, ⟨0, hk⟩, 0, rfl⟩
  obtain ⟨_, ⟨i, s, rfl⟩, hmax⟩ := (isCompact_traceSet D).exists_isMaxOn hne
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn
  have hle : ∀ j t, D j t 1 ≤ D i s 1 := fun j t => hmax ⟨j, t, rfl⟩
  have hv1 := deriv_apply_one_of_forall_le (hle i)
  have hv0 : deriv (D i) s 0 ≠ 0 := fun h => D.deriv_ne_zero i s (by
    ext j; fin_cases j <;> [exact h; exact hv1])
  -- the sign whose right side is up
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * deriv (D i) s 0 < 0 := by
    rcases hv0.lt_or_gt with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  -- the last crossing before the point in that direction
  let T : Set ℝ := {θ | 0 ≤ θ ∧ D i (s - σ * θ) ∈ D.crossings}
  have hT : IsClosed T :=
    isClosed_Ici.inter (D.finite_crossings.isClosed.preimage ((D.contDiff i).continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))))
  have hTne : T.Nonempty := by
    obtain ⟨t, ht⟩ := hall i
    obtain ⟨n, hn⟩ := exists_nat_ge (|s - t| / (2 * Real.pi))
    rw [div_le_iff₀ Real.two_pi_pos] at hn
    refine ⟨σ * (s - t) + n * (2 * Real.pi), ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
    · rcases hσ with rfl | rfl
      · rw [show s - 1 * (1 * (s - t) + n * (2 * Real.pi)) = t - n * (2 * Real.pi) by ring,
          (D.periodic i).sub_nat_mul_eq n]
        exact ht
      · rw [show s - -1 * (-1 * (s - t) + n * (2 * Real.pi)) = t + n * (2 * Real.pi) by ring,
          (D.periodic i).nat_mul n t]
        exact ht
  have hbdd : BddBelow T := ⟨0, fun θ hθ => hθ.1⟩
  have hmem := hT.csInf_mem hTne hbdd
  set θ₀ := sInf T with hθ₀
  have hθpos : 0 < θ₀ := by
    refine hmem.1.lt_of_ne fun h => ?_
    have := hmem.2
    rw [← h, mul_zero, sub_zero] at this
    exact notMem_crossings_of_forall_le hle this
  obtain ⟨d, ⟨hcomp, m, hpar⟩, hout⟩ := hm.exists_dart hmem.2 (decide (0 < σ))
  have hsgn : o.sgn d = σ := by
    rcases hσ with rfl | rfl
    · exact o.sgn_of_out (by simp [hout])
    · exact o.sgn_of_not_out (by simp [hout])
  have hshift : ∀ θ, par d + σ * θ = s - σ * (θ₀ - θ) + m * (2 * Real.pi) := fun θ => by linarith
  refine ⟨d, isOuterDart_of_mem hm hθpos (fun θ hθ hc => ?_) ?_⟩
  · rw [hcomp, hsgn, hshift, (D.periodic i).int_mul m] at hc
    exact notMem_of_lt_csInf (by linarith [hθ.1] : θ₀ - θ < θ₀) hbdd ⟨by linarith [hθ.2], hc⟩
  · rw [hcomp, hsgn, hshift, sub_self, mul_zero, sub_zero]
    have hper := (D.periodic i).int_mul m
    refine isOuterSide_of_forall_le (fun j t => hper s ▸ hle j t) ?_
    have hd : deriv (D i) (s + m * (2 * Real.pi)) = deriv (D i) s := by
      rw [← deriv_comp_add_const (D i) (m * (2 * Real.pi)) s]
      exact congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) => deriv f s) (funext hper)
    rwa [hd]

/-- An arc through a highest point makes the dart at its beginning or the dart at its end outer,
according to the side that lies above. -/
theorem isOuterDart_of_max {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) {d : P.Dart}
    (hd : o.out d = true) {s v : ℝ} (hs : par d < s) (hsv : s < v)
    (hv : SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) v)
    (hfree : ∀ t ∈ Ioo (par d) v, D (comp d) t ∉ D.crossings)
    (hmax : ∀ i t, D i t 1 ≤ D (comp d) s 1) :
    (deriv (D (comp d)) s 0 < 0 → IsOuterDart o D comp par d) ∧
      (0 < deriv (D (comp d)) s 0 → IsOuterDart o D comp par (P.edge d)) := by
  constructor <;> intro hsign
  · refine isOuterDart_of_mem hm (sub_pos.2 hs) (fun θ hθ => ?_) ?_
    · rw [o.sgn_of_out hd, one_mul]
      exact hfree _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · rw [o.sgn_of_out hd, one_mul, add_sub_cancel]
      exact isOuterSide_of_forall_le hmax (by linarith)
  · have hsgn : o.sgn (P.edge d) = -1 := o.sgn_of_not_out (by simp [o.out_edge, hd])
    obtain ⟨hcomp, l, hl⟩ := hv
    have hshift : ∀ θ, par (P.edge d) + -1 * θ = v - θ + l * (2 * Real.pi) := fun θ => by linarith
    have hper := (D.periodic (comp d)).int_mul l
    refine isOuterDart_of_mem hm (sub_pos.2 hsv) (fun θ hθ => ?_) ?_
    · rw [hcomp, hsgn, hshift, hper]
      exact hfree _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · rw [hcomp, hsgn, hshift, sub_sub_cancel]
      refine isOuterSide_of_forall_le (fun i t => hper s ▸ hmax i t) ?_
      have e : deriv (D (comp d)) (s + l * (2 * Real.pi)) = deriv (D (comp d)) s := by
        rw [← deriv_comp_add_const (D (comp d)) (l * (2 * Real.pi)) s]
        exact congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) => deriv f s) (funext hper)
      rw [e]
      linarith

end LowDimensionalTopology
