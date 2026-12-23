/-
Every closed disoriented one-manifold has a type.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.OrbitInterval
import Canon.Lemmas.Manifold.IntegralCurve.ClosedOrbit
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Types of closed disoriented one-manifolds

A closed disoriented one-manifold is made of circles and intervals as a smoothing prescribes: they
are the orbits of a positive flow.

## Main result

* `ClarkMorrisonWalker.DisorientedCurve.exists_disorientedSmoothing`
-/

open Set Filter Function Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable {X : DisorientedCurve}

namespace PositiveFlow

variable (P : X.PositiveFlow)

theorem flow_notMem {x : X.carrier} (hx : x ∉ X.mark) (t : ℝ) : P.flow t x ∉ X.mark :=
  fun h => hx (P.isRayFlow.mem_of_mem t x h)

theorem flow_eq_of_flow_eq {x y : X.carrier} {s t : ℝ} (h : P.flow s x = P.flow t y) :
    P.flow (-t + s) x = y := by
  rw [P.flow_add, h, ← P.flow_add, neg_add_cancel, P.flow_zero]

/-- Orbits with a common point are equal. -/
theorem range_flow_subset {x y : X.carrier} {s t : ℝ} (h : P.flow s x = P.flow t y) :
    (range fun t => P.flow t y) ⊆ range fun t => P.flow t x := by
  rintro _ ⟨u, rfl⟩
  exact ⟨u + (-t + s), (P.flow_add _ _ _).trans (congrArg _ (P.flow_eq_of_flow_eq h))⟩

/-- A closed orbit is a circle. -/
theorem exists_circle {x : X.carrier} (hx : x ∉ X.mark) (hinj : ¬ Injective fun t => P.flow t x) :
    ∃ (f : Circle → X.carrier) (a : ℝ), 0 < a ∧ ContMDiff (𝓡 1) (𝓡 1) ∞ f ∧ Injective f ∧
      (∀ t, f (Circle.exp t) = P.flow (t * a) x) ∧ range f = range fun t => P.flow t x := by
  obtain ⟨f, a, ha, hf, hfi, hft⟩ := exists_circle_of_isMIntegralCurve (P.isMIntegralCurve x)
    P.contMDiff_field (P.isPositive_field _ (P.flow_notMem hx 0)).ne_zero hinj
  refine ⟨f, a, ha, hf, hfi, hft, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t * a, (hft t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨Circle.exp (t / a), by rw [hft, div_mul_cancel₀ _ ha.ne']⟩

/-- There are finitely many closed orbits. -/
theorem finite_closedOrbit : {O : Set X.carrier | ∃ x ∉ X.mark,
    ¬ Injective (fun t => P.flow t x) ∧ range (fun t => P.flow t x) = O}.Finite := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) X.carrier
  have : Finite (ConnectedComponents X.carrier) := finite_of_compact_of_discrete
  refine (finite_range fun c : ConnectedComponents X.carrier =>
    (ConnectedComponents.mk ⁻¹' {c} : Set X.carrier)).subset ?_
  rintro _ ⟨x, hx, hinj, rfl⟩
  refine ⟨x, (connectedComponents_preimage_singleton).trans (Subset.antisymm ?_ ?_)⟩
  · refine IsClopen.connectedComponent_subset ⟨?_, ?_⟩ ⟨0, P.flow_zero x⟩
    · obtain ⟨f, -, -, hf, -, -, h⟩ := P.exists_circle hx hinj
      exact h ▸ (isCompact_range hf.continuous).isClosed
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨t, rfl⟩
      refine mem_of_superset (P.isRayFlow.orbit_mem_nhds _ (P.flow_notMem hx t) 1 one_pos) ?_
      rintro _ ⟨s, -, rfl⟩
      exact ⟨s + t, P.flow_add s t x⟩
  · exact (isPreconnected_range (P.isMIntegralCurve x).continuous).subset_connectedComponent
      ⟨0, P.flow_zero x⟩

end PositiveFlow

variable (X)

/-- **Every closed disoriented one-manifold has a type**: it is made of circles and intervals. -/
theorem exists_disorientedSmoothing : ∃ S : DisorientedSmoothing, X.HasType S := by
  obtain ⟨P⟩ := X.nonempty_positiveFlow
  obtain ⟨e, he⟩ := P.isRayFlow.exists_equiv
  have hfin := X.finite_mark.to_subtype
  have hfin' := P.finite_closedOrbit.to_subtype
  let S : DisorientedSmoothing :=
    { Circle := {O : Set X.carrier | ∃ x ∉ X.mark, ¬ Injective (fun t => P.flow t x) ∧
        range (fun t => P.flow t x) = O}
      Source := {m : X.mark // P.sign m = 1}
      Sink := {m : X.mark // P.sign m = -1}
      interval := e }
  choose x hx hinj hO using fun O : S.Circle => O.2
  choose f a ha hf hfi hft hfr using fun O : S.Circle => P.exists_circle (hx O) (hinj O)
  choose t s hs hts using he
  choose γ hγ hγ0 hγ1 hγt hγs hγf using fun i : S.Source × Bool =>
    P.exists_interval i.1.2 (e i).1.2 (hs i) (hts i)
  refine ⟨S, ⟨{
    mark := Sum.elim (fun m => m.1.1) fun m => m.1.1
    circle := f
    interval := γ
    contMDiff_circle := hf
    contMDiffOn_interval := hγ
    interval_zero := hγ0
    interval_one := hγ1
    bijective := ?_
    isPositive_circle := fun O t => ?_
    isPositive_interval := fun i t ht => (hγt i t ht).2
    pointsToSide_start := hγs
    pointsToSide_finish := hγf }⟩⟩
  · have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hfr' (O : S.Circle) (z : Circle) : ∃ t, P.flow t (x O) = f O z := by
      have h := mem_range_self (f := f O) z
      rwa [hfr] at h
    have hmem (m : S.Mark) :
        (Sum.elim (fun m => m.1.1) (fun m => m.1.1) m : X.carrier) ∈ X.mark := by
      rcases m with m | m <;> exact m.1.2
    have hcirc (p : S.Circle × Circle) : f p.1 p.2 ∉ X.mark := by
      obtain ⟨t, ht⟩ := hfr' p.1 p.2
      exact ht ▸ P.flow_notMem (hx p.1) t
    have hint (p : (S.Source × Bool) × Ioo (0 : ℝ) 1) : γ p.1 p.2 ∉ X.mark := by
      rw [(hγt p.1 p.2 p.2.2).1]
      exact P.flow_notMem (P.isRayFlow.source_notMem p.1 _ h2) _
    refine ⟨Injective.sumElim (Injective.sumElim (Subtype.val_injective.comp Subtype.val_injective)
      (Subtype.val_injective.comp Subtype.val_injective) fun m m' h => ?_)
      (Injective.sumElim (fun p p' h => ?_) (fun p p' h => ?_) fun p q h => ?_) fun m p h => ?_,
      fun y => ?_⟩
    · have h3 := congrArg P.sign (Subtype.ext h : m.1 = m'.1)
      rw [m.2, m'.2] at h3
      norm_num at h3
    · obtain ⟨O, z⟩ := p
      obtain ⟨O', z'⟩ := p'
      obtain ⟨t, ht⟩ := hfr' O z
      obtain ⟨t', ht'⟩ := hfr' O' z'
      have h3 : P.flow t (x O) = P.flow t' (x O') := ht.trans (h.trans ht'.symm)
      obtain rfl : O = O' := Subtype.ext ((hO O).symm.trans ((Subset.antisymm
        (P.range_flow_subset h3.symm) (P.range_flow_subset h3)).trans (hO O')))
      exact Prod.ext rfl (hfi O h)
    · rw [(hγt p.1 p.2 p.2.2).1, (hγt p'.1 p'.2 p'.2.2).1] at h
      obtain ⟨h3, h4⟩ := P.isRayFlow.eq_and_eq_of_source h2 h2 (P.flow_zero _)
        (P.flow_eq_of_flow_eq h)
      have h5 := congrArg Real.exp (sub_eq_zero.1 ((neg_add_eq_sub _ _).symm.trans
        (neg_injective (Real.exp_injective (mul_left_cancel₀ h2.1.ne' h4))).symm))
      rw [exp_log_sub_log_one_sub p.2.2, exp_log_sub_log_one_sub p'.2.2,
        div_eq_div_iff (sub_pos.2 p.2.2.2).ne' (sub_pos.2 p'.2.2.2).ne'] at h5
      exact Prod.ext h3 (Subtype.ext (by linarith))
    · obtain ⟨t, ht⟩ := hfr' p.1 p.2
      rw [(hγt q.1 q.2 q.2.2).1] at h
      exact hinj p.1 (P.isRayFlow.injective_of_source h2 (P.flow_eq_of_flow_eq (ht.trans h)))
    · rcases p with p | p
      · exact hcirc p (mem_of_eq_of_mem h.symm (hmem m))
      · exact hint p (mem_of_eq_of_mem h.symm (hmem m))
    · by_cases hy : y ∈ X.mark
      · rcases P.sign_eq ⟨y, hy⟩ with h | h
        · exact ⟨Sum.inl (Sum.inl ⟨⟨y, hy⟩, h⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨⟨y, hy⟩, h⟩), rfl⟩
      by_cases hy' : Injective fun t => P.flow t y
      · obtain ⟨i, t, s, hs, ht⟩ := P.isRayFlow.exists_source hy hy'
        have h3 := P.flow_eq_of_flow_eq ((P.isRayFlow.flow_source i hs h2).trans ht.symm)
        refine ⟨Sum.inr (Sum.inr (i, ⟨Real.sigmoid (-t + (Real.log s - Real.log (1 / 2))),
          Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)), ((hγt i _ ⟨Real.sigmoid_pos _,
            Real.sigmoid_lt_one _⟩).1).trans ?_⟩
        rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, Real.log_mul (Real.sigmoid_pos _).ne'
          (Real.exp_pos _).ne', Real.log_exp, sub_add_cancel_left, neg_neg]
        exact h3
      · obtain ⟨z, hz⟩ : y ∈ range (f ⟨_, y, hy, hy', rfl⟩) := by
          rw [hfr, hO]
          exact ⟨0, P.flow_zero y⟩
        exact ⟨Sum.inr (Sum.inl ⟨_, z⟩), hz⟩
  · have h1 := ((P.isMIntegralCurve (x O) (t * a O)).comp t
      ((hasDerivAt_id' t).mul_const (a O)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall (hft O))
    refine (P.isPositive_field _ (P.flow_notMem (hx O) (t * a O))).smul_congr (ha O) (hft O t)
      ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h1.mfderiv).trans ?_)
    exact congrArg (fun r : ℝ => r • (P.field _ : EuclideanSpace ℝ (Fin 1)))
      ((one_smul ℝ _).trans (one_mul _))

end ClarkMorrisonWalker.DisorientedCurve
