import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandFixed

/-!
# The sense in which a closed curve runs

Two parameters of a closed curve have the same sense if the one is the other after a change of
parameter which advances by one in one period. The cut systems of curves by which faithfulness of
the framed presentation is proved are followed together with their senses, so that the last
diffeomorphism of the induction keeps the two sides of every curve.

## Main definitions

* `CobordismLow.SameSense γ δ`.

## Main results

* `CobordismLow.sameSense_of_eventually`: curves with the same points which agree near one
  parameter up to an increasing affine change have the same sense;
* `CobordismLow.eq_one_of_homotopy_in_band`: a homotopy inside a band keeps the sense.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CobordismLow

open Canon

variable {M : Type*}

/-- `γ` is `δ` after a continuous change of parameter which advances by one in one period. -/
def SameSense (γ δ : ℝ → M) : Prop :=
  ∃ u : ℝ → ℝ, Continuous u ∧ (∀ t, u (t + 1) = u t + 1) ∧ ∀ t, γ t = δ (u t)

namespace SameSense

variable {γ δ ε : ℝ → M}

/-- Having the same sense is transitive. -/
theorem trans (h : SameSense γ δ) (h' : SameSense δ ε) : SameSense γ ε := by
  obtain ⟨u, hu, hu1, hue⟩ := h
  obtain ⟨v, hv, hv1, hve⟩ := h'
  exact ⟨v ∘ u, hv.comp hu, fun t ↦ by simp [hu1, hv1], fun t ↦ (hue t).trans (hve _)⟩

/-- Maps preserve having the same sense. -/
theorem map {N : Type*} (h : SameSense γ δ) (f : M → N) : SameSense (f ∘ γ) (f ∘ δ) := by
  obtain ⟨u, hu, hu1, hue⟩ := h
  exact ⟨u, hu, hu1, fun t ↦ congrArg f (hue t)⟩

/-- A parameter change that advances by one in a period takes every value. -/
theorem surjective {u : ℝ → ℝ} (hu : Continuous u) (hu1 : ∀ t, u (t + 1) = u t + 1) :
    Surjective u := by
  have h : ∀ (n : ℤ) (t : ℝ), u (t + n) = u t + n := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ q ih =>
      intro t
      push_cast at ih ⊢
      rw [← add_assoc, hu1, ih]
      ring
    | pred q ih =>
      intro t
      push_cast at ih ⊢
      have h1 := hu1 (t + (-(q : ℝ) - 1))
      rw [show t + (-(q : ℝ) - 1) + 1 = t + -(q : ℝ) by ring, ih] at h1
      linear_combination -h1
  intro y
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hu.continuousOn
    (show u 0 + Int.fract (y - u 0) ∈ Icc (u 0) (u 1) from
      ⟨by linarith [Int.fract_nonneg (y - u 0)], by
        have := hu1 0
        rw [zero_add] at this
        linarith [Int.fract_lt_one (y - u 0)]⟩)
  refine ⟨t + ⌊y - u 0⌋, ?_⟩
  rw [h, ht, Int.fract]
  ring

/-- Parameters of the same sense have the same points. -/
theorem range_eq (h : SameSense γ δ) : Set.range γ = Set.range δ := by
  obtain ⟨u, hu, hu1, hue⟩ := h
  rw [show γ = δ ∘ u from funext hue, (surjective hu hu1).range_comp]

end SameSense

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Of two parameters of one curve the first has the sense of the second or the reversed one. -/
theorem exists_change_of_range_eq {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.range = δ.range) :
    ∃ (u : ℝ → ℝ) (d : ℝ), (∀ t, δ (u t) = γ t) ∧ ContDiff ℝ ∞ u ∧
      ((d = 1 ∧ ∀ t, 0 < deriv u t) ∨ (d = -1 ∧ ∀ t, deriv u t < 0)) ∧
      ∀ t, u (t + 1) = u t + d :=
  exists_reparam_of_range_subset (I := 𝓡 2) γ.contMDiff_toFun δ.contMDiff_toFun γ.periodic
    δ.periodic γ.immersion δ.immersion γ.injective_mod δ.injective_mod h.le

/-- Parameters of one curve of the same sense may be exchanged. -/
theorem SameSense.symm {γ δ : SimpleClosedCurve (𝓡 2) F} (h : SameSense γ.toFun δ.toFun) :
    SameSense δ.toFun γ.toFun := by
  have hr := h.range_eq
  obtain ⟨u, hu, hu1, hue⟩ := h
  obtain ⟨v, d, hv, hvs, hd, hv1⟩ := exists_change_of_range_eq (γ := δ) (δ := γ) hr.symm
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ t, u (v t) - t = k := by
    refine ⟨u (v 0) - 0, fun t ↦ ?_⟩
    refine eq_add_of_exists_int isPreconnected_univ (hu.comp hvs.continuous).continuousOn
      continuous_id.continuousOn (fun s _ ↦ ?_) (mem_univ 0) (mem_univ t)
    obtain ⟨m, hm⟩ := δ.injective_mod s (u (v s)) ((hv s).symm.trans (hue (v s)))
    exact ⟨m, hm⟩
  refine ⟨v, hvs.continuous, fun t ↦ ?_, fun t ↦ (hv t).symm⟩
  rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hv1 t
  · exfalso
    have h0 := hk 0
    have h1 := hk 1
    have hvv : v 1 = v 0 + -1 := by simpa using hv1 0
    have hm : u (v 0) = u (v 1) + 1 := by
      have := hu1 (v 0 + -1)
      rw [← hvv] at this
      simpa [hvv] using this
    linarith

/-- Two parameters of one curve which agree near one parameter up to an increasing affine change
have the same sense. -/
theorem sameSense_of_eventually {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.range = δ.range)
    {t₀ k c : ℝ} (hk : 0 < k) (he : ∀ᶠ t in 𝓝 t₀, γ t = δ (k * t + c)) :
    SameSense γ.toFun δ.toFun := by
  obtain ⟨u, d, hue, hus, hd, hu1⟩ := exists_change_of_range_eq h
  refine ⟨u, hus.continuous, fun t ↦ ?_, fun t ↦ (hue t).symm⟩
  rcases hd with ⟨rfl, -⟩ | ⟨rfl, hneg⟩
  · exact hu1 t
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 he
    have hd : HasDerivAt u k t₀ := by
      have hline : HasDerivAt (fun t ↦ k * t + (u t₀ - k * t₀)) k t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul k).add_const (u t₀ - k * t₀)
      refine hline.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht
      have := eq_add_of_exists_int (convex_ball t₀ r).isPreconnected hus.continuous.continuousOn
        (v := fun t ↦ k * t + c) (by fun_prop) (fun s hs ↦ ?_) (Metric.mem_ball_self hr) ht
      · linarith
      · obtain ⟨m, hm⟩ := δ.injective_mod (k * s + c) (u s) ((hball s hs).symm.trans (hue s).symm)
        exact ⟨m, hm⟩
    linarith [hneg t₀, hd.deriv]

omit [T2Space F] in
/-- A family of closed paths inside a band which runs from the core, with a parameter advancing
by one, to the core with parameter `σ x` has `σ = 1`. -/
theorem eq_one_of_homotopy_in_band {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {Φ : ℝ × ℝ → F} (hΦ : Continuous Φ) (hper : ∀ τ x, Φ (τ, x + 1) = Φ (τ, x))
    (hmem : ∀ p, Φ p ∈ range e) {u : ℝ → ℝ} (hu : Continuous u) (hu1 : ∀ x, u (x + 1) = u x + 1)
    (h0 : ∀ x, Φ (0, x) = e (u x, 0)) {σ : ℝ} (h1 : ∀ x, Φ (1, x) = e (σ * x, 0)) : σ = 1 := by
  classical
  set C : F → AddCircle (1 : ℝ) := extend e (fun q ↦ ((q.1 : ℝ) : AddCircle (1 : ℝ))) fun _ ↦ 0
  have hC : ∀ q, C (e q) = ((q.1 : ℝ) : AddCircle (1 : ℝ)) := fun q ↦
    FactorsThrough.extend_apply (fun a b h ↦ by
      obtain ⟨-, m, hm⟩ := he.injective_mod a b h
      refine QuotientAddGroup.eq.2 ⟨m, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      linarith) _ q
  have hCc : ∀ z ∈ range e, ContinuousAt C z := by
    rintro - ⟨q, rfl⟩
    have hmap : map e (𝓝 q) = 𝓝 (e q) :=
      le_antisymm he.contMDiff.continuous.continuousAt ((Band.isOpenMap_band he).nhds_le q)
    rw [ContinuousAt, ← hmap, tendsto_map'_iff, show C ∘ e = _ from funext hC, hC]
    exact ((AddCircle.continuous_mk' 1).comp continuous_fst).continuousAt
  have hG : Continuous (C ∘ Φ) := continuous_iff_continuousAt.2 fun p ↦
    (hCc _ (hmem p)).comp hΦ.continuousAt
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨C ∘ Φ, hG⟩ (0, 0) (u 0) (by simp [h0, hC])
  have hL' : ∀ p, ((L p : ℝ) : AddCircle (1 : ℝ)) = C (Φ p) := fun p ↦ congrFun hL p
  have hint : ∀ a b : ℝ, (a : AddCircle (1 : ℝ)) = b → ∃ m : ℤ, b = a + m := fun a b h ↦ by
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 h
    simp only [zsmul_eq_mul, mul_one] at hm
    exact ⟨m, by linarith⟩
  -- the advance in one period does not depend on the time or the parameter
  have hadv : ∀ τ x, L (τ, x + 1) - L (τ, x) = L (0, 0 + 1) - L (0, 0) := fun τ x ↦ by
    exact (isPreconnected_univ (α := ℝ × ℝ)).constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
      (f := fun p : ℝ × ℝ ↦ L (p.1, p.2 + 1) - L p) (by fun_prop)
      (fun p _ ↦ by
        obtain ⟨m, hm⟩ := hint _ _ ((hL' p).trans ((congrArg C (hper p.1 p.2)).symm.trans
          (hL' (p.1, p.2 + 1)).symm))
        exact ⟨m, by simp [hm]⟩) (mem_univ (τ, x)) (mem_univ (0, 0))
  have hline : ∀ (τ : ℝ) (w : ℝ → ℝ), Continuous w → (∀ x, Φ (τ, x) = e (w x, 0)) →
      L (τ, 1) - L (τ, 0) = w 1 - w 0 := fun τ w hw hwe ↦ by
    have := eq_add_of_exists_int isPreconnected_univ (u := fun x ↦ L (τ, x)) (v := w)
      (by fun_prop) hw.continuousOn (fun x _ ↦ hint (w x) (L (τ, x)) (by rw [hL', hwe, hC]))
      (mem_univ 0) (mem_univ 1)
    linarith
  have e0 := hline 0 u hu h0
  have e1 := hline 1 (fun x ↦ σ * x) (by fun_prop) h1
  have ha := hadv 1 0
  rw [zero_add] at ha
  have hu01 := hu1 0
  rw [zero_add] at hu01
  simp only [mul_one, mul_zero, sub_zero] at e1
  linarith

end CobordismLow
