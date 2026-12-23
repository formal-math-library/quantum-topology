/-
Finitely many closed Reeb orbits of bounded period.
-/
import Canon.Lemmas.EmbeddedContact.NondegenerateBelow
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.Manifold.ImmersionInjOn
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Finitely many short orbits

If the Reeb flow of a contact form on a closed manifold is nondegenerate, the closed orbits near a
closed orbit, with a period near that of the orbit, are equal to it.  So there are finitely many
closed orbits below every bound on the period.

## Main results

* `EmbeddedContact.Flat.finite_setOf_isReebOrbit`.
* `EmbeddedContact.IsNondegenerateBelow.finite_setOf_isReebOrbit`: the same if only the short orbits
  are nondegenerate.
-/

open Manifold3 Manifold3.Reeb Set Filter Topology EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {φ : ℝ → M → M}

/-- Near a point `x` that comes back after a nondegenerate period, no other point of a disc across
the flow comes back after a time close to the period. -/
theorem eventually_eq_of_flow_eq (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {x : M} {T : ℝ}
    (hT : φ T x = x)
    (hn : ∀ v : E3, α x (fun _ => v) = 0 → flowDifferential φ T x v = v → v = 0) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, T), φ q.2 q.1 = q.1 →
      linearForm (α x) (extChartAt (𝓡 3) x q.1 - extChartAt (𝓡 3) x x) = 0 → q.1 = x := by
  let e := extChartAt (𝓡 3) x
  let A := linearForm (α x)
  let Φ : ℝ × E3 → E3 := fun p => e (φ p.1 (e.symm p.2))
  have hr : range (𝓘(ℝ, ℝ).prod (𝓡 3)) = univ := ModelWithCorners.range_eq_univ _
  have h₁ : ContDiffAt ℝ ∞ Φ (T, e x) := by
    have h := (contMDiffAt_iff.1 (hφ.1 (T, x))).2
    simp only [hT, extChartAt_prod, hr, contDiffWithinAt_univ] at h
    exact h
  obtain ⟨D, hD⟩ : ∃ D : ℝ × E3 →L[ℝ] E3, D =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => φ p.1 p.2) (T, x) := ⟨_, rfl⟩
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => φ p.1 p.2) (T, x) :=
    (hφ.1 (T, x)).mdifferentiableAt (by simp)
  have h₂ : HasFDerivAt Φ D (T, e x) := by
    have h := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, hT, extChartAt_prod, hr] at h
    rw [hD]
    exact hasFDerivWithinAt_univ.1 h
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E3, L = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ t x) T := ⟨_, rfl⟩
  have hR : IsReebVector α x (L 1) :=
    Eq.mp (congrArg (fun y => IsReebVector α y (L 1 : E3)) hT) (hL ▸ (hφ.2.2 x).2 T)
  have hDR (s : ℝ) (w : E3) : D (s, w) = s • L 1 + flowDifferential φ T x w := by
    rw [← map_smul, smul_eq_mul, mul_one, hD, hL]
    exact mfderiv_prod_eq_add_apply hd (v := (s, w))
  let K : ℝ × E3 → E3 × ℝ := fun p => (Φ p - p.2, A (p.2 - e x))
  obtain ⟨V, hV, hi⟩ : ∃ V ∈ 𝓝 (T, e x), InjOn K V := by
    have hK : ContDiffAt ℝ 1 K (T, e x) := ((h₁.of_le (by simp)).sub contDiffAt_snd).prodMk
      (A.contDiff.contDiffAt.comp _ (contDiffAt_snd.sub contDiffAt_const))
    have hK' : HasFDerivAt K ((D - .snd ℝ ℝ E3).prod (A.comp (.snd ℝ ℝ E3))) (T, e x) :=
      (h₂.sub hasFDerivAt_snd).prodMk (A.hasFDerivAt.comp _ (hasFDerivAt_snd.sub_const (e x)))
    rw [← nhdsWithin_univ]
    refine Manifold.exists_mem_nhdsWithin_injOn_of_injective_fderivWithin convex_univ
      uniqueDiffOn_univ (mem_univ _) hK.contDiffWithinAt ?_
    rw [fderivWithin_univ, hK'.fderiv]
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨s, w⟩ h
    have hw : A w = 0 := congrArg Prod.snd h
    have hs : s • L 1 + flowDifferential φ T x w = w := by
      rw [← hDR]
      exact sub_eq_zero.1 (congrArg Prod.fst h)
    have hP : A (flowDifferential φ T x w) = A w := by
      have h := apply_flowDifferential hα hφ T x w
      rw [hT] at h
      exact h
    have hs₀ : s = 0 := by
      have h := congrArg A hs
      rw [map_add, map_smul, hP, hw, add_zero, show A (L 1) = 1 from hR.1] at h
      simpa using h
    rw [hs₀, zero_smul, zero_add] at hs
    rw [hs₀, hn w hw hs]
    rfl
  have hq : ContinuousAt (fun q : M × ℝ => (q.2, e q.1)) (x, T) :=
    continuousAt_snd.prodMk (ContinuousAt.comp (g := e) (x := (x, T)) (continuousAt_extChartAt x)
      continuousAt_fst)
  filter_upwards [hq.preimage_mem_nhds hV, continuous_fst.continuousAt.preimage_mem_nhds
    (x := (x, T)) (extChartAt_source_mem_nhds (I := 𝓡 3) x)] with q hqV hqe hfix hq₀
  refine e.injOn hqe (mem_extChartAt_source x)
    (congrArg Prod.snd (hi hqV (mem_of_mem_nhds hV) (Prod.ext ?_ ?_)))
  · simp only [K, Φ]
    rw [e.left_inv hqe, hfix, e.left_inv (mem_extChartAt_source x), hT, sub_self, sub_self]
  · simp only [K, sub_self, map_zero]
    exact hq₀

/-- The points near `x` flow to a disc across the flow at `x`, without leaving a given
neighbourhood. -/
theorem eventually_exists_flow (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, ∃ t, φ t y ∈ U ∧
      linearForm (α x) (extChartAt (𝓡 3) x (φ t y) - extChartAt (𝓡 3) x x) = 0 := by
  let e := extChartAt (𝓡 3) x
  let A := linearForm (α x)
  let f : ℝ → M → ℝ := fun t y => A (e (φ t y) - e x)
  have hc : Continuous fun p : ℝ × M => φ p.1 p.2 := hφ.1.continuous
  have h₀ : U ∩ e.source ∈ 𝓝 (φ (0, x).1 (0, x).2) :=
    (hφ.2.1 x).symm ▸ inter_mem hU (extChartAt_source_mem_nhds x)
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.1 (hc.continuousAt.preimage_mem_nhds h₀)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (f t x) = SignType.sign (t - 0) := by
    refine eventually_nhdsWithin_sign_eq_of_deriv_pos ?_ (by simp [f, hφ.2.1])
    have h := ((isMIntegralCurve_field hα (hφ.2.2 x)).isMIntegralCurveAt
      0).eventually_hasDerivAt.self_of_nhds
    simp only [hφ.2.1] at h
    obtain ⟨r, hr⟩ : ∃ r : E3, r = field hα (φ 0 x) := ⟨_, rfl⟩
    have h₁ : IsReebVector α x r := Eq.mp (congrArg (fun y => IsReebVector α y r) (hφ.2.1 x))
      (hr ▸ (existsUnique_isReebVector hα (φ 0 x)).choose_spec.1)
    have h₂ : HasDerivAt (fun t => f t x) (A r) 0 := by
      refine A.hasFDerivAt.comp_hasDerivAt 0 (HasDerivAt.sub_const (e x) ?_)
      rw [hr]
      exact h.congr_deriv (tangentCoordChange_self (mem_extChartAt_source x))
    rw [h₂.deriv, show A r = 1 from h₁.1]
    exact one_pos
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (inter_mem hS hf)
  have hI {t : ℝ} (ht : t ∈ Icc (-(ε / 2)) (ε / 2)) : t ∈ S ∧
      SignType.sign (f t x) = SignType.sign (t - 0) :=
    hεS (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact (abs_le.2 ht).trans_lt (by linarith))
  have hε₁ : ε / 2 ∈ Icc (-(ε / 2)) (ε / 2) := right_mem_Icc.2 (by linarith)
  have hε₂ : -(ε / 2) ∈ Icc (-(ε / 2)) (ε / 2) := left_mem_Icc.2 (by linarith)
  have hf₁ : 0 < f (ε / 2) x := by
    have h := (hI hε₁).2
    rwa [sub_zero, sign_pos (half_pos hε), sign_eq_one_iff] at h
  have hf₂ : f (-(ε / 2)) x < 0 := by
    have h := (hI hε₂).2
    rwa [sub_zero, sign_neg (neg_lt_zero.2 (half_pos hε)), sign_eq_neg_one_iff] at h
  have hfc {t : ℝ} {y : M} (ht : t ∈ Icc (-(ε / 2)) (ε / 2)) (hy : y ∈ V) :
      ContinuousAt (fun p : ℝ × M => f p.1 p.2) (t, y) :=
    A.continuous.continuousAt.comp ((ContinuousAt.comp (g := e) (x := (t, y))
      (continuousAt_extChartAt' (hSV (mk_mem_prod (hI ht).1 hy)).2) hc.continuousAt).sub
        continuousAt_const)
  have hx := mem_of_mem_nhds hV
  filter_upwards [hV, ((hfc hε₂ hx).comp
    (continuousAt_const.prodMk continuousAt_id)).eventually_lt_const hf₂, ((hfc hε₁ hx).comp
    (continuousAt_const.prodMk continuousAt_id)).eventually_const_lt hf₁] with y hy h₁ h₂
  have hcy : ContinuousOn (fun t => f t y) (Icc (-(ε / 2)) (ε / 2)) := fun t ht =>
    (ContinuousAt.comp (f := fun t : ℝ => (t, y)) (x := t) (hfc ht hy)
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc (by linarith) hcy ⟨h₁.le, h₂.le⟩
  exact ⟨t, (hSV (mk_mem_prod (hI ht).1 hy)).1, ht₀⟩

/-- Near a point that comes back after a nondegenerate period, the points that come back after a
time close to the period are on the orbit of the point. -/
theorem eventually_mem_range [T2Space M] (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {x : M}
    {T : ℝ} (hT : φ T x = x)
    (hn : ∀ v : E3, α x (fun _ => v) = 0 → flowDifferential φ T x v = v → v = 0) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, T), φ q.2 q.1 = q.1 → q.1 ∈ range fun t => φ t x := by
  obtain ⟨U, hU, S, hS, hUS⟩ := mem_nhds_prod_iff.1 (eventually_eq_of_flow_eq hα hφ hT hn)
  filter_upwards [(eventually_exists_flow hα hφ hU).prod_nhds hS] with q hq hfix
  obtain ⟨⟨t, htU, ht⟩, hqS⟩ := hq
  have h : φ t q.1 = x := hUS (mk_mem_prod htU hqS)
    (by dsimp only; rw [← flow_add hα hφ, add_comm, flow_add hα hφ, hfix]) ht
  exact ⟨-t, by rw [← h]; dsimp only; rw [← flow_add hα hφ, neg_add_cancel, hφ.2.1]⟩

/-- Every positive number at most `L` has a multiple between `L / 2` and `L`. -/
theorem exists_mul_mem_Icc {T L : ℝ} (hT : 0 < T) (hL : T ≤ L) :
    ∃ k : ℕ, k * T ∈ Icc (L / 2) L := by
  refine ⟨⌊L / T⌋₊, ?_, (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg (hT.le.trans hL) hT.le))⟩
  have h₁ : (1 : ℝ) ≤ ⌊L / T⌋₊ :=
    Nat.one_le_cast.2 (Nat.le_floor (by simpa [one_le_div hT] using hL))
  have h₂ := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (L / T))
  nlinarith

/-- **Finitely many short orbits.**  If the closed Reeb orbits of period below `L'` are
nondegenerate, there are finitely many of period below `L`, for every `L < L'`. -/
theorem _root_.EmbeddedContact.IsNondegenerateBelow.finite_setOf_isReebOrbit [T2Space M]
    [CompactSpace M] (hα : IsContactForm o α) {L L' : ℝ} (hn : IsNondegenerateBelow α L')
    (hLL : L < L') : {C | ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C}.Finite := by
  obtain ⟨φ, hφ, hn⟩ := hn
  have hc : Continuous fun q : M × ℝ => φ q.2 q.1 := hφ.1.continuous.comp continuous_swap
  have hloc (q : M × ℝ) (hq : 0 < q.2) (hqL : q.2 ≤ L) :
      {q' : M × ℝ | φ q'.2 q'.1 = q'.1 → q'.1 ∈ range fun t => φ t q.1} ∈ 𝓝 q := by
    by_cases hf : φ q.2 q.1 = q.1
    · exact eventually_mem_range hα hφ hf fun v h₁ h₂ =>
        hn q.1 q.2 hq (hqL.trans_lt hLL) hf v h₁ h₂
    · filter_upwards [(isClosed_eq hc continuous_fst).isOpen_compl.mem_nhds hf] with q' hq' h
      exact (hq' h).elim
  rcases le_or_gt L 0 with hL | hL
  · refine finite_empty.subset ?_
    rintro _ ⟨γ, T, hγ, hT, -⟩
    exact (hγ.1.trans hT).not_ge hL
  obtain ⟨t, ht, hcover⟩ := (isCompact_univ.prod isCompact_Icc).elim_nhds_subcover _
    fun q (hq : q ∈ (univ ×ˢ Icc (L / 2) L : Set (M × ℝ))) =>
      hloc q ((half_pos hL).trans_le hq.2.1) hq.2.2
  refine (t.finite_toSet.image fun q => range fun s => φ s q.1).subset ?_
  rintro _ ⟨γ, T, hγ, hT, rfl⟩
  have hφγ (s : ℝ) : φ s (γ 0) = γ s :=
    congrFun (trajectory_eq hα hφ (hφ.2.2 (γ 0)) hγ.2.1 (t₀ := 0) (hφ.2.1 _)) s
  obtain ⟨k, hk⟩ := exists_mul_mem_Icc hγ.1 hT.le
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 (hcover (mk_mem_prod (mem_univ (γ 0)) hk))
  obtain ⟨s, hs⟩ : γ 0 ∈ range fun t => φ t q.1 :=
    h ((hφγ _).trans (hγ.2.2.1.nat_mul k).eq)
  refine ⟨q, hq, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u - s, by rw [← hφγ, ← hs]; dsimp only; rw [← flow_add hα hφ, sub_add_cancel]⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u + s, by rw [← hφγ, ← hs]; dsimp only; rw [← flow_add hα hφ]⟩

/-- **Finitely many short orbits.**  A nondegenerate contact form on a closed manifold has finitely
many closed Reeb orbits of period below `L`. -/
theorem finite_setOf_isReebOrbit [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (L : ℝ) :
    {C | ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C}.Finite :=
  (isNondegenerateBelow_of_isNondegenerateReeb hn (L + 1)).finite_setOf_isReebOrbit hα
    (lt_add_one L)

end EmbeddedContact.Flat
