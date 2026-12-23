/-
Boxes about a linear rest point of a flow along which a height increases.
-/
import Canon.Lemmas.SingularHomology.EulerFlowDescent
import Canon.Other.Proofs.Lemmas.Topology.Flow.Attractor

/-!
# Boxes at a rest point of a flow with a height

A height increases along a flow and `p` is a linear rest point.  On the expanded factor the height
is above `f p` and on the contracted one below.  So small boxes can be chosen out of which the
expanded factor leaves for good, upwards, while the points of their sides over the contracted
sphere are below.

## Main definitions

* `Sutured.EndFlow.IsExit ψ f R m`: on the rim of radius `R` of the expanded factor the height is
  at least `m`.
* `Sutured.EndFlow.IsBox ψ f R m r s`: the properties of the radii `r` and `s` used for a level.

## Main results

* `Sutured.EndFlow.exists_isExit`: a rim in a given neighbourhood, above the level.
* `Sutured.EndFlow.exists_isBox`: radii inside a rim.
* `Sutured.EndFlow.IsBox.mem_core_or_exit`: an orbit in the core stays there or passes its rim.
-/

open Set Filter Topology Metric
open Canon.FlowAttractor

noncomputable section

namespace Sutured.EndFlow

variable {X : Type} [TopologicalSpace X] {φ : Flow ℝ X} {p : X} {f : X → ℝ}
  {Eu Es : Type} [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] (ψ : LinearRestPoint φ p Eu Es)

/-- The flow backwards in a linear rest point expands the contracted factor. -/
theorem map_neg_flow {a : Eu} {b : Es} {t : ℝ} (ht : 0 ≤ t) (ha : ‖a‖ ≤ ψ.radius)
    (hb : ‖b‖ * Real.exp t ≤ ψ.radius) :
    φ (-t) (ψ.toFun (a, b)) = ψ.toFun (Real.exp (-t) • a, Real.exp t • b) := by
  have h := ψ.map_flow (Real.exp (-t) • a) (Real.exp t • b) t ht (by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm (Real.exp (-t)), mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact ha) (by rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]; exact hb)
  rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, neg_add_cancel,
    Real.exp_zero, one_smul, one_smul] at h
  rw [← h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]

/-- On the rim of radius `R` of the expanded factor, which is in the linear range, the height is
at least `m`, and in the box of that radius the height is above the level on the expanded factor
and below it on the contracted one, off the rest point. -/
structure IsExit (f : X → ℝ) (R m : ℝ) : Prop where
  pos : 0 < R
  le_radius : R ≤ ψ.radius
  lt_bound : f p < m
  above : ∀ a : Eu, ‖a‖ ≤ R → a ≠ 0 → f p < f (ψ.toFun (a, 0))
  below : ∀ b : Es, ‖b‖ ≤ R → b ≠ 0 → f (ψ.toFun (0, b)) < f p
  bound_le : ∀ a : Eu, ‖a‖ = R → m ≤ f (ψ.toFun (a, 0))

/-- Radii of a box for the level of the rest point, inside a rim of radius `R`: the closed box of
radius `r` is below the height `m`, from its rim an orbit of the expanded factor either stays
between the two rims or is at least as high as `m`, and the part of the box over the contracted
sphere of radius `r` with expanded coordinate up to `s` is below the level. -/
structure IsBox (f : X → ℝ) (R m r s : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  le_radius : r ≤ ψ.radius
  pos' : 0 < s
  le : s ≤ r
  lt_bound : ∀ z ∈ ψ.toFun '' (closedBall 0 r ×ˢ closedBall 0 r), f z < m
  rim_above : ∀ a : Eu, ‖a‖ = r → f p < f (ψ.toFun (a, 0))
  rim_leaves : ∀ a : Eu, ‖a‖ = r → ∀ t, 0 ≤ t → m ≤ f (φ t (ψ.toFun (a, 0))) ∨
    ∃ a' : Eu, r ≤ ‖a'‖ ∧ ‖a'‖ ≤ R ∧ φ t (ψ.toFun (a, 0)) = ψ.toFun (a', 0)
  side_below : ∀ a : Eu, ∀ b : Es, ‖a‖ ≤ s → ‖b‖ = r → f (ψ.toFun (a, b)) < f p

variable {ψ}

/-- An orbit that starts in the core stays there or passes its rim. -/
theorem IsBox.mem_core_or_exit {R m r s : ℝ} (h : IsBox ψ f R m r s) {a : Eu} (ha : ‖a‖ < r) {t : ℝ}
    (ht : 0 ≤ t) :
    (∃ a' : Eu, ‖a'‖ < r ∧ φ t (ψ.toFun (a, 0)) = ψ.toFun (a', 0)) ∨
      ∃ a' : Eu, ∃ t' : ℝ, 0 ≤ t' ∧ ‖a'‖ = r ∧
        φ t (ψ.toFun (a, 0)) = φ t' (ψ.toFun (a', 0)) := by
  have hlin : ∀ u, 0 ≤ u → ‖a‖ * Real.exp u ≤ r →
      φ u (ψ.toFun (a, 0)) = ψ.toFun (Real.exp u • a, 0) := fun u hu hle => by
    simpa using ψ.map_flow a 0 u hu (hle.trans h.le_radius) (by simp [ψ.radius_pos.le])
  have hn : ∀ u : ℝ, ‖Real.exp u • a‖ = ‖a‖ * Real.exp u := fun u => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
  rcases lt_or_ge (‖a‖ * Real.exp t) r with hlt | hge
  · exact .inl ⟨_, (hn t).trans_lt hlt, hlin t ht hlt.le⟩
  obtain ⟨u, hu, hua⟩ := intermediate_value_Icc ht
    (f := fun u => ‖a‖ * Real.exp u) (by fun_prop)
    (show r ∈ Icc (‖a‖ * Real.exp 0) (‖a‖ * Real.exp t) from ⟨by simpa using ha.le, hge⟩)
  exact .inr ⟨_, t - u, sub_nonneg.2 hu.2, (hn u).trans hua,
    by rw [← hlin u hu.1 hua.le, ← φ.map_add, sub_add_cancel]⟩

variable (ψ) [FiniteDimensional ℝ Eu] [FiniteDimensional ℝ Es]

omit [FiniteDimensional ℝ Es] in
/-- In a neighbourhood without another fixed point there is a rim above the level. -/
theorem exists_isExit (hf : Continuous f) (hφ : φ.Increases f) {U : Set X} (hU : U ∈ 𝓝 p)
    (hfix : ∀ z ∈ U, (∀ t, φ t z = z) → z = p) :
    ∃ R m, IsExit ψ f R m ∧ ψ.toFun '' (closedBall 0 R ×ˢ closedBall 0 R) ⊆ U := by
  have := FiniteDimensional.proper ℝ Eu
  have hcψ := ψ.isOpenEmbedding.continuous
  obtain ⟨R, hR, hRle, hRU⟩ := ψ.exists_box_subset hU
  have hmoves : ∀ a : Eu, ∀ b : Es, ‖a‖ ≤ R → ‖b‖ ≤ R → (a, b) ≠ 0 →
      StrictMono fun t => f (φ t (ψ.toFun (a, b))) := fun a b ha hb' hne =>
    (hφ _).resolve_left fun hfx => hne <| ψ.isOpenEmbedding.injective <| by
      rw [hfix _ (hRU ⟨(a, b), ⟨mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 hb'⟩, rfl⟩)
        hfx, ψ.map_zero]
  have habove : ∀ a : Eu, ‖a‖ ≤ R → a ≠ 0 → f p < f (ψ.toFun (a, 0)) := by
    intro a ha hne
    have hlim : Tendsto (fun t : ℝ => f (φ (-t) (ψ.toFun (a, 0)))) atTop (𝓝 (f p)) := by
      have h1 : Tendsto (fun t : ℝ => f (ψ.toFun (Real.exp (-t) • a, 0))) atTop
          (𝓝 (f (ψ.toFun ((0 : ℝ) • a, 0)))) :=
        ((hf.comp hcψ).tendsto _).comp
          ((Real.tendsto_exp_neg_atTop_nhds_zero.smul_const a).prodMk_nhds tendsto_const_nhds)
      rw [zero_smul, Prod.mk_zero_zero, ψ.map_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
      show f (ψ.toFun (Real.exp (-t) • a, 0)) = f (φ (-t) (ψ.toFun (a, 0)))
      rw [map_neg_flow ψ ht (ha.trans hRle) (by simp [ψ.radius_pos.le]), smul_zero]
    have hm := hmoves a 0 ha (by simp [hR.le]) (by simp [hne])
    have h1 : f (φ (-1) (ψ.toFun (a, 0))) < f (ψ.toFun (a, 0)) := by
      simpa using hm (show (-1 : ℝ) < 0 by norm_num)
    exact (le_of_tendsto hlim ((eventually_ge_atTop 1).mono fun t ht =>
      hm.monotone (neg_le_neg ht))).trans_lt h1
  have hbelow : ∀ b : Es, ‖b‖ ≤ R → b ≠ 0 → f (ψ.toFun (0, b)) < f p := by
    intro b' hb' hne
    have hlim : Tendsto (fun t : ℝ => f (φ t (ψ.toFun (0, b')))) atTop (𝓝 (f p)) := by
      have h1 : Tendsto (fun t : ℝ => f (ψ.toFun (0, Real.exp (-t) • b'))) atTop
          (𝓝 (f (ψ.toFun (0, (0 : ℝ) • b')))) :=
        ((hf.comp hcψ).tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const b'))
      rw [zero_smul, Prod.mk_zero_zero, ψ.map_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
      show f (ψ.toFun (0, Real.exp (-t) • b')) = f (φ t (ψ.toFun (0, b')))
      rw [ψ.map_flow 0 b' t ht (by simp [ψ.radius_pos.le]) (hb'.trans hRle), smul_zero]
    have hm := hmoves 0 b' (by simp [hR.le]) hb' (by simp [hne])
    have h1 : f (ψ.toFun (0, b')) < f (φ 1 (ψ.toFun (0, b'))) := by
      simpa using hm (zero_lt_one (α := ℝ))
    exact h1.trans_le (ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun t ht =>
      hm.monotone ht))
  obtain ⟨m, hm, hmle⟩ := (isCompact_sphere (0 : Eu) R).exists_forall_le'
    (f := fun a => f (ψ.toFun (a, 0))) (by fun_prop) (a := f p) fun a ha => by
      rw [mem_sphere_zero_iff_norm] at ha
      exact habove a ha.le fun h => by simp [h] at ha; linarith
  exact ⟨R, m, ⟨hR, hRle, hm, habove, hbelow, fun a ha =>
    hmle a (mem_sphere_zero_iff_norm.2 ha)⟩, hRU⟩

omit [FiniteDimensional ℝ Eu] in
/-- Inside a rim above the level there is a box, below any height above the level that is not
above the rim. -/
theorem exists_isBox (hf : Continuous f) (hφ : φ.Increases f) {R m m' : ℝ}
    (h : IsExit ψ f R m) (hm' : f p < m') (hle : m' ≤ m) : ∃ r s, IsBox ψ f R m' r s := by
  have := FiniteDimensional.proper ℝ Es
  have hcψ := ψ.isOpenEmbedding.continuous
  obtain ⟨r₁, hr₁, -, hr₁U⟩ := ψ.exists_box_subset
    ((isOpen_lt hf continuous_const).mem_nhds (show f p < m' from hm'))
  set r := min r₁ (R / 2)
  have hrpos : 0 < r := lt_min hr₁ (half_pos h.pos)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self h.pos)
  have hside : ∀ᶠ a in 𝓝 (0 : Eu), ∀ b' ∈ sphere (0 : Es) r, f (ψ.toFun (a, b')) < f p :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun b' hb' => by
      rw [mem_sphere_zero_iff_norm] at hb'
      exact (hf.comp hcψ).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (h.below b' (hb'.le.trans hrR.le) fun h0 => by
          simp [h0] at hb'; linarith))
  obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hside
  refine ⟨r, min s r, ⟨hrpos, hrR, hrR.le.trans h.le_radius, lt_min hs hrpos, min_le_right _ _,
    fun z hz => hr₁U (image_mono (Set.prod_mono (closedBall_subset_closedBall (min_le_left _ _))
      (closedBall_subset_closedBall (min_le_left _ _))) hz),
    fun a ha => h.above a (ha.le.trans hrR.le) fun h0 => by simp [h0] at ha; linarith,
    fun a ha t ht => ?_, fun a b' ha hb' => hsub (mem_closedBall_zero_iff.2
      (ha.trans (min_le_left _ _))) b' (mem_sphere_zero_iff_norm.2 hb')⟩⟩
  have hlin : ∀ u, 0 ≤ u → r * Real.exp u ≤ R →
      φ u (ψ.toFun (a, 0)) = ψ.toFun (Real.exp u • a, 0) := fun u hu hu' => by
    simpa using ψ.map_flow a 0 u hu (by rw [ha]; exact hu'.trans h.le_radius)
      (by simp [ψ.radius_pos.le])
  have hn : ∀ u : ℝ, ‖Real.exp u • a‖ = r * Real.exp u := fun u => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, ha, mul_comm]
  rcases le_or_gt (r * Real.exp t) R with hle' | hlt
  · exact .inr ⟨_, (hn t).ge.trans' (le_mul_of_one_le_right hrpos.le (Real.one_le_exp ht)),
      (hn t).trans_le hle', hlin t ht hle'⟩
  · obtain ⟨u, hu, hua⟩ := intermediate_value_Icc ht
      (f := fun u => r * Real.exp u) (by fun_prop)
      (show R ∈ Icc (r * Real.exp 0) (r * Real.exp t) from ⟨by simpa using hrR.le, hlt.le⟩)
    have h1 : m ≤ f (φ u (ψ.toFun (a, 0))) := by
      rw [hlin u hu.1 hua.le]
      exact h.bound_le _ ((hn u).trans hua)
    exact .inl (hle.trans (h1.trans (hφ.monotone _ hu.2)))

end Sutured.EndFlow

end
