/-
The translations of the strip act freely and properly on the non-constant maps of the disk.
-/
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Translations act freely and properly on non-constant maps of the disk

The real numbers act on the maps of the closed unit disk through the automorphisms that fix `±i`.
On any invariant set of non-constant continuous maps into a Hausdorff space, with the topology of
uniform convergence, this action is free and proper, whatever equation the maps satisfy.

## Main results

* `FloerAnalysis.eq_zero_of_comp_diskShift_eq`: only `0` fixes a non-constant map.
* `FloerAnalysis.isProperMap_comp_diskShift`: `(τ, u) ↦ (u ∘ τ, u)` is proper.
-/

open Filter Metric Topology
open scoped Topology

namespace FloerAnalysis

open HeegaardFloer

noncomputable section

/-- The parameter `-tanh (π τ / 2)` of the automorphism of the disk that is the translation by `τ`
in the coordinates of the strip. -/
def shiftParam (τ : ℝ) : ℝ := -Real.tanh (Real.pi * τ / 2)

/-- The parameter of a translation has absolute value less than one. -/
theorem abs_shiftParam_lt (τ : ℝ) : |shiftParam τ| < 1 := by
  rw [shiftParam, abs_neg]
  exact Real.abs_tanh_lt_one _

/-- The translation by `τ` as a map of the closed unit disk into itself. -/
def diskShift (τ : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  diskTranslation (shiftParam τ) (abs_shiftParam_lt τ)

/-- The parameter of a translation depends continuously on it. -/
theorem continuous_shiftParam : Continuous shiftParam := by
  simp only [funext fun τ => show shiftParam τ = -(Real.sinh (Real.pi * τ / 2) /
    Real.cosh (Real.pi * τ / 2)) by rw [shiftParam, Real.tanh_eq_sinh_div_cosh]]
  exact (Continuous.div (by fun_prop) (by fun_prop) fun τ => (Real.cosh_pos _).ne').neg

/-- The translation by `-(2/π) artanh c` has the parameter `c`. -/
theorem shiftParam_artanh {c : ℝ} (hc : |c| < 1) :
    shiftParam (-(2 / Real.pi) * Real.artanh c) = c := by
  have h : Real.pi * (-(2 / Real.pi) * Real.artanh c) / 2 = -Real.artanh c := by
    field_simp
  rw [shiftParam, h, Real.tanh_neg, neg_neg, Real.tanh_artanh (abs_lt.1 hc)]

/-- The translation is recovered from its parameter by the inverse hyperbolic tangent. -/
theorem artanh_shiftParam (τ : ℝ) :
    -(2 / Real.pi) * Real.artanh (shiftParam τ) = τ := by
  rw [shiftParam, ← Real.tanh_neg, Real.artanh_tanh]
  field_simp

/-- Adding translations composes the maps of the disk. -/
theorem diskShift_add (τ σ : ℝ) : diskShift (τ + σ) = (diskShift τ).comp (diskShift σ) := by
  ext z : 1
  have key : shiftParam (τ + σ) =
      (shiftParam τ + shiftParam σ) / (1 + shiftParam τ * shiftParam σ) := by
    simp only [shiftParam]
    rw [show Real.pi * (τ + σ) / 2 = Real.pi * τ / 2 + Real.pi * σ / 2 by ring,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_add, Real.cosh_add]
    have h1 := Real.cosh_pos (Real.pi * τ / 2)
    have h2 := Real.cosh_pos (Real.pi * σ / 2)
    field_simp
    ring
  rw [ContinuousMap.comp_apply, diskShift, diskShift, diskShift, diskTranslation_comp]
  congr 1
  ext w : 1
  exact Subtype.ext (by simp [key])

/-- The translation by `0` is the identity. -/
theorem diskShift_zero : diskShift 0 = ContinuousMap.id _ := by
  ext z : 1
  refine Subtype.ext ?_
  simp [diskShift, shiftParam, diskTranslationFun_zero]

/-- The translations depend continuously on the number, uniformly on the disk. -/
theorem continuous_diskShift : Continuous diskShift := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
  change Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => diskTranslationFun (shiftParam p.1) p.2
  unfold diskTranslationFun
  have := continuous_shiftParam
  exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
    one_add_I_mul_ne_zero (abs_shiftParam_lt p.1) (mem_closedBall_zero_iff.1 p.2.2)

variable {X : Type*} [TopologicalSpace X]

/-- The translated map depends continuously on the number and on the map. -/
theorem continuous_comp_diskShift :
    Continuous fun p : ℝ × C(closedBall (0 : ℂ) 1, X) => p.2.comp (diskShift p.1) :=
  ContinuousMap.continuous_comp'.comp
    ((continuous_diskShift.comp continuous_fst).prodMk continuous_snd)

/-- A parameter tending to `a = ±1` sends every point of the disk other than `±i` to `-a i`. -/
theorem tendsto_diskTranslation {ι : Type*} {l : Filter ι} {c : ι → ℝ} (hc : ∀ i, |c i| < 1)
    {a : ℝ} (ha : a = 1 ∨ a = -1) (hl : Tendsto c l (𝓝 a)) (z : closedBall (0 : ℂ) 1)
    (hz : (z : ℂ) ≠ Complex.I) (hz' : (z : ℂ) ≠ -Complex.I) :
    Tendsto (fun i => diskTranslation (c i) (hc i) z) l
      (𝓝 ⟨-(a * Complex.I), by rcases ha with rfl | rfl <;> simp⟩) := by
  rw [tendsto_subtype_rng]
  simp only [coe_diskTranslation]
  have hden : (1 : ℂ) + Complex.I * a * z ≠ 0 := by
    intro h
    rcases ha with rfl | rfl
    · exact hz (by push_cast at h; linear_combination (-Complex.I) * h + (z : ℂ) * Complex.I_mul_I)
    · exact hz' (by push_cast at h; linear_combination Complex.I * h + (z : ℂ) * Complex.I_mul_I)
  have hf : ContinuousAt (fun r : ℝ => diskTranslationFun r z) a := by
    unfold diskTranslationFun
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hv : diskTranslationFun a z = -(a * Complex.I) := by
    rw [diskTranslationFun, div_eq_iff hden]
    rcases ha with rfl | rfl <;> push_cast <;> linear_combination (z : ℂ) * Complex.I_mul_I
  exact hv ▸ hf.tendsto.comp hl

/-- A map that is constant off `±i` is constant. -/
theorem const_of_forall_ne {v : C(closedBall (0 : ℂ) 1, X)} [T2Space X] {b : X}
    (h : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ Complex.I → (z : ℂ) ≠ -Complex.I → v z = b) :
    ∀ z, v z = b := by
  intro z
  have hw : Tendsto (fun r : ℝ => (r : ℂ) * (z : ℂ)) (𝓝[<] 1) (𝓝 z) := by
    have : Continuous fun r : ℝ => (r : ℂ) * (z : ℂ) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r : ℂ) * z‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with r h1 h0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Set.mem_Ioi.1 h0)]
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 z.2) (Set.mem_Ioi.1 h0).le
    linarith [Set.mem_Iio.1 h1]
  refine tendsto_nhds_unique (f := fun r : ℝ =>
    v ⟨if ‖(r : ℂ) * z‖ ≤ 1 then (r : ℂ) * z else z, by
      rw [mem_closedBall_zero_iff]
      split_ifs with hr
      · exact hr
      · exact mem_closedBall_zero_iff.1 z.2⟩) (l := 𝓝[<] (1 : ℝ)) ?_ ?_
  · refine (v.continuous.tendsto z).comp (tendsto_subtype_rng.2 (hw.congr' ?_))
    filter_upwards [hmem] with r hr
    exact (if_pos hr.le).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with r hr
    refine (h _ ?_ ?_).symm <;>
    · simp only [hr.le, if_true]
      intro he
      rw [he] at hr
      simp at hr

/-- If maps `u i` tend uniformly to `u₀` and parameters to `±1`, a limit of the composites is
constant. -/
theorem eq_const_of_tendsto_comp [T2Space X] {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ}
    (hc : ∀ i, |c i| < 1) {a : ℝ} (ha : a = 1 ∨ a = -1) (hl : Tendsto c l (𝓝 a))
    {u : ι → C(closedBall (0 : ℂ) 1, X)} {u₀ v : C(closedBall (0 : ℂ) 1, X)}
    (hu : Tendsto u l (𝓝 u₀))
    (hv : Tendsto (fun i => (u i).comp (diskTranslation (c i) (hc i))) l (𝓝 v)) :
    ∀ z z', v z = v z' := by
  have hb := const_of_forall_ne (v := v)
    (b := u₀ ⟨-(a * Complex.I), by rcases ha with rfl | rfl <;> simp⟩) fun z hz hz' => by
    refine tendsto_nhds_unique (((continuous_eval_const z).tendsto v).comp hv) ?_
    exact (continuous_eval.tendsto (u₀, _)).comp
      (hu.prodMk_nhds (tendsto_diskTranslation hc ha hl z hz hz'))
  intro z z'
  rw [hb z, hb z']

/-- A non-constant map is fixed by no translation but the trivial one. -/
theorem eq_zero_of_comp_diskShift_eq [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∃ z z', u z ≠ u z') {τ : ℝ} (h : u.comp (diskShift τ) = u) : τ = 0 := by
  by_contra hτ
  wlog hpos : 0 < τ generalizing τ
  · refine this (τ := -τ) ?_ (neg_ne_zero.2 hτ) (by linarith [lt_of_le_of_ne (not_lt.1 hpos) hτ])
    conv_lhs => rw [← h, ContinuousMap.comp_assoc, ← diskShift_add, add_neg_cancel, diskShift_zero,
      ContinuousMap.comp_id]
  have hn : ∀ n : ℕ, u.comp (diskShift (n * τ)) = u := by
    intro n
    induction n with
    | zero => simp [diskShift_zero]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * τ = τ + n * τ by push_cast; ring, diskShift_add,
        ← ContinuousMap.comp_assoc, h, ih]
  have hbd : ∀ n : ℕ, shiftParam (n * τ) ∈ Set.Icc (-1 : ℝ) 1 := fun n =>
    abs_le.1 (abs_shiftParam_lt _).le
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbd
  have hinj : a = 1 ∨ a = -1 := by
    by_contra hne
    rw [not_or] at hne
    have ha' : a ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 (Ne.symm hne.2), lt_of_le_of_ne ha.2 hne.1⟩
    have hb : ∀ᶠ n in atTop, ((φ n : ℕ) : ℝ) * τ ≤
        max (-(2 / Real.pi) * Real.artanh ((a - 1) / 2)) 0 + 0 := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds (show (a - 1) / 2 < a by linarith [ha'.1]))]
        with n hn
      have hm := Real.artanh_le_artanh (x := (a - 1) / 2) (by linarith [ha'.1])
        (abs_lt.1 (abs_shiftParam_lt _)).2 hn.le
      have hτn := artanh_shiftParam ((φ n : ℕ) * τ)
      have hp : 0 < 2 / Real.pi := by positivity
      have := le_max_left (-(2 / Real.pi) * Real.artanh ((a - 1) / 2)) 0
      nlinarith
    have hdiv : Tendsto (fun n => ((φ n : ℕ) : ℝ) * τ) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const hpos
    obtain ⟨n, h1, h2⟩ := ((hdiv.eventually_gt_atTop _).and hb).exists
    exact absurd h2 (not_le.2 h1)
  obtain ⟨z, z', hzz⟩ := hu
  refine hzz (eq_const_of_tendsto_comp (fun n => abs_shiftParam_lt _) hinj hlim
    (u := fun _ => u) (u₀ := u) (v := u) tendsto_const_nhds ?_ z z')
  exact tendsto_const_nhds.congr fun n => (hn (φ n)).symm

/-- An invariant set of non-constant maps has no isolated point. -/
theorem not_isolated_of_comp_diskShift_mem [T2Space X] {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hinv : ∀ τ, ∀ u ∈ M, u.comp (diskShift τ) ∈ M) {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ M)
    (hne : ∃ z z', u z ≠ u z') : ¬ ∀ᶠ v in 𝓝[M] u, v = u := by
  intro h
  have hc : Tendsto (fun τ : ℝ => u.comp (diskShift τ)) (𝓝[≠] 0) (𝓝[M] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => hinv τ u hu⟩
    have hcont : Continuous fun τ : ℝ => u.comp (diskShift τ) :=
      continuous_comp_diskShift.comp (continuous_id.prodMk continuous_const)
    simpa [diskShift_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨τ, hτ, hτ0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  exact hτ0 (eq_zero_of_comp_diskShift_eq hne hτ)

/-- On an invariant set `M` of non-constant maps the map `(τ, u) ↦ (u ∘ τ, u)` is proper. -/
theorem isProperMap_comp_diskShift [T2Space X] {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hM : ∀ u ∈ M, ∃ z z', u z ≠ u z') (hinv : ∀ τ, ∀ u ∈ M, u.comp (diskShift τ) ∈ M) :
    IsProperMap fun p : ℝ × M =>
      ((⟨(p.2 : C(closedBall (0 : ℂ) 1, X)).comp (diskShift p.1), hinv p.1 _ p.2.2⟩ : M), p.2) := by
  have hcont : Continuous fun p : ℝ × M =>
      ((⟨(p.2 : C(closedBall (0 : ℂ) 1, X)).comp (diskShift p.1), hinv p.1 _ p.2.2⟩ : M), p.2) := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    exact continuous_comp_diskShift.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine isProperMap_iff_ultrafilter.2 ⟨hcont, fun U q hq => ?_⟩
  obtain ⟨h1, h2⟩ := (Prod.tendsto_iff _ _).1 hq
  simp only at h1 h2
  rw [tendsto_subtype_rng] at h1
  let f : ℝ × M → ℝ := fun p => shiftParam p.1
  obtain ⟨a, ha, hUa⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (-1 : ℝ) 1) (U.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact univ_mem' fun p => abs_le.1 (abs_shiftParam_lt p.1).le)
  rw [Ultrafilter.coe_map] at hUa
  have hca : Tendsto (fun p : ℝ × M => shiftParam p.1) U (𝓝 a) := hUa
  by_cases hend : a = 1 ∨ a = -1
  · obtain ⟨z, z', hzz⟩ := hM _ q.1.2
    exact absurd (eq_const_of_tendsto_comp (fun p : ℝ × M => abs_shiftParam_lt p.1) hend hca
      (tendsto_subtype_rng.1 h2) h1 z z') hzz
  · rw [not_or] at hend
    have ha' : a ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 (Ne.symm hend.2), lt_of_le_of_ne ha.2 hend.1⟩
    have hτ : Tendsto (fun p : ℝ × M => p.1) U (𝓝 (-(2 / Real.pi) * Real.artanh a)) := by
      have hA : ContinuousAt (fun c => -(2 / Real.pi) * Real.artanh c) a := by
        refine continuousAt_const.mul ?_
        unfold Real.artanh
        have hd : 0 < (1 + a) / (1 - a) := div_pos (by linarith [ha'.1]) (by linarith [ha'.2])
        refine ContinuousAt.log (Real.continuous_sqrt.continuousAt.comp ?_)
          (Real.sqrt_pos.2 hd).ne'
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [ha'.2])
      exact (hA.tendsto.comp hca).congr fun p => artanh_shiftParam p.1
    have hU : (U : Filter (ℝ × M)) ≤ 𝓝 (-(2 / Real.pi) * Real.artanh a, q.2) := by
      simpa [Filter.Tendsto] using hτ.prodMk_nhds h2
    exact ⟨_, tendsto_nhds_unique ((hcont.tendsto _).mono_left hU) hq, hU⟩

end

end FloerAnalysis
