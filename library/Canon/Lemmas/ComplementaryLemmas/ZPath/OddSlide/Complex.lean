/-
The Morse complexes in a handle slide of dimension three.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Signs

/-!
# The Morse complexes of the fibres

In the family of dimension three we choose signs for the Morse complex of each fibre, and count the
trajectories from the saddles to the minima.

## Main results

* `ComplementaryLemmas.ZPath.OddSlide.morseData`: the choices behind the Morse complex.
* `ComplementaryLemmas.ZPath.OddSlide.incidence_zero`, `ComplementaryLemmas.ZPath.OddSlide.incidence_one`: the
  boundary operator.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath

section General

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {ξ : TotalSpace F E → F} {p q : Set (TotalSpace F E)}

theorem descendingManifold_mono (h : p ⊆ q) : descendingManifold ξ p ⊆ descendingManifold ξ q :=
  fun _ ⟨γ, h1, h2, y, hy, h3⟩ ↦ ⟨γ, h1, h2, y, h hy, h3⟩

theorem ascendingManifold_mono (h : p ⊆ q) : ascendingManifold ξ p ⊆ ascendingManifold ξ q :=
  fun _ ⟨γ, h1, h2, y, hy, h3⟩ ↦ ⟨γ, h1, h2, y, h hy, h3⟩

end General

namespace OddSlide

variable {a b : ℝ} {y z : Fin 3 → ℝ}

theorem mem_descendingManifold_singleton : (⟨b, z⟩ : Tot) ∈ descendingManifold ξ {⟨a, y⟩} ↔
    b = a ∧ (⟨b, z⟩ : Tot) ∈ descendingManifold ξ {x | x.2 = y} := by
  constructor
  · intro h
    refine ⟨?_, descendingManifold_mono (q := {x | x.2 = y}) (singleton_subset_iff.2 rfl) h⟩
    obtain ⟨γ, -, -, _, rfl, h3⟩ := h
    exact tendsto_nhds_unique tendsto_const_nhds ((HandleSlide.continuous_proj.tendsto _).comp h3)
  · rintro ⟨rfl, γ, h1, h2, y', rfl, h3⟩
    have e : y'.proj = b := tendsto_nhds_unique ((HandleSlide.continuous_proj.tendsto _).comp h3)
      tendsto_const_nhds
    exact ⟨γ, h1, h2, y', HandleSlide.ext e rfl, h3⟩

theorem mem_ascendingManifold_singleton : (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ {⟨a, y⟩} ↔
    b = a ∧ (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ {x | x.2 = y} := by
  constructor
  · intro h
    refine ⟨?_, ascendingManifold_mono (q := {x | x.2 = y}) (singleton_subset_iff.2 rfl) h⟩
    obtain ⟨γ, -, -, _, rfl, h3⟩ := h
    exact tendsto_nhds_unique tendsto_const_nhds ((HandleSlide.continuous_proj.tendsto _).comp h3)
  · rintro ⟨rfl, γ, h1, h2, y', rfl, h3⟩
    have e : y'.proj = b := tendsto_nhds_unique ((HandleSlide.continuous_proj.tendsto _).comp h3)
      tendsto_const_nhds
    exact ⟨γ, h1, h2, y', HandleSlide.ext e rfl, h3⟩

/-- The equations of the tangent spaces of the descending manifold of `y` in the fibre over `a`. -/
def fibD (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin k → ℝ :=
  (ContinuousLinearMap.pi fun j : Fin k ↦ eqD y (a, w) j) ∘L
    ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)

/-- The equations of the tangent spaces of the ascending manifold of `y` in the fibre over `a`. -/
def fibA (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin k → ℝ :=
  (ContinuousLinearMap.pi fun j : Fin k ↦ eqA y (a, w) j) ∘L
    ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)

theorem hasFDerivAt_fibD (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) (w : Fin 3 → ℝ) :
    HasFDerivAt (fun w ↦ fun j : Fin k ↦ funD y (a, w) j) (fibD a y k w) w :=
  (hasFDerivAt_funD y k (a, w)).comp w (hasFDerivAt_prodMk_right a w)

theorem hasFDerivAt_fibA (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) (w : Fin 3 → ℝ) :
    HasFDerivAt (fun w ↦ fun j : Fin k ↦ funA y (a, w) j) (fibA a y k w) w :=
  (hasFDerivAt_funA y k (a, w)).comp w (hasFDerivAt_prodMk_right a w)

theorem continuous_fibD (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) : Continuous (fibD a y k) :=
  ((continuous_eqD y k).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem continuous_fibA (a : ℝ) (y : Fin 3 → ℝ) (k : ℕ) : Continuous (fibA a y k) :=
  ((continuous_eqA y k).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem isCoorientationAlong_fibD (a : ℝ) (hy : y ∈ crit) :
    IsCoorientationAlong {w | fiberPoint a w ∈ descendingManifold ξ {(⟨a, y⟩ : Tot)}} fun w ↦
      detForm (fibD a y (3 - ind y) w) :=
  isCoorientationAlong_detForm (hasFDerivAt_fibD a y _) (continuous_fibD a y _) fun w hw ↦ by
    have h := descending_spec hy (z := (a, w)) (mem_descendingManifold_singleton.1 hw).2 rfl
    exact ⟨h.1, detForm_ne_zero (v := fun j ↦ normal y j) h.2⟩

theorem isCoorientationAlong_fibA (a : ℝ) (hy : y ∈ crit) :
    IsCoorientationAlong {w | fiberPoint a w ∈ ascendingManifold ξ {(⟨a, y⟩ : Tot)}} fun w ↦
      detForm (fibA a y (ind y) w) :=
  isCoorientationAlong_detForm (hasFDerivAt_fibA a y _) (continuous_fibA a y _) fun w hw ↦ by
    obtain ⟨h, v, hv⟩ :=
      ascending_spec hy (z := (a, w)) (mem_ascendingManifold_singleton.1 hw).2 rfl
    exact ⟨h, detForm_ne_zero (v := v) hv⟩

/-- The critical points in the fibre over `a`. -/
def critOver (a : ℝ) : Finset Tot :=
  ((show crit.Finite by unfold crit; exact toFinite _).image fun w ↦ (⟨a, w⟩ : Tot)).toFinset

theorem mem_critOver {x : Tot} : x ∈ critOver a ↔ ∃ y ∈ crit, (⟨a, y⟩ : Tot) = x := by
  rw [critOver, Set.Finite.mem_toFinset, mem_image]

/-- A level just below a critical point. -/
def level (x : Tot) : ℝ := if x.2 0 = 0 then -1 / 12 else if x.2 1 = 0 then -41 / 102 else -1

theorem f_mk (a x w v : ℝ) : f ⟨a, ![x, w, v]⟩ =
    x ^ 3 / 3 - x ^ 2 / 2 + (1 - 2 * x) * (w ^ 2 / (1 + x ^ 4 * w ^ 4)) + v ^ 2 / 2 := rfl

theorem level_lt {p : Tot} (hp : p ∈ critOver a) :
    level p < f p ∧ ∀ q ∈ critOver a, f q < f p → f q < level p := by
  obtain ⟨y, hy, rfl⟩ := mem_critOver.1 hp
  simp only [mem_critOver, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [crit, mem_insert_iff, mem_singleton_iff] at hy
  simp only [crit, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num [f_mk, level]

theorem detForm_id (v : Fin 3 → Fin 3 → ℝ) :
    detForm (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v = det3 (v 0) (v 1) (v 2) := by
  rw [detForm_apply, Matrix.det_fin_three]
  simp [det3]
  ring

theorem detForm_fibD_two (w : Fin 3 → ℝ) (v : Fin 2 → Fin 3 → ℝ) : detForm (fibD a y 2 w) v =
    eqD y (a, w) 0 (0, v 0) * eqD y (a, w) 1 (0, v 1) -
      eqD y (a, w) 1 (0, v 0) * eqD y (a, w) 0 (0, v 1) :=
  Matrix.det_fin_two _

theorem detForm_fibA_one (w : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) : detForm (fibA a y 1 w) v =
    eqA y (a, w) 0 (0, v 0) :=
  Matrix.det_fin_one _

/-- The coorientations are normalised. -/
theorem normalised_fibres (hy : y ∈ crit) {P : Set Tot} (hP : P ⊆ {x | x.2 = y}) {k l : ℕ}
    (hk : k = 3 - ind y) (hl : l = ind y) (hkl : 3 = k + l) (u : Fin k → Fin 3 → ℝ)
    (v : Fin l → Fin 3 → ℝ)
    (hu : ∀ j, u j ∈ Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint a w ∈ ascendingManifold ξ P} y))
    (hv : ∀ j, v j ∈ Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint a w ∈ descendingManifold ξ P} y))
    (hD : 0 < detForm (fibD a y k y) u) (hA : 0 < detForm (fibA a y l y) v) :
    0 < detForm (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (Fin.append u v ∘ Fin.cast hkl) := by
  have key {s : Set (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → ℝ} {g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
      (hg : HasFDerivAt g g' y) (hs : ∀ w ∈ s, g w = 0) (h0 : g y = 0) {z : Fin 3 → ℝ}
      (hz : z ∈ Submodule.span ℝ (tangentConeAt ℝ s y)) : g' z = 0 :=
    (Submodule.span_le.2 fun z hz ↦ apply_eq_zero_of_mem_tangentCone hg.hasFDerivWithinAt hs h0 hz :
      _ ≤ g'.ker) hz
  simp only [crit, mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | hy
  · obtain rfl : k = 2 := by simpa [ind] using hk
    obtain rfl : l = 1 := by simpa [ind] using hl
    have hu0 (j : Fin 2) : u j 0 = 0 := key (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) _)
      (fun w hw ↦ mem_ascendingManifold_zero.1 (ascendingManifold_mono hP hw)) rfl (hu j)
    rw [detForm_fibD_two] at hD
    rw [detForm_fibA_one] at hA
    rw [detForm_id]
    simp [eqD, eqA, gD', cov_apply, hu0] at hD hA
    change 0 < det3 (u 0) (u 1) (v 0)
    simp [det3, hu0]
    nlinarith [mul_pos (sub_pos.2 hD) hA]
  · obtain rfl : k = 2 := by simpa [ind] using hk
    obtain rfl : l = 1 := by simpa [ind] using hl
    have hu0 (j : Fin 2) : eqA ![1, 0, 0] (a, ![1, 0, 0]) 0 (0, u j) = 0 :=
      key (hasFDerivAt_pi'.1 (hasFDerivAt_fibA a ![1, 0, 0] 1 _) 0)
        (fun w hw ↦ congrFun (ascending_spec (by simp [crit]) (z := (a, w))
          (ascendingManifold_mono hP hw) hl).1 0) (by norm_num [funA, gA]) (hu j)
    have hv0 : v 0 0 = 0 := key ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) _).sub_const 1)
      (fun w hw ↦ sub_eq_zero.2
        (mem_descendingManifold_one.1 (descendingManifold_mono hP hw)).1) (by simp) (hv 0)
    have hv2 : v 0 2 = 0 := key (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) _)
      (fun w hw ↦ (mem_descendingManifold_one.1 (descendingManifold_mono hP hw)).2.2)
      rfl (hv 0)
    rw [detForm_fibD_two] at hD
    rw [detForm_fibA_one] at hA
    rw [detForm_id]
    simp [eqD, eqA, gA', cov_apply, hv0] at hD hA hu0
    change 0 < det3 (u 0) (u 1) (v 0)
    simp [det3, hv0, hv2]
    nlinarith [mul_pos (sub_pos.2 hD) (neg_pos.2 hA)]
  · have hy1 : y 1 ≠ 0 := by rcases hy with rfl | rfl <;> simp
    have hy0 : y 0 ≠ 0 := by rcases hy with rfl | rfl <;> simp
    obtain rfl : k = 3 := by simpa [ind, hy1] using hk
    obtain rfl : l = 0 := by simpa [ind, hy1] using hl
    refine hD.trans_eq ?_
    rw [detForm_id, detForm_apply, Matrix.det_fin_three]
    simp [fibD, eqD, hy0, hy1, cov_apply]
    change _ = det3 (u 0) (u 1) (u 2)
    simp [det3]
    ring

theorem ker_eq_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} {L : V →L[ℝ] Fin k → ℝ} {e : Fin k → V} (he : detForm L e ≠ 0)
    (hk : k + 1 = Module.finrank ℝ V) {n : V} (hn : n ≠ 0) (hL : L n = 0) :
    Submodule.span ℝ {n} = L.ker := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (singleton_subset_iff.2 hL)) ?_
  have h1 := Submodule.finrank_add_eq_of_isCompl (isCompl_of_detForm he)
  rw [finrank_span_eq_card (LinearIndependent.of_comp L.toLinearMap
    (linearIndependent_of_detForm he)), Fintype.card_fin] at h1
  rw [finrank_span_singleton hn]
  omega

theorem neg_mem_tangentCone {P : Set Tot} (h : (⟨a, z⟩ : Tot) ∈ descendingManifold ξ P) :
    -ξ ⟨a, z⟩ ∈ tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ P} z := by
  obtain ⟨γ, h1, rfl, y, hy, h3⟩ := h
  exact mem_tangentCone_of_hasDerivAt (h1 0) (Filter.Eventually.of_forall fun r ↦
    ⟨fun t ↦ γ (t + r), fun t ↦ (h1 (t + r)).comp_add_const t r, by simp; rfl, y, hy,
      h3.comp (tendsto_atBot_add_const_right _ r tendsto_id)⟩)

/-- The tangent space of the descending manifold of a saddle is spanned by the field. -/
theorem span_fibD (hy : y ∈ crit) (hz : (⟨a, z⟩ : Tot) ∈ descendingManifold ξ {(⟨a, y⟩ : Tot)})
    (h0 : -ξ ⟨a, z⟩ ≠ 0) {k : ℕ} (hk : k = 3 - ind y) (hk2 : k = 2) :
    Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint a w ∈ descendingManifold ξ {(⟨a, y⟩ : Tot)}} z) = (fibD a y k z).ker ∧
    fibD a y k z (-ξ ⟨a, z⟩) = 0 := by
  have hD {w : Fin 3 → ℝ} (hw : fiberPoint a w ∈ descendingManifold ξ {(⟨a, y⟩ : Tot)}) :=
    descending_spec hy (z := (a, w)) (mem_descendingManifold_singleton.1 hw).2 hk
  have hn := neg_mem_tangentCone hz
  have hL : fibD a y k z (-ξ ⟨a, z⟩) = 0 := apply_eq_zero_of_mem_tangentCone
    (hasFDerivAt_fibD a y k z).hasFDerivWithinAt (fun w hw ↦ (hD hw).1) (hD hz).1 hn
  refine ⟨le_antisymm (Submodule.span_le.2 fun v hv ↦ apply_eq_zero_of_mem_tangentCone
    (hasFDerivAt_fibD a y k z).hasFDerivWithinAt (fun w hw ↦ (hD hw).1) (hD hz).1 hv)
      fun v hv ↦ ?_, hL⟩
  have := ker_eq_span (L := fibD a y k z) (e := fun j ↦ normal y j) (hD hz).2.ne'
    (by rw [hk2]; simp) h0 hL
  exact Submodule.span_mono (singleton_subset_iff.2 hn) (this.ge hv)

/-- The ascending manifold of a minimum has dimension three. -/
theorem span_fibA {e : ℝ} (he : e = 1 ∨ e = -1) (hs : 0 < 1 - z 0 ^ 2 * z 1 ^ 2)
    (hx : z 0 ∈ Ioc 0 1) (hz : (⟨a, z⟩ : Tot) ∈ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)}) :
    Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint a w ∈ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)}} z) = ⊤ := by
  let U := {w : Fin 3 → ℝ | 0 < w 0 ∧ 0 < 1 - w 0 ^ 2 * w 1 ^ 2 ∧
    0 < e * (6 * w 0 * w 1 + a * (1 - w 0) * (1 + 2 * w 0) * (1 - w 0 ^ 2 * w 1 ^ 2))}
  have hU : IsOpen U := by
    refine IsOpen.and ?_ (IsOpen.and ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  have hzU : z ∈ U := ⟨hx.1, hs,
    (mem_ascendingManifold_min' he hs hx).1 (mem_ascendingManifold_singleton.1 hz).2⟩
  have key (v : Fin 3 → ℝ) (hv : v 0 ≤ 0) : v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint a w ∈ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)}} z) := by
    have hc : ∀ᶠ r in 𝓝 (0 : ℝ), z + r • v ∈ U :=
      (show Continuous fun r : ℝ ↦ z + r • v by fun_prop).continuousAt.eventually_mem
        (hU.mem_nhds (by simpa using hzU))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hc
    have hm := mem_tangentConeAt_of_segment_subset (x := z) (y := z + (δ / 2) • v)
      (s := {w | fiberPoint a w ∈ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)}}) (by
        rw [segment_eq_image']
        rintro _ ⟨θ, hθ, rfl⟩
        have h1 := h (y := θ * (δ / 2)) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hθ.1; positivity)]
          nlinarith [hθ.2])
        simp only [add_sub_cancel_left, smul_smul]
        refine mem_ascendingManifold_singleton.2 ⟨rfl, (mem_ascendingManifold_min' he h1.2.1
          ⟨h1.1, ?_⟩).2 h1.2.2⟩
        change z 0 + θ * (δ / 2) * v 0 ≤ 1
        have := hθ.1
        nlinarith [hx.2, mul_nonneg (mul_nonneg hθ.1 (half_pos hδ).le) (neg_nonneg.2 hv)])
    rw [add_sub_cancel_left] at hm
    have := Submodule.smul_mem _ (δ / 2)⁻¹ (Submodule.subset_span (R := ℝ) hm)
    rwa [smul_smul, inv_mul_cancel₀ (half_pos hδ).ne', one_smul] at this
  refine eq_top_iff.2 fun v _ ↦ ?_
  rcases le_total (v 0) 0 with hv | hv
  · exact key v hv
  · exact neg_neg v ▸ neg_mem (key (-v) (neg_nonpos.2 hv))

theorem eq_half (hz : (⟨a, z⟩ : Tot) ∈ descendingManifold ξ (locus 0 0))
    (hf : f ⟨a, z⟩ = -1 / 12) : z 0 = 1 / 2 := by
  obtain ⟨-, hx, -, h2⟩ := mem_descendingManifold_zero.1 hz
  change z 0 ^ 3 / 3 - z 0 ^ 2 / 2 + (1 - 2 * z 0) * (z 1 ^ 2 / (1 + z 0 ^ 4 * z 1 ^ 4)) +
    z 2 ^ 2 / 2 = -1 / 12 at hf
  have hr : 0 ≤ z 1 ^ 2 / (1 + z 0 ^ 4 * z 1 ^ 4) := by positivity
  have h : (1 - 2 * z 0) * ((1 + 2 * (z 0 * (1 - z 0))) / 12 +
      z 1 ^ 2 / (1 + z 0 ^ 4 * z 1 ^ 4)) = 0 := by
    rw [h2] at hf
    linear_combination hf
  have h0 := hx.1
  have h1 := sub_pos.2 hx.2
  have := (mul_eq_zero.1 h).resolve_right (by positivity)
  linarith

theorem sq_eq (hz : (⟨a, z⟩ : Tot) ∈ descendingManifold ξ (locus 1 0))
    (hf : f ⟨a, z⟩ = -41 / 102) : z 1 ^ 2 = 1 / 4 := by
  obtain ⟨h0, h1, h2⟩ := mem_descendingManifold_one.1 hz
  change z 0 ^ 3 / 3 - z 0 ^ 2 / 2 + (1 - 2 * z 0) * (z 1 ^ 2 / (1 + z 0 ^ 4 * z 1 ^ 4)) +
    z 2 ^ 2 / 2 = -41 / 102 at hf
  rw [h0, h2] at hf
  have hd : 1 + z 1 ^ 4 ≠ 0 := by positivity
  have h : (z 1 ^ 2 - 4) * (z 1 ^ 2 - 1 / 4) = 0 := by
    have := div_mul_cancel₀ (z 1 ^ 2) hd
    simp only [one_pow, one_mul] at hf
    linear_combination 17 / 4 * this + 17 / 4 * (1 + z 1 ^ 4) * hf
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by linarith))

theorem neg_ξ_one (h0 : z 0 = 1) (h1 : z 1 ^ 2 = 1 / 4) : (-ξ (⟨a, z⟩ : Tot)) 1 = 3 / 5 * z 1 := by
  change - -wdot a (z 0) (z 1) = _
  rw [h0, wdot, show z 1 ^ 3 = z 1 ^ 2 * z 1 by ring, h1]
  norm_num
  ring

/-- Where a trajectory from a saddle to a minimum crosses the level below the saddle. -/
theorem trajectory_spec {p q b : Tot} (hp : p ∈ critOver a) (hq : q ∈ critOver a)
    (hi : morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) (trivializationCoord q) + 1)
    (hb : b ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {level p}) {k l : ℕ}
    (hk : k = 3 - ind p.2) (hl : l = ind q.2) :
    Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ {p}}
      (trivializationCoord b)) = (fibD a p.2 k b.2).ker ∧
    Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint a w ∈ ascendingManifold ξ {q}}
      (trivializationCoord b)) = (fibA a q.2 l b.2).ker ∧
    0 < detForm (fibD a p.2 k b.2) (fun j ↦ normal p.2 j) ∧ k = 2 ∧ l = 0 ∧ -ξ b ≠ 0 ∧
    fibD a p.2 k b.2 (-ξ b) = 0 := by
  obtain ⟨y, hy, rfl⟩ := mem_critOver.1 hp
  obtain ⟨y', hy', rfl⟩ := mem_critOver.1 hq
  obtain ⟨b, z⟩ := b
  obtain ⟨⟨hD, hA⟩, hf⟩ := hb
  obtain rfl := (mem_descendingManifold_singleton.1 hD).1
  replace hi : ind y = ind y' + 1 :=
    (morseIndex_fiberRep b hy).symm.trans (hi.trans (congrArg (· + 1) (morseIndex_fiberRep b hy')))
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ y' = ![1, e, 0] := by
    rcases crit_cases hy' with ⟨-, h⟩ | ⟨e, he, rfl⟩
    · rw [h, ind] at hi
      split_ifs at hi
      exact absurd hi (by norm_num)
    · exact ⟨e, sq_eq_one_iff.1 he, rfl⟩
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hi0 : ind ![1, e, 0] = 0 := by simp [ind, he0]
  rw [hi0] at hi
  obtain rfl : k = 2 := by simpa [hi] using hk
  obtain rfl : l = 0 := hl.trans hi0
  have hA' : (fibA b ![1, e, 0] 0 z).ker = ⊤ := eq_top_iff.2 fun v _ ↦ Subsingleton.elim _ _
  have hn : 0 < 1 - z 0 ^ 2 * z 1 ^ 2 ∧ z 0 ∈ Ioc 0 1 ∧ -ξ (⟨b, z⟩ : Tot) ≠ 0 := by
    have hD := (mem_descendingManifold_singleton.1 hD).2
    rcases crit_cases hy with ⟨rfl | rfl, -⟩ | ⟨e, he, rfl⟩
    · have h0 := eq_half hD (hf.trans (by simp [level]))
      refine ⟨(mem_descendingManifold_zero.1 hD).1, by norm_num [h0], fun h ↦ ?_⟩
      have := congrFun h 0
      norm_num [ξ, h0] at this
    · have h1 := sq_eq hD (hf.trans (by simp [level]))
      have h0 := (mem_descendingManifold_one.1 hD).1
      refine ⟨by norm_num [h0, h1], by norm_num [h0], fun h ↦ ?_⟩
      have := congrFun h 1
      rw [neg_ξ_one h0 h1] at this
      have h2 : z 1 = 0 := by simpa using this
      rw [h2] at h1
      norm_num at h1
    · have : e ≠ 0 := by rintro rfl; norm_num at he
      simp [ind, this] at hi
  obtain ⟨h1, h2⟩ := span_fibD hy hD hn.2.2 hk rfl
  exact ⟨h1, hA' ▸ span_fibA he hn.1 hn.2.1 hA,
    (descending_spec hy (z := (b, z)) (mem_descendingManifold_singleton.1 hD).2 hk).2, rfl, rfl,
    hn.2.2, h2⟩

theorem detForm_id_ne_zero : detForm (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ≠ 0 := fun h ↦ by
  have := detForm_id ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  rw [h] at this
  simp [det3] at this

theorem finrank_fibre : 3 = Module.finrank ℝ (Fin 3 → ℝ) := by simp

/-- The orientation `dx ∧ dw ∧ dv` of a fibre. -/
def or3 : Orientation ℝ (Fin 3 → ℝ) (Fin (Module.finrank ℝ (Fin 3 → ℝ))) :=
  orient (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) finrank_fibre detForm_id_ne_zero

theorem detForm_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ℕ} (hl : l = 0)
    (M : V →L[ℝ] Fin l → ℝ) (v : Fin l → V) : 0 < detForm M v := by
  subst hl
  rw [detForm_apply, Matrix.det_isEmpty]
  exact one_pos

theorem sub_ind_add (y : Fin 3 → ℝ) : 3 - ind y + ind y = 3 := by
  rw [ind]
  split_ifs <;> rfl

/-- The choices behind the Morse complex of the fibre over `a`. -/
def morseData (a : ℝ) : MorseComplexData f ξ a where
  crit := critOver a
  mem_crit := fun x ↦ by
    rw [mem_critOver, mem_fiberwiseCriticalSet_iff]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨rfl, hy⟩, fun ⟨h1, h2⟩ ↦ ⟨x.2, h2, HandleSlide.ext h1.symm rfl⟩⟩
  level := level
  level_lt := fun _ ↦ level_lt
  orientation := or3
  codimD := fun p ↦ 3 - ind p.2
  codimA := fun p ↦ ind p.2
  codim_add := fun p _ ↦ by
    rw [← finrank_fibre]
    exact sub_ind_add p.2
  coD := fun p w ↦ detForm (fibD a p.2 (3 - ind p.2) w)
  coA := fun p w ↦ detForm (fibA a p.2 (ind p.2) w)
  isCoorientationD := fun p hp ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_critOver.1 hp
    exact isCoorientationAlong_fibD a hy
  isCoorientationA := fun p hp ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_critOver.1 hp
    exact isCoorientationAlong_fibA a hy
  normalised := fun p hp u v hu hv hD hA ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_critOver.1 hp
    rw [← sign_eq_one_iff, or3, sign_orient, sign_eq_one_iff]
    exact normalised_fibres hy (singleton_subset_iff.2 rfl) rfl rfl (sub_ind_add y).symm u v hu hv
      hD hA
  coorientation := fun p hp q hq hi b hb ↦
    have e := trajectory_spec hp hq hi hb rfl rfl
    have : IsEmpty (Fin (ind q.2)) := by
      rw [e.2.2.2.2.1]
      infer_instance
    trajectoryCoorientation (fun j ↦ normal p.2 j) isEmptyElim hb.1 e.1 e.2.1 e.2.2.1
      (detForm_pos e.2.2.2.2.1 _ _) (fun _ ↦ Subsingleton.elim _ _) isEmptyElim
      (by rw [← finrank_fibre, e.2.2.2.1, e.2.2.2.2.1]) e.2.2.2.2.2.1 e.2.2.2.2.2.2
      (Subsingleton.elim _ _)

/-- The sign of a trajectory from a saddle to a minimum. -/
theorem sign_eq {p q b : Tot} (hp : p ∈ critOver a) (hq : q ∈ critOver a)
    (hi : morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) (trivializationCoord q) + 1)
    (hb : b ∈ descendingManifold ξ {p} ∩ ascendingManifold ξ {q} ∩ f ⁻¹' {level p}) :
    (morseData a).sign p q b =
      SignType.sign (det3 (-ξ b) (normal p.2 0) (normal p.2 1)) := by
  have e := trajectory_spec hp hq hi hb rfl rfl
  have key {k l : ℕ} (hk : k = 2) (hl : l = 0) (n : Fin 3 → ℝ) (u : ℕ → Fin 3 → ℝ)
      (v : Fin l → Fin 3 → ℝ) (h : 3 = 1 + (k + l)) :
      Fin.append (fun _ : Fin 1 ↦ n) (Fin.append (fun j : Fin k ↦ u j) v) ∘ Fin.cast h =
        ![n, u 0, u 1] := by
    subst hk hl
    funext i
    fin_cases i <;> rfl
  rw [MorseComplexData.sign, dif_pos ⟨hp, hq, hi, hb⟩, TrajectoryCoorientation.sign]
  refine congrArg (fun x : SignType ↦ (x : ℤ)) ?_
  exact (sign_orient finrank_fibre detForm_id_ne_zero _).trans (congrArg SignType.sign
    ((congrArg (detForm _) (key e.2.2.2.1 e.2.2.2.2.1 (-ξ b) (normal p.2) _
      (by rw [e.2.2.2.1, e.2.2.2.2.1]))).trans (detForm_id _)))

theorem morseIndex_eq_add {y : Fin 3 → ℝ} (hy : y ∈ crit) (hi : ind y = 1) {e : ℝ}
    (he : e = 1 ∨ e = -1) : morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) y =
      morseIndex 𝓘(ℝ, Fin 3 → ℝ) (fiberRep f a) ![1, e, 0] + 1 := by
  rw [morseIndex_fiberRep a hy, morseIndex_fiberRep a, hi]
  · rcases he with rfl | rfl <;> simp [ind]
  · rcases he with rfl | rfl <;> simp [crit]

theorem mem_inter {y' : Fin 3 → ℝ} {c : ℝ} :
    (⟨b, z⟩ : Tot) ∈ descendingManifold ξ {(⟨a, y⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨a, y'⟩ : Tot)} ∩ f ⁻¹' {c} ↔ b = a ∧
      (⟨b, z⟩ : Tot) ∈ descendingManifold ξ {x | x.2 = y} ∧
      (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ {x | x.2 = y'} ∧ f ⟨b, z⟩ = c := by
  rw [mem_inter_iff, mem_inter_iff, mem_descendingManifold_singleton,
    mem_ascendingManifold_singleton]
  exact ⟨fun h ↦ ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2⟩, fun h ↦ ⟨⟨⟨h.1, h.2.1⟩, h.1, h.2.2.1⟩, h.2.2.2⟩⟩

theorem inter_one {e : ℝ} (he : e = 1 ∨ e = -1) :
    descendingManifold ξ {(⟨a, ![1, 0, 0]⟩ : Tot)} ∩ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)} ∩
      f ⁻¹' {level ⟨a, ![1, 0, 0]⟩} = {⟨a, ![1, e / 2, 0]⟩} := by
  have hl : level ⟨a, ![1, 0, 0]⟩ = -41 / 102 := by simp [level]
  rw [hl]
  ext ⟨b, z⟩
  rw [mem_inter, mem_singleton_iff]
  constructor
  · rintro ⟨rfl, hD, hA, hf⟩
    have h1 := sq_eq hD hf
    obtain ⟨h0, -, h2⟩ := mem_descendingManifold_one.1 hD
    have := (mem_ascendingManifold_min' he (by norm_num [h0, h1]) (by norm_num [h0])).1 hA
    rw [h0, sub_self, mul_zero, zero_mul, zero_mul, add_zero] at this
    have he2 : e ^ 2 = 1 := sq_eq_one_iff.2 he
    have h3 : (z 1 - e / 2) * (z 1 + e / 2) = 0 := by linear_combination h1 - he2 / 4
    have h4 : z 1 - e / 2 = 0 := (mul_eq_zero.1 h3).resolve_right fun h ↦ by nlinarith
    exact congrArg (TotalSpace.mk b) (funext (forall_three.2 ⟨h0, sub_eq_zero.1 h4, h2⟩))
  · intro h
    obtain rfl : b = a := congrArg TotalSpace.proj h
    obtain rfl : z = ![1, e / 2, 0] := TotalSpace.mk_inj.1 h
    refine ⟨rfl, mem_descendingManifold_one.2 ⟨rfl, ?_, rfl⟩,
      (mem_ascendingManifold_min' he ?_ ?_).2 ?_, ?_⟩
    · rcases he with rfl | rfl <;> norm_num
    · rcases he with rfl | rfl <;> norm_num
    · norm_num
    · rcases he with rfl | rfl <;> norm_num
    · rcases he with rfl | rfl <;> norm_num [f_mk]

/-- The trajectories from `(1, 0, 0)` to a minimum. -/
theorem incidence_one {e : ℝ} (he : e = 1 ∨ e = -1) :
    (morseData a).incidence ⟨a, ![1, 0, 0]⟩ ⟨a, ![1, e, 0]⟩ = if 0 < e then -1 else 1 := by
  have hp : (⟨a, ![1, 0, 0]⟩ : Tot) ∈ critOver a := mem_critOver.2 ⟨_, by simp [crit], rfl⟩
  have hq : (⟨a, ![1, e, 0]⟩ : Tot) ∈ critOver a :=
    mem_critOver.2 ⟨_, by rcases he with rfl | rfl <;> simp [crit], rfl⟩
  change ∑ᶠ b ∈ descendingManifold ξ {(⟨a, ![1, 0, 0]⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)} ∩ f ⁻¹' {level ⟨a, ![1, 0, 0]⟩},
        (morseData a).sign _ _ b = _
  rw [inter_one he, finsum_mem_singleton, sign_eq hp hq
    (morseIndex_eq_add (y := ![1, 0, 0]) (by simp [crit]) (by simp [ind]) he)
    (by rw [inter_one he]; rfl)]
  have h1 : (-ξ (⟨a, ![1, e / 2, 0]⟩ : Tot)) 1 = 3 / 5 * (e / 2) := neg_ξ_one rfl (by
    rcases he with rfl | rfl <;> norm_num)
  have h2 : det3 (-ξ (⟨a, ![1, e / 2, 0]⟩ : Tot)) ![1, 0, 0] ![0, 0, 1] = -(3 / 5 * (e / 2)) := by
    rw [det3, h1]
    simp
  have hn : normal ![1, 0, 0] 0 = ![1, 0, 0] ∧ normal ![1, 0, 0] 1 = ![0, 0, 1] := by simp [normal]
  change ((SignType.sign (det3 _ (normal ![1, 0, 0] 0) (normal ![1, 0, 0] 1)) : SignType) : ℤ) = _
  rw [hn.1, hn.2, h2]
  rcases he with rfl | rfl <;> norm_num

theorem inter_zero {e : ℝ} (he : e = 1 ∨ e = -1) :
    descendingManifold ξ {(⟨a, ![0, 0, 0]⟩ : Tot)} ∩ ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)} ∩
      f ⁻¹' {level ⟨a, ![0, 0, 0]⟩} =
        if 0 < e * a then {⟨a, ![1 / 2, wOf (1 / 2) (a / 3), 0]⟩} else ∅ := by
  have hl : level ⟨a, ![0, 0, 0]⟩ = -1 / 12 := by simp [level]
  have hw := wOf_eq (1 / 2) (a / 3)
  have key {z : Fin 3 → ℝ} : (⟨a, z⟩ : Tot) ∈ descendingManifold ξ {x | x.2 = ![0, 0, 0]} ∧
      f ⟨a, z⟩ = -1 / 12 ↔ z = ![1 / 2, wOf (1 / 2) (a / 3), 0] := by
    refine ⟨fun ⟨hD, hf⟩ ↦ ?_, ?_⟩
    · have h0 := eq_half hD hf
      obtain ⟨hs, -, h, h2⟩ := mem_descendingManifold_zero.1 hD
      rw [h0] at hs h
      refine funext (forall_three.2 ⟨h0, ?_, h2⟩)
      rw [← wOf_unique hs]
      congr 1
      rw [div_eq_iff hs.ne']
      linear_combination h / 3
    · rintro rfl
      refine ⟨mem_descendingManifold_zero.2 ⟨hw.1, by norm_num, ?_, rfl⟩, ?_⟩
      · have := (div_eq_iff hw.1.ne').1 hw.2
        change 6 * (1 - 1 / 2) * wOf (1 / 2) (a / 3) =
          a * (1 / 2) * (3 - 2 * (1 / 2)) * (1 - (1 / 2) ^ 2 * wOf (1 / 2) (a / 3) ^ 2)
        linear_combination 3 * this
      · rw [f_mk]
        norm_num
  have hA : (⟨a, ![1 / 2, wOf (1 / 2) (a / 3), 0]⟩ : Tot) ∈ ascendingManifold ξ
      {x | x.2 = ![1, e, 0]} ↔ 0 < e * a := by
    refine (mem_ascendingManifold_min' he hw.1 (by norm_num)).trans ?_
    have := (div_eq_iff hw.1.ne').1 hw.2
    have h : e * (6 * (1 / 2) * wOf (1 / 2) (a / 3) + a * (1 - 1 / 2) * (1 + 2 * (1 / 2)) *
        (1 - (1 / 2) ^ 2 * wOf (1 / 2) (a / 3) ^ 2)) =
        2 * (1 - (1 / 2) ^ 2 * wOf (1 / 2) (a / 3) ^ 2) * (e * a) := by
      linear_combination 3 * e * this
    exact (iff_of_eq (congrArg (0 < ·) h)).trans (mul_pos_iff_of_pos_left (mul_pos two_pos hw.1))
  ext ⟨b, z⟩
  rw [mem_inter, hl]
  constructor
  · rintro ⟨rfl, hD, hA', hf⟩
    obtain rfl := key.1 ⟨hD, hf⟩
    rw [if_pos (hA.1 hA')]
    rfl
  · intro h
    split_ifs at h with h0
    · obtain rfl : b = a := congrArg TotalSpace.proj h
      obtain rfl : z = ![1 / 2, wOf (1 / 2) (b / 3), 0] := TotalSpace.mk_inj.1 h
      exact ⟨rfl, (key.2 rfl).1, hA.2 h0, (key.2 rfl).2⟩
    · exact absurd h (notMem_empty _)

/-- The trajectories from `(0, 0, 0)` to a minimum. -/
theorem incidence_zero {e : ℝ} (he : e = 1 ∨ e = -1) :
    (morseData a).incidence ⟨a, ![0, 0, 0]⟩ ⟨a, ![1, e, 0]⟩ = if 0 < e * a then 1 else 0 := by
  have hp : (⟨a, ![0, 0, 0]⟩ : Tot) ∈ critOver a := mem_critOver.2 ⟨_, by simp [crit], rfl⟩
  have hq : (⟨a, ![1, e, 0]⟩ : Tot) ∈ critOver a :=
    mem_critOver.2 ⟨_, by rcases he with rfl | rfl <;> simp [crit], rfl⟩
  change ∑ᶠ b ∈ descendingManifold ξ {(⟨a, ![0, 0, 0]⟩ : Tot)} ∩
      ascendingManifold ξ {(⟨a, ![1, e, 0]⟩ : Tot)} ∩ f ⁻¹' {level ⟨a, ![0, 0, 0]⟩},
        (morseData a).sign _ _ b = _
  have hS := inter_zero (a := a) he
  split_ifs at hS ⊢ with h
  · rw [hS, finsum_mem_singleton, sign_eq hp hq
      (morseIndex_eq_add (y := ![0, 0, 0]) (by simp [crit]) (by simp [ind]) he) (by rw [hS]; rfl)]
    have hn : normal ![0, 0, 0] 0 = ![0, 1, 0] ∧ normal ![0, 0, 0] 1 = ![0, 0, 1] := by
      simp [normal]
    change ((SignType.sign (det3 _ (normal ![0, 0, 0] 0) (normal ![0, 0, 0] 1)) : SignType) : ℤ) = _
    rw [hn.1, hn.2, sign_pos]
    · rfl
    · simp [det3, ξ]
      norm_num
  · rw [hS, finsum_mem_empty]

end OddSlide

end ComplementaryLemmas.ZPath
