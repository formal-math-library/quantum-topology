/-
Germs of changes of coordinates that keep the projections forgetting the first coordinates.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Triangular germs

A change of coordinates of `ℝⁿ` is triangular if its `i`-th component depends only on the
coordinates from the `i`-th on; its diagonal partial derivatives are positive. Two such charts at
a point differ by a germ at the origin of the same kind.

* `ComplementaryLemmas.SingularityIndex.IsUpper`: upper triangular linear equivalences with positive
  diagonal.
* `ComplementaryLemmas.SingularityIndex.eventually_level`: near the centre of a triangular chart, two
  points have the same last coordinates exactly if their images have, and the chart keeps the order
  of the next coordinate.
* `ComplementaryLemmas.SingularityIndex.IsTriangularGerm`: triangular germs, with their inverses and the
  comparison of two charts.
-/

open Set Filter
open scoped Topology ContDiff

namespace ComplementaryLemmas.SingularityIndex

variable {n : ℕ}

/-- An upper triangular linear equivalence of `ℝⁿ` with positive diagonal. -/
def IsUpper (D : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ i, 0 < D (Pi.single i 1) i ∧ ∀ j, i < j → D (Pi.single i 1) j = 0

namespace IsUpper

variable {D : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}

theorem apply_eq (D : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) (j : Fin n) :
    D v j = ∑ k, v k * D (Pi.single k 1) j := by
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [Finset.sum_apply]

/-- If the coordinates of `v` after the `i`-th vanish, those of its image vanish too, and the
`i`-th coordinate is multiplied by the `i`-th diagonal entry. -/
theorem apply_level (hD : IsUpper D) {v : Fin n → ℝ} {i : Fin n} (hv : ∀ j, i < j → v j = 0) :
    (∀ j, i < j → D v j = 0) ∧ D v i = v i * D (Pi.single i 1) i := by
  constructor
  · intro j hj
    rw [apply_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases le_or_gt k i with hk | hk
    · rw [(hD k).2 j (hk.trans_lt hj), mul_zero]
    · rw [hv k hk, zero_mul]
  · rw [apply_eq]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
    rcases hk.lt_or_gt with h | h
    · rw [(hD k).2 i h, mul_zero]
    · rw [hv k h, zero_mul]

theorem symm (hD : IsUpper D) : IsUpper D.symm := by
  intro i
  -- the coordinates of the preimage of the `i`-th basis vector after the `i`-th vanish
  have hv : ∀ j, i < j → D.symm (Pi.single i 1) j = 0 := by
    intro j
    induction j using WellFoundedGT.induction with
    | _ j ih =>
      intro hj
      have h := (hD.apply_level (v := D.symm (Pi.single i 1)) (i := j)
        fun k hk => ih k hk (hj.trans hk)).2
      rw [D.apply_symm_apply, Pi.single_eq_of_ne hj.ne'] at h
      exact (mul_eq_zero.1 h.symm).resolve_right (hD j).1.ne'
  refine ⟨?_, hv⟩
  have h := (hD.apply_level hv).2
  rw [D.apply_symm_apply, Pi.single_eq_same] at h
  exact pos_of_mul_pos_left (h ▸ one_pos) (hD i).1.le

theorem trans (hD : IsUpper D) {D' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)} (hD' : IsUpper D') :
    IsUpper (D.trans D') := by
  intro i
  have h := hD'.apply_level (v := D (Pi.single i 1)) (i := i) (hD i).2
  refine ⟨?_, h.1⟩
  rw [ContinuousLinearEquiv.trans_apply, h.2]
  exact mul_pos (hD i).1 (hD' i).1

end IsUpper

/-- Near the centre `b` of a triangular chart, two points have the same coordinates after the
`i`-th exactly if their images have, and then the chart keeps the order of the `i`-th
coordinate. -/
theorem eventually_level {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ}
    {D : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (hψ : HasStrictFDerivAt ψ (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b) (hD : IsUpper D)
    (htri : ∀ (i : Fin n) (y y' : Fin n → ℝ), (∀ j, i ≤ j → y j = y' j) → ψ y i = ψ y' i) :
    ∀ᶠ q in 𝓝 (b, b), ∀ i,
      ((∀ j, i < j → q.1 j = q.2 j) ↔ ∀ j, i < j → ψ q.1 j = ψ q.2 j) ∧
      ((∀ j, i < j → q.1 j = q.2 j) → (q.1 i < q.2 i ↔ ψ q.1 i < ψ q.2 i)) := by
  -- the chart keeps the order of the first coordinate in which two points differ from above
  have h1 : ∀ᶠ q in 𝓝 (b, b), ∀ i, (∀ j, i < j → q.1 j = q.2 j) →
      (q.1 i < q.2 i ↔ ψ q.1 i < ψ q.2 i) := by
    refine eventually_all.2 fun i => ?_
    let T : (Fin n → ℝ) → Fin n → ℝ := fun y j => if j < i then b j else y j
    have hT : Continuous T := continuous_pi fun j => by
      by_cases hj : j < i
      · simpa [T, hj] using continuous_const
      · simpa [T, hj] using continuous_apply j
    have hTb : T b = b := by ext j; simp [T]
    have hTT : Tendsto (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (T q.1, T q.2)) (𝓝 (b, b))
        (𝓝 (b, b)) := by
      have hc : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => (T q.1, T q.2) := by fun_prop
      simpa [hTb] using hc.tendsto (b, b)
    have hpos := (hD i).1
    filter_upwards [hTT.eventually (hψ.isLittleO.def (half_pos hpos))] with q hq hj
    have hd : T q.1 - T q.2 = (q.1 i - q.2 i) • (Pi.single i 1 : Fin n → ℝ) := by
      ext j
      rcases lt_trichotomy j i with h | rfl | h
      · simp [T, h, h.ne]
      · simp [T]
      · simp [T, h.not_gt, hj j h, h.ne']
    have hψT : ∀ y, ψ (T y) i = ψ y i := fun y =>
      htri i _ _ fun j hij => by simp [T, hij.not_gt]
    have h2 : |ψ q.1 i - ψ q.2 i - (q.1 i - q.2 i) * D (Pi.single i 1) i| ≤
        D (Pi.single i 1) i / 2 * |q.1 i - q.2 i| := by
      have h3 := (norm_le_pi_norm _ i).trans hq
      rw [hd] at h3
      simpa [hψT, norm_smul, Pi.norm_single, Real.norm_eq_abs] using h3
    have h4 := abs_le.1 h2
    constructor
    · intro h
      rw [abs_of_neg (by linarith)] at h4
      nlinarith [h4.2]
    · intro h
      by_contra hn
      rw [not_lt] at hn
      rw [abs_of_nonneg (by linarith)] at h4
      nlinarith [h4.1]
  have h2 : ∀ᶠ q in 𝓝 (b, b), ∀ i, (∀ j, i < j → q.2 j = q.1 j) →
      (q.2 i < q.1 i ↔ ψ q.2 i < ψ q.1 i) := by
    have hs : Tendsto (Prod.swap : (Fin n → ℝ) × (Fin n → ℝ) → _) (𝓝 (b, b)) (𝓝 (b, b)) :=
      continuous_swap.tendsto' _ _ rfl
    exact hs.eventually h1
  filter_upwards [h1, h2] with q hq hq' i
  refine ⟨⟨fun h j hj => htri j _ _ fun k hk => h k (hj.trans_le hk), fun h j => ?_⟩, hq i⟩
  induction j using WellFoundedGT.induction with
  | _ j ih =>
    intro hj
    have hk : ∀ k, j < k → q.1 k = q.2 k := fun k hk => ih k hk (hj.trans hk)
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact ((hq' j fun k hk' => (hk k hk').symm).1 hlt).ne' (h j hj)
    · exact ((hq j hk).1 hlt).ne (h j hj)

/-- Two charts with the same centre, both vanishing there, differ by a germ at the origin. -/
theorem exists_germ {ψ ψ' : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ}
    {D D' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (hψ : HasStrictFDerivAt ψ (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b) (h0 : ψ b = 0)
    (hψ' : HasStrictFDerivAt ψ' (D' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b) (h0' : ψ' b = 0) :
    ∃ χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), 0 ∈ χ.source ∧ χ 0 = 0 ∧
      HasFDerivAt χ (D.symm.trans D' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) 0 ∧
      (∀ P : (Fin n → ℝ) → (Fin n → ℝ) → Prop, (∀ᶠ y in 𝓝 b, P (ψ y) (ψ' y)) →
        ∀ᶠ z in 𝓝 0, P z (χ z)) ∧
      ∀ P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop,
        (∀ᶠ q in 𝓝 (b, b), P (ψ q.1) (ψ q.2) (ψ' q.1) (ψ' q.2)) →
          ∀ᶠ q in 𝓝 ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)), P q.1 q.2 (χ q.1) (χ q.2) := by
  let Ψ := hψ.toOpenPartialHomeomorph ψ
  let Ψ' := hψ'.toOpenPartialHomeomorph ψ'
  have hb : b ∈ Ψ.source := hψ.mem_toOpenPartialHomeomorph_source
  have hb' : b ∈ Ψ'.source := hψ'.mem_toOpenPartialHomeomorph_source
  have hΨ : ∀ y, Ψ y = ψ y := fun _ => rfl
  have hΨ' : ∀ y, Ψ' y = ψ' y := fun _ => rfl
  have ht : 0 ∈ Ψ.target := by simpa [hΨ, h0] using Ψ.map_source hb
  have hs0 : Ψ.symm 0 = b := by
    have := Ψ.left_inv hb
    rwa [hΨ, h0] at this
  have hs : Tendsto Ψ.symm (𝓝 0) (𝓝 b) := by
    simpa [hs0] using (Ψ.continuousAt_symm ht).tendsto
  refine ⟨Ψ.symm.trans Ψ', ?_, ?_, ?_, fun P hP => ?_, fun P hP => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ht, by simpa [hs0] using hb'⟩
  · simp [hs0, hΨ', h0']
  · have h1 : HasFDerivAt Ψ.symm (D.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) 0 :=
      Ψ.hasFDerivAt_symm ht (by rw [hs0]; exact hψ.hasFDerivAt)
    exact HasFDerivAt.comp (0 : Fin n → ℝ) (by rw [hs0]; exact hψ'.hasFDerivAt) h1
  · filter_upwards [hs.eventually hP, Ψ.open_target.mem_nhds ht] with z hz hz'
    rwa [← hΨ, Ψ.right_inv hz'] at hz
  · have hss : Tendsto (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (Ψ.symm q.1, Ψ.symm q.2))
        (𝓝 (0, 0)) (𝓝 (b, b)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (hs.comp tendsto_fst).prodMk (hs.comp tendsto_snd)
    have hst : ∀ᶠ q in 𝓝 ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)),
        q.1 ∈ Ψ.target ∧ q.2 ∈ Ψ.target := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (Ψ.open_target.mem_nhds ht) (Ψ.open_target.mem_nhds ht)
    filter_upwards [hss.eventually hP, hst] with q hq hqs
    rwa [← hΨ, ← hΨ, Ψ.right_inv hqs.1, Ψ.right_inv hqs.2] at hq

/-- A germ at the origin of a triangular change of coordinates: it fixes the origin, has there an
upper triangular derivative with positive diagonal, and two points near the origin have the same
coordinates after the `i`-th exactly if their images have, the order of the `i`-th coordinate
being kept then. -/
structure IsTriangularGerm (χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) : Prop where
  mem_source : 0 ∈ χ.source
  map_zero : χ 0 = 0
  hasFDerivAt : ∃ A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
    HasFDerivAt χ (A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) 0 ∧ IsUpper A
  level : ∀ᶠ q in 𝓝 ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)), ∀ i,
    ((∀ j, i < j → q.1 j = q.2 j) ↔ ∀ j, i < j → χ q.1 j = χ q.2 j) ∧
    ((∀ j, i < j → q.1 j = q.2 j) → (q.1 i < q.2 i ↔ χ q.1 i < χ q.2 i))

namespace IsTriangularGerm

variable {χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}

theorem symm_zero (h : IsTriangularGerm χ) : χ.symm 0 = 0 := by
  have := χ.left_inv h.mem_source
  rwa [h.map_zero] at this

theorem mem_target (h : IsTriangularGerm χ) : 0 ∈ χ.target := by
  simpa [h.map_zero] using χ.map_source h.mem_source

theorem tendsto (h : IsTriangularGerm χ) : Tendsto χ (𝓝 0) (𝓝 0) := by
  simpa [h.map_zero] using (χ.continuousAt h.mem_source).tendsto

theorem tendsto_symm (h : IsTriangularGerm χ) : Tendsto χ.symm (𝓝 0) (𝓝 0) := by
  simpa [h.symm_zero] using (χ.continuousAt_symm h.mem_target).tendsto

theorem symm (h : IsTriangularGerm χ) : IsTriangularGerm χ.symm := by
  obtain ⟨A, hA, hA'⟩ := h.hasFDerivAt
  refine ⟨h.mem_target, h.symm_zero, ⟨A.symm, ?_, hA'.symm⟩, ?_⟩
  · exact χ.hasFDerivAt_symm h.mem_target (by rwa [h.symm_zero])
  · have ht : Tendsto (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (χ.symm q.1, χ.symm q.2))
        (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact (h.tendsto_symm.comp tendsto_fst).prodMk (h.tendsto_symm.comp tendsto_snd)
    have hs : ∀ᶠ q in 𝓝 ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)),
        q.1 ∈ χ.target ∧ q.2 ∈ χ.target := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (χ.open_target.mem_nhds h.mem_target)
        (χ.open_target.mem_nhds h.mem_target)
    filter_upwards [ht.eventually h.level, hs] with q hq hqs i
    have := hq i
    simp only [χ.right_inv hqs.1, χ.right_inv hqs.2] at this
    exact ⟨this.1.symm, fun h => (this.2 (this.1.2 h)).symm⟩

/-- A point near the origin with vanishing coordinates after the `i`-th has an image of the same
kind, with the same sign of the `i`-th coordinate. -/
theorem eventually_sign (h : IsTriangularGerm χ) : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), ∀ i,
    (∀ j, i < j → y j = 0) → (∀ j, i < j → χ y j = 0) ∧ (0 < y i ↔ 0 < χ y i) ∧
      (y i < 0 ↔ χ y i < 0) := by
  have h1 : Tendsto (fun y : Fin n → ℝ => (y, (0 : Fin n → ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (Continuous.prodMk_left (0 : Fin n → ℝ)).tendsto' _ _ rfl
  have h2 : Tendsto (fun y : Fin n → ℝ => ((0 : Fin n → ℝ), y)) (𝓝 0) (𝓝 (0, 0)) :=
    (Continuous.prodMk_right (0 : Fin n → ℝ)).tendsto' _ _ rfl
  filter_upwards [h1.eventually h.level, h2.eventually h.level] with y hy hy' i hi
  simp only [h.map_zero, Pi.zero_apply] at hy hy'
  exact ⟨(hy i).1.1 hi, (hy' i).2 fun j hj => (hi j hj).symm, (hy i).2 hi⟩

/-- Two triangular charts with the same centre, both vanishing there, differ by a triangular
germ. -/
theorem exists_of_charts {ψ ψ' : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ}
    {D D' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (hψ : HasStrictFDerivAt ψ (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b) (hD : IsUpper D)
    (htri : ∀ (i : Fin n) (y y' : Fin n → ℝ), (∀ j, i ≤ j → y j = y' j) → ψ y i = ψ y' i)
    (h0 : ψ b = 0)
    (hψ' : HasStrictFDerivAt ψ' (D' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) b) (hD' : IsUpper D')
    (htri' : ∀ (i : Fin n) (y y' : Fin n → ℝ), (∀ j, i ≤ j → y j = y' j) → ψ' y i = ψ' y' i)
    (h0' : ψ' b = 0) :
    ∃ χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), IsTriangularGerm χ ∧
      ∀ P : (Fin n → ℝ) → (Fin n → ℝ) → Prop, (∀ᶠ y in 𝓝 b, P (ψ y) (ψ' y)) →
        ∀ᶠ z in 𝓝 0, P z (χ z) := by
  obtain ⟨χ, hs, hχ, hd, hP, hPP⟩ := exists_germ hψ h0 hψ' h0'
  refine ⟨χ, ⟨hs, hχ, ⟨D.symm.trans D', hd, hD.symm.trans hD'⟩, hPP (fun x x' y y' => ∀ i,
    ((∀ j, i < j → x j = x' j) ↔ ∀ j, i < j → y j = y' j) ∧
    ((∀ j, i < j → x j = x' j) → (x i < x' i ↔ y i < y' i))) ?_⟩, hP⟩
  filter_upwards [eventually_level hψ hD htri, eventually_level hψ' hD' htri'] with q h1 h2 i
  exact ⟨(h1 i).1.symm.trans (h2 i).1, fun h =>
    ((h1 i).2 ((h1 i).1.2 h)).symm.trans ((h2 i).2 ((h1 i).1.2 h))⟩

end IsTriangularGerm

end ComplementaryLemmas.SingularityIndex
