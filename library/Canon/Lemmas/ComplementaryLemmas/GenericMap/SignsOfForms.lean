/-
The signs in the normal forms of generic maps are invariants.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.MultipleValue
import Canon.Lemmas.ComplementaryLemmas.GenericMap.RealCubic
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TriangularGerm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The signs in the normal forms of generic maps

Let a triangular germ `χ` take the values that one normal form takes at two points to the values
that another normal form of the same type takes at two points. Then the signs in the two normal
forms agree.

* `ComplementaryLemmas.SingularityIndex.Relates`: a germ takes the values at `m` points of one map to those
  of another.
* `IsTriangularGerm.fold_sign`, `IsTriangularGerm.cusp_sign`: folds and cusps.
* `IsTriangularGerm.square_sign`, `IsTriangularGerm.morse_saddle`, `IsTriangularGerm.relation_cube`,
  `IsTriangularGerm.relation_mixed`: 2D Morse singularities and 2D Morse relations.
* `IsTriangularGerm.inversion_linear`, `IsTriangularGerm.inversion_quadratic`,
  `IsTriangularGerm.flip_linear`, `IsTriangularGerm.flip_quadratic`: cusp inversions and cusp flips.
-/

open Set Filter Function
open scoped Topology ContDiff

namespace ComplementaryLemmas.SingularityIndex

variable {n : ℕ}

/-- The values at `m` points of a map that changes one coordinate only. -/
theorem mem_multipleValues_update {c : Fin n} {h : (Fin n → ℝ) → ℝ} {m : ℕ} {w : Fin n → ℝ} :
    w ∈ multipleValues (fun z => update z c (h z)) m ↔
      ∃ t : Fin m ↪ ℝ, ∀ i, h (update w c (t i)) = w c := by
  constructor
  · rintro ⟨z, hz⟩
    have hw : ∀ i, update w c (z i c) = z i := fun i => by
      have hi : update (z i) c (h (z i)) = w := hz i
      rw [← hi, update_idem, update_eq_self]
    refine ⟨⟨fun i => z i c, fun i j hij => z.injective ?_⟩, fun i => ?_⟩
    · rw [← hw i, ← hw j]
      exact congrArg _ hij
    · have hi : update (z i) c (h (z i)) = w := hz i
      have := congrFun hi c
      rw [update_self] at this
      rw [← this]
      exact congrArg h (hw i)
  · rintro ⟨t, ht⟩
    refine ⟨⟨fun i => update w c (t i), fun i j hij => t.injective ?_⟩, fun i => ?_⟩
    · simpa using congrFun hij c
    · show update (update w c (t i)) c (h (update w c (t i))) = w
      rw [ht i, update_idem, update_eq_self]

theorem mem_multipleValues_update_two {c : Fin n} {h : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} :
    w ∈ multipleValues (fun z => update z c (h z)) 2 ↔
      ∃ t t', t ≠ t' ∧ h (update w c t) = w c ∧ h (update w c t') = w c := by
  rw [mem_multipleValues_update]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t 0, t 1, fun h => by simpa using t.injective h, ht 0, ht 1⟩
  · rintro ⟨t, t', h, ht, ht'⟩
    refine ⟨⟨![t, t'], fun i j hij => ?_⟩, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i
      exacts [ht, ht']

/-- A square with a sign takes a value twice exactly if the value is not zero and has this
sign. -/
theorem exists_sq_eq_iff {e a : ℝ} (he : e = 1 ∨ e = -1) :
    (∃ t t' : ℝ, t ≠ t' ∧ e * t ^ 2 = a ∧ e * t' ^ 2 = a) ↔ 0 < e * a := by
  constructor
  · rintro ⟨t, t', h, rfl, ht'⟩
    have h1 : t ^ 2 = t' ^ 2 := by rcases he with rfl | rfl <;> linarith
    have h2 : t ≠ 0 := by
      rintro rfl
      exact h (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : t' ^ 2 = 0)).symm
    have h3 : 0 < t ^ 2 := by positivity
    rcases he with rfl | rfl <;> linarith
  · intro h
    have h1 : √(e * a) ^ 2 = e * a := Real.sq_sqrt h.le
    have h2 : 0 < √(e * a) := Real.sqrt_pos.2 h
    refine ⟨√(e * a), -√(e * a), by linarith, ?_, ?_⟩ <;>
      rcases he with rfl | rfl <;> simp only [neg_sq, h1] <;> ring

/-- If `t ^ 3 + p t` takes a value twice, then `p` is negative. -/
theorem neg_of_cubic {p a t t' : ℝ} (h : t ≠ t') (ht : t ^ 3 + p * t = a)
    (ht' : t' ^ 3 + p * t' = a) : p < 0 := by
  have h1 : (t - t') * (t ^ 2 + t * t' + t' ^ 2 + p) = 0 := by linear_combination ht - ht'
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)
  have h3 : 0 < (t - t') ^ 2 := by
    have := sub_ne_zero.2 h
    positivity
  nlinarith [sq_nonneg (t + t')]

/-- A property that holds near the origin holds on a curve through the origin at a positive
time. -/
theorem exists_pos_of_eventually {P : (Fin n → ℝ) → Prop} (hP : ∀ᶠ z in 𝓝 0, P z)
    {γ : ℝ → Fin n → ℝ} (hγ : Continuous γ) (h0 : γ 0 = 0) : ∃ s > 0, P (γ s) := by
  have h1 := (hγ.tendsto' 0 0 h0).eventually hP
  obtain ⟨s, hs, hs'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨s, hs', hs⟩

theorem eq_of_mul_pos {e e' : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (h : 0 ≤ e * e') : e = e' := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | norm_num at h

/-- The germ at the origin of a change of coordinates of the target takes the values at `m` points
of `N` to those of `N'`. -/
def Relates (χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (m : ℕ)
    (N N' : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 0, z ∈ multipleValues N m ↔ χ z ∈ multipleValues N' m

theorem Relates.symm {χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {m : ℕ}
    {N N' : (Fin n → ℝ) → Fin n → ℝ} (h : Relates χ m N N') (hχ : IsTriangularGerm χ) :
    Relates χ.symm m N' N := by
  filter_upwards [hχ.tendsto_symm.eventually h, χ.open_target.mem_nhds hχ.mem_target] with z hz hz'
  rw [hz, χ.right_inv hz']

namespace IsTriangularGerm

/-- The direction of the image of a curve through the origin. -/
theorem tendsto_smul {χ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)} (hχ : χ 0 = 0)
    (hA : HasFDerivAt χ (A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) 0) {γ : ℝ → Fin n → ℝ}
    {v : Fin n → ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = 0) (j : Fin n) :
    Tendsto (fun s : ℝ => s⁻¹ * χ (γ s) j) (𝓝[>] 0) (𝓝 (A v j)) := by
  have h1 := hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hA hγ h0.symm) j
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsGT_le_nhdsNE 0)
  simpa [h0, hχ] using h2

/-- The sign of the fold. -/
theorem fold_sign {χ : OpenPartialHomeomorph (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)}
    (hχ : IsTriangularGerm χ) {e e' : ℝ} (he : e = 1 ∨ e = -1)
    (he' : e' = 1 ∨ e' = -1) (h : Relates χ 2 (fun z => update z 0 (e * z 0 ^ 2))
      fun z => update z 0 (e' * z 0 ^ 2)) : e = e' := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 0 (e * s)) ((continuous_single 0).comp (by fun_prop)) (by simp)
  have h3 := (h2 0 (fun j hj => by simp [hj.ne'])).2
  simp only [mem_multipleValues_update_two, update_self, exists_sq_eq_iff he,
    exists_sq_eq_iff he'] at h1
  simp only [Pi.single_eq_same] at h1 h3
  have h4 := h1.1 (by rcases he with rfl | rfl <;> linarith)
  refine eq_of_mul_pos he he' ?_
  rcases he with rfl | rfl
  · have := h3.1.1 (by linarith)
    exact (pos_of_mul_pos_left h4 this.le).le.trans (by linarith)
  · have := h3.2.1 (by linarith)
    nlinarith

/-- The sign of the cusp. -/
theorem cusp_sign {χ : OpenPartialHomeomorph (Fin (n + 2) → ℝ) (Fin (n + 2) → ℝ)}
    (hχ : IsTriangularGerm χ) {e e' : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (h : Relates χ 2 (fun z => update z 0 (z 0 ^ 3 + e * z 0 * z 1))
      fun z => update z 0 (z 0 ^ 3 + e' * z 0 * z 1)) : e = e' := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 1 (-e * s ^ 2)) ((continuous_single 1).comp (by fun_prop)) (by simp)
  have h3 := (h2 1 (fun j hj => by simp [hj.ne'])).2
  have hs2 : 0 < s ^ 2 := by positivity
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨t, t', ht, e1, e2⟩ := mem_multipleValues_update_two.1 (h1.1
    (mem_multipleValues_update_two.2 ⟨0, s, hs.ne, by simp, by
      simp
      linear_combination -s ^ 3 * he2⟩))
  simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne] at e1 e2
  have h4 := neg_of_cubic (p := e' * χ (Pi.single 1 (-e * s ^ 2)) 1)
    (a := χ (Pi.single 1 (-e * s ^ 2)) 0) ht (by linear_combination e1) (by linear_combination e2)
  simp only [Pi.single_eq_same] at h3
  refine eq_of_mul_pos he he' ?_
  rcases he with rfl | rfl
  · have := h3.2.1 (by linarith)
    nlinarith
  · have := h3.1.1 (by linarith)
    nlinarith

/-- The values at two points of the 2D Morse singularity and its relatives. -/
theorem mem_multipleValues_sq_iff {c : Fin n} {e : ℝ} (he : e = 1 ∨ e = -1)
    {g : (Fin n → ℝ) → ℝ} (hg : ∀ z t, g (update z c t) = g z) {w : Fin n → ℝ} :
    w ∈ multipleValues (fun z => update z c (e * z c ^ 2 + g z)) 2 ↔ 0 < e * (w c - g w) := by
  rw [mem_multipleValues_update_two, ← exists_sq_eq_iff he]
  simp only [update_self, hg, eq_sub_iff_add_eq]

/-- The sign of the square of the second coordinate in the 2D Morse singularity and its
relatives. -/
theorem square_sign {χ : OpenPartialHomeomorph (Fin (n + 2) → ℝ) (Fin (n + 2) → ℝ)}
    (hχ : IsTriangularGerm χ) {e e' : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    {g g' : (Fin (n + 2) → ℝ) → ℝ} (hg : ∀ z t, g (update z 1 t) = g z)
    (hg' : ∀ z t, g' (update z 1 t) = g' z) (hg0 : g 0 = 0)
    (hgd' : HasFDerivAt g' (0 : (Fin (n + 2) → ℝ) →L[ℝ] ℝ) 0) (hg0' : g' 0 = 0)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + g z))
      fun z => update z 1 (e' * z 1 ^ 2 + g' z)) : e = e' := by
  obtain ⟨A, hA, hA'⟩ := hχ.hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (Pi.single 1 (e * s) : Fin (n + 2) → ℝ))
      (Pi.single 1 e) 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    rcases eq_or_ne j 1 with rfl | hj
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul e
    · simpa [hj] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hγ0 : (Pi.single 1 (e * 0) : Fin (n + 2) → ℝ) = 0 := by simp
  have h1 := tendsto_smul hχ.map_zero hA hγ hγ0 1
  have h2 : Tendsto (fun s : ℝ => s⁻¹ * g' (χ (Pi.single 1 (e * s)))) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (hχ.map_zero.symm ▸ hgd').comp_hasDerivAt_of_eq (0 : ℝ)
      (hA.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm) (by simp)
    have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left (nhdsGT_le_nhdsNE 0)
    simpa [hχ.map_zero, hg0'] using h4
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ e' * (s⁻¹ * χ (Pi.single 1 (e * s)) 1 -
      s⁻¹ * g' (χ (Pi.single 1 (e * s)))) := by
    have hc : Tendsto (fun s : ℝ => (Pi.single 1 (e * s) : Fin (n + 2) → ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [hγ0] using hγ.continuousAt.tendsto
    have h4 := (hc.eventually h).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [h4, self_mem_nhdsWithin] with s hs hs'
    have hs' : 0 < s := hs'
    rw [mem_multipleValues_sq_iff he hg, mem_multipleValues_sq_iff he' hg'] at hs
    have hgs : g (Pi.single 1 (e * s)) = 0 := by
      have := hg 0 (e * s)
      rwa [hg0] at this
    have h5 := hs.1 (by
      rw [hgs]
      rcases he with rfl | rfl <;> simp [hs'])
    have h6 : 0 < s⁻¹ := inv_pos.2 hs'
    nlinarith
  have h4 := ge_of_tendsto ((h1.sub h2).const_mul e') h3
  have h5 := (hA'.apply_level (v := Pi.single 1 e) (i := 1) fun j hj => by simp [hj.ne']).2
  rw [h5, sub_zero, Pi.single_eq_same] at h4
  refine eq_of_mul_pos he he' ?_
  have h6 := (hA' 1).1
  exact nonneg_of_mul_nonneg_left (by linarith) h6

/-- If the 2D Morse singularity is a saddle in one system of coordinates, so it is in the
other. -/
theorem morse_saddle {χ : OpenPartialHomeomorph (Fin (n + 2) → ℝ) (Fin (n + 2) → ℝ)}
    (hχ : IsTriangularGerm χ) {e d e' d' : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + d * z 0 ^ 2))
      fun z => update z 1 (e' * z 1 ^ 2 + d' * z 0 ^ 2)) (hs : e * d < 0) : e' * d' < 0 := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 0 s) ((continuous_single 0).comp continuous_id) (by simp)
  have h3 := (h2 0 (fun j hj => by simp [hj.ne'])).1 1 Fin.zero_lt_one
  rw [mem_multipleValues_sq_iff he (by simp), mem_multipleValues_sq_iff he' (by simp), h3] at h1
  have h4 := h1.1 (by
    have : 0 < s ^ 2 := by positivity
    simp
    nlinarith)
  by_contra hn
  rw [not_lt] at hn
  nlinarith [mul_nonneg hn (sq_nonneg (χ (Pi.single 0 s) 0))]

/-- The sign of the cube in the 2D Morse relation, up to that of the square. -/
theorem relation_cube {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {e c d e' c' d' : ℝ} (he : e = 1 ∨ e = -1)
    (hd : d = 1 ∨ d = -1) (he' : e' = 1 ∨ e' = -1) (hd' : d' = 1 ∨ d' = -1)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + (c * z 0 * z 2 + d * z 0 ^ 3)))
      fun z => update z 1 (e' * z 1 ^ 2 + (c' * z 0 * z 2 + d' * z 0 ^ 3))) :
    e * d = e' * d' := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 0 (-(e * d) * s)) ((continuous_single 0).comp (by fun_prop)) (by simp)
  have h3 := h2 0 (fun j hj => by simp [hj.ne'])
  rw [mem_multipleValues_sq_iff he (by simp), mem_multipleValues_sq_iff he' (by simp),
    h3.1 1 (by decide), h3.1 2 (by decide)] at h1
  have hs3 : 0 < s ^ 3 := by positivity
  have h4 := h1.1 (by
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> simp <;> nlinarith)
  have h5 := h3.2
  simp only [Pi.single_eq_same] at h5
  set x := χ (Pi.single 0 (-(e * d) * s)) 0
  have hx : 0 < -(e' * d') * x ^ 3 := by linarith
  have hed : e * d = 1 ∨ e * d = -1 := by
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  have hed' : e' * d' = 1 ∨ e' * d' = -1 := by
    rcases he' with rfl | rfl <;> rcases hd' with rfl | rfl <;> norm_num
  rcases hed with h6 | h6 <;> rcases hed' with h7 | h7 <;> rw [h6, h7] <;> exfalso <;>
    rw [h6] at h5 <;> rw [h7] at hx
  · have h8 := h5.2.1 (by linarith)
    have : x ^ 3 < 0 := Odd.pow_neg (by decide) h8
    linarith
  · have h8 := h5.1.1 (by linarith)
    have : 0 < x ^ 3 := pow_pos h8 3
    linarith

/-- If two 2D Morse singularities are born in one system of coordinates, so they are in the
other: the sign of the mixed term in the 2D Morse relation, up to that of the cube. -/
theorem relation_mixed {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {e c d e' c' d' : ℝ} (he : e = 1 ∨ e = -1)
    (hd : d = 1 ∨ d = -1) (he' : e' = 1 ∨ e' = -1) (hd' : d' = 1 ∨ d' = -1)
    (h : Relates χ 2 (fun z => update z 1 (e * z 1 ^ 2 + (c * z 0 * z 2 + d * z 0 ^ 3)))
      fun z => update z 1 (e' * z 1 ^ 2 + (c' * z 0 * z 2 + d' * z 0 ^ 3))) (hc : c = -d) :
    c' ≠ d' := by
  rintro rfl
  subst hc
  -- three points on a line `y₁ = 0`, `y₂ > 0`
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun k s => ![k * s, 0, s ^ 2]
  have hγ : ∀ k, Continuous (γ k) := fun k => continuous_pi fun j => by
    fin_cases j
    exacts [(by fun_prop : Continuous fun s : ℝ => k * s), continuous_const,
      (by fun_prop : Continuous fun s : ℝ => s ^ 2)]
  have hγ0 : ∀ k, γ k 0 = 0 := fun k => by ext j; fin_cases j <;> simp [γ]
  have ht : ∀ k, Tendsto (γ k) (𝓝[>] 0) (𝓝 0) := fun k =>
    ((hγ k).tendsto' 0 0 (hγ0 k)).mono_left nhdsWithin_le_nhds
  have hl : ∀ k k', ∀ᶠ s in 𝓝[>] (0 : ℝ), k * s < k' * s →
      (χ (γ k s) 1 = χ (γ k' s) 1 ∧ χ (γ k s) 2 = χ (γ k' s) 2) ∧
        χ (γ k s) 0 < χ (γ k' s) 0 := by
    intro k k'
    have h1 : Tendsto (fun s => (γ k s, γ k' s)) (𝓝[>] 0)
        (𝓝 ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ))) := by
      rw [nhds_prod_eq]
      exact (ht k).prodMk (ht k')
    filter_upwards [h1.eventually hχ.level] with s hs hk
    have h2 : ∀ j : Fin 3, 0 < j → γ k s j = γ k' s j := by
      intro j hj
      fin_cases j
      exacts [absurd hj (lt_irrefl _), rfl, rfl]
    have h3 := (hs 0).1.1 h2
    exact ⟨⟨h3 1 (by decide), h3 2 (by decide)⟩, ((hs 0).2 h2).1 hk⟩
  obtain ⟨s, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hs⟩ := (((((((ht (-2)).eventually h).and
    ((ht (-(1 / 2))).eventually h)).and ((ht (1 / 2)).eventually h)).and
    (hl (-2) (-(1 / 2)))).and (hl (-(1 / 2)) (1 / 2))).and
    ((ht (1 / 2)).eventually hχ.eventually_sign)).and self_mem_nhdsWithin |>.exists
  have hs : 0 < s := hs
  obtain ⟨⟨e1, e2⟩, k1⟩ := h4 (by linarith)
  obtain ⟨⟨e3, e4⟩, k2⟩ := h5 (by linarith)
  have hμ : 0 < χ (γ (1 / 2) s) 2 :=
    ((h6 2 fun j hj => (hj.not_ge (Fin.le_last j)).elim).2.1).1 (show 0 < s ^ 2 by positivity)
  have hg : ∀ (a b : ℝ) (z : Fin 3 → ℝ) (t : ℝ), a * update z 1 t 0 * update z 1 t 2 +
      b * update z 1 t 0 ^ 3 = a * z 0 * z 2 + b * z 0 ^ 3 := fun a b z t => by simp
  rw [mem_multipleValues_sq_iff he (hg _ _), mem_multipleValues_sq_iff he' (hg _ _)] at h1 h2 h3
  rw [e1, e2, e3, e4] at h1
  rw [e3, e4] at h2
  set m := χ (γ (1 / 2) s) 1
  set r := χ (γ (1 / 2) s) 2
  set x₁ := χ (γ (-2) s) 0
  set x₂ := χ (γ (-(1 / 2)) s) 0
  set x₃ := χ (γ (1 / 2) s) 0
  have hs3 : 0 < s ^ 3 := by positivity
  have k3 : x₁ * r + x₁ ^ 3 < x₂ * r + x₂ ^ 3 := add_lt_add (mul_lt_mul_of_pos_right k1 hμ)
    ((Odd.strictMono_pow (by decide)) k1)
  have k4 : x₂ * r + x₂ ^ 3 < x₃ * r + x₃ ^ 3 := add_lt_add (mul_lt_mul_of_pos_right k2 hμ)
    ((Odd.strictMono_pow (by decide)) k2)
  have f1 : 0 < e * d ↔ 0 < e' * m - e' * c' * (x₁ * r + x₁ ^ 3) := by
    have h7 : e * (γ (-2) s 1 - (-d * γ (-2) s 0 * γ (-2) s 2 + d * γ (-2) s 0 ^ 3)) =
        6 * s ^ 3 * (e * d) := by
      simp [γ]
      ring
    rw [h7, mul_pos_iff_of_pos_left (by positivity)] at h1
    rw [h1]
    ring_nf
  have f2 : 0 < -(e * d) ↔ 0 < e' * m - e' * c' * (x₂ * r + x₂ ^ 3) := by
    have h7 : e * (γ (-(1 / 2)) s 1 - (-d * γ (-(1 / 2)) s 0 * γ (-(1 / 2)) s 2 +
        d * γ (-(1 / 2)) s 0 ^ 3)) = 3 / 8 * s ^ 3 * -(e * d) := by
      simp [γ]
      ring
    rw [h7, mul_pos_iff_of_pos_left (by positivity)] at h2
    rw [h2]
    ring_nf
  have f3 : 0 < e * d ↔ 0 < e' * m - e' * c' * (x₃ * r + x₃ ^ 3) := by
    have h7 : e * (γ (1 / 2) s 1 - (-d * γ (1 / 2) s 0 * γ (1 / 2) s 2 + d * γ (1 / 2) s 0 ^ 3)) =
        3 / 8 * s ^ 3 * (e * d) := by
      simp [γ]
      ring
    rw [h7, mul_pos_iff_of_pos_left (by positivity)] at h3
    rw [h3]
    ring_nf
  have hed : e * d = 1 ∨ e * d = -1 := by
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  have hed' : e' * c' = 1 ∨ e' * c' = -1 := by
    rcases he' with rfl | rfl <;> rcases hd' with rfl | rfl <;> norm_num
  rcases hed with h7 | h7 <;> rw [h7] at f1 f2 f3
  · have g1 := f1.1 one_pos
    have g2 := not_lt.1 fun h => absurd (f2.2 h) (by norm_num)
    have g3 := f3.1 one_pos
    rcases hed' with h8 | h8 <;> rw [h8] at g1 g2 g3 <;> linarith
  · have g1 := not_lt.1 fun h => absurd (f1.2 h) (by norm_num)
    have g2 := f2.1 (by norm_num)
    have g3 := not_lt.1 fun h => absurd (f3.2 h) (by norm_num)
    rcases hed' with h8 | h8 <;> rw [h8] at g1 g2 g3 <;> linarith

/-- If `t ^ 3 + p t = a` has two solutions in a cusp inversion, then `p` is negative. -/
theorem neg_of_mem_inversion {c d : ℝ} {w : Fin 3 → ℝ} (h : w ∈ multipleValues
    (fun z => update z 0 (z 0 ^ 3 + c * z 2 * z 0 + d * z 1 ^ 2 * z 0)) 2) :
    c * w 2 + d * w 1 ^ 2 < 0 := by
  obtain ⟨t, t', ht, e1, e2⟩ := mem_multipleValues_update_two.1 h
  simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
    show (2 : Fin 3) ≠ 0 by decide] at e1 e2
  exact neg_of_cubic (a := w 0) ht (by linear_combination e1) (by linear_combination e2)

/-- The sign of the linear term of the cusp inversion. -/
theorem inversion_linear {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c d c' d' : ℝ} (hc : c = 1 ∨ c = -1) (hc' : c' = 1 ∨ c' = -1)
    (h : Relates χ 2 (fun z => update z 0 (z 0 ^ 3 + c * z 2 * z 0 + d * z 1 ^ 2 * z 0))
      fun z => update z 0 (z 0 ^ 3 + c' * z 2 * z 0 + d' * z 1 ^ 2 * z 0)) : c = c' := by
  obtain ⟨A, hA, hA'⟩ := hχ.hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (Pi.single 2 (-c * s) : Fin 3 → ℝ)) (Pi.single 2 (-c)) 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    rcases eq_or_ne j 2 with rfl | hj
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    · simpa [hj] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hγ0 : (Pi.single 2 (-c * 0) : Fin 3 → ℝ) = 0 := by simp
  have hc0 : Tendsto (fun s : ℝ => (Pi.single 2 (-c * s) : Fin 3 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [hγ0] using hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 := tendsto_smul hχ.map_zero hA hγ hγ0 2
  have h2 := tendsto_smul hχ.map_zero hA hγ hγ0 1
  have h3 : Tendsto (fun s : ℝ => χ (Pi.single 2 (-c * s)) 1) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_apply 1).tendsto' 0 0 rfl).comp (hχ.tendsto.comp hc0)
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), c' * (s⁻¹ * χ (Pi.single 2 (-c * s)) 2) +
      d' * (s⁻¹ * χ (Pi.single 2 (-c * s)) 1 * χ (Pi.single 2 (-c * s)) 1) ≤ 0 := by
    filter_upwards [hc0.eventually h, self_mem_nhdsWithin] with s hs hs'
    have hs' : 0 < s := hs'
    have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    have h5 := neg_of_mem_inversion (hs.1 (mem_multipleValues_update_two.2
      ⟨0, √s, (Real.sqrt_pos.2 hs').ne, by simp, by
        have := Real.sq_sqrt hs'.le
        simp
        linear_combination √s * this - √s * s * hcc⟩))
    have h6 : 0 < s⁻¹ := inv_pos.2 hs'
    nlinarith
  have h5 := le_of_tendsto ((h1.const_mul c').add ((h2.mul h3).const_mul d')) h4
  have h6 := (hA'.apply_level (v := Pi.single 2 (-c)) (i := 2)
    fun j hj => (hj.not_ge (Fin.le_last j)).elim).2
  rw [h6, mul_zero, mul_zero, add_zero, Pi.single_eq_same] at h5
  refine eq_of_mul_pos hc hc' (nonneg_of_mul_nonneg_left ?_ (hA' 2).1)
  linarith

/-- The sign of the quadratic term of the cusp inversion. -/
theorem inversion_quadratic {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c c' d' : ℝ}
    (h : Relates χ 2 (fun z => update z 0 (z 0 ^ 3 + c * z 2 * z 0 + -1 * z 1 ^ 2 * z 0))
      fun z => update z 0 (z 0 ^ 3 + c' * z 2 * z 0 + d' * z 1 ^ 2 * z 0)) : d' < 0 := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 1 s) ((continuous_single 1).comp continuous_id) (by simp)
  have h3 := (h2 1 (fun j hj => by simp [hj.ne'])).1 2 (by decide)
  have h4 := neg_of_mem_inversion (h1.1 (mem_multipleValues_update_two.2
    ⟨0, s, hs.ne, by simp, by
      simp
      ring⟩))
  rw [h3] at h4
  by_contra hn
  nlinarith [mul_nonneg (not_lt.1 hn) (sq_nonneg (χ (Pi.single 1 s) 1))]

/-- The sign of the linear term of the cusp flip. -/
theorem flip_linear {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c d c' d' : ℝ} (hc : c = 1 ∨ c = -1) (hc' : c' = 1 ∨ c' = -1)
    (h : Relates χ 2 (fun z => update z 1 (z 1 ^ 3 + c * z 1 * z 0 + d * z 1 ^ 2 * z 2))
      fun z => update z 1 (z 1 ^ 3 + c' * z 1 * z 0 + d' * z 1 ^ 2 * z 2)) : c = c' := by
  obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_eventually (h.and hχ.eventually_sign)
    (γ := fun s => Pi.single 0 (-c * s ^ 2)) ((continuous_single 0).comp (by fun_prop)) (by simp)
  have h3 := h2 0 (fun j hj => by simp [hj.ne'])
  have hs2 : 0 < s ^ 2 := by positivity
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨t, t', ht, e1, e2⟩ := mem_multipleValues_update_two.1 (h1.1
    (mem_multipleValues_update_two.2 ⟨0, s, hs.ne, by simp, by
      simp
      linear_combination -s ^ 3 * hcc⟩))
  simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne,
    show (2 : Fin 3) ≠ 1 by decide, h3.1 1 (by decide), h3.1 2 (by decide)] at e1 e2
  have h4 := neg_of_cubic (p := c' * χ (Pi.single 0 (-c * s ^ 2)) 0) (a := 0) ht
    (by linear_combination e1) (by linear_combination e2)
  have h5 := h3.2
  simp only [Pi.single_eq_same] at h5
  refine eq_of_mul_pos hc hc' ?_
  rcases hc with rfl | rfl
  · have := h5.2.1 (by linarith)
    nlinarith
  · have := h5.1.1 (by linarith)
    nlinarith

/-- The quadratic terms of two cusp flips cannot have different signs. -/
theorem flip_quadratic {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
    (hχ : IsTriangularGerm χ) {c c' : ℝ} (hc' : c' = 1 ∨ c' = -1)
    (h : Relates χ 2 (fun z => update z 1 (z 1 ^ 3 + c * z 1 * z 0 + 1 * z 1 ^ 2 * z 2))
      fun z => update z 1 (z 1 ^ 3 + c' * z 1 * z 0 + -1 * z 1 ^ 2 * z 2)) : False := by
  have hcc : c' * c' = 1 := by rcases hc' with rfl | rfl <;> norm_num
  have hdiag : Tendsto (fun z : Fin 3 → ℝ => (z, z)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).tendsto' _ _ rfl
  obtain ⟨s, hs, ⟨⟨E1, E2⟩, E3⟩, E4⟩ := exists_pos_of_eventually
    ((((eventually_eventually_nhds.2 h).and
      (hdiag.eventually (eventually_eventually_nhds.2 hχ.level))).and
      (χ.open_source.mem_nhds hχ.mem_source)).and hχ.eventually_sign)
    (γ := fun s => Pi.single 2 s) ((continuous_single 2).comp continuous_id) (by simp)
  set w : Fin 3 → ℝ := Pi.single 2 s with hw
  have w0 : w 0 = 0 := by simp [hw]
  have w1 : w 1 = 0 := by simp [hw]
  have w2 : w 2 = s := by simp [hw]
  have E3 : w ∈ χ.source := E3
  set μ := χ w with hμ
  have hμt : μ ∈ χ.target := χ.map_source E3
  have hr : 0 < μ 2 :=
    ((E4 2 fun j hj => (hj.not_ge (Fin.le_last j)).elim).2.1).1 (by rw [w2]; exact hs)
  have one_lt : ∀ j : Fin 3, 1 < j → j = 2 := by decide
  -- all points of the target near `μ` with the same last coordinates are values at two points
  have H1 : ∀ᶠ x in 𝓝 (c' * μ 0), ∃ t t' : ℝ, t ≠ t' ∧
      t ^ 3 + -μ 2 * t ^ 2 + x * t + -μ 1 = 0 ∧ t' ^ 3 + -μ 2 * t' ^ 2 + x * t' + -μ 1 = 0 := by
    have hκ : Tendsto (fun x : ℝ => update μ 0 (c' * x)) (𝓝 (c' * μ 0)) (𝓝 μ) := by
      have hcont : Continuous fun x : ℝ => update μ 0 (c' * x) :=
        continuous_const.update 0 (by fun_prop)
      refine hcont.tendsto' _ _ ?_
      rw [← mul_assoc, hcc, one_mul, update_eq_self]
    have hz : Tendsto (fun x : ℝ => χ.symm (update μ 0 (c' * x))) (𝓝 (c' * μ 0)) (𝓝 w) := by
      have := (χ.continuousAt_symm hμt).tendsto.comp hκ
      rwa [hμ, χ.left_inv E3] at this
    have hz0 : Tendsto (fun x : ℝ => 4 * c * χ.symm (update μ 0 (c' * x)) 0) (𝓝 (c' * μ 0))
        (𝓝 0) := by
      have := ((continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hz).const_mul (4 * c)
      simpa [w0] using this
    have hzz : Tendsto (fun x : ℝ => (χ.symm (update μ 0 (c' * x)), w)) (𝓝 (c' * μ 0))
        (𝓝 (w, w)) := by
      rw [nhds_prod_eq]
      exact hz.prodMk (tendsto_const_nhds)
    filter_upwards [hz.eventually E1, hzz.eventually E2,
      hκ.eventually (χ.open_target.mem_nhds hμt),
      hz0.eventually (gt_mem_nhds (by positivity : 0 < s ^ 2))] with x h1 h2 h3 h4
    set z := χ.symm (update μ 0 (c' * x))
    have hχz : χ z = update μ 0 (c' * x) := χ.right_inv h3
    have h5 : ∀ j : Fin 3, 0 < j → z j = w j := (h2 0).1.2 fun j hj => by
      show χ z j = μ j
      rw [hχz, update_of_ne hj.ne']
    have z1 : z 1 = 0 := (h5 1 (by decide)).trans w1
    have z2 : z 2 = s := (h5 2 (by decide)).trans w2
    have h6 : √(s ^ 2 - 4 * c * z 0) ^ 2 = s ^ 2 - 4 * c * z 0 := Real.sq_sqrt (by linarith)
    have h7 : 0 ≤ √(s ^ 2 - 4 * c * z 0) := Real.sqrt_nonneg _
    obtain ⟨t, t', ht, e1, e2⟩ := mem_multipleValues_update_two.1 (h1.1
      (mem_multipleValues_update_two.2 ⟨0, (-s - √(s ^ 2 - 4 * c * z 0)) / 2, by linarith,
        by simp [z1], by
          simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne,
            show (2 : Fin 3) ≠ 1 by decide, z1, z2]
          linear_combination (-s - √(s ^ 2 - 4 * c * z 0)) / 8 * h6⟩))
    simp only [update_self, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, update_of_ne,
      show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide, hχz] at e1 e2
    exact ⟨t, t', ht, by linear_combination e1 - t * x * hcc,
      by linear_combination e2 - t' * x * hcc⟩
  -- but the points below are not
  have H2 := eventually_two_roots hr H1
  let γ : ℝ → Fin 3 → ℝ := fun r => ![0, -r, s]
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 w) := by
    have hc : Continuous γ := continuous_pi fun j => by
      fin_cases j
      exacts [continuous_const, continuous_neg, continuous_const]
    refine (hc.tendsto' 0 w ?_).mono_left nhdsWithin_le_nhds
    ext j
    fin_cases j
    exacts [w0.symm, by simp [γ, w1], w2.symm]
  have hχγ : Tendsto (fun r => χ (γ r)) (𝓝[>] 0) (𝓝 μ) := (χ.continuousAt E3).tendsto.comp hγ
  have hq : Tendsto (fun r => (c' * χ (γ r) 0, χ (γ r) 1)) (𝓝[>] 0) (𝓝 (c' * μ 0, μ 1)) := by
    rw [nhds_prod_eq]
    exact (((continuous_apply 0).continuousAt.tendsto.comp hχγ).const_mul c').prodMk
      ((continuous_apply 1).continuousAt.tendsto.comp hχγ)
  have hγγ : Tendsto (fun r => (γ r, w)) (𝓝[>] 0) (𝓝 (w, w)) := by
    rw [nhds_prod_eq]
    exact hγ.prodMk tendsto_const_nhds
  obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, hr0⟩ := ((((hq.eventually H2).and (hγγ.eventually E2)).and
    (hγ.eventually E1)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have h4 : ∀ j : Fin 3, 1 < j → γ r j = w j := fun j hj => by
    rw [one_lt j hj, w2]
    rfl
  have h5 : χ (γ r) 2 = μ 2 := (h2 1).1.1 h4 2 (by decide)
  have h6 : χ (γ r) 1 < μ 1 := ((h2 1).2 h4).1 (show -r < w 1 by linarith)
  obtain ⟨t, t', ht, e1, e2⟩ := h1 h6
  obtain ⟨u, u', hu, f1, f2⟩ := mem_multipleValues_update_two.1 (h3.2
    (mem_multipleValues_update_two.2 ⟨t, t', ht, by
      simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne,
        show (2 : Fin 3) ≠ 1 by decide, h5]
      linear_combination e1, by
      simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne,
        show (2 : Fin 3) ≠ 1 by decide, h5]
      linear_combination e2⟩))
  have g0 : γ r 0 = 0 := rfl
  have g1 : γ r 1 = -r := rfl
  have g2 : γ r 2 = s := rfl
  simp only [update_self, ne_eq, zero_ne_one, not_false_eq_true, update_of_ne,
    show (2 : Fin 3) ≠ 1 by decide, g0, g1, g2] at f1 f2
  -- both roots lie below `-s`, where the cubic is monotone
  have key : ∀ u : ℝ, u ^ 3 + c * u * 0 + 1 * u ^ 2 * s = -r → u < -s := fun u hu => by
    by_contra hn
    have : 0 ≤ u ^ 2 * (u + s) := mul_nonneg (sq_nonneg u) (by linarith)
    nlinarith
  have k1 := key u f1
  have k2 := key u' f2
  have k3 : (u - u') * (u * (u + s) + u' * (u' + s) + u * u') = 0 := by linear_combination f1 - f2
  have k4 := (mul_eq_zero.1 k3).resolve_left (sub_ne_zero.2 hu)
  have k5 : 0 < u * (u + s) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have k6 : 0 < u' * (u' + s) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have k7 : 0 < u * u' := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith

end IsTriangularGerm

end ComplementaryLemmas.SingularityIndex
