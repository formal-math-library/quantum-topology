/-
The local indices of the singular vector field of the triangulated torus.
-/
import Canon.Lemmas.EulerStructure.TorusGridCanonical

/-!
# The indices of the singular field of the triangulated torus

Near the barycentre of a simplex `s` of the grid the singular field of the torus is never a
non-positive multiple of a model field, linear in the displacement `w`: `w` for a vertex, `-w`
for a triangle, and for an edge the reflection which reverses the edge and fixes the direction
towards the third vertices of the two triangles on the edge.  So the index of the zero is
`(-1) ^ dim s`: near the zero the field is `w ^ ((-1) ^ dim s)` times a function with a
continuous logarithm.

## Main results

* `AbstractSimplicialComplex.exists_log_torusGridSingularCoeff`: this local form of the field.
-/

open Set Metric Filter Manifold Manifold.FlatTorus SmoothEulerStructure
open scoped Topology ComplexConjugate

noncomputable section

namespace AbstractSimplicialComplex

/-- The point of the plane with the coordinates `(re z, im z)`. -/
def planePoint (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]

/-- The point of the plane depends continuously on the complex number. -/
theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
  fin_cases m
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- The vertices of the horizontal edges lie in one row. -/
def IsRowEdge (s : Finset (Fin 9)) : Prop := ∀ k ∈ s, ∀ l ∈ s, gridRow k = gridRow l

/-- Whether the vertices lie in one row is decidable. -/
instance decidableIsRowEdge (s : Finset (Fin 9)) : Decidable (IsRowEdge s) :=
  inferInstanceAs (Decidable (∀ k ∈ s, ∀ l ∈ s, gridRow k = gridRow l))

/-- The vertices of the vertical edges lie in one column. -/
def IsColEdge (s : Finset (Fin 9)) : Prop := ∀ k ∈ s, ∀ l ∈ s, gridCol k = gridCol l

/-- Whether the vertices lie in one column is decidable. -/
instance decidableIsColEdge (s : Finset (Fin 9)) : Decidable (IsColEdge s) :=
  inferInstanceAs (Decidable (∀ k ∈ s, ∀ l ∈ s, gridCol k = gridCol l))

/-- The coefficients of the model field at the barycentre of `s`. -/
def gridModelCoeff (s : Finset (Fin 9)) : ℂ × ℂ :=
  if s.card = 2 then
    if IsRowEdge s then (-Complex.I / 2, -1 + Complex.I / 2)
    else if IsColEdge s then (Complex.I / 2, 1 + Complex.I / 2) else (0, -Complex.I)
  else if s.card = 1 then (1, 0) else (-1, 0)

/-- The model field at the barycentre of `s`. -/
def gridModel (s : Finset (Fin 9)) (z : ℂ) : ℂ :=
  (gridModelCoeff s).1 * z + (gridModelCoeff s).2 * conj z

/-- The four corners of a square are different. -/
theorem gridVertex_ne_corners (i j : Fin 3) :
    gridVertex i j ≠ gridVertex (i + 1) j ∧ gridVertex i j ≠ gridVertex i (j + 1) ∧
    gridVertex i j ≠ gridVertex (i + 1) (j + 1) ∧
    gridVertex (i + 1) j ≠ gridVertex (i + 1) (j + 1) ∧
    gridVertex i (j + 1) ≠ gridVertex (i + 1) (j + 1) := by
  revert i j
  decide

/-- The vertices of an edge of a lower triangle. -/
theorem eq_of_subset_gridLower (i j : Fin 3) :
    ∀ s ∈ (gridLower i j).powerset, s.card = 2 →
      s = {gridVertex i j, gridVertex (i + 1) j} ∨
      s = {gridVertex (i + 1) j, gridVertex (i + 1) (j + 1)} ∨
      s = {gridVertex i j, gridVertex (i + 1) (j + 1)} := by
  intro s hs h2
  rw [Finset.mem_powerset] at hs
  obtain ⟨n1, n2, n3, n4, n5⟩ := gridVertex_ne_corners i j
  have h3 : (gridLower i j).card = 3 := by simp [gridLower, n1, n3, n4]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (gridLower i j \ s).card = 1 by
    rw [Finset.card_sdiff_of_subset hs]; omega)
  have hxm : x ∈ gridLower i j := (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)).1
  have e : s = gridLower i j \ {x} := by rw [← hx, Finset.sdiff_sdiff_eq_self hs]
  subst e
  simp only [gridLower, Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with rfl | rfl | rfl
  · refine Or.inr (Or.inl ?_)
    ext k; simp [gridLower]; aesop
  · refine Or.inr (Or.inr ?_)
    ext k; simp [gridLower]; aesop
  · refine Or.inl ?_
    ext k; simp [gridLower]; aesop

/-- The vertices of an edge of an upper triangle. -/
theorem eq_of_subset_gridUpper (i j : Fin 3) :
    ∀ s ∈ (gridUpper i j).powerset, s.card = 2 →
      s = {gridVertex i j, gridVertex i (j + 1)} ∨
      s = {gridVertex i (j + 1), gridVertex (i + 1) (j + 1)} ∨
      s = {gridVertex i j, gridVertex (i + 1) (j + 1)} := by
  intro s hs h2
  rw [Finset.mem_powerset] at hs
  obtain ⟨n1, n2, n3, n4, n5⟩ := gridVertex_ne_corners i j
  have h3 : (gridUpper i j).card = 3 := by simp [gridUpper, n2, n3, n5]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (gridUpper i j \ s).card = 1 by
    rw [Finset.card_sdiff_of_subset hs]; omega)
  have hxm : x ∈ gridUpper i j := (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)).1
  have e : s = gridUpper i j \ {x} := by rw [← hx, Finset.sdiff_sdiff_eq_self hs]
  subst e
  simp only [gridUpper, Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with rfl | rfl | rfl
  · refine Or.inr (Or.inl ?_)
    ext k; simp [gridUpper]; aesop
  · refine Or.inr (Or.inr ?_)
    ext k; simp [gridUpper]; aesop
  · refine Or.inl ?_
    ext k; simp [gridUpper]; aesop

/-- The directions of the six kinds of edges of the triangles. -/
theorem edge_directions (i j : Fin 3) :
    IsRowEdge {gridVertex i j, gridVertex (i + 1) j} ∧
    (¬ IsRowEdge {gridVertex (i + 1) j, gridVertex (i + 1) (j + 1)} ∧
      IsColEdge {gridVertex (i + 1) j, gridVertex (i + 1) (j + 1)}) ∧
    (¬ IsRowEdge {gridVertex i j, gridVertex (i + 1) (j + 1)} ∧
      ¬ IsColEdge {gridVertex i j, gridVertex (i + 1) (j + 1)}) ∧
    (¬ IsRowEdge {gridVertex i j, gridVertex i (j + 1)} ∧
      IsColEdge {gridVertex i j, gridVertex i (j + 1)}) ∧
    IsRowEdge {gridVertex i (j + 1), gridVertex (i + 1) (j + 1)} := by
  revert i j
  decide

/-- The vector which the model field at the barycentre of `s` attaches to the displacement `δ`
in the triangle `σ`. -/
def gridModelVector (s σ : Finset (Fin 9)) (δ : Fin 9 → ℝ) : Fin 9 → ℝ := fun k =>
  if s.card = 2 then
    if k ∈ s then -δ k - ∑ l ∈ σ \ s, δ l else δ k
  else if s.card = 1 then δ k else -δ k

/-- The image of a vector supported in a square by the linear part of its affine map. -/
theorem planeComplex_gridLinear (i j : Fin 3) {v : Fin 9 → ℝ}
    (hv : ∀ c r, (c = i + 2 ∨ r = j + 2) → v (gridVertex c r) = 0) :
    planeComplex (gridLinear i j v) =
      ⟨(v (gridVertex (i + 1) j) + v (gridVertex (i + 1) (j + 1))) / 3,
        (v (gridVertex i (j + 1)) + v (gridVertex (i + 1) (j + 1))) / 3⟩ := by
  obtain ⟨-, h1, -, -, h2, -⟩ := gridWeight_of_square hv
  rw [gridLinear_apply, h1, h2]
  apply Complex.ext <;> simp [planeComplex]

/-- The vector of the model field is tangent to the triangle. -/
theorem gridModelVector_tangent {s σ : Finset (Fin 9)} (hs : s ⊆ σ) {δ : Fin 9 → ℝ}
    (h0 : ∀ k, k ∉ σ → δ k = 0) (hsum : ∑ k, δ k = 0) :
    (∀ k, k ∉ σ → gridModelVector s σ δ k = 0) ∧ ∑ k, gridModelVector s σ δ k = 0 := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hks : k ∉ s := fun h => hk (hs h)
    simp [gridModelVector, h0 k hk, hks]
  · have hσ : ∑ k ∈ σ, δ k = 0 := by
      rwa [Finset.sum_subset (Finset.subset_univ σ) fun k _ hk => h0 k hk]
    unfold gridModelVector
    split_ifs with h2 h1
    · rw [← Finset.sum_subset (Finset.subset_univ σ) fun k _ hk => by
        rw [if_neg fun h => hk (hs h), h0 k hk]]
      rw [← Finset.sum_sdiff hs, Finset.sum_congr rfl fun k hk =>
        if_neg (Finset.mem_sdiff.1 hk).2]
      rw [Finset.sum_congr (s₁ := s) rfl fun k hk => if_pos hk]
      rw [← Finset.sum_sdiff hs] at hσ
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, h2,
        nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    · exact hsum
    · simp [hsum]

/-- The model field is the image of the vector of the model field. -/
theorem gridModel_gridLinear {i j : Fin 3} {s σ : Finset (Fin 9)}
    (hσ : σ = gridLower i j ∨ σ = gridUpper i j) (hs : s ⊆ σ) (hne : s.Nonempty)
    {δ : Fin 9 → ℝ} (h0 : ∀ k, k ∉ σ → δ k = 0) (hsum : ∑ k, δ k = 0) :
    gridModel s (planeComplex (gridLinear i j δ)) =
      planeComplex (gridLinear i j (gridModelVector s σ δ)) := by
  obtain ⟨hM, -⟩ := gridModelVector_tangent hs h0 hsum
  obtain ⟨n1, n2, n3, n4, n5⟩ := gridVertex_ne_corners i j
  obtain ⟨d1, d2, d3, d4, d5⟩ := edge_directions i j
  have hsumσ : ∑ k ∈ σ, δ k = 0 := by
    rwa [Finset.sum_subset (Finset.subset_univ σ) fun k _ hk => h0 k hk]
  have hsq : ∀ c r, (c = i + 2 ∨ r = j + 2) → gridVertex c r ∉ σ := fun c r h => by
    rcases hσ with rfl | rfl
    · exact gridVertex_notMem_gridLower h
    · exact gridVertex_notMem_gridUpper h
  rw [planeComplex_gridLinear i j fun c r h => h0 _ (hsq c r h),
    planeComplex_gridLinear i j fun c r h => hM _ (hsq c r h)]
  by_cases h2 : s.card = 2
  · rcases hσ with rfl | rfl
    · have hz := h0 _ (gridVertex_succ_notMem_gridLower i j)
      have hz' := hM _ (gridVertex_succ_notMem_gridLower i j)
      rw [gridLower, Finset.sum_insert (by simp [n1, n3]), Finset.sum_insert (by simp [n4]),
        Finset.sum_singleton] at hsumσ
      rw [hz, hz']
      rcases eq_of_subset_gridLower i j s (Finset.mem_powerset.2 hs) h2 with rfl | rfl | rfl
      · have e : gridLower i j \ {gridVertex i j, gridVertex (i + 1) j} =
            {gridVertex (i + 1) (j + 1)} := by
          ext k; simp [gridLower]; aesop
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d1, e, n3.symm, n4.symm] <;> ring
      · have e : gridLower i j \ {gridVertex (i + 1) j, gridVertex (i + 1) (j + 1)} =
            {gridVertex i j} := by
          ext k; simp [gridLower]; aesop
        have hd : δ (gridVertex i j) =
            -δ (gridVertex (i + 1) j) - δ (gridVertex (i + 1) (j + 1)) := by linarith
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d2.1, d2.2, e, hd] <;> ring
      · have e : gridLower i j \ {gridVertex i j, gridVertex (i + 1) (j + 1)} =
            {gridVertex (i + 1) j} := by
          ext k; simp [gridLower]; aesop
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d3.1, d3.2, e, n1.symm, n4] <;>
          ring
    · have hz := h0 _ (gridVertex_succ_notMem_gridUpper i j)
      have hz' := hM _ (gridVertex_succ_notMem_gridUpper i j)
      rw [gridUpper, Finset.sum_insert (by simp [n2, n3]), Finset.sum_insert (by simp [n5]),
        Finset.sum_singleton] at hsumσ
      rw [hz, hz']
      rcases eq_of_subset_gridUpper i j s (Finset.mem_powerset.2 hs) h2 with rfl | rfl | rfl
      · have e : gridUpper i j \ {gridVertex i j, gridVertex i (j + 1)} =
            {gridVertex (i + 1) (j + 1)} := by
          ext k; simp [gridUpper]; aesop
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d4.1, d4.2, e, n3.symm,
            n5.symm]
        ring
      · have e : gridUpper i j \ {gridVertex i (j + 1), gridVertex (i + 1) (j + 1)} =
            {gridVertex i j} := by
          ext k; simp [gridUpper]; aesop
        have hd : δ (gridVertex i j) =
            -δ (gridVertex i (j + 1)) - δ (gridVertex (i + 1) (j + 1)) := by linarith
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d5, e, hd] <;> ring
      · have e : gridUpper i j \ {gridVertex i j, gridVertex (i + 1) (j + 1)} =
            {gridVertex i (j + 1)} := by
          ext k; simp [gridUpper]; aesop
        apply Complex.ext <;>
          simp [gridModel, gridModelCoeff, gridModelVector, h2, d3.1, d3.2, e, n2.symm, n5] <;>
          ring
  · by_cases h1 : s.card = 1
    · simp [gridModel, gridModelCoeff, gridModelVector, h1]
    · simp only [gridModel, gridModelCoeff, gridModelVector, if_neg h2, if_neg h1]
      apply Complex.ext <;> (simp; ring)

/-- The singular vector of the standard simplex is never, near the barycentre of `s`, a
non-positive multiple of the vector of the model field. -/
theorem eq_zero_of_gridSingular_eq_smul {s σ : Finset (Fin 9)} (hs : s ⊆ σ) (hne : s.Nonempty)
    (hcard : σ.card = 3) {y b : Fin 9 → ℝ} (hy : y ∈ closedFace σ)
    (hb : ∀ k, b k = if k ∈ s then (s.card : ℝ)⁻¹ else 0) (hnear : ∀ k, |y k - b k| < 1 / 30)
    {t : ℝ} (ht : 0 ≤ t) (h : gridSingular y = -t • gridModelVector s σ (y - b)) : y = b := by
  classical
  have hs3 : s.card ≤ 3 := hcard ▸ Finset.card_le_card hs
  have hs1 : 1 ≤ s.card := hne.card_pos
  have hout : ∀ k, k ∉ s → b k = 0 := fun k hk => by simp [hb, hk]
  have hbin : ∀ k ∈ s, (1 : ℝ) / 3 ≤ b k := fun k hk => by
    rw [hb, if_pos hk, one_div]
    exact inv_anti₀ (by exact_mod_cast hs1) (by exact_mod_cast hs3)
  have hS : 1 / 12 ≤ ∑ l, y l ^ 2 := by
    obtain ⟨k, hk⟩ := hne
    have h1 := (abs_lt.1 (hnear k)).1
    have h2 := hbin k hk
    exact le_trans (by nlinarith) (Finset.single_le_sum (fun l _ => sq_nonneg (y l))
      (Finset.mem_univ k))
  have hcomp : ∀ k, y k * (∑ l, y l ^ 2 - y k) = -(t * gridModelVector s σ (y - b) k) :=
    fun k => by simpa [gridSingular] using congrFun h k
  -- the coordinates outside `s` vanish
  have hzero : ∀ k, k ∉ s → y k = 0 := by
    intro k hk
    by_cases hkσ : k ∈ σ
    · have hsne : s.card ≠ 3 := fun h3 => hk (by
        rwa [Finset.eq_of_subset_of_card_le hs (by omega)])
      have hδ : gridModelVector s σ (y - b) k = y k := by
        rcases (show s.card = 1 ∨ s.card = 2 by omega) with h1 | h1 <;>
          simp [gridModelVector, h1, hk, hout k hk]
      have h3 := hcomp k
      rw [hδ] at h3
      have h4 := (abs_lt.1 (hnear k)).2
      rw [hout k hk, sub_zero] at h4
      have h5 : y k * ((∑ l, y l ^ 2 - y k) + t) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact h6
      · linarith
    · exact hy.2 k hkσ
  have hsum : ∑ l ∈ s, y l = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) fun k _ hk => hzero k hk]
    exact hy.1.2
  have hbsum : ∑ l ∈ s, b l = 1 := by
    rw [Finset.sum_congr rfl fun l hl => (hb l).trans (if_pos hl), Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (show s.card ≠ 0 by omega))]
  have hmv : ∀ k ∈ s, s.card ≠ 1 → gridModelVector s σ (y - b) k = -(y k - b k) := by
    intro k hk h1
    by_cases h2 : s.card = 2
    · have hz : ∑ l ∈ σ \ s, (y - b) l = 0 := Finset.sum_eq_zero fun l hl => by
        simp [hzero l (Finset.mem_sdiff.1 hl).2, hout l (Finset.mem_sdiff.1 hl).2]
      simp only [gridModelVector, if_pos h2, if_pos hk]
      rw [hz, sub_zero]
      rfl
    · simp [gridModelVector, h2, h1]
  by_contra hne'
  -- a coordinate above its value at the barycentre is the largest one
  obtain ⟨k, hk, hkmax⟩ := s.exists_max_image y hne
  obtain ⟨l, hl, hlk⟩ : ∃ l ∈ s, y l < y k := by
    by_contra hall
    push Not at hall
    refine hne' (funext fun m => ?_)
    by_cases hm : m ∈ s
    · rw [Finset.sum_congr rfl fun l hl => le_antisymm (hkmax l hl) (hall l hl),
        Finset.sum_const, nsmul_eq_mul] at hsum
      rw [hb, if_pos hm, le_antisymm (hkmax m hm) (hall m hm)]
      exact eq_inv_of_mul_eq_one_right hsum
    · rw [hzero m hm, hout m hm]
  have hpos : ∀ m ∈ s, 0 < y m := fun m hm => by
    linarith [(abs_lt.1 (hnear m)).1, hbin m hm]
  have hSlt : ∑ m, y m ^ 2 < y k := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun m _ hm => by simp [hzero m hm],
      ← mul_one (y k), ← hsum, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun m hm => by nlinarith [hpos m hm, hkmax m hm])
      ⟨l, hl, by nlinarith [hpos l hl]⟩
  have hbk : b k < y k := by
    by_contra hle
    push Not at hle
    have : ∑ m ∈ s, y m < ∑ m ∈ s, b m := by
      refine Finset.sum_lt_sum (fun m hm => ?_) ⟨l, hl, ?_⟩
      · rw [hb m, if_pos hm, ← if_pos (c := k ∈ s) (t := (s.card : ℝ)⁻¹) (e := 0) hk, ← hb k]
        exact (hkmax m hm).trans hle
      · rw [hb l, if_pos hl, ← if_pos (c := k ∈ s) (t := (s.card : ℝ)⁻¹) (e := 0) hk, ← hb k]
        exact hlk.trans_le hle
    rw [hsum, hbsum] at this
    exact lt_irrefl _ this
  have hc1 : s.card ≠ 1 := fun h1 => hlk.ne (by
    rw [Finset.card_le_one.1 h1.le l hl k hk])
  have h3 := hcomp k
  rw [hmv k hk hc1] at h3
  nlinarith [hpos k hk, mul_nonneg ht (sub_nonneg.2 hbk.le)]

/-- The sign `(-1) ^ dim s` of a simplex `s`. -/
def simplexSign (s : Finset (Fin 9)) : ℤ := (-1) ^ (s.card - 1)

/-- The model field is `w ^ ((-1) ^ dim s)` times a function with a continuous logarithm. -/
theorem exists_log_gridModel {s : Finset (Fin 9)} (hs : s.card ∈ ({1, 2, 3} : Finset ℕ)) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ {0}ᶜ ∧
      ∀ w : ℂ, w ≠ 0 → gridModel s w = Complex.exp (ℓ w) * w ^ simplexSign s := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h
  · exact ⟨fun _ => 0, continuousOn_const, fun w _ => by
      simp [gridModel, gridModelCoeff, simplexSign, h]⟩
  · set a := (gridModelCoeff s).1 with ha
    set b := (gridModelCoeff s).2 with hb
    have hab : Complex.normSq a < Complex.normSq b := by
      simp only [ha, hb, gridModelCoeff, h, if_true]
      split_ifs <;> simp [Complex.normSq_apply]
    have hb0 : b ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hab
      exact absurd hab (not_lt.2 (Complex.normSq_nonneg a))
    have hab' : ‖a / b‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hb0)]
      simp only [Complex.normSq_eq_norm_sq] at hab
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hab
    have hslit : ∀ w : ℂ, w ≠ 0 → 1 + a / b * (w / conj w) ∈ Complex.slitPlane := by
      intro w hw
      left
      have h1 := Complex.abs_re_le_norm (a / b * (w / conj w))
      rw [norm_mul, norm_div w, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hw), mul_one] at h1
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_le.1 h1).1]
    refine ⟨fun w => Complex.log b + ((2 * Real.log ‖w‖ : ℝ) : ℂ) +
      Complex.log (1 + a / b * (w / conj w)), ?_, fun w hw => ?_⟩
    · refine (continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul
          (continuous_norm.continuousOn.log fun w hw => by simpa using hw)))).add ?_
      exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.div
        Complex.continuous_conj.continuousOn fun w hw => by simpa using hw))).clog
        fun w hw => hslit w hw
    · have hwc : conj w ≠ 0 := by simpa using hw
      have hsign : w ^ simplexSign s = w⁻¹ := by simp [simplexSign, h]
      rw [hsign, Complex.exp_add, Complex.exp_add, Complex.exp_log hb0,
        Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw))]
      have hn : Complex.exp ((2 * Real.log ‖w‖ : ℝ) : ℂ) = w * conj w := by
        rw [← Complex.ofReal_exp, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 hw),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
      rw [hn]
      show a * w + b * conj w = _
      field_simp
      ring
  · exact ⟨fun _ => Real.pi * Complex.I, continuousOn_const, fun w _ => by
      simp [gridModel, gridModelCoeff, simplexSign, h, Complex.exp_pi_mul_I]⟩

/-- **The local form of the singular field of the triangulated torus.**  Near a lift `x` of the
barycentre of a simplex `s`, the field read in the complex plane is, in the displacement `w`,
the power `w ^ ((-1) ^ dim s)` times a function with a continuous logarithm. -/
theorem exists_log_torusGridSingularCoeff {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : proj x = torusGridTriangulation.barycentre s hs) :
    ∃ r > 0, ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (ball 0 r \ {0}) ∧ ∀ w ∈ ball 0 r \ {0},
      planeComplex (torusGridSingularCoeff (proj (x + planePoint w))) =
        Complex.exp (ℓ w) * w ^ simplexSign s := by
  let bR : torusGrid.stdRealization := torusGridTriangulation.barycentreCoord s hs
  let b : Fin 9 → ℝ := bR.1
  have hb : ∀ k, b k = if k ∈ s then (s.card : ℝ)⁻¹ else 0 := fun k => rfl
  have hne : s.Nonempty := hs.1
  have hcard := card_le_three_of_mem_torusGrid hs
  obtain ⟨ℓ, hℓc, hℓ⟩ := exists_log_gridModel (s := s) (by
    have := hne.card_pos
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  let Y : ℂ → Fin 9 → ℝ := fun w => torusGridBarycentric (proj (x + planePoint w))
  have hYc : Continuous Y := continuous_torusGridBarycentric.comp
    (continuous_proj.comp (continuous_const.add continuous_planePoint))
  have hY0 : Y 0 = b := by
    have h1 : planePoint 0 = 0 := by
      ext m
      fin_cases m <;> simp [planePoint]
    show torusGridBarycentric (proj (x + planePoint 0)) = _
    rw [h1, add_zero, hx]
    exact torusGridBarycentric_homeomorph bR
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 / 4 ∧ ∀ k, |Y w k - b k| < 1 / 30 := by
    refine Filter.Eventually.and ?_ ((eventually_all (ι := Fin 9)).2 fun k => ?_)
    · exact continuous_norm.continuousAt.eventually
        (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1 / 4))
    · refine ((((continuous_apply k).comp hYc).sub continuous_const).abs.continuousAt).eventually
        (eventually_lt_nhds ?_)
      simp [hY0, b]
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 hev
  let V : ℂ → ℂ := fun w => planeComplex (torusGridSingularCoeff (proj (x + planePoint w)))
  have hVc : Continuous V := continuous_planeComplex.comp (continuous_torusGridSingularCoeff.comp
    (continuous_proj.comp (continuous_const.add continuous_planePoint)))
  have key : ∀ w ∈ ball (0 : ℂ) r \ {0}, V w / gridModel s w ∈ Complex.slitPlane := by
    intro w hw
    obtain ⟨hwn, hclose⟩ := hball w hw.1
    have hw0 : w ≠ 0 := hw.2
    obtain ⟨y, hy⟩ := torusGridHomeomorph.surjective (proj (x + planePoint w))
    have hYy : Y w = (y : Fin 9 → ℝ) := by
      show torusGridBarycentric _ = _
      rw [← hy, torusGridBarycentric_homeomorph]
    rw [hYy] at hclose
    obtain ⟨s', hs', hys'⟩ := mem_iUnion₂.mp y.2
    have hss' : s ⊆ s' := fun k hk => by
      by_contra hk'
      have h1 := hclose k
      rw [hys'.2 k hk', hb, if_pos hk, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
      have h3 : (1 : ℝ) / 3 ≤ (s.card : ℝ)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by exact_mod_cast hne.card_pos) (by exact_mod_cast hcard)
      linarith
    obtain ⟨i, j, σ, hσ, hs'σ⟩ : ∃ i j, ∃ σ, (σ = gridLower i j ∨ σ = gridUpper i j) ∧ s' ⊆ σ := by
      obtain ⟨-, i, j, h | h⟩ := hs'
      · exact ⟨i, j, _, Or.inl rfl, h⟩
      · exact ⟨i, j, _, Or.inr rfl, h⟩
    have hsq : ∀ c r, (c = i + 2 ∨ r = j + 2) → gridVertex c r ∉ σ := fun c r h => by
      rcases hσ with rfl | rfl
      · exact gridVertex_notMem_gridLower h
      · exact gridVertex_notMem_gridUpper h
    have hσ3 : σ.card = 3 := by
      obtain ⟨n1, n2, n3, n4, n5⟩ := gridVertex_ne_corners i j
      rcases hσ with rfl | rfl
      · simp [gridLower, n1, n3, n4]
      · simp [gridUpper, n2, n3, n5]
    have hsσ : s ⊆ σ := hss'.trans hs'σ
    have hyσ : (y : Fin 9 → ℝ) ∈ closedFace σ :=
      ⟨hys'.1, fun k hk => hys'.2 k fun h => hk (hs'σ h)⟩
    have hbσ : ∀ k, k ∉ σ → b k = 0 := fun k hk => by
      rw [hb, if_neg fun h => hk (hsσ h)]
    set δ : Fin 9 → ℝ := (y : Fin 9 → ℝ) - b with hδ
    have hδσ : ∀ k, k ∉ σ → δ k = 0 := fun k hk => by simp [hδ, hyσ.2 k hk, hbσ k hk]
    have hδsum : ∑ k, δ k = 0 := by
      rw [hδ]
      have hb1 : ∑ k, b k = 1 := (torusGrid.realization_subset_stdSimplex bR.2).2
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hyσ.1.2, hb1, sub_self]
    -- the displacement
    have hdisp : planeComplex (gridLinear i j δ) = w := by
      obtain ⟨-, -, a3, -, -, b3⟩ := gridWeight_of_square (w := (y : Fin 9 → ℝ))
        fun c r h => hyσ.2 _ (hsq c r h)
      obtain ⟨-, -, a3', -, -, b3'⟩ := gridWeight_of_square (w := b)
        fun c r h => hbσ _ (hsq c r h)
      have e1 : proj (gridAffine i j y) = proj (x + planePoint w) :=
        (torusGridToTorus_eq y a3 b3).symm.trans hy
      have e2 : proj (gridAffine i j b) = proj x :=
        (torusGridToTorus_eq bR a3' b3').symm.trans hx.symm
      have e3 : gridLinear i j δ = gridAffine i j y - gridAffine i j b := by
        rw [gridAffine_eq, gridAffine_eq, hδ, map_sub]
        abel
      have hcoord : ∀ m, |gridLinear i j δ m| < 1 / 4 := by
        have hd : ∀ k, |δ k| < 1 / 30 := hclose
        intro m
        fin_cases m
        · show |gridColWeight δ (i + 1) / 3| < 1 / 4
          unfold gridColWeight
          rw [Fin.sum_univ_three, abs_lt]
          have h1 := abs_lt.1 (hd (gridVertex (i + 1) 0))
          have h2 := abs_lt.1 (hd (gridVertex (i + 1) 1))
          have h3 := abs_lt.1 (hd (gridVertex (i + 1) 2))
          constructor <;> linarith
        · show |gridRowWeight δ (j + 1) / 3| < 1 / 4
          unfold gridRowWeight
          rw [Fin.sum_univ_three, abs_lt]
          have h1 := abs_lt.1 (hd (gridVertex 0 (j + 1)))
          have h2 := abs_lt.1 (hd (gridVertex 1 (j + 1)))
          have h3 := abs_lt.1 (hd (gridVertex 2 (j + 1)))
          constructor <;> linarith
      have hp : gridLinear i j δ = planePoint w := by
        ext m
        obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e1 m
        obtain ⟨n', hn'⟩ := proj_eq_proj_iff.1 e2 m
        have h1 : gridLinear i j δ m - planePoint w m = ((n' - n : ℤ) : ℝ) := by
          rw [e3, PiLp.sub_apply]
          rw [PiLp.add_apply] at hn
          push_cast
          linarith
        have h2 : |planePoint w m| < 1 / 4 := by
          fin_cases m
          · exact (Complex.abs_re_le_norm w).trans_lt hwn
          · exact (Complex.abs_im_le_norm w).trans_lt hwn
        have h3 : |((n' - n : ℤ) : ℝ)| < 1 := by
          rw [← h1]
          linarith [abs_sub (gridLinear i j δ m) (planePoint w m), hcoord m]
        have h4 : n' - n = 0 := by
          rw [← Int.cast_abs] at h3
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
        rw [h4, Int.cast_zero, sub_eq_zero] at h1
        exact h1
      rw [hp]
      exact planeComplex_re_im w
    have hV : V w = planeComplex (gridLinear i j (gridSingular y)) := by
      show planeComplex (torusGridSingularCoeff (proj (x + planePoint w))) = _
      rw [← hy, torusGridSingularCoeff_eq_gridLinear y fun c r h => hyσ.2 _ (hsq c r h)]
    obtain ⟨hMσ, hMsum⟩ := gridModelVector_tangent hsσ hδσ hδsum
    have hM : gridModel s w = planeComplex (gridLinear i j (gridModelVector s σ δ)) := by
      rw [← gridModel_gridLinear hσ hsσ hne hδσ hδsum, hdisp]
    have hM0 : gridModel s w ≠ 0 := by
      rw [hℓ w hw0]
      exact mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hw0)
    rw [Complex.mem_slitPlane_iff]
    by_contra hneg
    push Not at hneg
    set t : ℝ := -(V w / gridModel s w).re with ht
    have hVt : V w = ((-t : ℝ) : ℂ) * gridModel s w := by
      have h1 : V w / gridModel s w = ((-t : ℝ) : ℂ) :=
        Complex.ext (by simp [ht]) (by simpa using hneg.2)
      rw [← h1, div_mul_cancel₀ _ hM0]
    -- so the singular vector is a non-positive multiple of the model vector
    have hv : gridSingular y + t • gridModelVector s σ δ = 0 := by
      have hz : ∀ k, k ∉ σ → (gridSingular y + t • gridModelVector s σ δ : Fin 9 → ℝ) k = 0 :=
        fun k hk => by simp [gridSingular_apply_of_eq_zero (hyσ.2 k hk), hMσ k hk]
      refine eq_zero_of_gridLinear_eq_zero (i := i) (j := j) (fun c r h => hz _ (hsq c r h))
        ?_ ?_ ?_
      · rcases hσ with rfl | rfl
        · exact Or.inr (hz _ (gridVertex_succ_notMem_gridLower i j))
        · exact Or.inl (hz _ (gridVertex_succ_notMem_gridUpper i j))
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hMsum, sum_gridSingular hyσ.1.2]
      · have h1 : planeComplex (gridLinear i j (gridSingular y + t • gridModelVector s σ δ)) =
            planeComplex (gridLinear i j (gridSingular y)) +
              (t : ℂ) * planeComplex (gridLinear i j (gridModelVector s σ δ)) := by
          rw [map_add, map_smul]
          simp [planeComplex]
          ring
        rw [← hV, ← hM, hVt] at h1
        have h2 : planeComplex (gridLinear i j (gridSingular y + t • gridModelVector s σ δ)) =
            0 := by
          rw [h1]
          push_cast
          ring
        by_contra h3
        exact planeComplex_ne_zero h3 h2
    have hyb := eq_zero_of_gridSingular_eq_smul hsσ hne hσ3 hyσ hb hclose
      (show 0 ≤ t by rw [ht]; linarith [hneg.1])
      (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv)
    refine hw0 (hdisp.symm.trans ?_)
    rw [hδ, hyb, sub_self, map_zero]
    simp [planeComplex]
  refine ⟨r, hr, fun w => Complex.log (V w / gridModel s w) + ℓ w, ?_, fun w hw => ?_⟩
  · have hMc : Continuous (gridModel s) := by
      unfold gridModel
      fun_prop
    refine ((hVc.continuousOn.div hMc.continuousOn fun w hw h0 => ?_).clog key).add
      (hℓc.mono fun w hw => hw.2)
    exact Complex.slitPlane_ne_zero (key w hw) (by rw [h0, div_zero])
  · have h1 : gridModel s w ≠ 0 := by
      rw [hℓ w hw.2]
      exact mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hw.2)
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (key w hw)), mul_assoc,
      ← hℓ w hw.2, div_mul_cancel₀ _ h1]

end AbstractSimplicialComplex
