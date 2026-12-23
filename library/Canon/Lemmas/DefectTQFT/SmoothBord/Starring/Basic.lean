import Canon.DefectTQFT.Orbifold.DualGraph

/-!
# Linear stars

The barycentric coordinates of a `C¹` triangulation look near an interior point like the coordinates
of a linear star around this point.  The star is described by the vertices, by the coordinates as
functions of the points, and by the size of the star with a given point on its boundary.

## Main definitions

* `DefectTQFT.Linear.IsStar`: coordinates in a linear star.
* `TriangulationB.coordinatesIn`: barycentric coordinates with other numbers for the vertices.

## Main result

* `DefectTQFT.Linear.IsStar.extend`: a linear star with other numbers for the vertices.
-/

open Filter Topology Function
open DefectTQFT (coordinates)

/-- The sum of a function extended by zero. -/
theorem Function.Injective.sum_extend_zero {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid G]
    {e : ι → κ} (he : Injective e) (f : ι → G) : ∑ i, extend e f (0 : κ → G) i = ∑ v, f v :=
  (Fintype.sum_of_injective e he f _ (fun i hi => extend_apply' f (0 : κ → G) i hi)
    fun v => (he.extend_apply f _ v).symm).symm

/-- The norm of a function extended by zero. -/
theorem Function.Injective.norm_extend_zero {ι κ G : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup G] {e : ι → κ} (he : Injective e) (f : ι → G) :
    ‖extend e f (0 : κ → G)‖ = ‖f‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v => ?_)
  · by_cases hi : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hi
      rw [he.extend_apply]
      exact norm_le_pi_norm f v
    · rw [extend_apply' _ _ _ hi, Pi.zero_apply, norm_zero]
      exact norm_nonneg f
  · rw [← he.extend_apply f 0 v]
    exact norm_le_pi_norm (extend e f 0) (e v)

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m N : ℕ}

/-- The functions `b` are coordinates in a linear star around the origin: the vertices `p i` with
positive weights `a i` span a simplex with the origin inside, the other functions `b i` are
nonnegative, and the coordinates of the points near the origin are `a + b`, which change linearly in
the directions of the simplex and of the vertices with positive coordinates.  The number `ρ z` is
the size of the star with `z` on its boundary. -/
structure IsStar (p : Fin N → E) (a : Fin N → ℝ) (b : E → Fin N → ℝ) (ρ : E → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  sum_eq_one : ∑ i, a i = 1
  sum_smul : ∑ i, a i • p i = 0
  sum_eq_zero : ∀ z, ∑ i, b z i = 0
  sum_apply_smul : ∀ z, ∑ i, b z i • p i = z
  smul : ∀ z, ∀ t : ℝ, 0 ≤ t → b (t • z) = t • b z
  lipschitz : ∃ C, LipschitzWith C b
  apply_add : ∀ z (e : Fin N → ℝ), ∑ i, e i = 0 → (∀ i, e i ≠ 0 → 0 < a i ∨ 0 < b z i) →
    ∀ᶠ q : E × ℝ in 𝓝 (z, 0), b (q.1 + q.2 • ∑ i, e i • p i) = b q.1 + q.2 • e
  add_nonneg : ∀ z i, 0 ≤ b z i + ρ z * a i
  exists_eq_zero : ∀ z, ∃ i, 0 < a i ∧ b z i + ρ z * a i = 0

variable {p : Fin m → E} {a : Fin m → ℝ} {b : E → Fin m → ℝ} {ρ : E → ℝ}

/-- A combination of vectors extended by zero. -/
theorem sum_smul_extend {e : Fin m → Fin N} (he : Injective e) (c : Fin N → ℝ) :
    ∑ i, c i • extend e p 0 i = ∑ v, c (e v) • p v :=
  (Fintype.sum_of_injective e he _ _ (fun i hi => by
    rw [extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero]) fun v => by
      rw [he.extend_apply]).symm

/-- A linear star with other numbers for the vertices. -/
theorem IsStar.extend (h : IsStar p a b ρ) {e : Fin m → Fin N} (he : Injective e) :
    IsStar (Function.extend e p 0) (Function.extend e a 0)
      (fun z => Function.extend e (b z) 0) ρ where
  nonneg i := by
    by_cases hi : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hi
      rw [he.extend_apply]
      exact h.nonneg v
    · rw [extend_apply' _ _ _ hi]
      rfl
  sum_eq_one := (he.sum_extend_zero a).trans h.sum_eq_one
  sum_smul := by
    rw [sum_smul_extend he]
    simpa only [he.extend_apply] using h.sum_smul
  sum_eq_zero z := (he.sum_extend_zero _).trans (h.sum_eq_zero z)
  sum_apply_smul z := by
    rw [sum_smul_extend he]
    simpa only [he.extend_apply] using h.sum_apply_smul z
  smul z t ht := by
    rw [h.smul z t ht, ← extend_smul, smul_zero]
  lipschitz := by
    obtain ⟨C, hC⟩ := h.lipschitz
    refine ⟨C, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have h1 := extend_sub e (b z) (b z') (0 : Fin N → ℝ) 0
    rw [sub_zero] at h1
    rw [dist_eq_norm, ← h1, he.norm_extend_zero, ← dist_eq_norm]
    exact hC.dist_le_mul z z'
  apply_add z c hc hc' := by
    have hsupp : ∀ i, c i ≠ 0 → ∃ v, e v = i := fun i hi => by
      by_contra hn
      have := hc' i hi
      rw [extend_apply' _ _ _ hn, extend_apply' _ _ _ hn] at this
      simp at this
    have hce : Function.extend e (fun v => c (e v)) 0 = c := by
      funext i
      by_cases hi : ∃ v, e v = i
      · obtain ⟨v, rfl⟩ := hi
        rw [he.extend_apply]
      · rw [extend_apply' _ _ _ hi]
        exact (not_not.1 (mt (hsupp i) hi)).symm
    have h1 := h.apply_add z (fun v => c (e v)) (by rwa [← he.sum_extend_zero, hce]) fun v hv => by
      simpa only [he.extend_apply] using hc' (e v) hv
    filter_upwards [h1] with q hq
    rw [sum_smul_extend he, hq]
    nth_rw 2 [← hce]
    rw [← extend_smul, smul_zero, ← extend_add, add_zero]
  add_nonneg z i := by
    by_cases hi : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hi
      rw [he.extend_apply, he.extend_apply]
      exact h.add_nonneg z v
    · rw [extend_apply' _ _ _ hi, extend_apply' _ _ _ hi]
      simp
  exists_eq_zero z := by
    obtain ⟨v, hv⟩ := h.exists_eq_zero z
    exact ⟨e v, by simpa only [he.extend_apply] using hv⟩

end DefectTQFT.Linear

/-- The barycentric coordinates of `T`, with the numbers `e` of the vertices. -/
noncomputable def TriangulationB.coordinatesIn {M : Type*} [TopologicalSpace M]
    (T : TriangulationB M) {N : ℕ} (e : Fin T.numVertices → Fin N) (y : M) : Fin N → ℝ :=
  extend e (coordinates T y) 0
