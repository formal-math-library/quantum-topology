import Canon.Geometry.Manifold.Corners.MorseFunction
import Canon.Geometry.Manifold.Corners.NondegenerateCritical.Sanity
import Canon.Lemmas.ComplementaryLemmas.QuadrantMorse

/-!
# Tests for Morse functions on a manifold with corners

The tests run on the quadrant `ℝ^n_+` with its identity chart, for restrictions of smooth
functions on `ℝ^n`, and on quadratic polynomials on `ℝ²_+`, whose critical points lie at the
corner, on the two edges or in the interior.
-/

namespace CornerMorseSanity

open Set Manifold Manifold.QuadrantModel ComplementaryLemmas.QuadrantModel
open scoped Manifold ContDiff

variable {n : ℕ}

/-- On the quadrant `ℝ^n_+` with its identity chart, the restriction of a smooth function `F` on
`ℝ^n` is a Morse function when at each critical point `p` the second derivative `D²F(p)` is
non-degenerate on the coordinate subspace `K` of the `v` with `v_i = 0` for the `i` with
`∂_i F(p) ≠ 0` (at a critical point these `i` are among those with `p_i = 0`). -/
theorem isCornerMorse_comp_val_iff {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F) :
    IsCornerMorseFunction n (fun q : EuclideanQuadrant n => F q.1) ↔
      ∀ p : EuclideanQuadrant n,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
          (fun q : EuclideanQuadrant n => F q.1) p →
        ∀ v : EuclideanSpace ℝ (Fin n),
          (∀ i, fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → v i = 0) →
          (∀ w : EuclideanSpace ℝ (Fin n),
            (∀ i, fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → w i = 0) →
            fderiv ℝ (fderiv ℝ F) p.1 v w = 0) → v = 0 := by
  obtain ⟨hd, hd2⟩ := differentiable_fderiv_of_contDiff hF
  unfold IsCornerMorseFunction
  rw [and_iff_right (contMDiff_comp_val hF)]
  refine forall_congr' fun p => imp_congr_right fun hc => ?_
  rw [NondegenerateCriticalSanity.isNondegenerate_comp_val_iff hd p (hd2 p.1), and_iff_right hc]
  simp only [fderiv_apply_eq_zero_and_iff p (hd p.1) hc]

/-- A Morse function is smooth. -/
theorem contMDiff_of_isCornerMorse {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] {f : M → ℝ}
    (h : IsCornerMorseFunction n f) :
    ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞ f :=
  h.1

/-- `K_p = T_p M` where `df_p = 0`: at a point `p` of `ℝ^n_+` (in the interior, on a face or at
a corner) where the derivative of a Morse function vanishes, the Hessian is a non-degenerate
bilinear form on all of `ℝ^n`. -/
theorem hessian_nondegenerate_of_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : IsCornerMorseFunction n (fun q : EuclideanQuadrant n => F q.1))
    (p : EuclideanQuadrant n) (h0 : fderiv ℝ F p.1 = 0) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ F) p.1 v w = 0) : v = 0 := by
  obtain ⟨hd, -⟩ := differentiable_fderiv_of_contDiff hF
  have hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
      (fun q : EuclideanQuadrant n => F q.1) p := by
    rw [isConeCriticalPoint_comp_val_iff p (hd p.1), h0]
    simp
  exact (isCornerMorse_comp_val_iff hF).1 h p hc v (fun i hi => absurd (by simp [h0]) hi)
    fun w _ => hv w

/-- `K_p = T_p S` when no derivative normal to the stratum `S` of `p` is zero: at such a critical
point of a Morse function the Hessian is non-degenerate on the vectors `v` with `v_i = 0` for the
`i` with `p_i = 0`. -/
theorem hessian_nondegenerate_on_stratum {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : IsCornerMorseFunction n (fun q : EuclideanQuadrant n => F q.1))
    (p : EuclideanQuadrant n)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
      (fun q : EuclideanQuadrant n => F q.1) p)
    (hne : ∀ i, p.1 i = 0 → fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ i, p.1 i = 0 → v i = 0)
    (hw : ∀ w : EuclideanSpace ℝ (Fin n), (∀ i, p.1 i = 0 → w i = 0) →
      fderiv ℝ (fderiv ℝ F) p.1 v w = 0) : v = 0 := by
  obtain ⟨hd, -⟩ := differentiable_fderiv_of_contDiff hF
  have hint := ((isConeCriticalPoint_comp_val_iff p (hd p.1)).1 hc).1
  exact (isCornerMorse_comp_val_iff hF).1 h p hc v
    (fun i hi => hv i (by_contra fun h0 => hi (hint i h0))) fun w hw' => hw w fun i hi =>
      hw' i (hne i hi)

/-- When `c(p) = 1` (and `df_p ≠ 0`) the space `K_p = T_p S` is `ker df_p`: at a critical point
`p` of a Morse function with non-zero derivative and a single vanishing coordinate, the Hessian
is non-degenerate on the kernel of the derivative. -/
theorem hessian_nondegenerate_on_ker_of_subsingleton {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : IsCornerMorseFunction n (fun q : EuclideanQuadrant n => F q.1))
    (p : EuclideanQuadrant n)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
      (fun q : EuclideanQuadrant n => F q.1) p)
    (hne : fderiv ℝ F p.1 ≠ 0) (hs : {i | p.1 i = 0}.Subsingleton)
    (v : EuclideanSpace ℝ (Fin n)) (hv : fderiv ℝ F p.1 v = 0)
    (hw : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ F p.1 w = 0 →
      fderiv ℝ (fderiv ℝ F) p.1 v w = 0) : v = 0 := by
  obtain ⟨hd, -⟩ := differentiable_fderiv_of_contDiff hF
  have key := fderiv_apply_eq_zero_iff_of_subsingleton p (hd p.1) hc hne hs
  refine hessian_nondegenerate_on_stratum hF h p hc (fun i hi h0 => ?_) v ((key v).1 hv)
    fun w hw' => hw w ((key w).2 hw')
  simpa using (key _).1 h0 i hi

/-- The quadratic polynomial `a x + b y + c x² + d x y + e y²` on the quadrant `ℝ²_+`. -/
def quadOn (a b c d e : ℝ) (q : EuclideanQuadrant 2) : ℝ :=
  a * q.1 0 + b * q.1 1 + c * q.1 0 ^ 2 + d * (q.1 0 * q.1 1) + e * q.1 1 ^ 2

/-- The point `(0, 1)` on an edge of `ℝ²_+`. -/
noncomputable def edgePt : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single 1 1, fun i => by fin_cases i <;> simp⟩

/-- The point `(1, 0)` on the other edge of `ℝ²_+`. -/
noncomputable def edgePt' : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single 0 1, fun i => by fin_cases i <;> simp⟩

/-- Morse functions among the polynomials `a x + b y + c x² + d x y + e y²` on `ℝ²_+`, in
coordinates: with `A = a + 2c x + d y` and `B = b + d x + 2e y` the partial derivatives at the
critical point `p = (x, y)`, the space `K` is cut out by `v₀ = 0` if `A ≠ 0` and `v₁ = 0` if
`B ≠ 0`; the Hessian is `(2c v₀ + d v₁) w₀ + (d v₀ + 2e v₁) w₁`. -/
theorem isCornerMorse_quadOn_iff (a b c d e : ℝ) :
    IsCornerMorseFunction 2 (quadOn a b c d e) ↔
      ∀ p : EuclideanQuadrant 2,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (quadOn a b c d e) p →
        ∀ v : EuclideanSpace ℝ (Fin 2),
          ((a + 2 * c * p.1 0 + d * p.1 1 ≠ 0 → v 0 = 0) ∧
            (b + d * p.1 0 + 2 * e * p.1 1 ≠ 0 → v 1 = 0)) →
          (∀ w : EuclideanSpace ℝ (Fin 2),
            ((a + 2 * c * p.1 0 + d * p.1 1 ≠ 0 → w 0 = 0) ∧
              (b + d * p.1 0 + 2 * e * p.1 1 ≠ 0 → w 1 = 0)) →
            (2 * c * v 0 + d * v 1) * w 0 + (d * v 0 + 2 * e * v 1) * w 1 = 0) → v = 0 := by
  rw [show quadOn a b c d e = fun q : EuclideanQuadrant 2 => quad a b c d e q.1 from rfl,
    isCornerMorse_comp_val_iff (contDiff_quad a b c d e)]
  simp only [Fin.forall_fin_two, fderiv_fderiv_quad_apply, (fderiv_quad_single a b c d e _).1,
    (fderiv_quad_single a b c d e _).2]

/-- The critical points of `a x + b y + c x² + d x y + e y²` on `ℝ²_+` in coordinates. -/
theorem isConeCriticalPoint_quadOn_iff (a b c d e : ℝ) (p : EuclideanQuadrant 2) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (quadOn a b c d e) p ↔
      ((p.1 0 ≠ 0 → a + 2 * c * p.1 0 + d * p.1 1 = 0) ∧
          (p.1 1 ≠ 0 → b + d * p.1 0 + 2 * e * p.1 1 = 0)) ∧
        (((p.1 0 = 0 → 0 ≤ a + 2 * c * p.1 0 + d * p.1 1) ∧
            (p.1 1 = 0 → 0 ≤ b + d * p.1 0 + 2 * e * p.1 1)) ∨
          ((p.1 0 = 0 → a + 2 * c * p.1 0 + d * p.1 1 ≤ 0) ∧
            (p.1 1 = 0 → b + d * p.1 0 + 2 * e * p.1 1 ≤ 0))) :=
  isConeCriticalPoint_quad_iff a b c d e p

theorem zero_val (i : Fin 2) : (0 : EuclideanQuadrant 2).1 i = 0 := rfl

theorem edgePt_val : edgePt.1 0 = 0 ∧ edgePt.1 1 = 1 := by
  simp [edgePt]

theorem edgePt'_val : edgePt'.1 0 = 1 ∧ edgePt'.1 1 = 0 := by
  simp [edgePt']

/-- The Morse functions among the quadratic forms `c x² + d x y + e y²` on `ℝ²_+`: the Hessian
determinant `4ce - d²` is not zero (non-degeneracy at the corner, where `df = 0` and `K = T_0`)
and `c ≠ 0`, `e ≠ 0` (else every point of an edge is a critical point, degenerate along the
edge). -/
theorem isCornerMorse_quadOn_homogeneous_iff (c d e : ℝ) :
    IsCornerMorseFunction 2 (quadOn 0 0 c d e) ↔ 4 * c * e - d ^ 2 ≠ 0 ∧ c ≠ 0 ∧ e ≠ 0 := by
  rw [isCornerMorse_quadOn_iff]
  constructor
  · intro h
    have hdet : 4 * c * e - d ^ 2 ≠ 0 := by
      intro hdet
      have hc0 : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
          (quadOn 0 0 c d e) 0 := by
        rw [isConeCriticalPoint_quadOn_iff]
        simp [zero_val]
      by_cases hcd : c = 0 ∧ d = 0
      · have hv := h 0 hc0 (EuclideanSpace.single 0 1) (by simp [zero_val])
          (fun w _ => by simp [hcd.1, hcd.2])
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
        simp at this
      · have hv := h 0 hc0 (d • EuclideanSpace.single 0 1 - (2 * c) • EuclideanSpace.single 1 1)
          (by simp [zero_val]) (fun w _ => by
            simp
            linear_combination (-w 1) * hdet)
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
        simp at h0 h1
        exact hcd ⟨h1, h0⟩
    have hd : d ≠ 0 ∨ (c ≠ 0 ∧ e ≠ 0) := by
      by_cases hd : d = 0
      · right
        rw [hd] at hdet
        constructor
        · rintro rfl
          simp at hdet
        · rintro rfl
          simp at hdet
      · exact Or.inl hd
    refine ⟨hdet, fun hc => ?_, fun he => ?_⟩
    · have hd' : d ≠ 0 := hd.resolve_right fun h' => h'.1 hc
      have hcr : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
          (quadOn 0 0 c d e) edgePt' := by
        rw [isConeCriticalPoint_quadOn_iff]
        simp only [edgePt'_val.1, edgePt'_val.2, hc]
        rcases le_total 0 d with h' | h' <;> simp [h']
      have hv := h edgePt' hcr (EuclideanSpace.single 0 1)
        (by simp [edgePt'_val.1, edgePt'_val.2, hc])
        (fun w hw => by
          have hw1 : w 1 = 0 := by
            simpa [edgePt'_val.1, edgePt'_val.2, hc, hd'] using hw
          simp [hc, hw1])
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
      simp at this
    · have hd' : d ≠ 0 := hd.resolve_right fun h' => h'.2 he
      have hcr : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
          (quadOn 0 0 c d e) edgePt := by
        rw [isConeCriticalPoint_quadOn_iff]
        simp only [edgePt_val.1, edgePt_val.2, he]
        rcases le_total 0 d with h' | h' <;> simp [h']
      have hv := h edgePt hcr (EuclideanSpace.single 1 1)
        (by simp [edgePt_val.1, edgePt_val.2, he])
        (fun w hw => by
          have hw0 : w 0 = 0 := by
            simpa [edgePt_val.1, edgePt_val.2, he, hd'] using hw
          simp [he, hw0])
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
      simp at this
  · rintro ⟨hdet, hc, he⟩ p hp
    rw [isConeCriticalPoint_quadOn_iff] at hp
    have hs : p.1 0 = 0 := by
      by_contra hs
      have hA := hp.1.1 hs
      by_cases ht : p.1 1 = 0
      · rw [ht] at hA
        simp only [mul_zero, add_zero, zero_add, mul_eq_zero] at hA
        rcases hA with (hA | hA) | hA
        · norm_num at hA
        · exact hc hA
        · exact hs hA
      · have hB := hp.1.2 ht
        have : (4 * c * e - d ^ 2) * p.1 0 = 0 := by linear_combination (2 * e) * hA - d * hB
        exact hs ((mul_eq_zero.1 this).resolve_left hdet)
    have ht : p.1 1 = 0 := by
      by_contra ht
      have hB := hp.1.2 ht
      rw [hs] at hB
      simp only [mul_zero, add_zero, zero_add, mul_eq_zero] at hB
      rcases hB with (hB | hB) | hB
      · norm_num at hB
      · exact he hB
      · exact ht hB
    have hAB : 0 + 2 * c * p.1 0 + d * p.1 1 = 0 ∧ 0 + d * p.1 0 + 2 * e * p.1 1 = 0 := by
      rw [hs, ht]
      simp
    intro v _ hw
    have h0 := hw (EuclideanSpace.single 0 1) ⟨fun hn => absurd hAB.1 hn, fun hn => absurd hAB.2 hn⟩
    have h1 := hw (EuclideanSpace.single 1 1) ⟨fun hn => absurd hAB.1 hn, fun hn => absurd hAB.2 hn⟩
    simp at h0 h1
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 (by linear_combination (2 * e) * h0 - d * h1 :
        (4 * c * e - d ^ 2) * v 0 = 0)).resolve_left hdet
    · exact (mul_eq_zero.1 (by linear_combination (2 * c) * h1 - d * h0 :
        (4 * c * e - d ^ 2) * v 1 = 0)).resolve_left hdet

/-- `det(Hess|K ⊗ K) ≠ 0` with `K = T_0`: a Morse function `c x² + d x y + e y²` on `ℝ²_+` has
non-zero Hessian determinant. -/
theorem det_ne_zero_of_isCornerMorse_quadOn (c d e : ℝ)
    (h : IsCornerMorseFunction 2 (quadOn 0 0 c d e)) :
    Matrix.det !![2 * c, d; d, 2 * e] ≠ 0 := by
  rw [Matrix.det_fin_two_of]
  intro h0
  exact ((isCornerMorse_quadOn_homogeneous_iff c d e).1 h).1 (by linear_combination h0)

/-- Example: `x² + y²` is a Morse function on `ℝ²_+` (one critical point, the corner, where
`df = 0` and the Hessian is definite). -/
theorem isCornerMorse_sq_add_sq :
    IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 + q.1 1 ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 + q.1 1 ^ 2) = quadOn 0 0 1 0 1 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Example: the saddle `x² - y²` is a Morse function on `ℝ²_+`. -/
theorem isCornerMorse_sq_sub_sq :
    IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - q.1 1 ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - q.1 1 ^ 2) = quadOn 0 0 1 0 (-1) := by
    funext q
    simp [quadOn]
    ring
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Non-example: the zero function on `ℝ²_+` is not a Morse function. -/
theorem not_isCornerMorse_zero :
    ¬IsCornerMorseFunction 2 (fun _ : EuclideanQuadrant 2 => (0 : ℝ)) := by
  have hf : (fun _ : EuclideanQuadrant 2 => (0 : ℝ)) = quadOn 0 0 0 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Non-example: `x y` is not a Morse function on `ℝ²_+`. Its Hessian is non-degenerate, but
each point `(0, y)` of an edge is a critical point with `df ≠ 0`, and the Hessian vanishes on
the tangent line `K` of the edge; `e₁ ∈ K` pairs non-trivially only with `e₀ ∉ K`. -/
theorem not_isCornerMorse_mul :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 * q.1 1) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 * q.1 1) = quadOn 0 0 0 1 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Non-example: `(x + y)²` is not a Morse function on `ℝ²_+`: the corner is a critical point
with `df = 0`, so `K = T_0`, and the Hessian `2 (v₀ + v₁)(w₀ + w₁)` is degenerate there
(although the stratum through the corner is a point). -/
theorem not_isCornerMorse_add_sq :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => (q.1 0 + q.1 1) ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => (q.1 0 + q.1 1) ^ 2) = quadOn 0 0 1 2 1 := by
    funext q
    simp [quadOn]
    ring
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Non-example: `x²` is not a Morse function on `ℝ²_+`. -/
theorem not_isCornerMorse_sq :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2) = quadOn 0 0 1 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_homogeneous_iff]
  norm_num

/-- Example: `x + y` is a Morse function on `ℝ²_+`. Its one critical point is the corner, where
`df ≠ 0` and `K = T_0 S = 0`, the stratum being a point. -/
theorem isCornerMorse_add :
    IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) = quadOn 1 1 0 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_iff]
  intro p _ v hv _
  ext i
  fin_cases i
  · exact hv.1 (by norm_num)
  · exact hv.2 (by norm_num)

/-- Example with a critical point on an edge: `-x - 2y + y²` is a Morse function on `ℝ²_+`, and
`(0, 1)` is one of its critical points. There `df = -dx ≠ 0`, `K` is the tangent line of the
edge `x = 0`, and the Hessian `2 v₁ w₁` is non-degenerate on `K` (it is degenerate on `T_p`). -/
theorem isCornerMorse_edge :
    IsCornerMorseFunction 2
        (fun q : EuclideanQuadrant 2 => -q.1 0 - 2 * q.1 1 + q.1 1 ^ 2) ∧
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => -q.1 0 - 2 * q.1 1 + q.1 1 ^ 2) edgePt := by
  have hf : (fun q : EuclideanQuadrant 2 => -q.1 0 - 2 * q.1 1 + q.1 1 ^ 2) =
      quadOn (-1) (-2) 0 0 1 := by
    funext q
    simp [quadOn]
    ring
  rw [hf]
  refine ⟨?_, ?_⟩
  · rw [isCornerMorse_quadOn_iff]
    intro p _ v hv hw
    have h1 := hw v hv
    ext i
    fin_cases i
    · exact hv.1 (by norm_num)
    · simpa using h1
  · rw [isConeCriticalPoint_quadOn_iff]
    simp only [edgePt_val.1, edgePt_val.2]
    norm_num

/-- Non-example, to compare with `-x - 2y + y²`: `-x + x²` is not a Morse function on `ℝ²_+`.
Each point `(0, y)` is a critical point with `df = -dx ≠ 0`, and the Hessian `2 v₀ w₀` vanishes
on the tangent line `K` of the edge `x = 0`. -/
theorem not_isCornerMorse_edge :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => -q.1 0 + q.1 0 ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => -q.1 0 + q.1 0 ^ 2) = quadOn (-1) 0 1 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_iff]
  intro h
  have hcr : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
      (quadOn (-1) 0 1 0 0) edgePt := by
    rw [isConeCriticalPoint_quadOn_iff]
    simp only [edgePt_val.1, edgePt_val.2]
    norm_num
  have hv := h edgePt hcr (EuclideanSpace.single 1 1)
    (by simp [edgePt_val.1, edgePt_val.2]) (fun w _ => by simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp at this

/-- Non-example: the coordinate `x` is not a Morse function on `ℝ²_+`: each point `(0, y)` of
an edge is a critical point in the sense of the inward cone (although `df ≠ 0` everywhere), and
the Hessian is zero on the tangent line of the edge. -/
theorem not_isCornerMorse_coord :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0) = quadOn 1 0 0 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_iff]
  intro h
  have hcr : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
      (quadOn 1 0 0 0 0) edgePt := by
    rw [isConeCriticalPoint_quadOn_iff]
    simp only [edgePt_val.1, edgePt_val.2]
    norm_num
  have hv := h edgePt hcr (EuclideanSpace.single 1 1)
    (by simp [edgePt_val.1, edgePt_val.2]) (fun w _ => by simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp at this

/-- Example without critical points: `x - y` has no critical point on `ℝ²_+` (at the corner
`df(C_0) = ℝ`), and is a Morse function. -/
theorem isCornerMorse_sub :
    (∀ p : EuclideanQuadrant 2, ¬IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => q.1 0 - q.1 1) p) ∧
      IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 - q.1 1) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 - q.1 1) = quadOn 1 (-1) 0 0 0 := by
    funext q
    simp [quadOn]
    ring
  rw [hf]
  have hno : ∀ p : EuclideanQuadrant 2, ¬IsConeCriticalPoint
      (modelWithCornersEuclideanQuadrant 2) (quadOn 1 (-1) 0 0 0) p := by
    intro p hp
    rw [isConeCriticalPoint_quadOn_iff] at hp
    have hs : p.1 0 = 0 := by
      by_contra hs
      have := hp.1.1 hs
      norm_num at this
    have ht : p.1 1 = 0 := by
      by_contra ht
      have := hp.1.2 ht
      norm_num at this
    rcases hp.2 with h | h
    · have := h.2 ht
      norm_num at this
    · have := h.1 hs
      norm_num at this
  exact ⟨hno, (isCornerMorse_quadOn_iff _ _ _ _ _).2 fun p hp => absurd hp (hno p)⟩

/-- A polynomial `a x + b y + c x² + d x y + e y²` with positive definite Hessian (`c > 0`,
`4ce - d² > 0`) is a Morse function on `ℝ²_+` whatever its linear part: a definite form is
non-degenerate on every subspace. -/
theorem isCornerMorse_quadOn_of_pos (a b : ℝ) {c d e : ℝ} (hc : 0 < c)
    (hdet : 0 < 4 * c * e - d ^ 2) : IsCornerMorseFunction 2 (quadOn a b c d e) := by
  rw [isCornerMorse_quadOn_iff]
  intro p _ v hv hw
  have h := hw v hv
  have h2 : (2 * c * v 0 + d * v 1) ^ 2 + (4 * c * e - d ^ 2) * v 1 ^ 2 = 0 := by
    linear_combination (2 * c) * h
  have hv1 : v 1 = 0 := by
    by_contra hne
    have : 0 < (4 * c * e - d ^ 2) * v 1 ^ 2 := mul_pos hdet (by positivity)
    nlinarith [sq_nonneg (2 * c * v 0 + d * v 1)]
  have hv0 : v 0 = 0 := by
    rw [hv1] at h2
    have h3 : (2 * c * v 0) ^ 2 = 0 := by linear_combination h2
    have h4 : 2 * c * v 0 = 0 := by simpa using h3
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- Example in every dimension: the sum of the coordinates is a Morse function on `ℝ^n_+`. Its
one critical point is the corner `0`, where `df ≠ 0` and `K = T_0 S = 0`. -/
theorem isCornerMorse_sum :
    IsCornerMorseFunction n (fun q : EuclideanQuadrant n => ∑ i, q.1 i) := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ i, EuclideanSpace.proj i with hL
  have hf : (fun q : EuclideanQuadrant n => ∑ i, q.1 i) =
      fun q : EuclideanQuadrant n => L q.1 := by
    funext q
    simp [hL]
  have hone : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      fderiv ℝ (fun y => L y) x (EuclideanSpace.single i 1) = 1 := by
    intro x i
    rw [L.fderiv]
    simp [hL]
  rw [hf, isCornerMorse_comp_val_iff L.contDiff]
  intro p _ v hv _
  ext i
  exact hv i (by rw [hone]; exact one_ne_zero)

/-- Non-example: a function on the half line `ℝ¹_+` that is not continuous is not a Morse
function. -/
theorem not_isCornerMorse_of_discontinuous :
    ¬IsCornerMorseFunction 1
      (fun q : EuclideanQuadrant 1 => if q.1 0 = 0 then (1 : ℝ) else 0) := by
  intro h
  have hcont := h.1.continuous
  have hγ : Continuous fun t : ℝ =>
      (⟨|t| • EuclideanSpace.single 0 1, fun i => by simp; split_ifs <;> positivity⟩ :
        EuclideanQuadrant 1) :=
    Continuous.subtype_mk (continuous_abs.smul continuous_const) _
  have hg := hcont.comp hγ
  have hopen := isOpen_Ioi (a := (1 / 2 : ℝ)).preimage hg
  have hset : (fun t : ℝ => if (|t| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0
      then (1 : ℝ) else 0) ⁻¹' Ioi (1 / 2) = {0} := by
    ext t
    by_cases ht : t = 0
    · simp [ht]
      norm_num
    · simp [ht]
  exact not_isOpen_singleton (0 : ℝ) (hset ▸ hopen)

/-- Comparison with the condition that restricts the Hessian to `ker df_p`
(`Manifold.HasNondegenerateKernelHessianAt` at every critical point, the form printed by
Lauda–Pfeiffer): for the restriction of a smooth `F` to `ℝ^n_+`, the two agree as soon as at each
critical point at most one partial derivative is non-zero, since then `K_p = ker df_p`. -/
theorem isCornerMorse_iff_forall_isNondegenerateCone {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hs : ∀ p : EuclideanQuadrant n,
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p →
      {i | fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0}.Subsingleton) :
    IsCornerMorseFunction n (fun q : EuclideanQuadrant n => F q.1) ↔
      ∀ p : EuclideanQuadrant n,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
          (fun q : EuclideanQuadrant n => F q.1) p →
        HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant n)
          (fun q : EuclideanQuadrant n => F q.1) p := by
  obtain ⟨hd, hd2⟩ := differentiable_fderiv_of_contDiff hF
  unfold IsCornerMorseFunction
  rw [and_iff_right (contMDiff_comp_val hF)]
  exact forall_congr' fun p => imp_congr_right fun hc =>
    NondegenerateCriticalSanity.isNondegenerateCorner_iff_isNondegenerateCone_of_subsingleton hd p
      (hd2 p.1) ((hs p hc).anti fun _ h => h.2)

/-- On the half line `ℝ¹_+`, a manifold with boundary and no corners, Morse functions are those
of Lauda–Pfeiffer's print: every critical point is non-degenerate on `ker df_p`. -/
theorem isCornerMorse_iff_forall_isNondegenerateCone_one {F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    IsCornerMorseFunction 1 (fun q : EuclideanQuadrant 1 => F q.1) ↔
      ∀ p : EuclideanQuadrant 1,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 1)
          (fun q : EuclideanQuadrant 1 => F q.1) p →
        HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 1)
          (fun q : EuclideanQuadrant 1 => F q.1) p :=
  isCornerMorse_iff_forall_isNondegenerateCone hF fun _ _ => subsingleton_of_subsingleton

/-- The departure from `ker df_p` at a corner: `x + y` is a Morse function on `ℝ²_+`, but its
critical point at the corner is degenerate in the sense of
`Manifold.HasNondegenerateKernelHessianAt` (there `ker df_0` is the line `v₀ + v₁ = 0`, where
the Hessian vanishes). -/
theorem isCornerMorse_add_and_not_isNondegenerateCone :
    IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) ∧
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) 0 ∧
      ¬HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) =
      fun q : EuclideanQuadrant 2 => quad 1 1 0 0 0 q.1 := by
    funext q
    simp [quad]
  have hc := (isConeCriticalPoint_quad_zero_iff 1 1 0 0 0).2 (Or.inl ⟨zero_le_one, zero_le_one⟩)
  refine ⟨isCornerMorse_add, hf ▸ hc, fun hnd => ?_⟩
  rw [hf] at hnd
  rw [isNondegenerateCone_comp_val_iff (differentiable_quad 1 1 0 0 0) _
    (hasFDerivAt_fderiv_quad 1 1 0 0 0 _).differentiableAt] at hnd
  have hv := hnd.2 (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
    (by rw [map_sub, (fderiv_quad_single 1 1 0 0 0 _).1, (fderiv_quad_single 1 1 0 0 0 _).2]
        simp)
    (fun w _ => by rw [fderiv_fderiv_quad_apply]; simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  simp at this

/-- Example: `x + y²` is a Morse function on `ℝ²_+`. At its critical point, the corner, `df = dx`
vanishes in the normal direction `y`, and the Hessian `2 v₁ w₁` is non-degenerate on the `y`-axis
`ker df`. -/
theorem isCornerMorse_add_sq_normal :
    IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) = quadOn 1 0 0 0 1 := by
    funext q
    simp [quadOn]
  rw [hf, isCornerMorse_quadOn_iff]
  intro p _ v hv hw
  have h1 := hw v hv
  ext i
  fin_cases i
  · exact hv.1 (by norm_num)
  · simpa using h1

/-- Non-example: `x + y³` is not a Morse function on `ℝ²_+`. At the corner `df = dx`, and the
Hessian vanishes on the `y`-axis `ker df`. The stratum through the corner is a point, so that a
test of the Hessian on the tangent space of the stratum alone would not see this. -/
theorem not_isCornerMorse_add_cube :
    ¬IsCornerMorseFunction 2 (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 3) := by
  intro h
  have hs := fderiv_addCube_single (0 : EuclideanQuadrant 2).1
  have hv := (isCornerMorse_comp_val_iff contDiff_addCube).1 h 0
    ((isConeCriticalPoint_addCube_iff 0).2 ⟨rfl, rfl⟩) (EuclideanSpace.single 1 1)
    (Fin.forall_fin_two.2 ⟨fun _ => by simp, fun h1 => absurd (hs.2.trans (by simp [zero_val])) h1⟩)
    fun w _ => congrArg (fun T => T (EuclideanSpace.single 1 1) w) fderiv_fderiv_addCube_zero
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv

/-- Non-example: `x + (x - 1) |x - 1|` is not a Morse function on the half line `ℝ¹_+`. Its only
critical point, `0`, is non-degenerate, but the function has no second derivative at `1`. -/
theorem not_isCornerMorse_of_not_smooth :
    ¬IsCornerMorseFunction 1
      (fun q : EuclideanQuadrant 1 => q.1 0 + (q.1 0 - 1) * |q.1 0 - 1|) :=
  fun h => not_contMDiff_addKink h.1

end CornerMorseSanity
