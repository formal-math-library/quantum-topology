/-
Tests for the resolved conifold and the conifold transition.
-/
import Canon.Geometry.Conifold.CotangentSphere.Sanity
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Lemmas.Geometry.Conifold.LineModel
import Canon.Lemmas.Geometry.Conifold.SlowArea
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.Geometry.Conifold.Transition
import Canon.Lemmas.FurtherNotions.SkeinCountTests.DeformedConifold
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the resolved conifold and the conifold transition
-/

namespace ConifoldTransition.ResolvedConifoldTest

noncomputable section

open scoped RealInnerProductSpace ContDiff Matrix
open Real

/-- The tangent equations in coordinates. -/
theorem mem_tangent_iff {n : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ}
    (hx : (n, W) ∈ resolvedConifold) (u : Fin 3 → ℝ) (V : Fin 2 → Fin 2 → ℂ) :
    (u, V) ∈ resolvedConifoldTangent (n, W) ↔
      n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0 ∧ ∀ j,
        (u 2 : ℂ) * W 0 j + ((u 0 : ℂ) - u 1 * Complex.I) * W 1 j +
            ((n 0 : ℂ) - n 1 * Complex.I) * V 1 j = (1 - n 2) * V 0 j ∧
        ((u 0 : ℂ) + u 1 * Complex.I) * W 0 j - u 2 * W 1 j +
            ((n 0 : ℂ) + n 1 * Complex.I) * V 0 j = (1 + n 2) * V 1 j := by
  simp only [resolvedConifoldTangent, Set.mem_ofPred_eq, hx, true_and, dotProduct,
    Fin.sum_univ_three]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h => ?_⟩
  · have h0 := congrFun (congrFun h 0) j
    have h1 := congrFun (congrFun h 1) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h0 h1
    simp [lineProjection, lineProjectionDeriv] at h0 h1
    exact ⟨by linear_combination 2 * h0, by linear_combination 2 * h1⟩
  · funext i j
    obtain ⟨a, b⟩ := h j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp [lineProjection, lineProjectionDeriv]
    · linear_combination a / 2
    · linear_combination b / 2

/-- Over the north pole the two vectors are multiples of `(1, 0)`. -/
theorem north_mem (s t : ℂ) : (![0, 0, 1], ![![s, t], ![0, 0]]) ∈ resolvedConifold := by
  rw [mem_resolvedConifold_iff]
  refine ⟨by simp, fun j => ?_⟩
  fin_cases j <;> simp

/-- A column out of the line is not allowed. -/
theorem off_line_not_mem : (![0, 0, 1], ![![0, 0], ![1, 0]]) ∉ resolvedConifold := by
  rw [mem_resolvedConifold_iff]
  rintro ⟨_, h⟩
  have := (h 0).2
  simp at this
  norm_num at this

/-- The line is a unit vector. -/
theorem long_not_mem : (![0, 0, 2], (0 : Fin 2 → Fin 2 → ℂ)) ∉ resolvedConifold := by
  rw [mem_resolvedConifold_iff]
  rintro ⟨h, _⟩
  simp at h
  norm_num at h

/-- The determinant of the matrix is the sum of the squares of the coordinates of the cone. -/
theorem sum_sq_quadricPoint (W : Fin 2 → Fin 2 → ℂ) :
    ∑ k, quadricPoint W k ^ 2 = W 0 0 * W 1 1 - W 0 1 * W 1 0 := by
  simp [quadricPoint, Fin.sum_univ_four]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The collapse maps the resolved conifold onto the quadric cone. -/
theorem collapse_image :
    (fun x => quadricPoint x.2) '' resolvedConifold = {z | ∑ k, z k ^ 2 = 0} := by
  ext z
  refine ⟨fun ⟨x, hx, hz⟩ => ?_, fun hz => ?_⟩
  · rw [Set.mem_ofPred_eq, ← hz, sum_sq_quadricPoint]
    exact det_eq_zero (n := x.1) hx
  · have hW : quadricMatrix z ∈ Prod.snd '' resolvedConifold := by
      rw [image_snd_resolvedConifold, Set.mem_ofPred_eq, Matrix.det_fin_two]
      rw [Set.mem_ofPred_eq, ← quadricPoint_quadricMatrix z, sum_sq_quadricPoint] at hz
      exact hz
    obtain ⟨x, hx, he⟩ := hW
    exact ⟨x, hx, by simp only [he, quadricPoint_quadricMatrix]⟩

/-- Exactly the zero section is collapsed to the vertex. -/
theorem collapse_eq_zero_iff {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold) :
    quadricPoint x.2 = 0 ↔ x ∈ zeroSection := by
  rw [mem_zeroSection_iff_snd_eq_zero hx]
  refine ⟨fun h => ?_, fun h => funext fun k => ?_⟩
  · rw [← quadricMatrix_quadricPoint x.2, h]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix]
  · fin_cases k <;> simp [h, quadricPoint]

/-- The collapse is injective off the zero section. -/
theorem collapse_injOn :
    Set.InjOn (fun x => quadricPoint x.2) (resolvedConifold \ zeroSection) :=
  fun x hx y hy h => injOn_snd_resolvedConifold hx hy
    ((quadricMatrix_quadricPoint x.2).symm.trans
      ((congrArg quadricMatrix h).trans (quadricMatrix_quadricPoint y.2)))

/-- The coordinates of the cone in terms of the entries. -/
theorem quadricPoint_value :
    quadricPoint ![![1, 2], ![4, 8]] = ![9 / 2, 7 / 2 * Complex.I, -1, -3 * Complex.I] := by
  funext k
  fin_cases k <;> simp [quadricPoint] <;> ring

/-- The zero section consists of the points with both vectors zero, one over each line. -/
theorem mem_zeroSection (n : Fin 3 → ℝ) (W : Fin 2 → Fin 2 → ℂ) :
    (n, W) ∈ zeroSection ↔ n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 ∧ W = 0 := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨((mem_resolvedConifold_iff _ _).1 h).1, h'⟩
  · rintro ⟨h, rfl⟩
    refine ⟨(mem_resolvedConifold_iff _ _).2 ⟨h, fun j => ?_⟩, rfl⟩
    simp

/-- A point over the north pole with a nonzero vector is off the zero section. -/
theorem north_not_mem_zeroSection :
    (![0, 0, 1], ![![1, 0], ![0, 0]]) ∉ zeroSection := by
  rintro ⟨_, h⟩
  exact one_ne_zero (congrFun (congrFun h 0) 0)

/-- The centre of the chart at the north pole. -/
theorem northCentre_mem : (![0, 0, 1], (0 : Fin 2 → Fin 2 → ℂ)) ∈ resolvedConifold :=
  ((mem_zeroSection _ _).2 ⟨by simp, rfl⟩).1

/-- The chart directions `du`, `ds`, `dt` at the north pole are tangent. -/
theorem chart_tangent (a s t : ℂ) :
    (![2 * a.re, 2 * a.im, 0], ![![s, t], ![0, 0]]) ∈
      resolvedConifoldTangent (![0, 0, 1], 0) := by
  rw [mem_tangent_iff northCentre_mem]
  refine ⟨by simp, fun j => ?_⟩
  fin_cases j <;> simp

/-- Along a fibre with a vector `(1, 0)` a motion of the line moves the vector. -/
theorem moving_line_tangent :
    (![2, 0, 0], ![![0, 0], ![1, 0]]) ∈
        resolvedConifoldTangent (![0, 0, 1], ![![1, 0], ![0, 0]]) ∧
      (![2, 0, 0], (0 : Fin 2 → Fin 2 → ℂ)) ∉
        resolvedConifoldTangent (![0, 0, 1], ![![1, 0], ![0, 0]]) ∧
      (![0, 0, 1], (0 : Fin 2 → Fin 2 → ℂ)) ∉ resolvedConifoldTangent (![0, 0, 1], 0) := by
  have hx := north_mem 1 0
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [mem_tangent_iff hx]
    refine ⟨by simp, fun j => ?_⟩
    fin_cases j <;> simp
    norm_num
  · rw [mem_tangent_iff hx] at h
    have := (h.2 0).2
    simp at this
  · rw [mem_tangent_iff northCentre_mem] at h
    simp at h

/-- The tangent vectors are the velocities of the curves of the resolved conifold. -/
theorem tangent_eq_velocities {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold) :
    resolvedConifoldTangent x = {v | ∃ c : ℝ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      c 0 = x ∧ (∀ᶠ t in nhds 0, c t ∈ resolvedConifold) ∧ HasDerivAt c v 0} :=
  Set.ext fun v => mem_resolvedConifoldTangent_iff_exists_curve hx v

/-- A pair outside the resolved conifold has no tangent vectors, not even zero. -/
theorem tangent_off_conifold :
    resolvedConifoldTangent (![0, 0, 2], (0 : Fin 2 → Fin 2 → ℂ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => long_not_mem h.1

/-- The complex structure at the north pole: a quarter turn from the first axis to the second. -/
theorem complexStructure_north :
    complexStructure (![0, 0, 1], 0) (![1, 0, 0], ![![1, 0], ![0, 0]]) =
      (![0, 1, 0], ![![Complex.I, 0], ![0, 0]]) := by
  refine Prod.ext ?_ ?_
  · funext i; fin_cases i <;> simp [complexStructure, crossProduct]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [complexStructure]

/-- The complex structure preserves tangent vectors. -/
theorem complexStructure_tangent (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ resolvedConifold) (hv : v ∈ resolvedConifoldTangent x) :
    complexStructure x v ∈ resolvedConifoldTangent x := by
  obtain ⟨n, W⟩ := x
  obtain ⟨u, V⟩ := v
  have hx₀ := hx
  rw [mem_resolvedConifold_iff] at hx
  rw [mem_tangent_iff hx₀] at hv
  obtain ⟨hn, hx⟩ := hx
  obtain ⟨hu, hv⟩ := hv
  show (n ⨯₃ u, Complex.I • V) ∈ _
  rw [mem_tangent_iff hx₀]
  have hnc : (n 0 : ℂ) * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by exact_mod_cast hn
  have huc : (n 0 : ℂ) * u 0 + n 1 * u 1 + n 2 * u 2 = 0 := by exact_mod_cast hu
  refine ⟨by simp [cross_apply]; ring, fun j => ?_⟩
  obtain ⟨a, b⟩ := hx j
  obtain ⟨c, d⟩ := hv j
  simp [cross_apply]
  constructor
  · linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
      Complex.I * c + Complex.I * (u 2 : ℂ) * a +
        Complex.I * ((u 0 : ℂ) - u 1 * Complex.I) * b - Complex.I * W 0 j * huc
  · linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
      Complex.I * d + Complex.I * ((u 0 : ℂ) + u 1 * Complex.I) * a -
        Complex.I * (u 2 : ℂ) * b - Complex.I * W 1 j * huc

/-- The complex structure squares to minus one on vectors tangent to the sphere. -/
theorem complexStructure_sq (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ resolvedConifold) (hv : v ∈ resolvedConifoldTangent x) :
    complexStructure x (complexStructure x v) = -v := by
  obtain ⟨n, W⟩ := x
  obtain ⟨u, V⟩ := v
  rw [mem_tangent_iff hx] at hv
  rw [mem_resolvedConifold_iff] at hx
  have hn := hx.1
  have hu := hv.1
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i <;> simp [complexStructure, cross_apply]
    · linear_combination n 0 * hu - u 0 * hn
    · linear_combination n 1 * hu - u 1 * hn
    · linear_combination n 2 * hu - u 2 * hn
  · funext i j
    simp [complexStructure, ← mul_assoc]

/-- The vectors `∂u, ∂s, ∂t` of the chart at the line of `(1, u)` for `u = 0`, as a family. -/
def chartFrame (c : ℂ) : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  ![(![2 * c.re, 2 * c.im, 0], 0), (0, ![![1, 0], ![0, 0]]), (0, ![![0, 1], ![0, 0]])]

/-- The six orderings of three elements. -/
theorem sum_perm_three (f : Equiv.Perm (Fin 3) → ℂ) :
    ∑ σ, f σ = f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `Ω` is `du ∧ ds ∧ dt` at the north pole, complex linear in `∂u`. -/
theorem holomorphicVolume_north (c : ℂ) (W : Fin 2 → Fin 2 → ℂ) :
    holomorphicVolume (![0, 0, 1], W) (chartFrame c) = c := by
  rw [holomorphicVolume, sum_perm_three]
  simp [chartFrame, lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  apply Complex.ext <;> simp <;> ring

/-- Exchanging `∂s` and `∂t` changes the sign of `Ω`. -/
theorem holomorphicVolume_swap (W : Fin 2 → Fin 2 → ℂ) :
    holomorphicVolume (![0, 0, 1], W) ![(![2, 0, 0], 0), (0, ![![0, 1], ![0, 0]]),
      (0, ![![1, 0], ![0, 0]])] = -1 := by
  rw [holomorphicVolume, sum_perm_three]
  simp [lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- `Ω` is alternating in all three vectors: permuting them multiplies the value by the sign. -/
theorem holomorphicVolume_comp_perm (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (τ : Equiv.Perm (Fin 3)) :
    holomorphicVolume x (v ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * holomorphicVolume x v := by
  rw [holomorphicVolume, holomorphicVolume, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have h : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
    Equiv.Perm.mul_apply, Function.comp_apply, ← mul_assoc, h, one_mul]

/-- At the line of `(1, 1)` the chart frame again has value one. -/
theorem holomorphicVolume_equator :
    holomorphicVolume (![1, 0, 0], 0) ![(![0, 0, -1], 0), (0, ![![1, 0], ![1, 0]]),
      (0, ![![0, 1], ![0, 1]])] = 1 := by
  rw [holomorphicVolume, sum_perm_three]
  simp [lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- At the south pole the chart `(ũ, 1)` gives `-dũ ∧ ds̃ ∧ dt̃`. -/
theorem holomorphicVolume_south :
    holomorphicVolume (![0, 0, -1], 0) ![(![2, 0, 0], 0), (0, ![![0, 0], ![1, 0]]),
      (0, ![![0, 0], ![0, 1]])] = -1 := by
  rw [holomorphicVolume, sum_perm_three]
  simp [lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- The derivative of the projection in the direction zero. -/
theorem lineProjectionDeriv_zero : lineProjectionDeriv 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lineProjectionDeriv]

/-- The quarter turn multiplies the differential of the line by `i` on the line. -/
theorem deriv_cross_mul {n u : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hu : n ⬝ᵥ u = 0) :
    lineProjectionDeriv (n ⨯₃ u) * lineProjection n =
      Complex.I • (lineProjectionDeriv u * lineProjection n) := by
  rw [lineProjectionDeriv_cross hu, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.smul_mul, lineProjection_mul_self hn, one_mul, two_nsmul, add_sub_cancel_right]

/-- `Ω` is complex linear in each argument: the complex structure in one of them multiplies the
value by `i`. -/
theorem holomorphicVolume_complexStructure (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ resolvedConifold) (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (k : Fin 3)
    (hv : v k ∈ resolvedConifoldTangent x) :
    holomorphicVolume x (Function.update v k (complexStructure x (v k))) =
      Complex.I * holomorphicVolume x v := by
  have hcol : ∀ (V : Fin 2 → Fin 2 → ℂ) (j : Fin 2),
      (fun i => (Complex.I • V) i j) = Complex.I • fun i => V i j := fun V j => rfl
  have hline : v k ∈ resolvedConifoldTangent x → ∀ w : Fin 2 → ℂ,
      (!![0, 1; -1, 0] * lineProjectionDeriv (x.1 ⨯₃ (v k).1)) *ᵥ (lineProjection x.1 *ᵥ w) =
        Complex.I •
          ((!![0, 1; -1, 0] * lineProjectionDeriv (v k).1) *ᵥ (lineProjection x.1 *ᵥ w)) := by
    intro h w
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, deriv_cross_mul hx.1 h.2.1, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  simp only [holomorphicVolume, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hne : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j h h' => h (σ.injective h')
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hv hline ⊢
  · rw [Function.update_self, Function.update_of_ne (hne 1 0 (by decide)),
      Function.update_of_ne (hne 2 0 (by decide))]
    simp only [complexStructure]
    rw [hline hv, dotProduct_smul, smul_eq_mul]
    ring
  · rw [Function.update_self, Function.update_of_ne (hne 0 1 (by decide)),
      Function.update_of_ne (hne 2 1 (by decide))]
    simp only [complexStructure]
    rw [hcol, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    ring
  · rw [Function.update_self, Function.update_of_ne (hne 0 2 (by decide)),
      Function.update_of_ne (hne 1 2 (by decide))]
    simp only [complexStructure]
    rw [hcol, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring

/-- A direction of the line, moved along with the matrix, is tangent. -/
theorem moved_line_tangent {n u : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ}
    (hx : (n, W) ∈ resolvedConifold) (hu : n ⬝ᵥ u = 0) :
    (u, Matrix.of.symm (lineProjectionDeriv u * Matrix.of W)) ∈
      resolvedConifoldTangent (n, W) := by
  refine ⟨hx, hu, ?_⟩
  simp only [dotProduct, Fin.sum_univ_three] at hu
  have h : lineProjectionDeriv u * lineProjection n + lineProjection n * lineProjectionDeriv u =
      lineProjectionDeriv u := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [lineProjectionDeriv, lineProjection] <;>
      apply Complex.ext <;> simp <;>
      first | ring1 | linear_combination (1 / 2 : ℝ) * hu
  simp only [Equiv.apply_symm_apply]
  conv_rhs => rw [← h, Matrix.add_mul, Matrix.mul_assoc, hx.2, Matrix.mul_assoc]

/-- The frame of a motion `u` of the line and of the vector `e` of the line in either column. -/
def lineFrame (u : Fin 3 → ℝ) (W : Fin 2 → Fin 2 → ℂ) (e : Fin 2 → ℂ) :
    Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  ![(u, Matrix.of.symm (lineProjectionDeriv u * Matrix.of W)),
    (0, fun i => ![e i, 0]), (0, fun i => ![0, e i])]

/-- Such a frame is tangent when `e` is in the line. -/
theorem lineFrame_tangent {n u : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ} {e : Fin 2 → ℂ}
    (hx : (n, W) ∈ resolvedConifold) (hu : n ⬝ᵥ u = 0) (he : lineProjection n *ᵥ e = e)
    (i : Fin 3) : lineFrame u W e i ∈ resolvedConifoldTangent (n, W) := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [Matrix.mulVec, dotProduct] at h0 h1
  fin_cases i
  · exact moved_line_tangent hx hu
  all_goals
    refine ⟨hx, by simp [lineFrame], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lineFrame, lineProjectionDeriv_zero, Matrix.mul_apply, h0, h1]

/-- On such a frame only one of the six orderings contributes. -/
theorem holomorphicVolume_lineFrame {n u : Fin 3 → ℝ} (W : Fin 2 → Fin 2 → ℂ) {e : Fin 2 → ℂ}
    (he : lineProjection n *ᵥ e = e) :
    holomorphicVolume (n, W) (lineFrame u W e) =
      e ⬝ᵥ ((!![0, 1; -1, 0] * lineProjectionDeriv u) *ᵥ e) := by
  have h0 : (fun _ : Fin 2 => (0 : ℂ)) = 0 := rfl
  rw [holomorphicVolume, sum_perm_three]
  simp [lineFrame, lineProjectionDeriv_zero, Equiv.swap_apply_def, he, h0]

/-- In the chart `(1, ζ)` around the north pole the frame `∂u, ∂s, ∂t` has value one at every
point, with `ζ` any complex number. -/
theorem holomorphicVolume_chart {n : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ}
    (hx : (n, W) ∈ resolvedConifold) (hn : 1 + n 2 ≠ 0) :
    let v := lineFrame ![1 + n 2 - n 0 * n 0, -(n 0 * n 1), -(n 0 * (1 + n 2))] W
      ![1, ((n 0 : ℂ) + n 1 * Complex.I) / (1 + n 2)]
    (∀ i, v i ∈ resolvedConifoldTangent (n, W)) ∧ holomorphicVolume (n, W) v = 1 := by
  have h1 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := ((mem_resolvedConifold_iff _ _).1 hx).1
  have ha : (1 + n 2 : ℂ) ≠ 0 := by exact_mod_cast hn
  have hzz : ((n 0 : ℂ) + n 1 * Complex.I) * ((n 0 : ℂ) - n 1 * Complex.I) =
      (1 + n 2) * (1 - n 2) := by
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination h1
  set z := (n 0 : ℂ) + n 1 * Complex.I with hz
  set zb := (n 0 : ℂ) - n 1 * Complex.I with hzb
  have hsum : z + zb = 2 * n 0 := by rw [hz, hzb]; ring
  have he : lineProjection n *ᵥ ![1, z / (1 + n 2)] = ![1, z / (1 + n 2)] := by
    funext i
    fin_cases i <;> simp [lineProjection, Matrix.mulVec, dotProduct, ← hz, ← hzb] <;> field_simp
    · linear_combination hzz
    · ring
  intro v
  refine ⟨lineFrame_tangent hx ?_ he, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination -(n 0) * h1
  · rw [holomorphicVolume_lineFrame W he]
    simp [lineProjectionDeriv, dotProduct, Matrix.mulVec, Matrix.mul_apply]
    field_simp
    have hw : ((1 + n 2 - n 0 * n 0 : ℝ) : ℂ) + (-(n 0 * n 1) : ℝ) * Complex.I =
        1 + n 2 - n 0 * z := by rw [hz]; push_cast; ring
    have hw' : ((1 + n 2 - n 0 * n 0 : ℝ) : ℂ) - (-(n 0 * n 1) : ℝ) * Complex.I =
        1 + n 2 - n 0 * zb := by rw [hzb]; push_cast; ring
    push_cast at hw hw'
    linear_combination (1 + n 2 : ℂ) ^ 2 * hw - z ^ 2 * hw' + (n 0 * z + (1 + n 2)) * hzz -
      (1 + n 2) * z * hsum

/-- `Ω` vanishes nowhere: at every point some tangent frame has nonzero value. -/
theorem holomorphicVolume_nowhere_zero (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ resolvedConifold) :
    ∃ v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      (∀ i, v i ∈ resolvedConifoldTangent x) ∧ holomorphicVolume x v ≠ 0 := by
  obtain ⟨n, W⟩ := x
  by_cases hn : 1 + n 2 = 0
  · have h1 := ((mem_resolvedConifold_iff _ _).1 hx).1
    have h2 : n 2 = -1 := by linarith
    have h0 : n 0 = 0 := by nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
    have h3 : n 1 = 0 := by nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
    have he : lineProjection n *ᵥ ![0, 1] = ![0, 1] := by
      funext i
      fin_cases i <;> simp [lineProjection, h0, h2, h3]
      norm_num
    refine ⟨lineFrame ![1, 0, 0] W ![0, 1], lineFrame_tangent hx ?_ he, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three, h0]
    · rw [holomorphicVolume_lineFrame W he]
      simp [lineProjectionDeriv, Matrix.vecHead, Matrix.vecTail]
  · exact ⟨_, (holomorphicVolume_chart hx hn).1, by
      rw [(holomorphicVolume_chart hx hn).2]; exact one_ne_zero⟩

/-- The cone form plus a positive multiple of the area form of the line is Kähler and asymptotic
to the cone form. -/
theorem standardForm_example (c : ℝ) (hc : 0 < c) :
    IsKahlerForm (standardForm c) ∧ IsAsymptoticToConeForm (standardForm c) :=
  ⟨standardForm_isKahlerForm c hc, standardForm_isAsymptotic c⟩

/-- The transition pulls the flat form of the matrix coordinates back to the canonical form of the
cotangent bundle of the sphere, with sign and factor. -/
theorem coneForm_pullback (a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hu : u ∈ cotangentSphereTangent a)
    (hv : v ∈ cotangentSphereTangent a) :
    coneForm ![fderiv ℝ conifoldMap a u, fderiv ℝ conifoldMap a v] =
      canonicalForm a ![u, v] :=
  coneForm_conifoldMap a u v ha hp hu hv

/-- **The transition is symplectic**: in the coordinates `z = x + i y` of the quadric it pulls
`∑ dxₖ ∧ dyₖ` back to the canonical form. -/
theorem sum_fderiv_conifoldMap {a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hu : u ∈ cotangentSphereTangent a)
    (hv : v ∈ cotangentSphereTangent a) :
    let dz (w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℂ :=
      quadricPoint (fderiv ℝ conifoldMap a w).2
    ∑ k, ((dz u k).re * (dz v k).im - (dz v k).re * (dz u k).im) = canonicalForm a ![u, v] := by
  rw [← coneForm_pullback a u v ha hp hu hv, coneForm_apply]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, quadricPoint]
  ring

open Filter Topology FurtherNotions.SkeinCountTests in
/-- **The transition is the limit of the smoothings**: for `ε > 0` the quadric `∑ zₖ² = ε` is the
cotangent bundle of the sphere by a symplectic diffeomorphism, and for `ε → 0` this becomes the
transition, followed by the collapse onto the cone. -/
theorem exists_smoothing_tendsto_conifoldMap :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → ℂ)
      (Φ' : (Fin 4 → ℂ) → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
      (∀ ε > 0, Set.BijOn (Φ ε) cotangentSphere {z | ∑ k, z k ^ 2 = (ε : ℂ)} ∧
        ContDiff ℝ ∞ (Φ ε) ∧
        (∀ a ∈ cotangentSphere, Φ' (Φ ε a) = a ∧ ContDiffAt ℝ ∞ Φ' (Φ ε a)) ∧
        ∀ a, ∀ u ∈ cotangentSphereTangent a, ∀ v ∈ cotangentSphereTangent a,
          ∑ k, ((fderiv ℝ (Φ ε) a u k).re * (fderiv ℝ (Φ ε) a v k).im -
            (fderiv ℝ (Φ ε) a v k).re * (fderiv ℝ (Φ ε) a u k).im) = canonicalForm a ![u, v]) ∧
      ∀ a ∈ cotangentSphere, a.2 ≠ 0 →
        Tendsto (fun ε => Φ ε a) (𝓝 0) (𝓝 (quadricPoint (conifoldMap a).2)) :=
  ⟨deformedPoint, deformedInverse, fun _ hε => ⟨bijOn_deformedPoint hε, contDiff_deformedPoint hε,
    fun _ ha => ⟨deformedInverse_deformedPoint hε ha,
      contDiffAt_deformedInverse hε (sum_sq_deformedPoint hε ha)⟩,
    fun _ _ hu _ hv => sum_fderiv_deformedPoint hε hu hv⟩,
    fun _ ha hp => tendsto_deformedPoint ha hp⟩

/-- The flat form of the matrix coordinates has no discrepancy on `T^*S³ ∖ S³`. -/
theorem coneForm_discrepancy (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : conifoldDiscrepancy (standardForm 0) a = 0 :=
  conifoldDiscrepancy_coneForm a ha hp

/-- The zero form is not Kähler. -/
theorem zero_not_isKahlerForm : ¬ IsKahlerForm 0 := by
  rintro ⟨_, h⟩
  have h2 := (h _ (north_mem 0 0)).2.2 (![1, 0, 0], 0) (by
    rw [mem_tangent_iff (north_mem 0 0)]
    refine ⟨by simp, fun j => ?_⟩
    fin_cases j <;> simp) (by
    intro h
    simpa using congrFun (congrArg Prod.fst h) 0)
  simp at h2

/-- The negative of the cone form fails positivity on the fibres. -/
theorem neg_not_isKahlerForm : ¬ IsKahlerForm fun x => -standardForm 1 x := by
  rintro ⟨_, h⟩
  have h2 := (h _ (north_mem 0 0)).2.2 (0, ![![1, 0], ![0, 0]]) (by
    rw [mem_tangent_iff (north_mem 0 0)]
    refine ⟨by simp, fun j => ?_⟩
    fin_cases j <;> simp) (by
    intro h
    simpa using congrFun (congrFun (congrArg Prod.snd h) 0) 0)
  simp [standardForm, coneForm_apply, areaForm_apply, complexStructure, Fin.sum_univ_two] at h2
  linarith

/-- A cone form weighted by a function of the point of `ℂP¹`, added to the standard form, leaves
the form positive and of type `(1, 1)`, but its differential is `d(exp n₀) ∧ coneForm`, which is not
zero on `∂u, ∂s, i ∂s`. -/
theorem baseWeighted_not_isKahlerForm :
    ¬ IsKahlerForm fun x => standardForm 1 x + Real.exp (x.1 0) • coneForm := by
  rintro ⟨-, h⟩
  have hD : ∀ y, HasFDerivAt (fun x => standardForm 1 x + Real.exp (lineCoord 0 x) • coneForm)
      (standardLinear 1 + (Real.exp (lineCoord 0 y) • lineCoord 0).smulRight coneForm) y :=
    fun y => (((contDiff_standardForm 1).differentiable (by simp) y).hasFDerivAt.congr_fderiv
      (fderiv_standardForm 1 y)).add ((lineCoord 0).hasFDerivAt.exp.smul_const coneForm)
  have h3 := (h _ northCentre_mem).1 _ (chart_tangent 1 0 0) _ (chart_tangent 0 1 0) _
    (chart_tangent 0 Complex.I 0)
  change extDeriv (fun x => standardForm 1 x + Real.exp (lineCoord 0 x) • coneForm) _ _ = 0 at h3
  rw [extDeriv, (hD _).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h3
  simp [Fin.sum_univ_succ, standardLinear, lineCoord, Fin.removeNth, coneForm, antisymm,
    ContinuousAlternatingMap.ofSubsingletonLIE, matrixRe, matrixIm,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h3

/-- Half of `dX₀₀ ∧ dY₀₁`, for `W = X + i Y`, added to the standard form leaves a closed positive
form, which distinguishes `(∂s, i ∂t)` from its image under the complex structure. -/
theorem mixedType_not_isKahlerForm : ¬ IsKahlerForm fun x =>
    standardForm 1 x + (1 / 2 : ℝ) • antisymm ((matrixRe 0 0).smulRight (matrixIm 0 1)) := by
  rintro ⟨-, h⟩
  have h2 := (h _ northCentre_mem).2.1 _ (chart_tangent 0 1 0) _ (chart_tangent 0 0 Complex.I)
  simp [standardForm, coneForm_apply, areaForm_apply, antisymm_apply, complexStructure, matrixRe,
    matrixIm, cross_apply] at h2

theorem hasDerivAt_sphericalPoint_polar (θ φ : ℝ) :
    HasDerivAt (fun t => sphericalPoint t φ) ![cos θ * cos φ, cos θ * sin φ, -sin θ] θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sphericalPoint] using (hasDerivAt_sin θ).mul_const (cos φ)
  · simpa [sphericalPoint] using (hasDerivAt_sin θ).mul_const (sin φ)
  · simpa [sphericalPoint] using hasDerivAt_cos θ

theorem hasDerivAt_sphericalPoint_azimuth (θ φ : ℝ) :
    HasDerivAt (fun t => sphericalPoint θ t) ![-(sin θ * sin φ), sin θ * cos φ, 0] φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sphericalPoint] using (hasDerivAt_cos φ).const_mul (sin θ)
  · simpa [sphericalPoint] using (hasDerivAt_sin φ).const_mul (sin θ)
  · simpa [sphericalPoint] using hasDerivAt_const φ (cos θ)

/-- The integral of `c sin θ` over the coordinate rectangle of the sphere. -/
theorem integral_sin_rectangle (c : ℝ) :
    (∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), c * sin θ) = 4 * π * c := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [integral_sin]
  simp
  ring

/-- The standard form has area `4πc` on the zero section. -/
theorem zeroSectionArea_standardForm (c : ℝ) : zeroSectionArea (standardForm c) = 4 * π * c := by
  rw [← integral_sin_rectangle c, zeroSectionArea, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  rw [((hasDerivAt_sphericalPoint_polar θ φ).prodMk (hasDerivAt_const θ _)).deriv,
    ((hasDerivAt_sphericalPoint_azimuth θ φ).prodMk (hasDerivAt_const φ _)).deriv]
  simp [standardForm, coneForm_apply, areaForm_apply, sphericalPoint]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  left
  linear_combination sin θ * (sin θ ^ 2 + cos θ ^ 2) * h2 + sin θ * h1

theorem comp_vec₂ {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

/-- The reading `(q, p) ↦ (p₃, p₂, p₁)` of the covectors at the point `(1, 0, 0, 0)`. -/
def fibreReading : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (ContinuousLinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj (![3, 2, 1] i : Fin 4)).comp
    (ContinuousLinearMap.snd ℝ _ _)).prod 0

/-- The inclusion `n ↦ (0, n₂, n₁, n₀)` of `ℝ³` in the covectors at `(1, 0, 0, 0)`. -/
def fibreLift : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight
      (EuclideanSpace.single 1 (1 : ℝ)) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight
      (EuclideanSpace.single 2 (1 : ℝ)) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight
      (EuclideanSpace.single 3 (1 : ℝ))

theorem fibreLift_apply (v : Fin 3 → ℝ) :
    (!₂[0, v 2, v 1, v 0] : EuclideanSpace ℝ (Fin 4)) = fibreLift v := by
  ext k
  fin_cases k <;> simp [fibreLift]

/-- The solid-angle form of the fibre has period `4π`: the orientation is that of
`(p₃, p₂, p₁)`. -/
theorem fibreSpherePeriod_solidAngle :
    fibreSpherePeriod (fun y => (areaForm (fibreReading y)).compContinuousLinearMap fibreReading)
      = 4 * π := by
  rw [← mul_one (4 * π), ← integral_sin_rectangle 1, fibreSpherePeriod, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  simp only [fibreLift_apply]
  rw [((hasDerivAt_const θ _).prodMk
      (fibreLift.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphericalPoint_polar θ φ))).deriv,
    ((hasDerivAt_const φ _).prodMk
      (fibreLift.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sphericalPoint_azimuth θ φ))).deriv]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    comp_vec₂]
  simp [areaForm_apply, fibreReading, fibreLift, sphericalPoint]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination sin θ * (sin θ ^ 2 + cos θ ^ 2) * h2 + sin θ * h1

/-- The four coordinate axes as covectors at `(1, 0, 0, 0)` go to the three coordinate lines. -/
theorem conifoldMap_axes :
    conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) =
        (![0, 0, 1], ![![2, 0], ![0, 0]]) ∧
      conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 2 1) =
        (![0, 1, 0], ![![1, -Complex.I], ![Complex.I, 1]]) ∧
      conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 3 1) =
        (![1, 0, 0], ![![1, 1], ![1, 1]]) := by
  have h : ∀ k : Fin 4, k ≠ 0 →
      ((EuclideanSpace.single 0 1, EuclideanSpace.single k 1) :
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈ cotangentSphere :=
    fun k hk => ⟨by simp, by simp [EuclideanSpace.inner_single_left, Ne.symm hk]⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [conifoldMap_eq (h _ (by decide)) (by simp)] <;>
    refine Prod.ext ?_ ?_
  all_goals
    funext i
    fin_cases i <;>
      simp [coneLift, columnLine, quadricMatrix, conePoint, Fin.sum_univ_two,
        Complex.normSq_apply] <;> norm_num

/-- On `T^*S³ ∖ S³` the transition inverts the collapse: its image lies over the point
`√|p| q - i p / √|p|` of the cone. -/
theorem collapse_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (k : Fin 4) :
    quadricPoint (conifoldMap a).2 k = ⟨√‖a.2‖ * a.1 k, -(a.2 k / √‖a.2‖)⟩ := by
  rw [conifoldMap_eq ha hp, coneLift, quadricPoint_quadricMatrix]
  apply Complex.ext <;> simp [conePoint]

/-- The transition is a bijection from `T^*S³ ∖ S³` onto `X ∖ P`, smooth there. -/
theorem conifoldMap_bijOn :
    Set.BijOn conifoldMap {a | a ∈ cotangentSphere ∧ a.2 ≠ 0} (resolvedConifold \ zeroSection) ∧
      ∀ a ∈ cotangentSphere, a.2 ≠ 0 → ContDiffAt ℝ ∞ conifoldMap a :=
  ⟨⟨fun _ ha => conifoldMap_mem ha.1 ha.2, injOn_conifoldMap, fun x hx =>
      ⟨conifoldInverse x, ⟨(conifoldMap_conifoldInverse hx).1,
        (conifoldMap_conifoldInverse hx).2.1⟩, (conifoldMap_conifoldInverse hx).2.2⟩⟩,
    fun _ ha hp => contDiffAt_conifoldMap ha hp⟩

/-- Over `p = 0`, and where `q = 0`, there is no point of the resolved conifold. -/
theorem conifoldMap_default :
    conifoldMap (EuclideanSpace.single 0 1, 0) = (0, 0) ∧
      conifoldMap (0, EuclideanSpace.single 1 1) = (0, 0) ∧
      ((0, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∉ resolvedConifold := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [conifoldMap, if_neg]
    exact fun h => h.2 (by simp [cotangentRetraction])
  · rw [conifoldMap, if_neg]
    rintro ⟨h, -⟩
    simpa [cotangentRetraction] using h.1
  · simpa [dotProduct] using h.1

/-- The radial flow preserves the resolved conifold and at time two multiplies `W` by `e`. -/
theorem conifoldFlow_spec (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    conifoldFlow 2 x = (x.1, exp 1 • x.2) ∧ conifoldFlow 0 x = x ∧
      ∀ s, x ∈ resolvedConifold → conifoldFlow s x ∈ resolvedConifold := by
  refine ⟨by simp [conifoldFlow], by simp [conifoldFlow], fun s hx => ⟨hx.1, ?_⟩⟩
  change lineProjection x.1 * Matrix.of (exp (s / 2) • x.2) = Matrix.of (exp (s / 2) • x.2)
  rw [← Matrix.smul_of, Matrix.mul_smul, hx.2]

/-- The zero section is fixed by the radial flow. -/
theorem conifoldFlow_zeroSection (s : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ zeroSection) : conifoldFlow s x = x :=
  Prod.ext rfl (by simp [conifoldFlow, hx.2])

/-- The transition carries the Liouville flow, which multiplies the covector by `e^s`, to the
radial flow at the same time. -/
theorem conifoldFlow_eq_liouvilleFlow (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (ha : a ∈ cotangentSphere)
    (hp : a.2 ≠ 0) :
    conifoldFlow s (conifoldMap a) = conifoldMap (a.1, exp s • a.2) ∧
      conifoldInverse (conifoldFlow s (conifoldMap a)) = liouvilleFlow s a := by
  refine ⟨(conifoldMap_liouvilleFlow s a).symm, ?_⟩
  rw [← conifoldMap_liouvilleFlow, conifoldInverse_conifoldMap (a := liouvilleFlow s a) ?_ ?_]
  · exact ⟨ha.1, by simp [liouvilleFlow, inner_smul_right, ha.2]⟩
  · exact smul_ne_zero (exp_pos s).ne' hp

/-- The radial flow at time `s` is the transition's image of multiplying the covector by `e^s`:
this fixes the factor `1/2` of its exponent. -/
theorem conifoldFlow_conifoldMap (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (ha : a ∈ cotangentSphere)
    (hp : a.2 ≠ 0) :
    conifoldFlow s (conifoldMap a) = conifoldMap (a.1, exp s • a.2) :=
  (conifoldFlow_eq_liouvilleFlow s a ha hp).1

/-- At the negative end the radial flow converges to the point of the zero section below, so the
zero section fills that end in. -/
theorem conifoldFlow_tendsto_zeroSection (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hx : x ∈ resolvedConifold) :
    Filter.Tendsto (fun s => conifoldFlow s x) Filter.atBot (nhds (x.1, 0)) ∧
      (x.1, 0) ∈ zeroSection := by
  refine ⟨?_, ⟨hx.1, by simp⟩, rfl⟩
  refine tendsto_const_nhds.prodMk_nhds ?_
  simpa using (tendsto_exp_atBot.comp
    (Filter.tendsto_id.atBot_div_const two_pos)).smul_const x.2

/-- The radial flow is a one-parameter group. -/
theorem conifoldFlow_add (s t : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    conifoldFlow (s + t) x = conifoldFlow s (conifoldFlow t x) := by
  simp [conifoldFlow, smul_smul, ← exp_add, add_div]

/-- Twice the cone form is not asymptotic to the cone form. -/
theorem twice_cone_not_isAsymptotic : ¬ IsAsymptoticToConeForm fun _ => (2 : ℝ) • coneForm := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨C, hC⟩ := h 0
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
  have ha : (e 0, e 1) ∈ cotangentSphere := by
    constructor <;> simp [e, EuclideanSpace.inner_single_left]
  let u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, e 2)
  let v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (e 2, 0)
  have hun : ‖u‖ = 1 := by simp [u, e, Prod.norm_def]
  have hvn : ‖v‖ = 1 := by simp [v, e, Prod.norm_def]
  have key : ∀ s, 0 ≤ s → exp s ≤ C * exp ((1 - ε) * s) := by
    intro s hs
    let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
    have hL : liouvilleFlow s = L := rfl
    have has : L (e 0, e 1) ∈ cotangentSphere := by
      rw [← hL]
      exact (CotangentSphereTest.liouvilleFlow_scales s _ ha (0, 0)).1
    have hsp : (L (e 0, e 1)).2 ≠ 0 :=
      smul_ne_zero (exp_pos s).ne' (fun h => by simpa [e] using congrArg (fun x => x 1) h)
    have htu : L u ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, u, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have htv : L v ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, v, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have hval : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun _ => (2 : ℝ) • coneForm)
        (e 0, e 1) ![u, v] = exp s := by
      rw [pullbackTwoForm_apply, hL, L.fderiv, conifoldDiscrepancy_tangent _ has hsp htu htv,
        ContinuousAlternatingMap.smul_apply, coneForm_conifoldMap _ _ _ has hsp htu htv,
        canonicalForm_apply]
      simp [L, u, v, e, inner_smul_left]
      ring
    have h1 := hC s hs (e 0, e 1) ha (by simp [e])
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 := ContinuousAlternatingMap.le_opNorm (pullbackTwoForm (liouvilleFlow s)
      (conifoldDiscrepancy fun _ => (2 : ℝ) • coneForm) (e 0, e 1)) ![u, v]
    simp [hval, hun, hvn, Fin.prod_univ_two] at h2
    linarith
  have hC1 : 1 ≤ C := by simpa using key 0 le_rfl
  have h' := key (C / ε) (by positivity)
  rw [sub_mul, one_mul, exp_sub, mul_div_assoc', le_div_iff₀ (exp_pos _)] at h'
  have h3 : exp (ε * (C / ε)) ≤ C := by
    have hpos := exp_pos (C / ε)
    exact le_of_mul_le_mul_left (by linarith) hpos
  rw [mul_div_cancel₀ C hε.ne'] at h3
  linarith [add_one_le_exp C]

/-- For every positive area some Kähler form is asymptotic to the cone form. -/
theorem exists_kahler_of_area (a : ℝ) (ha : 0 < a) :
    ∃ η, IsKahlerForm η ∧ zeroSectionArea η = a ∧ IsAsymptoticToConeForm η :=
  ⟨standardForm (a / (4 * π)), standardForm_isKahlerForm _ (by positivity),
    by rw [zeroSectionArea_standardForm]; field_simp, standardForm_isAsymptotic _⟩

/-- Over the south pole the vectors are multiples of `(0, 1)`. -/
theorem south_mem : (![0, 0, -1], ![![0, 0], ![1, 1]]) ∈ resolvedConifold ∧
    (![0, 0, -1], ![![1, 1], ![0, 0]]) ∉ resolvedConifold := by
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_resolvedConifold_iff]
    refine ⟨by simp, fun j => ?_⟩
    fin_cases j <;> simp
  · rw [mem_resolvedConifold_iff] at h
    have := (h.2 0).1
    simp at this
    norm_num at this

/-- The retraction of `((2, 0, 0, 0), (1, 1, 0, 0))` is `((1, 0, 0, 0), (0, 1, 0, 0))`. -/
theorem cotangentRetraction_value :
    cotangentRetraction ((2 : ℝ) • EuclideanSpace.single 0 1,
        EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) := by
  refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
    simp [cotangentRetraction, inner_smul_left, inner_add_right, norm_smul,
      EuclideanSpace.inner_single_left]
  all_goals norm_num

/-- Off `T^*S³` the transition is that of the retracted covector. -/
theorem conifoldMap_retraction_value :
    conifoldMap ((2 : ℝ) • EuclideanSpace.single 0 1,
        EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) := by
  rw [conifoldMap_eq_coneLift_retraction (by simp) (by rw [cotangentRetraction_value]; simp),
    cotangentRetraction_value,
    conifoldMap_eq (by constructor <;> simp [EuclideanSpace.inner_single_left]) (by simp)]

/-- At time two the radial flow multiplies the matrix by `e`. -/
theorem conifoldFlow_value :
    (conifoldFlow 2 (0, fun _ _ => 1)).2 0 0 = ((exp 1 : ℝ) : ℂ) := by
  simp [conifoldFlow, Complex.real_smul]

/-- The covector `∂q₂` at `(1, 0, 0, 0)` goes to a matrix with upper right entry `-i`. -/
theorem conifoldMap_third_entry :
    (conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 2 1)).2 0 1 = -Complex.I := by
  rw [conifoldMap_axes.2.1]
  simp

/-- The covector `∂q₃` at `(1, 0, 0, 0)` lies over the first coordinate axis. -/
theorem conifoldMap_first_axis :
    (conifoldMap (EuclideanSpace.single 0 1, EuclideanSpace.single 3 1)).1 0 = 1 := by
  rw [conifoldMap_axes.2.2]
  simp

/-- The sum of the squared moduli of the fibre coordinates. -/
def fibreSq (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (x.2 i j)

/-- Over `q = (1, 0, 0, 0)`, `p = (0, r, 0, 0)` the line turns at unit speed, in a negative
sense, as `q` moves in the last two directions. -/
theorem linePart_value (r : ℝ) (hr : 0 < r) :
    linePart 1 (EuclideanSpace.single 0 1, r • EuclideanSpace.single 1 1)
      ![(EuclideanSpace.single 2 1, 0), (EuclideanSpace.single 3 1, 0)] = -1 := by
  set b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.single 0 1, r • EuclideanSpace.single 1 1) with hb
  have hbS : b ∈ cotangentSphere := by
    constructor <;> simp [hb, EuclideanSpace.inner_single_left, inner_smul_right]
  have hbp : b.2 ≠ 0 := fun h => by
    simpa [hb, hr.ne'] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have turn : ∀ (k : Fin 4) (n : ℝ → Fin 3 → ℝ) (n' : Fin 3 → ℝ), k ≠ 0 → k ≠ 1 →
      HasDerivAt n n' 0 →
      (∀ t, (coneLift (cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single k 1,
        r • EuclideanSpace.single 1 1)).1 = n t) →
      (fderiv ℝ retractedMap b (EuclideanSpace.single k 1, 0)).1 = n' := by
    intro k n n' hk hk1 hn hval
    let q : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun t =>
      (cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single k 1,
        r • EuclideanSpace.single 1 1)
    have hq : HasDerivAt q (EuclideanSpace.single k 1, 0) 0 := by
      simpa [q] using ((((hasDerivAt_cos 0).smul_const
         (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
        ((hasDerivAt_sin 0).smul_const (EuclideanSpace.single k 1))).prodMk
          (hasDerivAt_const 0 (r • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))))
    have hS : ∀ t, q t ∈ cotangentSphere := fun t => by
      refine ⟨?_, ?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real]
        simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
          Ne.symm hk]
      · simp [q, inner_add_left, inner_smul_left, inner_smul_right,
          EuclideanSpace.inner_single_left, Ne.symm hk1]
    have hd := ((contDiffAt_retractedMap b (mem_regularSet b hbS hbp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp [q, hb])
    have h1 := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hd
    refine h1.unique (hn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    simpa [Function.comp_def, retractedMap, cotangentRetraction_eq (hS t),
      conifoldMap_eq (hS t) hbp] using hval t
  have h2 := turn 2 (fun t => ![-sin t, 0, cos t]) ![-1, 0, 0] (by decide) (by decide)
    (hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using (hasDerivAt_sin (0 : ℝ)).fun_neg
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa using hasDerivAt_cos (0 : ℝ)) (fun t => by
    have h := sin_sq_add_cos_sq t
    generalize sin t = σ at h ⊢
    generalize cos t = c at h ⊢
    funext i
    fin_cases i <;> simp [coneLift, columnLine, quadricMatrix, conePoint, Fin.sum_univ_two,
      Complex.normSq_apply, norm_smul, abs_of_pos hr] <;> field_simp <;>
      rw [show (c + 1) ^ 2 + σ ^ 2 + (σ ^ 2 + (c + -1) ^ 2) = 4 by linear_combination 2 * h] <;>
      ring)
  have h3 := turn 3 (fun t => ![0, sin t, cos t]) ![0, 1, 0] (by decide) (by decide)
    (hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa using hasDerivAt_sin (0 : ℝ)
      · simpa using hasDerivAt_cos (0 : ℝ)) (fun t => by
    have h := sin_sq_add_cos_sq t
    generalize sin t = σ at h ⊢
    generalize cos t = c at h ⊢
    funext i
    fin_cases i <;> simp [coneLift, columnLine, quadricMatrix, conePoint, Fin.sum_univ_two,
      Complex.normSq_apply, norm_smul, abs_of_pos hr] <;> field_simp <;>
      rw [show (c + 1) ^ 2 + σ ^ 2 + (σ ^ 2 + (c + -1) ^ 2) = 4 by linear_combination 2 * h] <;>
      ring)
  have hn : (retractedMap b).1 = ![0, 0, 1] := by
    rw [retractedMap, cotangentRetraction_eq hbS, conifoldMap_eq hbS hbp, hb]
    funext i
    fin_cases i <;> simp [coneLift, columnLine,
      quadricMatrix, conePoint, Fin.sum_univ_two, Complex.normSq_apply, norm_smul,
      abs_of_pos hr, (sqrt_pos.2 hr).ne']
  rw [linePart, ContinuousAlternatingMap.smul_apply, pullbackTwoForm_apply, areaForm_apply, h2, h3,
    hn]
  simp

/-- The transition carries the covector `(0, n₂, n₁, n₀)` at `(1, 0, 0, 0)` over the line of
`n`. -/
theorem conifoldMap_fibre {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    let a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (EuclideanSpace.single 0 1, !₂[0, n 2, n 1, n 0])
    a ∈ cotangentSphere ∧ a.2 ≠ 0 ∧ (conifoldMap a).1 = n := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  have hN : ‖(!₂[0, n 2, n 1, n 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
    linear_combination hn
  intro a
  have ha : a ∈ cotangentSphere :=
    ⟨by simp [a], by simp [a, EuclideanSpace.inner_single_left]⟩
  have hp : a.2 ≠ 0 := norm_pos_iff.1 (hN ▸ one_pos)
  refine ⟨ha, hp, ?_⟩
  rw [conifoldMap_eq ha hp]
  funext i
  fin_cases i <;> simp [a, coneLift, columnLine, quadricMatrix, conePoint, Fin.sum_univ_two,
    Complex.normSq_apply, hN]
  all_goals
    field_simp
    grind

/-- The spherical point is a unit vector. -/
theorem sphericalPoint_unit (θ φ : ℝ) : sphericalPoint θ φ ⬝ᵥ sphericalPoint θ φ = 1 := by
  simp [dotProduct, Fin.sum_univ_three, sphericalPoint]
  linear_combination sin θ ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ

/-- The covectors of length `r` at the point to which `R` rotates `(1, 0, 0, 0)`. -/
def rotatedFibre (R : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (r θ φ : ℝ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (R (EuclideanSpace.single 0 1),
    r • R !₂[0, sphericalPoint θ φ 2, sphericalPoint θ φ 1, sphericalPoint θ φ 0])

/-- A closed form has the same period on every fibre sphere, of every radius. -/
theorem fibreSpherePeriod_rotated_fibre
    {β : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β {a | a.1 ≠ 0 ∧ a.2 ≠ 0})
    (hcl : ∀ a ∈ cotangentSphere, a.2 ≠ 0 → ∀ u ∈ cotangentSphereTangent a,
      ∀ v ∈ cotangentSphereTangent a, ∀ w ∈ cotangentSphereTangent a,
        extDeriv β a ![u, v, w] = 0)
    {A : ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hA : ContDiff ℝ ∞ A)
    (hA₀ : A 0 = ContinuousLinearMap.id ℝ _) (hiso : ∀ s x, ‖A s x‖ = ‖x‖) {r : ℝ} (hr : 0 < r) :
    sphereIntegral β (rotatedFibre (A 1) r) = fibreSpherePeriod β :=
  sphereIntegral_rotated_fibre
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
    (fun a ha hp => ⟨fun h => by simpa [h] using ha.1, hp⟩) hβ hcl hA hA₀ hiso hr

/-- The transition carries the fibre sphere to the zero section with degree one: the pulled
back area form of the line has period `4π c` on it. -/
theorem fibreSpherePeriod_linePart (c : ℝ) : fibreSpherePeriod (linePart c) = 4 * π * c := by
  rw [← integral_sin_rectangle c, fibreSpherePeriod, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  have hs := sphericalPoint_unit
  have hb := conifoldMap_fibre (hs θ φ)
  have hreg := mem_regularSet _ hb.1 hb.2.1
  let L := fibreLift
  have hline : ∀ θ φ, (retractedMap (EuclideanSpace.single 0 1, L (sphericalPoint θ φ))).1 =
      sphericalPoint θ φ := fun θ φ => by
    have h := conifoldMap_fibre (hs θ φ)
    simp only [fibreLift_apply] at h
    rw [retractedMap, cotangentRetraction_eq h.1, h.2.2]
  simp only [fibreLift_apply] at hreg ⊢
  set b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.single 0 1, L (sphericalPoint θ φ)) with hb'
  have turn : ∀ (g : ℝ → Fin 3 → ℝ) (g' : Fin 3 → ℝ) (t : ℝ), HasDerivAt g g' t →
      (EuclideanSpace.single 0 1, L (g t)) = b →
      (∀ s, (retractedMap (EuclideanSpace.single 0 1, L (g s))).1 = g s) →
      (fderiv ℝ retractedMap b
        (deriv (fun s => ((EuclideanSpace.single 0 1, L (g s)) :
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) t)).1 = g' := by
    intro g g' t hg hgt hval
    have hq := (hasDerivAt_const t (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).prodMk
      (L.hasFDerivAt.comp_hasDerivAt t hg)
    have hd := ((contDiffAt_retractedMap b hreg).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hq hgt.symm
    have h1 := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt t hd
    rw [show (fun s => ((EuclideanSpace.single 0 1, L (g s)) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) =
        fun s => (EuclideanSpace.single 0 1, (L ∘ g) s) from rfl, hq.deriv]
    exact h1.unique (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hval s))
  rw [linePart, ContinuousAlternatingMap.smul_apply,
    pullbackTwoForm_apply, areaForm_apply,
    turn _ _ θ (hasDerivAt_sphericalPoint_polar θ φ) rfl fun s => hline s φ,
    turn _ _ φ (hasDerivAt_sphericalPoint_azimuth θ φ) rfl fun s => hline θ s, hline θ φ]
  simp [sphericalPoint]
  left
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination sin θ * (sin θ ^ 2 + cos θ ^ 2) * h2 + sin θ * h1

/-- On the fibre sphere the discrepancy of the standard form has the area of the zero section as
its period. -/
theorem fibreSpherePeriod_standardForm (c : ℝ) :
    fibreSpherePeriod (conifoldDiscrepancy (standardForm c)) =
      zeroSectionArea (standardForm c) := by
  rw [zeroSectionArea_standardForm, ← fibreSpherePeriod_linePart c, fibreSpherePeriod,
    fibreSpherePeriod, sphereIntegral, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  obtain ⟨h1, h2, -⟩ := conifoldMap_fibre (sphericalPoint_unit θ φ)
  rw [conifoldDiscrepancy_standardForm c _ (mem_regularSet _ h1 h2)]

/-- For a Kähler form the discrepancy is closed on `T^*S³ ∖ S³`, with the area of the zero section
as its period. -/
theorem conifoldDiscrepancy_kahler {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm η) (ha : 0 < zeroSectionArea η) :
    (∀ x ∈ cotangentSphere, x.2 ≠ 0 → extDeriv (conifoldDiscrepancy η) x = 0) ∧
      fibreSpherePeriod (conifoldDiscrepancy η) = zeroSectionArea η :=
  ⟨fun _ hx hp => extDeriv_conifoldDiscrepancy hη hx hp,
    (transition_properties _ ha η hη rfl).2.2.2.2.2.2.1⟩

/-- The discrepancy of the zero form is minus the canonical form. -/
theorem conifoldDiscrepancy_zero :
    conifoldDiscrepancy 0 (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)
      ![(0, EuclideanSpace.single 2 1), (EuclideanSpace.single 2 1, 0)] = -1 := by
  rw [conifoldDiscrepancy_tangent _ (by constructor <;> simp [EuclideanSpace.inner_single_left])
    (by simp) (by constructor <;> simp [EuclideanSpace.inner_single_left])
    (by constructor <;> simp [EuclideanSpace.inner_single_left]), canonicalForm_apply]
  simp

/-- An area coefficient that oscillates towards infinity keeps the discrepancy bounded there, but
not its derivatives of high order, however slowly the frequency grows: smallness is asked of every
derivative. -/
theorem ripples_not_isAsymptotic {r : ℝ} (hr : 0 < r) :
    ¬ IsAsymptoticToConeForm fun x => standardForm (Real.sin (fibreSq x ^ r)) x := by
  rintro ⟨ε, hε, h⟩
  choose C hC using h
  obtain ⟨n, hn⟩ := exists_nat_ge r⁻¹
  let c (t : ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.single 0 1, (1 + t) ^ r⁻¹ • EuclideanSpace.single 1 1)
  let L := ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ℝ
    ![(EuclideanSpace.single 2 1, 0), (EuclideanSpace.single 3 1, 0)]
  let T : Set ℝ := Set.Ioi (-1)
  have hT {t} (ht : t ∈ T) : 0 < 1 + t := by linarith [Set.mem_Ioi.1 ht]
  have hcS {t} (ht : t ∈ T) : c t ∈ cotangentSphere ∧ ‖(c t).2‖ = (1 + t) ^ r⁻¹ := by
    refine ⟨?_, ?_⟩
    · constructor <;> simp [c, EuclideanSpace.inner_single_left, inner_smul_right]
    · simp [c, norm_smul, abs_of_pos (rpow_pos_of_pos (hT ht) _)]
  have hcR : Set.MapsTo c T regularSet := fun t ht => mem_regularSet _ (hcS ht).1 fun h => by
    have h1 := (hcS ht).2
    rw [h, norm_zero] at h1
    exact (rpow_pos_of_pos (hT ht) _).ne h1
  have hc : ContDiffOn ℝ ∞ c T := fun t ht => (contDiffAt_const.prodMk
    (((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (hT ht).ne').smul
      contDiffAt_const)).contDiffWithinAt
  let M := ∑ i ∈ Finset.range (2 * n + 1), |C i|
  let D := 1 + ∑ i ∈ Finset.range (2 * n + 1), ‖iteratedFDerivWithin ℝ i c T 0‖
  let K := (2 * n).factorial * (‖L‖ * M) * D ^ (2 * n)
  have hK : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * (1 + K) ^ ε⁻¹) ^ r)
  set l : ℝ := π / 2 + N * (2 * π) with hl
  have hlN : (4 * (1 + K) ^ ε⁻¹) ^ r ≤ l := by
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1K : 1 ≤ (1 + K) ^ ε⁻¹ := one_le_rpow (by linarith) (by positivity)
  have hl1 : 1 ≤ l := (one_le_rpow (by linarith) hr.le).trans hlN
  set E : ℝ := l ^ r⁻¹ / 4 with hE
  have hEK : (1 + K) ^ ε⁻¹ ≤ E := by
    rw [hE, le_div_iff₀' (by norm_num),
      ← rpow_rpow_inv (by positivity : 0 ≤ 4 * (1 + K) ^ ε⁻¹) hr.ne']
    exact rpow_le_rpow (by positivity) hlN (by positivity)
  have hE1 : 1 ≤ E := h1K.trans hEK
  set s : ℝ := Real.log E with hs
  have hEs : exp s = E := exp_log (by linarith)
  let g (y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
    sin ((4 * E * ‖(cotangentRetraction y).2‖) ^ r)
  have heq {y} (hy : y ∈ regularSet) : pullbackTwoForm (liouvilleFlow s)
      (conifoldDiscrepancy fun x => standardForm (Real.sin (fibreSq x ^ r)) x) y =
      g y • linePart 1 y :=
    (pullback_conifoldDiscrepancy (fun t => sin (t ^ r)) s hy).trans (by simp only [g, hEs])
  have hF : ContDiffOn ℝ ∞ (fun y => g y • linePart 1 y) regularSet := fun y hy =>
    (((contDiffAt_const.mul ((contDiffAt_snd.comp y (contDiffAt_cotangentRetraction hy.1)).norm ℝ
      hy.2)).rpow_const_of_ne (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hy.2))).sin.smul
        (contDiffAt_linePart 1 y hy)).contDiffWithinAt
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have hle (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
  have hR := isOpen_regularSet.mem_nhds (hcR h0)
  have h1 := norm_iteratedFDerivWithin_comp_le (L.contDiff.comp_contDiffOn hF) hc
    (n := 2 * n) (hle _) isOpen_regularSet.uniqueDiffOn isOpen_Ioi.uniqueDiffOn
    hcR h0 (C := ‖L‖ * (M * exp ((1 - ε) * s))) (D := D) (fun i hi => ?_) fun i hi hi' => ?_
  · have h3 : Set.EqOn ((L ∘ fun y => g y • linePart 1 y) ∘ c) (fun t => -cos (l * t)) T := by
      intro t ht
      have h4 : (4 * E * (1 + t) ^ r⁻¹) ^ r = l * t + π / 2 + N * (2 * π) := by
        rw [show 4 * E = l ^ r⁻¹ by rw [hE]; ring, ← mul_rpow (by positivity) (hT ht).le,
          rpow_inv_rpow (mul_nonneg (by positivity) (hT ht).le) hr.ne', hl]
        ring
      have h5 : cotangentRetraction (c t) = c t := cotangentRetraction_eq (hcS ht).1
      show (g (c t) • linePart 1 (c t)) _ = _
      rw [ContinuousAlternatingMap.smul_apply, linePart_value _ (rpow_pos_of_pos (hT ht) _)]
      simp only [g]
      rw [h5, (hcS ht).2, h4, sin_add_nat_mul_two_pi, sin_add_pi_div_two]
      simp
    rw [iteratedFDerivWithin_congr h3 h0, iteratedFDerivWithin_of_isOpen _ isOpen_Ioi h0,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg,
      iteratedDeriv_comp_const_mul contDiff_cos, iteratedDeriv_even_cos] at h1
    have h2 : ‖-(l ^ (2 * n) * ((-1) ^ n * cos : ℝ → ℝ) (l * 0))‖ = l ^ (2 * n) := by
      simp [abs_of_pos (one_pos.trans_le hl1)]
    have h4 : 4 * E ≤ K * exp ((1 - ε) * s) := by
      refine le_trans ?_ ((h2.symm.trans_le h1).trans_eq (by simp only [K]; ring))
      rw [show 4 * E = l ^ r⁻¹ by rw [hE]; ring, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hl1 (by push_cast; linarith [inv_pos.2 hr])
    have h5 : 1 + K ≤ exp (ε * s) := by
      have h6 := rpow_le_rpow (by positivity) hEK hε.le
      rwa [rpow_inv_rpow (by linarith) hε.ne', rpow_def_of_pos (by linarith), mul_comm] at h6
    have h6 : 4 * E * exp (ε * s) ≤ K * E := by
      refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← exp_add, show (1 - ε) * s + ε * s = s by ring, hEs]
    nlinarith
  · rw [iteratedFDerivWithin_of_isOpen i isOpen_regularSet (hcR h0)]
    refine (L.norm_iteratedFDeriv_comp_left (hF.contDiffAt hR)
      (hle i)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 := hC i s (log_nonneg hE1) (c 0) (hcS h0).1 (by simpa using (hcS h0).2)
    have h3 : (fun y => g y • linePart 1 y) =ᶠ[nhds (c 0)] pullbackTwoForm (liouvilleFlow s)
        (conifoldDiscrepancy fun x => standardForm (Real.sin (fibreSq x ^ r)) x) := by
      filter_upwards [hR] with y hy
      exact (heq hy).symm
    rw [(h3.iteratedFDeriv ℝ i).eq_of_nhds]
    exact h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
        (exp_pos _).le)
  · refine (le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun i => ‖iteratedFDerivWithin ℝ i c T 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega : i < 2 * n + 1)))).trans (le_self_pow₀ ?_ (by omega))
    exact le_add_of_nonneg_right (by positivity)

/-- One bound has to hold on the whole unit cosphere bundle. An area coefficient with a bump that
grows like the cone form while it moves towards the lines with `n₀ = 0` is excluded, although over
every single line the bump is soon over. -/
theorem slidingBump_not_isAsymptotic {f : ℝ → ℝ} (hf : f 1 = 1) :
    ¬ IsAsymptoticToConeForm fun x => standardForm (fibreSq x * f (x.1 0 * fibreSq x)) x := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨C, hC⟩ := h 0
  let a (t : ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.single 0 1, !₂[0, √(1 - t ^ 2), 0, t])
  have key {s : ℝ} (hs : 0 ≤ s) :
      4 * ‖linePart 1 (a (exp (-s) / 4))‖ ≤ C * exp (-(ε * s)) := by
    set t := exp (-s) / 4 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ^ 2 ≤ 1 := by
      have := exp_le_one_iff.2 (neg_nonpos.2 hs)
      nlinarith
    obtain ⟨ha, hp, hn⟩ := conifoldMap_fibre (n := ![t, 0, √(1 - t ^ 2)]) (by
      simp only [dotProduct, Fin.sum_univ_three]
      simp [← sq, sq_sqrt (sub_nonneg.2 ht1)])
    change a t ∈ cotangentSphere at ha
    change (a t).2 ≠ 0 at hp
    change (conifoldMap (a t)).1 = _ at hn
    have hN : ‖(a t).2‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp [a, sq_sqrt (sub_nonneg.2 ht1)]
    have hy := mem_regularSet _ ha hp
    have hR : retractedMap (liouvilleFlow s (a t)) = conifoldMap ((a t).1, exp s • (a t).2) := by
      rw [retractedMap, (liouvilleFlow_regularSet s (a t)).1, cotangentRetraction_eq ha,
        liouvilleFlow]
    have h0 : (retractedMap (liouvilleFlow s (a t))).1 0 = t := by
      rw [hR, ← conifoldFlow_conifoldMap s (a t) ha hp, conifoldFlow, hn]
      rfl
    have hsq : fibreSq (retractedMap (liouvilleFlow s (a t))) = 4 * exp s := by
      have hflow := (liouvilleFlow_regularSet s (a t)).2 hy
      rw [fibreSq, retractedMap, sum_normSq_conifoldMap (cotangentRetraction_mem hflow.1) hflow.2,
        (liouvilleFlow_regularSet s (a t)).1, cotangentRetraction_eq ha, liouvilleFlow, norm_smul,
        hN, norm_eq_abs, abs_exp, mul_one]
    have hval : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
        standardForm (fibreSq x * f (x.1 0 * fibreSq x)) x) (a t) =
          (4 * exp s) • linePart 1 (a t) := by
      have e : conifoldDiscrepancy (fun x =>
          standardForm (fibreSq x * f (x.1 0 * fibreSq x)) x) (liouvilleFlow s (a t)) =
          conifoldDiscrepancy (standardForm (4 * exp s)) (liouvilleFlow s (a t)) := by
        have h4 : t * (4 * exp s) = 1 := by
          rw [ht, exp_neg]
          field_simp
        rw [show standardForm (4 * exp s) = standardForm
          (fibreSq (retractedMap (liouvilleFlow s (a t))) *
            f ((retractedMap (liouvilleFlow s (a t))).1 0 *
              fibreSq (retractedMap (liouvilleFlow s (a t))))) by rw [h0, hsq, h4, hf, mul_one]]
        unfold conifoldDiscrepancy pullbackTwoForm retractedMap
        rfl
      rw [← linePart_liouvilleFlow 1 s (a t) hy]
      refine twoForm_ext fun u v => ?_
      simp only [pullbackTwoForm_apply, ContinuousAlternatingMap.smul_apply]
      rw [e, conifoldDiscrepancy_standardForm _ _ ((liouvilleFlow_regularSet s (a t)).2 hy)]
      simp [linePart]
    have h1 := hC s hs (a t) ha hN
    rw [norm_iteratedFDeriv_zero, hval, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    refine le_of_mul_le_mul_left ?_ (exp_pos s)
    calc exp s * (4 * ‖linePart 1 (a t)‖) = 4 * exp s * ‖linePart 1 (a t)‖ := by ring
      _ ≤ C * exp ((1 - ε) * s) := h1
      _ = exp s * (C * exp (-(ε * s))) := by
        rw [mul_left_comm, ← exp_add]
        ring_nf
  have ha0 : a 0 ∈ regularSet := by
    refine mem_regularSet _ ?_ fun h => ?_
    · constructor <;> simp [a, EuclideanSpace.inner_single_left]
    · simpa [a] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have hlim : Filter.Tendsto (fun s : ℝ => 4 * ‖linePart 1 (a (exp (-s) / 4))‖) Filter.atTop
      (nhds (4 * ‖linePart 1 (a 0)‖)) := by
    have h1 : ContinuousAt a 0 := by
      refine continuousAt_const.prodMk (Continuous.continuousAt ?_)
      fun_prop
    have h2 : Filter.Tendsto (fun s : ℝ => exp (-s) / 4) Filter.atTop (nhds 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero).div_const 4
    exact (((contDiffAt_linePart 1 _ ha0).continuousAt.comp h1).tendsto.comp h2).norm.const_mul 4
  have hzero : Filter.Tendsto (fun s : ℝ => C * exp (-(ε * s))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hε)).const_mul C
  have h0 := le_of_tendsto_of_tendsto hlim hzero
    (Filter.eventually_atTop.2 ⟨0, fun s hs => key hs⟩)
  have h1 : linePart 1 (a 0) = 0 := norm_le_zero_iff.1 (by linarith)
  have h2 := linePart_value 1 one_pos
  have h3 : (EuclideanSpace.single 0 1, (1 : ℝ) • EuclideanSpace.single 1 1) = a 0 := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp [a]
  rw [h3, h1] at h2
  norm_num at h2

/-- The discrepancy need not stay bounded in the symplectisation coordinate: it only has to grow
more slowly than the cone form. The area form of the line with a power below one of the squared norm
of the fibre coordinates as its coefficient is allowed. -/
theorem slowArea_isAsymptotic {r : ℝ} (hr : r < 1) :
    IsAsymptoticToConeForm fun x => standardForm (fibreSq x ^ r) x :=
  standardForm_rpow_isAsymptotic hr

/-- Only the behaviour at infinity counts, and the discrepancy need not stay bounded there: for
every `r < 1` there is a smooth form asymptotic to the cone form whose discrepancy, moved from the
level `e^s` to the unit cosphere bundle, has the value `-(1 + 4 e^s)^r` on two fixed vectors.
Towards the zero section, for `s → -∞`, it tends to `-1` and not to zero. -/
theorem exists_isAsymptotic_slow {r : ℝ} (hr : r < 1) :
    ∃ η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
        ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiff ℝ ∞ η ∧ IsAsymptoticToConeForm η ∧
        ∀ s, pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η)
          (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)
          ![(EuclideanSpace.single 2 1, 0), (EuclideanSpace.single 3 1, 0)] =
            -(1 + 4 * exp s) ^ r := by
  refine ⟨fun x => standardForm ((1 + fibreSq x) ^ r) x, ?_,
    standardForm_add_rpow_isAsymptotic zero_le_one hr, fun s => ?_⟩
  · have hf : ContDiff ℝ ∞ fibreSq := by
      have h : fibreSq = fun x => ∑ i, ∑ j, (matrixRe i j x ^ 2 + matrixIm i j x ^ 2) := by
        funext x
        simp [fibreSq, matrixRe, matrixIm, Complex.normSq_apply, sq]
      rw [h]
      fun_prop
    have hA : ∀ c x, standardForm c x = coneForm + c • standardLinear 1 x := fun c x => by
      simp [standardForm, standardLinear, areaForm, lineCoord]
    simp only [hA]
    refine contDiff_const.add (((contDiff_const.add hf).rpow_const_of_ne fun x => ?_).smul
      (standardLinear 1).contDiff)
    have : 0 ≤ fibreSq x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _
    positivity
  · have hb : ((EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) :
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈ cotangentSphere := by
      constructor <;> simp [EuclideanSpace.inner_single_left]
    have h := linePart_value 1 one_pos
    rw [one_smul] at h
    refine (DFunLike.congr_fun (pullback_conifoldDiscrepancy (fun t => (1 + t) ^ r) s
      (mem_regularSet _ hb (by simp))) _).trans ?_
    rw [ContinuousAlternatingMap.smul_apply, h, cotangentRetraction_eq hb]
    simp

/-- With a frequency that grows fast the first derivative is too large already. -/
theorem rippledArea_not_isAsymptotic :
    ¬ IsAsymptoticToConeForm fun x => standardForm (Real.sin (fibreSq x ^ 2)) x := by
  simpa using ripples_not_isAsymptotic two_pos

/-- An area coefficient `f (∑ |W i j|²)`, moved by the Liouville flow: on the image of the
transition `∑ |W i j|²` is `4 |p|`. -/
theorem pullback_discrepancy_radialArea (f : ℝ → ℝ) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hy : y ∈ regularSet) :
    pullbackTwoForm (liouvilleFlow s)
        (conifoldDiscrepancy fun x => standardForm (f (fibreSq x)) x) y =
      f (exp s * (4 * ‖(cotangentRetraction y).2‖)) • linePart 1 y := by
  obtain ⟨hR, hflow⟩ := liouvilleFlow_regularSet s y
  have hf : fibreSq (retractedMap (liouvilleFlow s y)) =
      exp s * (4 * ‖(cotangentRetraction y).2‖) := by
    rw [fibreSq, retractedMap, sum_normSq_conifoldMap (cotangentRetraction_mem (hflow hy).1)
      (hflow hy).2, hR, liouvilleFlow, norm_smul, norm_eq_abs, abs_exp]
    ring
  have e : conifoldDiscrepancy (fun x => standardForm (f (fibreSq x)) x) (liouvilleFlow s y) =
      linePart (f (exp s * (4 * ‖(cotangentRetraction y).2‖))) (liouvilleFlow s y) :=
    (conifoldDiscrepancy_standardForm (f (fibreSq (retractedMap (liouvilleFlow s y)))) _
      (hflow hy)).trans (by rw [hf])
  rw [pullbackTwoForm, e, ← pullbackTwoForm, linePart_liouvilleFlow _ s y hy]
  simp [linePart]

/-- The discrepancy may grow, if more slowly than the cone form by an exponential factor: an area
coefficient `|W|^{2r}` is allowed exactly when `r < 1`. -/
theorem powerArea_isAsymptotic_iff (r : ℝ) :
    IsAsymptoticToConeForm (fun x => standardForm (fibreSq x ^ r) x) ↔ r < 1 := by
  have hreg {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
      (hp : ‖a.2‖ = 1) : a ∈ regularSet := mem_regularSet a ha fun h => by simp [h] at hp
  refine ⟨fun ⟨ε, hε, h⟩ => not_le.1 fun hr => ?_, fun hr => ⟨1 - r, sub_pos.2 hr, fun k => ?_⟩⟩
  · obtain ⟨C, hC⟩ := h 0
    have key : ∀ s, 0 ≤ s → exp (ε * s) ≤ C := fun s hs => by
      have ha : ((EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) :
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈ cotangentSphere := by
        constructor <;> simp [EuclideanSpace.inner_single_left]
      have h1 := hC s hs _ ha (by simp)
      rw [norm_iteratedFDeriv_zero,
        pullback_discrepancy_radialArea (· ^ r) s (hreg ha (by simp))] at h1
      have h2 := ContinuousAlternatingMap.le_opNorm ((exp s * (4 * ‖(cotangentRetraction
        (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)).2‖)) ^ r • linePart 1
          (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1))
        ![(EuclideanSpace.single 2 1, 0), (EuclideanSpace.single 3 1, 0)]
      have h3 := linePart_value 1 one_pos
      rw [one_smul] at h3
      rw [ContinuousAlternatingMap.smul_apply, h3] at h2
      rw [cotangentRetraction_eq ha] at h1 h2
      simp [Fin.prod_univ_two, Prod.norm_def] at h1 h2
      have h4 : exp s ≤ (exp s * 4) ^ r := (le_mul_of_one_le_right (exp_pos s).le
        (by norm_num)).trans (self_le_rpow_of_one_le (by linarith [one_le_exp hs]) hr)
      refine le_of_mul_le_mul_right ?_ (exp_pos ((1 - ε) * s))
      rw [← exp_add, ← add_mul, add_sub_cancel, one_mul]
      exact h4.trans ((le_abs_self _).trans (h2.trans h1))
    have h1 := key (C / ε) (by
      have := (exp_pos (ε * 0)).trans_le (key 0 le_rfl)
      positivity)
    rw [mul_div_cancel₀ C hε.ne'] at h1
    linarith [add_one_le_exp C]
  · let G (y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      (4 * ‖(cotangentRetraction y).2‖) ^ r • linePart 1 y
    have hG {a} (ha : a ∈ regularSet) : ContDiffAt ℝ ∞ G a :=
      ((contDiffAt_const.mul ((contDiffAt_snd.comp a (contDiffAt_cotangentRetraction ha.1)).norm ℝ
        ha.2)).rpow_const_of_ne (mul_ne_zero four_ne_zero (norm_ne_zero_iff.2 ha.2))).smul
          (contDiffAt_linePart 1 a ha)
    have hK : IsCompact {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
      refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
        (fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩)
      exact ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun a => ‖iteratedFDeriv ℝ k G a‖) fun a ha =>
      ((hG (hreg ha.1 ha.2)).iteratedFDeriv_right (m := 0)
        (by exact_mod_cast le_top)).continuousAt.norm.continuousWithinAt
    refine ⟨C, fun s _ a ha hp => ?_⟩
    have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
        standardForm (fibreSq x ^ r) x) =ᶠ[nhds a] exp s ^ r • G := by
      filter_upwards [isOpen_regularSet.mem_nhds (hreg ha hp)] with y hy
      rw [pullback_discrepancy_radialArea (· ^ r) s hy, mul_rpow (exp_pos s).le (by positivity),
        mul_smul, Pi.smul_apply]
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply
      ((hG (hreg ha hp)).of_le (by exact_mod_cast le_top)), norm_smul, ← exp_mul, norm_eq_abs,
      abs_exp, sub_sub_cancel, mul_comm s, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC (Set.mem_image_of_mem _ ⟨ha, hp⟩)) (exp_pos _).le

/-- Some Kähler form is positive on a vector and its multiple by `i`. -/
theorem exists_kahler_positive :
    ∃ η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
        ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ,
      IsKahlerForm η ∧ 0 < η (![0, 0, 1], 0)
        ![(0, ![![1, 0], ![0, 0]]), (0, ![![Complex.I, 0], ![0, 0]])] := by
  refine ⟨standardForm 1, standardForm_isKahlerForm 1 one_pos, ?_⟩
  simp [standardForm, coneForm_apply, areaForm_apply, Fin.sum_univ_two]

/-- The coefficient of the area form may be any smooth positive function on the sphere, as every
two-form on a surface is closed: it need be neither constant nor analytic. -/
theorem variableArea_isKahlerForm {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ t, 0 < g t) :
    IsKahlerForm fun x => standardForm (g (x.1 2)) x := by
  have hη : ContDiff ℝ ∞ fun x => standardForm (g (x.1 2)) x := by
    have hA : ∀ c x, standardForm c x = coneForm + c • standardLinear 1 x := fun c x => by
      simp [standardForm, standardLinear, areaForm, lineCoord]
    simp only [hA]
    exact contDiff_const.add ((hg.comp (lineCoord 2).contDiff).smul (standardLinear 1).contDiff)
  refine ⟨hη, fun x hx => ⟨fun u hu v hv w hw => ?_,
    ((standardForm_isKahlerForm _ (hg0 _)).2 x hx).2⟩⟩
  have key : ∀ d p q : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      fderiv ℝ (fun y => standardForm (g (y.1 2)) y ![p, q]) x d =
        deriv g (x.1 2) * d.1 2 * areaForm x ![p, q] + g (x.1 2) * areaForm d ![p, q] := by
    intro d p q
    have h1 : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => g (y.1 2))
        (deriv g (x.1 2) • lineCoord 2) x :=
      (hg.differentiable (by simp) (x.1 2)).hasDerivAt.comp_hasFDerivAt x
        (lineCoord 2).hasFDerivAt
    have h2 : HasFDerivAt (fun y => areaForm y ![p, q])
        ((p.1 1 * q.1 2 - q.1 1 * p.1 2) • lineCoord 0 +
          (p.1 2 * q.1 0 - q.1 2 * p.1 0) • lineCoord 1 +
            (p.1 0 * q.1 1 - q.1 0 * p.1 1) • lineCoord 2) x := by
      refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [areaForm_apply, lineCoord]
      ring
    have h3 : HasFDerivAt (fun y => standardForm (g (y.1 2)) y ![p, q]) _ x :=
      (h1.mul h2).const_add (coneForm ![p, q])
    rw [h3.fderiv]
    simp [areaForm_apply, lineCoord]
    ring
  rw [extDeriv_apply (hη.differentiable (by simp) x), Fin.sum_univ_three]
  have e0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  simp [e0, e1, e2, key, areaForm_apply]
  have hn := hx.1
  have hu' := hu.2.1
  have hv' := hv.2.1
  have hw' := hw.2.1
  simp [dotProduct, Fin.sum_univ_three] at hn hu' hv' hw'
  have hdet : u.1 0 * (v.1 1 * w.1 2 - w.1 1 * v.1 2) + u.1 1 * (v.1 2 * w.1 0 - w.1 2 * v.1 0) +
      u.1 2 * (v.1 0 * w.1 1 - w.1 0 * v.1 1) = 0 := by
    linear_combination
      (x.1 0 * (v.1 1 * w.1 2 - w.1 1 * v.1 2) + x.1 1 * (v.1 2 * w.1 0 - w.1 2 * v.1 0) +
        x.1 2 * (v.1 0 * w.1 1 - w.1 0 * v.1 1)) * hu' +
      (x.1 0 * (w.1 1 * u.1 2 - u.1 1 * w.1 2) + x.1 1 * (w.1 2 * u.1 0 - u.1 2 * w.1 0) +
        x.1 2 * (w.1 0 * u.1 1 - u.1 0 * w.1 1)) * hv' +
      (x.1 0 * (u.1 1 * v.1 2 - v.1 1 * u.1 2) + x.1 1 * (u.1 2 * v.1 0 - v.1 2 * u.1 0) +
        x.1 2 * (u.1 0 * v.1 1 - v.1 0 * u.1 1)) * hw' -
      (u.1 0 * (v.1 1 * w.1 2 - w.1 1 * v.1 2) + u.1 1 * (v.1 2 * w.1 0 - w.1 2 * v.1 0) +
        u.1 2 * (v.1 0 * w.1 1 - w.1 0 * v.1 1)) * hn
  linear_combination (3 * g (x.1 2) + deriv g (x.1 2) * x.1 2) * hdet

/-- A Kähler form is smooth: the coefficient of the area form may be any positive smooth function,
and one that is differentiable only finitely often gives no Kähler form. -/
theorem variableArea_isKahlerForm_iff {g : ℝ → ℝ} (hg0 : ∀ t, 0 < g t) :
    (IsKahlerForm fun x => standardForm (g (x.1 2)) x) ↔ ContDiff ℝ ∞ g := by
  refine ⟨fun h => ?_, fun hg => variableArea_isKahlerForm hg hg0⟩
  have hp : ContDiff ℝ ∞ fun t : ℝ => ((![1, 0, t], 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :=
    (contDiff_pi.2 fun i => by fin_cases i <;> simp [contDiff_const, contDiff_fun_id]).prodMk
      contDiff_const
  have h1 := (ContinuousAlternatingMap.apply ℝ _ ℝ
    ![(![0, 1, 0], 0), (![0, 0, 1], 0)]).contDiff.comp (h.1.comp hp)
  simpa [Function.comp_def, standardForm, coneForm_apply, areaForm_apply] using h1

/-- The zero form is not asymptotic to the cone form. -/
theorem zero_not_isAsymptotic :
    ¬ IsAsymptoticToConeForm (0 : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨C, hC⟩ := h 0
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
  have ha : (e 0, e 1) ∈ cotangentSphere := by
    constructor <;> simp [e, EuclideanSpace.inner_single_left]
  let u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, e 2)
  let v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (e 2, 0)
  have hun : ‖u‖ = 1 := by simp [u, e, Prod.norm_def]
  have hvn : ‖v‖ = 1 := by simp [v, e, Prod.norm_def]
  have key : ∀ s, 0 ≤ s → exp s ≤ C * exp ((1 - ε) * s) := by
    intro s hs
    let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
    have hL : liouvilleFlow s = L := rfl
    have has : L (e 0, e 1) ∈ cotangentSphere := by
      rw [← hL]
      exact (CotangentSphereTest.liouvilleFlow_scales s _ ha (0, 0)).1
    have hsp : (L (e 0, e 1)).2 ≠ 0 :=
      smul_ne_zero (exp_pos s).ne' (fun h => by simpa [e] using congrArg (fun x => x 1) h)
    have htu : L u ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, u, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have htv : L v ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, v, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have hval : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy 0) (e 0, e 1) ![u, v] =
        -exp s := by
      rw [pullbackTwoForm_apply, hL, L.fderiv, conifoldDiscrepancy_tangent _ has hsp htu htv,
        canonicalForm_apply]
      simp [L, u, v, e, inner_smul_left]
    have h1 := hC s hs (e 0, e 1) ha (by simp [e])
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 := ContinuousAlternatingMap.le_opNorm (pullbackTwoForm (liouvilleFlow s)
      (conifoldDiscrepancy 0) (e 0, e 1)) ![u, v]
    simp [hval, hun, hvn, Fin.prod_univ_two] at h2
    linarith
  have h' := key (C / ε) (by
    have hC1 : 1 ≤ C := by simpa using key 0 le_rfl
    positivity)
  rw [sub_mul, one_mul, exp_sub, mul_div_assoc', le_div_iff₀ (exp_pos _)] at h'
  have h3 : exp (ε * (C / ε)) ≤ C := le_of_mul_le_mul_left (by linarith) (exp_pos (C / ε))
  rw [mul_div_cancel₀ C hε.ne'] at h3
  linarith [add_one_le_exp C]

end

end ConifoldTransition.ResolvedConifoldTest
