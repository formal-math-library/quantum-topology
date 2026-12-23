import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Hyperbolic.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

noncomputable section

open scoped UpperHalfPlane

namespace UpperHalfSpace.RegularSimplexSanity

def pt (x y z : ℝ) (hz : 0 < z) : UpperHalfSpace := ⟨!₂[x, y, z], by simpa using hz⟩

def ofUpperHalfPlane (z : ℍ) : UpperHalfSpace := pt z.re 0 z.im z.im_pos

def v₀ : Fin 4 → UpperHalfSpace :=
  ![pt 1 (-1) 1 one_pos, pt (1 / 3) (1 / 3) (1 / 3) (by norm_num),
    pt (-1 / 3) (-1 / 3) (1 / 3) (by norm_num), pt (-1) 1 1 one_pos]

theorem norm_pt_sub (a b c a' b' c' : ℝ) (h : 0 < c) (h' : 0 < c') :
    ‖((pt a b c h : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3)) - pt a' b' c' h'‖ =
      Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_three]

theorem pt_height (a b c : ℝ) (h : 0 < c) : (pt a b c h).1 2 = c := by
  simp [pt]

theorem sqrt_div_eq_sqrt_two (d k : ℝ) (hk : 0 < k) (h8 : d = 8 * k) :
    Real.sqrt d / (2 * Real.sqrt k) = Real.sqrt 2 := by
  rw [h8, show (8 : ℝ) * k = 2 ^ 2 * 2 * k by ring, Real.sqrt_mul' _ hk.le,
    Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have := Real.sqrt_pos.2 hk
  rw [div_eq_iff (by positivity)]
  ring

theorem hyperbolicDist_ofUpperHalfPlane (z w : ℍ) :
    hyperbolicDist (ofUpperHalfPlane z) (ofUpperHalfPlane w) = dist z w := by
  rw [UpperHalfPlane.dist_eq, Complex.dist_eq_re_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ofUpperHalfPlane,
    ofUpperHalfPlane, hyperbolicDist, norm_pt_sub, pt_height, pt_height, show (0 - 0 : ℝ) ^ 2 = 0 by ring, add_zero]

theorem hyperbolicDist_vertical (t : ℝ) (ht : 0 ≤ t) :
    hyperbolicDist (pt 0 0 1 one_pos) (pt 0 0 (Real.exp t) (Real.exp_pos t)) = t := by
  rw [hyperbolicDist, norm_pt_sub, pt_height, pt_height]
  have hu : 0 < Real.exp (t / 2) := Real.exp_pos _
  have h1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  have e : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hs : Real.sqrt ((0 - 0) ^ 2 + (0 - 0) ^ 2 + (1 - Real.exp t) ^ 2) /
      (2 * Real.sqrt (1 * Real.exp t)) = Real.sinh (t / 2) := by
    rw [e, one_mul, Real.sqrt_sq hu.le, Real.sinh_eq, Real.exp_neg,
      show (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (1 - Real.exp (t / 2) ^ 2) ^ 2 =
        (Real.exp (t / 2) ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq (by nlinarith)]
    field_simp
  rw [hs, Real.arsinh_sinh]
  ring

theorem pt_mem_geodesicSimplex_arc :
    pt (1 / 5) 0 (7 / 5) (by norm_num) ∈ geodesicSimplex
      ![pt (-1) 0 1 one_pos, pt (-1) 0 1 one_pos, pt 1 0 1 one_pos, pt 1 0 1 one_pos] := by
  refine ⟨![2 / 7, 0, 3 / 7, 0], fun i => by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, pt, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num

theorem center_mem_geodesicSimplex : pt 0 0 1 one_pos ∈ geodesicSimplex v₀ := by
  refine ⟨fun _ => 1 / 8, fun _ => by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, v₀, pt, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num

theorem pt_not_mem_geodesicSimplex : pt 0 0 3 (by norm_num) ∉ geodesicSimplex v₀ := by
  rintro ⟨c, hc, h⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp [hermitianMatrix, v₀, pt, Fin.sum_univ_four] at h00 h11
  norm_num at h00 h11
  linarith [hc 0, hc 1, hc 2, hc 3]

theorem not_isRegularSimplex_zero (S : Set UpperHalfSpace) : ¬ IsRegularSimplex 0 S :=
  fun h => lt_irrefl 0 h.1

theorem isRegularSimplex_v₀ :
    IsRegularSimplex (2 * Real.arsinh (Real.sqrt 2)) (geodesicSimplex v₀) := by
  refine ⟨mul_pos two_pos (Real.arsinh_pos_iff.2 (by positivity)), v₀, fun i j hij => ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp [v₀] at hij ⊢ <;>
    rw [hyperbolicDist, norm_pt_sub, pt_height, pt_height, sqrt_div_eq_sqrt_two] <;> norm_num

theorem cosh_hyperbolicDist_eq_five :
    ∀ p q : UpperHalfSpace, p.1 = !₂[1, -1, 1] → q.1 = !₂[-1, 1, 1] →
      Real.cosh (hyperbolicDist p q) = 5 := by
  intro p q hp hq
  obtain rfl : p = pt 1 (-1) 1 one_pos := UpperHalfSpace.ext hp
  obtain rfl : q = pt (-1) 1 1 one_pos := UpperHalfSpace.ext hq
  rw [hyperbolicDist, norm_pt_sub, pt_height, pt_height,
    sqrt_div_eq_sqrt_two _ _ (by norm_num) (by norm_num), Real.cosh_two_mul, Real.cosh_arsinh,
    Real.sinh_arsinh, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  norm_num

theorem not_mem_geodesicSimplex_coords :
    ∀ (p : UpperHalfSpace) (v : Fin 4 → UpperHalfSpace), p.1 = !₂[0, 0, 3] →
      (v 0).1 = !₂[1, -1, 1] → (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] →
      (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] → (v 3).1 = !₂[-1, 1, 1] →
      p ∉ geodesicSimplex v := by
  intro p v hp h0 h1 h2 h3
  obtain rfl : p = pt 0 0 3 (by norm_num) := UpperHalfSpace.ext hp
  obtain rfl : v = v₀ := funext fun i => by
    fin_cases i
    exacts [UpperHalfSpace.ext h0, UpperHalfSpace.ext h1, UpperHalfSpace.ext h2,
      UpperHalfSpace.ext h3]
  exact pt_not_mem_geodesicSimplex

theorem center_mem_geodesicSimplex_coords :
    ∀ (p : UpperHalfSpace) (v : Fin 4 → UpperHalfSpace), p.1 = !₂[0, 0, 1] →
      (v 0).1 = !₂[1, -1, 1] → (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] →
      (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] → (v 3).1 = !₂[-1, 1, 1] →
      p ∈ geodesicSimplex v := by
  intro p v hp h0 h1 h2 h3
  obtain rfl : p = pt 0 0 1 one_pos := UpperHalfSpace.ext hp
  obtain rfl : v = v₀ := funext fun i => by
    fin_cases i
    exacts [UpperHalfSpace.ext h0, UpperHalfSpace.ext h1, UpperHalfSpace.ext h2,
      UpperHalfSpace.ext h3]
  exact center_mem_geodesicSimplex

theorem isRegularSimplex_coords :
    ∀ v : Fin 4 → UpperHalfSpace, (v 0).1 = !₂[1, -1, 1] →
      (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] → (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] →
      (v 3).1 = !₂[-1, 1, 1] →
      IsRegularSimplex (2 * Real.arsinh (Real.sqrt 2)) (geodesicSimplex v) := by
  intro v h0 h1 h2 h3
  obtain rfl : v = v₀ := funext fun i => by
    fin_cases i
    exacts [UpperHalfSpace.ext h0, UpperHalfSpace.ext h1, UpperHalfSpace.ext h2,
      UpperHalfSpace.ext h3]
  exact isRegularSimplex_v₀

/-- The regular simplex with vertices `(1, -1, 1)`, `(1/3, 1/3, 1/3)`, `(-1/3, -1/3, 1/3)`,
`(-1, 1, 1)` (edge length `2 arsinh √2`) is the whole hyperbolic convex hull of its vertices and
nothing more: it contains its centre `(0, 0, 1)`, which is no vertex, and it does not contain the
point `(0, 0, 3)` above the centre. -/
theorem isRegularSimplex_coords_points :
    ∀ (v : Fin 4 → UpperHalfSpace) (p q : UpperHalfSpace), (v 0).1 = !₂[1, -1, 1] →
      (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] → (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] →
      (v 3).1 = !₂[-1, 1, 1] → p.1 = !₂[0, 0, 1] → q.1 = !₂[0, 0, 3] →
      IsRegularSimplex (2 * Real.arsinh (Real.sqrt 2)) (geodesicSimplex v) ∧
        p ∈ geodesicSimplex v ∧ q ∉ geodesicSimplex v := by
  intro v p q h0 h1 h2 h3 hp hq
  exact ⟨isRegularSimplex_coords v h0 h1 h2 h3,
    center_mem_geodesicSimplex_coords p v hp h0 h1 h2 h3,
    not_mem_geodesicSimplex_coords q v hq h0 h1 h2 h3⟩

theorem edge_midpoint_mem_geodesicSimplex :
    pt 0 0 (Real.sqrt 3) (by positivity) ∈ geodesicSimplex v₀ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  refine ⟨![Real.sqrt 3 / 6, 0, 0, Real.sqrt 3 / 6],
    fun i => by fin_cases i <;> simp <;> positivity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, v₀, pt, Fin.sum_univ_four, Complex.ext_iff] <;>
    field_simp <;> nlinarith [h3]

theorem euclidean_midpoint_not_mem_geodesicSimplex :
    pt 0 0 (1 / 3) (by norm_num) ∉ geodesicSimplex v₀ := by
  rintro ⟨c, hc, h⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp [hermitianMatrix, v₀, pt, Fin.sum_univ_four] at h00 h11
  norm_num at h00 h11
  linarith [hc 0, hc 1, hc 2, hc 3]

/-- The regular simplex on these vertices is the hyperbolic convex hull of its vertices, not the
Euclidean one. It contains `(0, 0, √3)`, the midpoint of the geodesic edge from `(1, -1, 1)` to
`(-1, 1, 1)`, which lies above all four vertices. It does not contain `(0, 0, 1/3)`, the
Euclidean midpoint of the vertices `(1/3, 1/3, 1/3)` and `(-1/3, -1/3, 1/3)`, which lies below
the geodesic edge joining them. -/
theorem isRegularSimplex_coords_hyperbolic_hull :
    ∀ (v : Fin 4 → UpperHalfSpace) (p q : UpperHalfSpace), (v 0).1 = !₂[1, -1, 1] →
      (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] → (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] →
      (v 3).1 = !₂[-1, 1, 1] → p.1 = !₂[0, 0, Real.sqrt 3] → q.1 = !₂[0, 0, 1 / 3] →
      IsRegularSimplex (2 * Real.arsinh (Real.sqrt 2)) (geodesicSimplex v) ∧
        p ∈ geodesicSimplex v ∧ q ∉ geodesicSimplex v := by
  intro v p q h0 h1 h2 h3 hp hq
  obtain rfl : v = v₀ := funext fun i => by
    fin_cases i
    exacts [UpperHalfSpace.ext h0, UpperHalfSpace.ext h1, UpperHalfSpace.ext h2,
      UpperHalfSpace.ext h3]
  obtain rfl : p = pt 0 0 (Real.sqrt 3) (by positivity) := UpperHalfSpace.ext hp
  obtain rfl : q = pt 0 0 (1 / 3) (by norm_num) := UpperHalfSpace.ext hq
  exact ⟨isRegularSimplex_v₀, edge_midpoint_mem_geodesicSimplex,
    euclidean_midpoint_not_mem_geodesicSimplex⟩

/-- The four real coordinates of the Hermitian matrix of a point of `H³`. -/
def hc (p : UpperHalfSpace) : Fin 4 → ℝ :=
  ![(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 2, 1 / p.1 2, p.1 0 / p.1 2, p.1 1 / p.1 2]

/-- Reading the four real coordinates off a `2 × 2` complex matrix. -/
def hcLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun M := ![(M 0 0).re, (M 1 1).re, (M 0 1).re, (M 0 1).im]
  map_add' M N := by ext i; fin_cases i <;> simp
  map_smul' r M := by ext i; fin_cases i <;> simp

theorem hcLin_hermitianMatrix (p : UpperHalfSpace) : hcLin (hermitianMatrix p) = hc p := by
  ext i; fin_cases i <;> simp [hcLin, hc, hermitianMatrix, -Complex.ofReal_pow]

theorem hc_of_mem_geodesicSimplex {p : UpperHalfSpace} {v : Fin 4 → UpperHalfSpace}
    (h : p ∈ geodesicSimplex v) : ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ hc p = ∑ i, c i • hc (v i) := by
  obtain ⟨c, hc0, hp⟩ := h
  refine ⟨c, hc0, ?_⟩
  have := congrArg hcLin hp
  simpa only [hcLin_hermitianMatrix, map_sum, map_smul] using this

theorem vertex_mem_geodesicSimplex (v : Fin 4 → UpperHalfSpace) (i : Fin 4) :
    v i ∈ geodesicSimplex v :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h⟩

theorem hc_quadric (p : UpperHalfSpace) : hc p 0 * hc p 1 - hc p 2 ^ 2 - hc p 3 ^ 2 = 1 := by
  have hz : (p.1 2) ≠ 0 := p.height_pos.ne'
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem eq_of_hc_eq {p q : UpperHalfSpace} (h : hc p = hc q) : p = q := by
  have hp : (p.1 2) ≠ 0 := p.height_pos.ne'
  have hq : (q.1 2) ≠ 0 := q.height_pos.ne'
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [hc, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  have hz : p.1 2 = q.1 2 := by
    have := h1; field_simp at this; linarith
  rw [hz] at h2 h3
  have hx : p.1 0 = q.1 0 := by field_simp at h2; linarith
  have hy : p.1 1 = q.1 1 := by field_simp at h3; linarith
  refine UpperHalfSpace.ext ?_
  ext i
  fin_cases i
  exacts [hx, hy, hz]

theorem eq_of_hc_eq_smul {p q : UpperHalfSpace} {t : ℝ} (ht : 0 < t) (h : hc p = t • hc q) :
    p = q := by
  have hp := hc_quadric p
  have hq := hc_quadric q
  rw [h] at hp
  simp only [Pi.smul_apply, smul_eq_mul] at hp
  have ht1 : t = 1 := by nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  exact eq_of_hc_eq (by rw [h, ht1, one_smul])

/-- Helper (linear algebra): if a linearly independent family `W` and a family `V` are
non-negative combinations of each other, then every `W i` is a positive multiple of some `V j`. -/
theorem exists_eq_smul_of_nonneg_combinations {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [AddCommGroup M] [Module ℝ M] {W : ι → M} {V : κ → M}
    (hW : LinearIndependent ℝ W) {C : ι → κ → ℝ} {D : κ → ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (hD : ∀ j k, 0 ≤ D j k) (hWV : ∀ i, W i = ∑ j, C i j • V j)
    (hVW : ∀ j, V j = ∑ k, D j k • W k) (i : ι) : ∃ j, 0 < D j i ∧ V j = D j i • W i := by
  have key : ∀ k, ∑ j, C i j * D j k = if k = i then 1 else 0 := by
    have h0 : ∑ k, ((∑ j, C i j * D j k) - if k = i then 1 else 0) • W k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_smul]
      rw [Finset.sum_comm, sub_eq_zero]
      conv_rhs => rw [hWV i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hVW j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]
    intro k
    have := Fintype.linearIndependent_iff.1 hW _ h0 k
    linarith
  have hi := key i
  rw [if_pos rfl] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hi]; exact one_ne_zero)
  have hDji : 0 < D j i := lt_of_le_of_ne (hD j i) fun h => hj (by rw [← h, mul_zero])
  have hCij : 0 < C i j := lt_of_le_of_ne (hC i j) fun h => hj (by rw [← h, zero_mul])
  refine ⟨j, hDji, ?_⟩
  rw [hVW j]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h
  have hk0 := key k
  rw [if_neg hk] at hk0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_nonneg (hC i j') (hD j' k)).1 hk0 j
    (Finset.mem_univ j)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hCij.ne'
  · rw [h, zero_smul]

/-- The vertices of a non-degenerate geodesic simplex are determined by the simplex: if the
Hermitian matrices of the `w i` are linearly independent and `v` spans the same geodesic simplex,
then every `w i` is one of the `v j`. -/
theorem exists_vertex_eq {v w : Fin 4 → UpperHalfSpace}
    (hw : LinearIndependent ℝ fun i => hc (w i)) (h : geodesicSimplex v = geodesicSimplex w)
    (i : Fin 4) : ∃ j, v j = w i := by
  have hC : ∀ i, ∃ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) ∧ hc (w i) = ∑ j, c j • hc (v j) := fun i =>
    hc_of_mem_geodesicSimplex (h ▸ vertex_mem_geodesicSimplex w i)
  have hD : ∀ j, ∃ d : Fin 4 → ℝ, (∀ k, 0 ≤ d k) ∧ hc (v j) = ∑ k, d k • hc (w k) := fun j =>
    hc_of_mem_geodesicSimplex (h ▸ vertex_mem_geodesicSimplex v j)
  choose C hC0 hC using hC
  choose D hD0 hD using hD
  obtain ⟨j, hj, hjv⟩ := exists_eq_smul_of_nonneg_combinations hw hC0 hD0 hC hD i
  exact ⟨j, eq_of_hc_eq_smul hj hjv⟩

/-- The Minkowski form on the coordinates of Hermitian matrices (the polar form of the
determinant). -/
def mink (a b : Fin 4 → ℝ) : ℝ := (a 0 * b 1 + a 1 * b 0) / 2 - a 2 * b 2 - a 3 * b 3

theorem mink_sum_smul (g : Fin 4 → ℝ) (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ) :
    mink (∑ i, g i • a i) b = ∑ i, g i * mink (a i) b := by
  simp only [mink, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_sub_sq (p q : UpperHalfSpace) :
    ‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_three]

/-- `cosh d(p, q) = 1 + ‖p - q‖² / (2 z_p z_q)`. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    Real.cosh (hyperbolicDist p q) =
      1 + ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2) /
        (2 * (p.1 2 * q.1 2)) := by
  have hz : 0 < p.1 2 * q.1 2 := mul_pos p.height_pos q.height_pos
  rw [hyperbolicDist, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, mul_pow,
    Real.sq_sqrt hz.le, norm_sub_sq]
  field_simp
  ring

theorem mink_hc (p q : UpperHalfSpace) : mink (hc p) (hc q) = Real.cosh (hyperbolicDist p q) := by
  have hp : (p.1 2) ≠ 0 := p.height_pos.ne'
  have hq : (q.1 2) ≠ 0 := q.height_pos.ne'
  rw [cosh_hyperbolicDist]
  simp only [mink, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem hyperbolicDist_self (p : UpperHalfSpace) : hyperbolicDist p p = 0 := by
  simp [hyperbolicDist]

/-- The Hermitian matrices of the vertices of a regular simplex are linearly independent: their
Gram matrix for the Minkowski form has `1` on the diagonal and `cosh E > 1` elsewhere. -/
theorem linearIndependent_hc_of_regular {v : Fin 4 → UpperHalfSpace} {E : ℝ} (hE : 0 < E)
    (hv : ∀ i j, i ≠ j → hyperbolicDist (v i) (v j) = E) :
    LinearIndependent ℝ fun i => hc (v i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc1 : 1 < Real.cosh E := Real.one_lt_cosh.2 hE.ne'
  have hG : ∀ i j, mink (hc (v i)) (hc (v j)) = if i = j then 1 else Real.cosh E := by
    intro i j
    rw [mink_hc]
    split_ifs with h
    · rw [h, hyperbolicDist_self, Real.cosh_zero]
    · rw [hv i j h]
  have hj : ∀ j, ∑ i, g i * mink (hc (v i)) (hc (v j)) = 0 := fun j => by
    rw [← mink_sum_smul, hg]; simp [mink]
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  have h3 := hj 3
  simp [hG, Fin.sum_univ_four] at h0 h1 h2 h3
  have key : ∀ a b : ℝ, (a - b) * (1 - Real.cosh E) = 0 → a = b := fun a b h => by
    rcases mul_eq_zero.1 h with h | h <;> linarith
  have e01 : g 0 = g 1 := key _ _ (by linarith)
  have e02 : g 0 = g 2 := key _ _ (by linarith)
  have e03 : g 0 = g 3 := key _ _ (by linarith)
  have hg0 : g 0 = 0 := by
    rw [← e01, ← e02, ← e03] at h0
    have : g 0 * (1 + 3 * Real.cosh E) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  intro i
  fin_cases i
  · exact hg0
  · exact e01 ▸ hg0
  · exact e02 ▸ hg0
  · exact e03 ▸ hg0

/-- The edge length of a regular simplex is determined by the simplex: a set is not a regular
simplex of two different edge lengths. -/
theorem isRegularSimplex_edge_unique {E E' : ℝ} {S : Set UpperHalfSpace}
    (h : IsRegularSimplex E S) (h' : IsRegularSimplex E' S) : E = E' := by
  obtain ⟨hE, v, hv, rfl⟩ := h
  obtain ⟨-, v', hv', hS⟩ := h'
  choose j hj using exists_vertex_eq (linearIndependent_hc_of_regular hE hv) hS.symm
  have h01 : j 0 ≠ j 1 := fun e => by
    have : v 0 = v 1 := by rw [← hj 0, ← hj 1, e]
    have h := hv 0 1 (by decide)
    rw [this, hyperbolicDist_self] at h
    exact hE.ne h
  rw [← hv 0 1 (by decide), ← hj 0, ← hj 1]
  exact hv' _ _ h01

/-- The regular simplex with vertices `(1, -1, 1)`, `(1/3, 1/3, 1/3)`, `(-1/3, -1/3, 1/3)`,
`(-1, 1, 1)` is a regular simplex of no edge length other than `2 arsinh √2`. -/
theorem isRegularSimplex_coords_edge :
    ∀ (v : Fin 4 → UpperHalfSpace) (E : ℝ), (v 0).1 = !₂[1, -1, 1] →
      (v 1).1 = !₂[1 / 3, 1 / 3, 1 / 3] → (v 2).1 = !₂[-1 / 3, -1 / 3, 1 / 3] →
      (v 3).1 = !₂[-1, 1, 1] → IsRegularSimplex E (geodesicSimplex v) →
      E = 2 * Real.arsinh (Real.sqrt 2) :=
  fun v _ h0 h1 h2 h3 h => isRegularSimplex_edge_unique h (isRegularSimplex_coords v h0 h1 h2 h3)

/-- A tetrahedron that is not regular: the vertex `(0, 0, 1)` is at the same distance
(`cosh = 5/4`) from the other three, but two of those are at another distance (`cosh = 49/40`). -/
def w₀ : Fin 4 → UpperHalfSpace :=
  ![pt 0 0 1 one_pos, pt 0 0 2 two_pos, pt (3 / 4) 0 (5 / 4) (by norm_num),
    pt 0 (3 / 4) (5 / 4) (by norm_num)]

theorem hc_pt (x y z : ℝ) (hz : 0 < z) :
    hc (pt x y z hz) = ![(x ^ 2 + y ^ 2 + z ^ 2) / z, 1 / z, x / z, y / z] := by
  simp [hc, pt]

theorem cosh_hyperbolicDist_pt (x y z x' y' z' : ℝ) (hz : 0 < z) (hz' : 0 < z') :
    Real.cosh (hyperbolicDist (pt x y z hz) (pt x' y' z' hz')) =
      1 + ((x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2) / (2 * (z * z')) := by
  rw [cosh_hyperbolicDist]
  simp [pt]

theorem linearIndependent_hc_w₀ : LinearIndependent ℝ fun i => hc (w₀ i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [w₀, hc_pt, Fin.sum_univ_four] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have g2 : g 2 = 0 := by linarith
  have g3 : g 3 = 0 := by linarith
  rw [g2, g3] at h0 h1
  intro i
  fin_cases i
  · show g 0 = 0; linarith
  · show g 1 = 0; linarith
  · exact g2
  · exact g3

theorem not_isRegularSimplex_w₀ (E : ℝ) : ¬ IsRegularSimplex E (geodesicSimplex w₀) := by
  rintro ⟨-, u, hu, hS⟩
  choose j hj using exists_vertex_eq linearIndependent_hc_w₀ hS.symm
  have c01 : Real.cosh (hyperbolicDist (w₀ 0) (w₀ 1)) = 5 / 4 := by
    simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one, cosh_hyperbolicDist_pt]; norm_num
  have c12 : Real.cosh (hyperbolicDist (w₀ 1) (w₀ 2)) = 49 / 40 := by
    simp only [w₀, Matrix.cons_val_one, Matrix.cons_val, cosh_hyperbolicDist_pt]; norm_num
  have h01 : j 0 ≠ j 1 := fun e => by
    have : w₀ 0 = w₀ 1 := by rw [← hj 0, ← hj 1, e]
    rw [this, hyperbolicDist_self, Real.cosh_zero] at c01
    norm_num at c01
  have h12 : j 1 ≠ j 2 := fun e => by
    have : w₀ 1 = w₀ 2 := by rw [← hj 1, ← hj 2, e]
    rw [this, hyperbolicDist_self, Real.cosh_zero] at c12
    norm_num at c12
  have e1 := hu _ _ h01
  have e2 := hu _ _ h12
  rw [hj 0, hj 1] at e1
  rw [hj 1, hj 2] at e2
  rw [e1] at c01
  rw [e2] at c12
  rw [c01] at c12
  norm_num at c12

/-- A tetrahedron with unequal edges is not a regular simplex of any edge length: on the vertices
`(0, 0, 1)`, `(0, 0, 2)`, `(3/4, 0, 5/4)`, `(0, 3/4, 5/4)` the first is at one distance from the
other three (`cosh = 5/4`), but `(0, 0, 2)` and `(3/4, 0, 5/4)` are at another (`cosh = 49/40`). -/
theorem not_isRegularSimplex_coords_unequal :
    ∀ v : Fin 4 → UpperHalfSpace, (v 0).1 = !₂[0, 0, 1] → (v 1).1 = !₂[0, 0, 2] →
      (v 2).1 = !₂[3 / 4, 0, 5 / 4] → (v 3).1 = !₂[0, 3 / 4, 5 / 4] →
      ∀ E : ℝ, ¬ IsRegularSimplex E (geodesicSimplex v) := by
  intro v h0 h1 h2 h3 E
  obtain rfl : v = w₀ := funext fun i => by
    fin_cases i
    exacts [UpperHalfSpace.ext h0, UpperHalfSpace.ext h1, UpperHalfSpace.ext h2,
      UpperHalfSpace.ext h3]
  exact not_isRegularSimplex_w₀ E

/-- The distance is the hyperbolic distance of the model on `ℂ × ℝ`: in the coordinates
`(x + i y, z)` of the points the two agree. -/
theorem hyperbolicDist_eq_coordinateModel :
    ∀ (p q : UpperHalfSpace) (p' q' : Hyperbolic.UpperHalfSpace),
      p'.1 = (⟨p.1 0, p.1 1⟩, p.1 2) → q'.1 = (⟨q.1 0, q.1 1⟩, q.1 2) →
      hyperbolicDist p q = Hyperbolic.UpperHalfSpace.hyperbolicDist p' q' := by
  intro p q p' q' hp hq
  simp only [hyperbolicDist, Hyperbolic.UpperHalfSpace.hyperbolicDist,
    Hyperbolic.UpperHalfSpace.z, Hyperbolic.UpperHalfSpace.t, hp, hq]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]
  ring_nf

end UpperHalfSpace.RegularSimplexSanity
