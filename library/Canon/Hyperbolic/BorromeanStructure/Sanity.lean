/-
Tests for the hyperbolic structure on the complement of the Borromean rings.
-/
import Canon.Hyperbolic.BorromeanStructure
import Canon.Lemmas.Knot.BorromeanStructure

/-!
# Tests for `Hyperbolic.IsBorromeanStructure`

* The Klein coordinates: the centre, a value, the bijection onto the open unit ball, the formula
  `cosh d = (1 - k · k') / (√(1 - |k|²) √(1 - |k'|²))` for the hyperbolic distance, the planes.
* The ideal points: the boundary points `1`, `i`, `-1`, `-i`, `0`, `∞` of the upper half-space
  correspond to the six vertices `±e₀`, `±e₁`, `±e₂` of the octahedron, its only points on the
  unit sphere.
* The octahedron in the upper half-space, points inside and outside, its symmetries; the face
  of the three signs `1` is the ideal triangle with the vertices `1`, `i`, `∞`, the faces are
  congruent and make up the boundary; the faces meet at right angles.
* The gluing: corresponding faces, the gluing maps are restrictions of isometries of order
  three, the senses of the turns alternate; two pairs of glued points with rational coordinates,
  a face point that is not glued to itself; interior points are identified with nothing, edges
  are glued in fours.
* The structure: the complement of the Borromean rings has one, of volume `16 Λ(π/4)`; every
  complete hyperbolic structure on the complement is one; the interiors of the octahedra embed;
  two octahedra in one place, or an octahedron and its mirror image without the turn, do not
  give the structure.
* The Borromean rings: the crossings of the three components of `Knot.borromeanRings`.
-/

noncomputable section

namespace Hyperbolic

open Complex UpperHalfSpace Borromean IsBorromeanStructure
open scoped Real Topology

/-! ### The Klein coordinates -/

/-- The Klein coordinates of the point `(z, t)`. -/
theorem kleinCoord_mk (z : ℂ) (t : ℝ) (ht : 0 < t) :
    kleinCoord (mk z t ht) = ![2 * z.re / (normSq z + t ^ 2 + 1),
      2 * z.im / (normSq z + t ^ 2 + 1), (normSq z + t ^ 2 - 1) / (normSq z + t ^ 2 + 1)] :=
  rfl

/-- The point `(0, 1)` has the Klein coordinates `0`: it is the centre of the ball. -/
theorem kleinCoord_mk_zero_one : kleinCoord (mk 0 1 one_pos) = 0 := by
  rw [kleinCoord_mk]
  funext j
  fin_cases j <;> simp

/-- The point `(1, 1)` has the Klein coordinates `(2/3, 0, 1/3)`. -/
theorem kleinCoord_mk_one_one : kleinCoord (mk 1 1 one_pos) = ![2 / 3, 0, 1 / 3] := by
  rw [kleinCoord_mk]
  funext j
  fin_cases j <;> norm_num

/-- The Klein coordinates map hyperbolic 3-space one to one onto the open unit ball of `ℝ³`. -/
theorem bijOn_kleinCoord :
    Set.BijOn kleinCoord Set.univ {k : Fin 3 → ℝ | ∑ j, k j ^ 2 < 1} :=
  ⟨fun p _ => sum_sq_kleinCoord_lt_one p, kleinCoord_injective.injOn,
    fun _ hk => (exists_kleinCoord_eq hk).imp fun _ h => ⟨trivial, h⟩⟩

/-- **The Klein coordinates are the coordinates of Klein's projective model**: the hyperbolic
distance of two points with the coordinates `k`, `k'` is given by
`cosh d = (1 - k · k') / (√(1 - |k|²) √(1 - |k'|²))`. -/
theorem cosh_dist_eq_kleinCoord (p q : UpperHalfSpace) :
    Real.cosh (dist p q) = (1 - ∑ j, kleinCoord p j * kleinCoord q j) /
      (√(1 - ∑ j, kleinCoord p j ^ 2) * √(1 - ∑ j, kleinCoord q j ^ 2)) := by
  have hp := normSq_add_sq_pos p
  have hq := normSq_add_sq_pos q
  have tp := p.t_pos
  have tq := q.t_pos
  have e : ∀ r : UpperHalfSpace, √(1 - ∑ j, kleinCoord r j ^ 2) =
      2 * r.t / (normSq r.z + r.t ^ 2 + 1) := by
    intro r
    have hr := normSq_add_sq_pos r
    have tr := r.t_pos
    rw [one_sub_sum_sq_kleinCoord,
      show 4 * r.t ^ 2 / (normSq r.z + r.t ^ 2 + 1) ^ 2 =
        (2 * r.t / (normSq r.z + r.t ^ 2 + 1)) ^ 2 by rw [div_pow]; ring,
      Real.sqrt_sq (by positivity)]
  rw [cosh_dist, e, e, Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two,
    kleinCoord_zero, kleinCoord_one, kleinCoord_two]
  have e2 : normSq (p.z - q.z) = normSq p.z + normSq q.z - 2 * (p.z.re * q.z.re) -
      2 * (p.z.im * q.z.im) := by
    rw [normSq_apply, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im]
    ring
  rw [e2]
  field_simp
  ring

/-- The hyperbolic planes `Re z = 0`, `Im z = 0` and the unit hemisphere centred at `0` are the
three coordinate planes of the Klein model, and the plane `Re z = 1` is the plane
`k₀ + k₂ = 1`. -/
theorem kleinCoord_planes (p : UpperHalfSpace) :
    (kleinCoord p 0 = 0 ↔ p.z.re = 0) ∧ (kleinCoord p 1 = 0 ↔ p.z.im = 0) ∧
      (kleinCoord p 2 = 0 ↔ normSq p.z + p.t ^ 2 = 1) ∧
      (kleinCoord p 0 + kleinCoord p 2 = 1 ↔ p.z.re = 1) := by
  obtain ⟨w0, w1, w2, -, w4, -⟩ := mem_wallOf_iff_kleinCoord p
  exact ⟨w0.symm, w2.symm, w4.symm, w1.symm⟩

/-! ### The ideal points -/

/-- As the height tends to `0`, the Klein coordinates of the point `(z, t)` tend to the point
`(2 Re z, 2 Im z, |z|² - 1) / (|z|² + 1)` of the unit sphere: the point `z` of the boundary plane
of the upper half-space corresponds to this point of the sphere at infinity of the Klein model. -/
theorem tendsto_kleinCoord_mk (z : ℂ) :
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk z (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![2 * z.re / (normSq z + 1), 2 * z.im / (normSq z + 1),
        (normSq z - 1) / (normSq z + 1)]) := by
  have hz := normSq_nonneg z
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : ∀ c : ℝ → ℝ, Continuous c →
      Continuous fun t : ℝ => c t / (normSq z + t ^ 2 + 1) := fun c hc =>
    hc.div (by fun_prop) fun t => by positivity
  rw [tendsto_pi_nhds]
  intro j
  fin_cases j
  · have e : (2 * z.re / (normSq z + 1) : ℝ) = 2 * z.re / (normSq z + 0 ^ 2 + 1) := by norm_num
    change Filter.Tendsto (fun n : ℕ => 2 * z.re / (normSq z + (1 / ((n : ℝ) + 1)) ^ 2 + 1))
      Filter.atTop (𝓝 (2 * z.re / (normSq z + 1)))
    rw [e]
    exact ((hc (fun _ => 2 * z.re) continuous_const).tendsto 0).comp h0
  · have e : (2 * z.im / (normSq z + 1) : ℝ) = 2 * z.im / (normSq z + 0 ^ 2 + 1) := by norm_num
    change Filter.Tendsto (fun n : ℕ => 2 * z.im / (normSq z + (1 / ((n : ℝ) + 1)) ^ 2 + 1))
      Filter.atTop (𝓝 (2 * z.im / (normSq z + 1)))
    rw [e]
    exact ((hc (fun _ => 2 * z.im) continuous_const).tendsto 0).comp h0
  · have e : ((normSq z - 1) / (normSq z + 1) : ℝ) =
        (normSq z + 0 ^ 2 - 1) / (normSq z + 0 ^ 2 + 1) := by norm_num
    change Filter.Tendsto (fun n : ℕ => (normSq z + (1 / ((n : ℝ) + 1)) ^ 2 - 1) /
      (normSq z + (1 / ((n : ℝ) + 1)) ^ 2 + 1)) Filter.atTop (𝓝 ((normSq z - 1) / (normSq z + 1)))
    rw [e]
    exact ((hc (fun t => normSq z + t ^ 2 - 1) (by fun_prop)).tendsto 0).comp h0

/-- As the height tends to infinity, the Klein coordinates of the point `(0, t)` tend to
`(0, 0, 1)`: the point at infinity of the upper half-space corresponds to this point of the
sphere at infinity of the Klein model. -/
theorem tendsto_kleinCoord_mk_zero :
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk 0 ((n : ℝ) + 1) (Nat.cast_add_one_pos n)))
      Filter.atTop (𝓝 ![0, 0, 1]) := by
  rw [tendsto_pi_nhds]
  intro j
  fin_cases j
  · simp [kleinCoord_mk]
  · simp [kleinCoord_mk]
  · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ ((Filter.tendsto_pow_atTop two_ne_zero).comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have h2 : Filter.Tendsto (fun n : ℕ => 1 - 2 / (((n : ℝ) + 1) ^ 2 + 1)) Filter.atTop
        (𝓝 (1 - 0)) := (h1.const_div_atTop 2).const_sub 1
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + 1 := by positivity
    simp only [kleinCoord_mk, map_zero, zero_add]
    change _ = (((n : ℝ) + 1) ^ 2 - 1) / (((n : ℝ) + 1) ^ 2 + 1)
    field_simp
    ring

/-- The ideal points `1`, `i`, `-1`, `-i`, `0` of the upper half-space correspond to the points
`e₀`, `e₁`, `-e₀`, `-e₁`, `-e₂` of the sphere at infinity of the Klein model. -/
theorem tendsto_kleinCoord_ideal_vertices :
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk 1 (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![1, 0, 0]) ∧
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk I (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![0, 1, 0]) ∧
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk (-1) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![-1, 0, 0]) ∧
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk (-I) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![0, -1, 0]) ∧
    Filter.Tendsto (fun n : ℕ => kleinCoord (mk 0 (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat))
      Filter.atTop (𝓝 ![0, 0, -1]) := by
  have e1 : (![1, 0, 0] : Fin 3 → ℝ) = ![2 * (1 : ℂ).re / (normSq 1 + 1),
      2 * (1 : ℂ).im / (normSq 1 + 1), (normSq 1 - 1) / (normSq 1 + 1)] := by norm_num
  have e2 : (![0, 1, 0] : Fin 3 → ℝ) = ![2 * I.re / (normSq I + 1),
      2 * I.im / (normSq I + 1), (normSq I - 1) / (normSq I + 1)] := by norm_num
  have e3 : (![-1, 0, 0] : Fin 3 → ℝ) = ![2 * (-1 : ℂ).re / (normSq (-1) + 1),
      2 * (-1 : ℂ).im / (normSq (-1) + 1), (normSq (-1) - 1) / (normSq (-1) + 1)] := by norm_num
  have e4 : (![0, -1, 0] : Fin 3 → ℝ) = ![2 * (-I).re / (normSq (-I) + 1),
      2 * (-I).im / (normSq (-I) + 1), (normSq (-I) - 1) / (normSq (-I) + 1)] := by norm_num
  have e5 : (![0, 0, -1] : Fin 3 → ℝ) = ![2 * (0 : ℂ).re / (normSq 0 + 1),
      2 * (0 : ℂ).im / (normSq 0 + 1), (normSq 0 - 1) / (normSq 0 + 1)] := by norm_num
  rw [e1, e2, e3, e4, e5]
  exact ⟨tendsto_kleinCoord_mk 1, tendsto_kleinCoord_mk I, tendsto_kleinCoord_mk (-1),
    tendsto_kleinCoord_mk (-I), tendsto_kleinCoord_mk 0⟩

/-- The Euclidean octahedron `|k₀| + |k₁| + |k₂| ≤ 1` meets the unit sphere, the sphere at
infinity of the Klein model, in its six vertices `±e₀`, `±e₁`, `±e₂` only: all the vertices of
the octahedron are ideal, and all its other points lie in hyperbolic 3-space. -/
theorem sum_abs_le_one_and_sum_sq_eq_one_iff (k : Fin 3 → ℝ) :
    (∑ j, |k j| ≤ 1 ∧ ∑ j, k j ^ 2 = 1) ↔
      ∃ (j : Fin 3) (e : ℤˣ), k = fun i => if i = j then ((e : ℤ) : ℝ) else 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [Fin.sum_univ_three] at h1 h2
    have a0 := abs_nonneg (k 0)
    have a1 := abs_nonneg (k 1)
    have a2 := abs_nonneg (k 2)
    have s0 := sq_abs (k 0)
    have s1 := sq_abs (k 1)
    have s2 := sq_abs (k 2)
    have p01 := mul_nonneg a0 a1
    have p12 := mul_nonneg a1 a2
    have p02 := mul_nonneg a0 a2
    have hsq : (|k 0| + |k 1| + |k 2|) ^ 2 ≤ 1 := by nlinarith
    have z01 : |k 0| * |k 1| = 0 := by nlinarith
    have z12 : |k 1| * |k 2| = 0 := by nlinarith
    have z02 : |k 0| * |k 2| = 0 := by nlinarith
    have key : ∀ x : ℝ, x ^ 2 = 1 → ∃ e : ℤˣ, x = ((e : ℤ) : ℝ) := by
      intro x hx
      have hx' : (x - 1) * (x + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 hx' with h | h
      · exact ⟨1, by simp [sub_eq_zero.1 h]⟩
      · exact ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
    by_cases h0 : k 0 = 0
    · by_cases h1' : k 1 = 0
      · obtain ⟨e, he⟩ := key (k 2) (by rw [h0, h1'] at h2; linarith)
        refine ⟨2, e, funext fun i => ?_⟩
        fin_cases i
        · simpa using h0
        · simpa using h1'
        · simpa using he
      · have h2' : k 2 = 0 := by
          rcases mul_eq_zero.1 z12 with h | h
          · exact absurd (abs_eq_zero.1 h) h1'
          · exact abs_eq_zero.1 h
        obtain ⟨e, he⟩ := key (k 1) (by rw [h0, h2'] at h2; linarith)
        refine ⟨1, e, funext fun i => ?_⟩
        fin_cases i
        · simpa using h0
        · simpa using he
        · simpa using h2'
    · have h1' : k 1 = 0 := by
        rcases mul_eq_zero.1 z01 with h | h
        · exact absurd (abs_eq_zero.1 h) h0
        · exact abs_eq_zero.1 h
      have h2' : k 2 = 0 := by
        rcases mul_eq_zero.1 z02 with h | h
        · exact absurd (abs_eq_zero.1 h) h0
        · exact abs_eq_zero.1 h
      obtain ⟨e, he⟩ := key (k 0) (by rw [h1', h2'] at h2; linarith)
      refine ⟨0, e, funext fun i => ?_⟩
      fin_cases i
      · simpa using he
      · simpa using h1'
      · simpa using h2'
  · rintro ⟨j, e, rfl⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rcases sign_cast e with h | h <;> fin_cases j <;> simp [h]

/-! ### The regular ideal octahedron -/

/-- **The octahedron in the upper half-space.**  A point `(z, t)` lies in the octahedron exactly
when `|Re z| + |Im z| ≤ 1` and `|Re z| + |Im z| ≤ |z|² + t²`: it lies over the square with the
vertices `1`, `i`, `-1`, `-i`, between the four vertical planes over the sides of the square, and
outside the four open half-balls on the discs with the diameters from `0` to `1 + i`, `-1 + i`,
`-1 - i`, `1 - i`, whose boundary circles pass through `0` and two consecutive vertices of the
square.  These eight planes are the planes through the triples of ideal points that span the
faces of the ideal octahedron with the vertices `1`, `i`, `-1`, `-i`, `0`, `∞`. -/
theorem mem_idealOctahedron_iff (p : UpperHalfSpace) :
    p ∈ idealOctahedron ↔ |p.z.re| + |p.z.im| ≤ 1 ∧
      |p.z.re| + |p.z.im| ≤ normSq p.z + p.t ^ 2 := by
  have hN := normSq_add_sq_pos p
  have hD : 0 < normSq p.z + p.t ^ 2 + 1 := by linarith
  change ∑ j, |kleinCoord p j| ≤ 1 ↔ _
  rw [Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two, abs_div, abs_div,
    abs_div, abs_of_pos hD, ← add_div, ← add_div, div_le_one hD, abs_mul, abs_mul, abs_two]
  constructor
  · intro h
    have h1 := le_abs_self (normSq p.z + p.t ^ 2 - 1)
    have h2 := neg_abs_le (normSq p.z + p.t ^ 2 - 1)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases abs_cases (normSq p.z + p.t ^ 2 - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- The centre `(0, 1)` lies in the octahedron. -/
theorem mk_zero_one_mem_idealOctahedron : mk 0 1 one_pos ∈ idealOctahedron := by
  rw [mem_idealOctahedron_iff, mk_z, mk_t]
  norm_num

/-- The point `(-1 - i, 1)` does not lie in the octahedron: it does not lie over the square. -/
theorem mk_neg_notMem_idealOctahedron : mk (-1 - I) 1 one_pos ∉ idealOctahedron := by
  rw [mem_idealOctahedron_iff, mk_z, mk_t]
  norm_num

/-- The point `(1/2, 1/4)` does not lie in the octahedron: it lies in the half-ball on the disc
with the diameter from `0` to `1 + i`. -/
theorem mk_half_notMem_idealOctahedron :
    mk (1 / 2) (1 / 4) (by norm_num) ∉ idealOctahedron := by
  rw [mem_idealOctahedron_iff, mk_z, mk_t]
  norm_num [normSq_apply]

/-- The octahedron is invariant under the changes of sign of the Klein coordinates. -/
theorem signFlip_mem_idealOctahedron_iff (ε : Fin 3 → ℤˣ) (p : UpperHalfSpace) :
    signFlip ε p ∈ idealOctahedron ↔ p ∈ idealOctahedron := by
  change ∑ j, |kleinCoord (signFlip ε p) j| ≤ 1 ↔ ∑ j, |kleinCoord p j| ≤ 1
  simp only [kleinCoord_signFlip, abs_sign_mul]

/-- The octahedron is invariant under the turn, the isometry of order three
`z ↦ i (z + 1) / (z - 1)` that permutes the Klein coordinates cyclically. -/
theorem turn_mem_idealOctahedron_iff (p : UpperHalfSpace) :
    turn p ∈ idealOctahedron ↔ p ∈ idealOctahedron := by
  change ∑ j, |kleinCoord (turn p) j| ≤ 1 ↔ ∑ j, |kleinCoord p j| ≤ 1
  have e1 : ∀ f : Fin 3 → ℝ, ∑ m, f (m + 1) = ∑ m, f m := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  simp only [kleinCoord_turn]
  rw [e1 fun j => |kleinCoord p j|]

/-! ### The faces -/

/-- The face of the three signs `1` in the upper half-space: the points `(z, t)` of the vertical
plane `Re z + Im z = 1` over the segment from `1` to `i` and outside the open unit half-ball
centred at `0`.  This is the ideal triangle with the vertices `1`, `i`, `∞`. -/
theorem mem_idealOctahedronFace_one_iff (p : UpperHalfSpace) :
    p ∈ idealOctahedronFace 1 ↔ p.z.re + p.z.im = 1 ∧ 0 ≤ p.z.re ∧ 0 ≤ p.z.im ∧
      1 ≤ normSq p.z + p.t ^ 2 := by
  have hN := normSq_add_sq_pos p
  have hD : 0 < normSq p.z + p.t ^ 2 + 1 := by linarith
  have e : ∑ j, (((1 : Fin 3 → ℤˣ) j : ℤ) : ℝ) * kleinCoord p j = 1 ↔ p.z.re + p.z.im = 1 := by
    rw [Fin.sum_univ_three, kleinCoord_zero, kleinCoord_one, kleinCoord_two]
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD.ne']
    constructor <;> intro h <;> linarith
  change (p ∈ idealOctahedron ∧ _) ↔ _
  rw [e, mem_idealOctahedron_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have a := le_abs_self p.z.re
    have b := le_abs_self p.z.im
    have hx : |p.z.re| = p.z.re := by linarith
    have hy : |p.z.im| = p.z.im := by linarith
    exact ⟨h3, by rw [← hx]; exact abs_nonneg _, by rw [← hy]; exact abs_nonneg _, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [abs_of_nonneg h2, abs_of_nonneg h3]
    exact ⟨⟨by linarith, by linarith⟩, h1⟩

/-- Each face is the image of the face of the three signs `1` under a change of signs of the
Klein coordinates, an isometry that preserves the octahedron: the eight faces are congruent. -/
theorem signFlip_mem_idealOctahedronFace_one_iff (ε : Fin 3 → ℤˣ) (p : UpperHalfSpace) :
    signFlip ε p ∈ idealOctahedronFace 1 ↔ p ∈ idealOctahedronFace ε := by
  change (signFlip ε p ∈ idealOctahedron ∧ _) ↔ (p ∈ idealOctahedron ∧ _)
  rw [signFlip_mem_idealOctahedron_iff]
  simp only [kleinCoord_signFlip, Pi.one_apply, Units.val_one, Int.cast_one, one_mul]

/-- The face of the three signs `1` is invariant under the turn. -/
theorem turn_mem_idealOctahedronFace_one_iff (p : UpperHalfSpace) :
    turn p ∈ idealOctahedronFace 1 ↔ p ∈ idealOctahedronFace 1 := by
  change (turn p ∈ idealOctahedron ∧ _) ↔ (p ∈ idealOctahedron ∧ _)
  rw [turn_mem_idealOctahedron_iff]
  have e1 : ∀ f : Fin 3 → ℝ, ∑ m, f (m + 1) = ∑ m, f m := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  simp only [kleinCoord_turn, Pi.one_apply, Units.val_one, Int.cast_one, one_mul]
  rw [e1 fun j => kleinCoord p j]

/-- The faces make up the boundary of the octahedron: a point of the octahedron lies on a face
exactly when the absolute values of its Klein coordinates add up to `1`. -/
theorem exists_mem_idealOctahedronFace_iff (p : UpperHalfSpace) :
    (∃ ε, p ∈ idealOctahedronFace ε) ↔ ∑ j, |kleinCoord p j| = 1 := by
  constructor
  · rintro ⟨ε, h1, h2⟩
    refine le_antisymm h1 ?_
    rw [← h2]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← abs_sign_mul (ε j)]
    exact le_abs_self _
  · intro h
    refine ⟨signs p, h.le, ?_⟩
    simp only [signs_mul]
    exact h

/-- The point `(3/14 + 3i/7, 9/14)` lies on the face of the signs `(1, 1, -1)`, the ideal
triangle with the vertices `1`, `i`, `0`; its Klein coordinates are `(6, 12, -5) / 23`. -/
theorem mk_mem_idealOctahedronFace :
    mk (3 / 14 + 3 / 7 * I) (9 / 14) (by norm_num) ∈ idealOctahedronFace ![1, 1, -1] := by
  have hk : kleinCoord (mk (3 / 14 + 3 / 7 * I) (9 / 14) (by norm_num)) =
      ![6 / 23, 12 / 23, -5 / 23] := by
    rw [kleinCoord_mk]
    funext j
    fin_cases j <;> norm_num [normSq_apply]
  refine ⟨?_, ?_⟩
  · change ∑ j, |kleinCoord _ j| ≤ 1
    rw [hk, Fin.sum_univ_three]
    change |(6 / 23 : ℝ)| + |(12 / 23 : ℝ)| + |(-5 / 23 : ℝ)| ≤ 1
    norm_num [abs_of_pos, abs_of_neg]
  · rw [hk, Fin.sum_univ_three]
    change (((1 : ℤˣ) : ℤ) : ℝ) * (6 / 23) + (((1 : ℤˣ) : ℤ) : ℝ) * (12 / 23) +
      (((-1 : ℤˣ) : ℤ) : ℝ) * (-5 / 23) = 1
    norm_num

/-! ### The dihedral angles -/

/-- The isometry `faceRefl` is the reflection in the plane of the face of the three signs `1`:
it is an involution whose fixed points are the points of this plane. -/
theorem faceRefl_eq_self_iff (p : UpperHalfSpace) :
    faceRefl p = p ↔ ∑ j, kleinCoord p j = 1 := by
  have hpos := two_sub_sum_kleinCoord_pos p
  constructor
  · intro h
    by_contra hs
    have key : ∀ j, kleinCoord p j = 1 := by
      intro j
      have h1 := kleinCoord_faceRefl p j
      rw [h, eq_div_iff hpos.ne'] at h1
      have h2 : (1 - ∑ i, kleinCoord p i) * (1 - kleinCoord p j) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (by linarith) hs
      · linarith
    have h3 := sum_sq_kleinCoord_lt_one p
    rw [Fin.sum_univ_three, key, key, key] at h3
    norm_num at h3
  · intro h
    refine kleinCoord_injective (funext fun j => ?_)
    rw [kleinCoord_faceRefl, h]
    norm_num

/-- **The faces meet at right angles.**  The reflection in the plane of the face of the three
signs `1` maps the plane of the adjacent face of the signs `(-1, 1, 1)` to itself, so the two
planes are perpendicular; the symmetries of the octahedron carry this pair of adjacent faces to
every other pair, so all the dihedral angles of the octahedron are right angles. -/
theorem sum_kleinCoord_faceRefl_eq_one_iff (p : UpperHalfSpace) :
    -kleinCoord (faceRefl p) 0 + kleinCoord (faceRefl p) 1 + kleinCoord (faceRefl p) 2 = 1 ↔
      -kleinCoord p 0 + kleinCoord p 1 + kleinCoord p 2 = 1 := by
  have hpos := two_sub_sum_kleinCoord_pos p
  rw [kleinCoord_faceRefl, kleinCoord_faceRefl, kleinCoord_faceRefl, neg_div', ← add_div,
    ← add_div, div_eq_one_iff_eq hpos.ne']
  constructor <;> intro h <;> linarith

/-! ### The gluing of the faces -/

/-- The gluing identifies a point of a face of the first octahedron with a point of the
corresponding face of the second. -/
theorem exists_mem_idealOctahedronFace_of_borromeanGluing {a b : ↥idealOctahedron × Fin 2}
    (h : Gluing a b) :
    ∃ ε, (a.1 : UpperHalfSpace) ∈ idealOctahedronFace ε ∧
      (b.1 : UpperHalfSpace) ∈ idealOctahedronFace ε := by
  obtain ⟨-, -, ε, ha, hab⟩ := h
  refine ⟨ε, ha, b.1.2, ?_⟩
  have e1 : ∀ f : Fin 3 → ℝ, ∑ m, f (m + 1) = ∑ m, f m := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  rw [← ha.2, ← e1 fun j => ((ε j : ℤ) : ℝ) * kleinCoord a.1 j]
  exact Finset.sum_congr rfl fun j _ => hab j

/-- **The gluing maps are isometries.**  The gluing of the face `ε` is the restriction of an
isometry of hyperbolic 3-space: the turn `z ↦ i (z + 1) / (z - 1)`, conjugated by the change of
the signs `ε` of the Klein coordinates, which carries the face of the three signs `1` to the
face `ε`. -/
theorem borromeanGluing_iff_turn (a b : ↥idealOctahedron × Fin 2) :
    Gluing a b ↔ a.2 = 0 ∧ b.2 = 1 ∧ ∃ ε : Fin 3 → ℤˣ,
      (a.1 : UpperHalfSpace) ∈ idealOctahedronFace ε ∧
        (b.1 : UpperHalfSpace) = signFlip ε (turn (signFlip ε a.1)) := by
  have key : ∀ (ε : Fin 3 → ℤˣ) (j : Fin 3),
      kleinCoord (signFlip ε (turn (signFlip ε a.1))) j =
        ((ε j : ℤ) : ℝ) * (((ε (j + 1) : ℤ) : ℝ) * kleinCoord a.1 (j + 1)) := fun ε j => by
    rw [kleinCoord_signFlip, kleinCoord_turn, kleinCoord_signFlip]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun ε =>
    and_congr_right fun _ => ?_
  constructor
  · intro h
    refine kleinCoord_injective (funext fun j => ?_)
    rw [key, ← h j, ← mul_assoc, sign_mul_self, one_mul]
  · intro h j
    rw [h, key, ← mul_assoc, sign_mul_self, one_mul]

/-- The turn is an isometry of order three. -/
theorem turn_turn_turn (p : UpperHalfSpace) : turn (turn (turn p)) = p := by
  refine kleinCoord_injective (funext fun j => ?_)
  have e : ∀ j : Fin 3, j + 1 + 1 + 1 = j := by decide
  rw [kleinCoord_turn, kleinCoord_turn, kleinCoord_turn, e]

/-- The fixed points of the turn are the points of the line `k₀ = k₁ = k₂`, which passes
through the centre of the octahedron and the centres of the faces of the signs `(1, 1, 1)` and
`(-1, -1, -1)`: the turn is the rotation through a third of a full turn about this line. -/
theorem turn_eq_self_iff (p : UpperHalfSpace) :
    turn p = p ↔ kleinCoord p 0 = kleinCoord p 1 ∧ kleinCoord p 1 = kleinCoord p 2 := by
  constructor
  · intro h
    have h0 := kleinCoord_turn p 0
    have h1 := kleinCoord_turn p 1
    rw [h] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine kleinCoord_injective (funext fun j => ?_)
    rw [kleinCoord_turn]
    fin_cases j
    · exact h0.symm
    · exact h1.symm
    · exact h0.trans h1

/-- **The senses of the turns alternate.**  If the gluing of the face `ε` takes the point with
the Klein coordinates `x` to the point with the coordinates `y`, then the determinant of the
outward normal `ε` of the face, `x` and `y`, multiplied by the product of the three signs, is
`-((ε₀ x₀ - ε₁ x₁)² + (ε₁ x₁ - ε₂ x₂)² + (ε₀ x₀ - ε₂ x₂)²) / 2`.  So for every point of the face
other than its centre the determinant has the sign opposite to the product of the signs: seen
from outside the octahedron, the faces with the product `1` turn in one sense and the faces with
the product `-1` in the other, and two faces with a common edge, which differ in one sign, turn
in opposite senses, like meshing gears. -/
theorem prod_mul_det_of_gluing {a b : UpperHalfSpace} {ε : Fin 3 → ℤˣ}
    (hab : ∀ j, ((ε j : ℤ) : ℝ) * kleinCoord b j =
      ((ε (j + 1) : ℤ) : ℝ) * kleinCoord a (j + 1)) :
    (∏ j, ((ε j : ℤ) : ℝ)) *
        Matrix.det !![((ε 0 : ℤ) : ℝ), ((ε 1 : ℤ) : ℝ), ((ε 2 : ℤ) : ℝ);
          kleinCoord a 0, kleinCoord a 1, kleinCoord a 2;
          kleinCoord b 0, kleinCoord b 1, kleinCoord b 2] =
      -((((ε 0 : ℤ) : ℝ) * kleinCoord a 0 - ((ε 1 : ℤ) : ℝ) * kleinCoord a 1) ^ 2 +
        (((ε 1 : ℤ) : ℝ) * kleinCoord a 1 - ((ε 2 : ℤ) : ℝ) * kleinCoord a 2) ^ 2 +
        (((ε 0 : ℤ) : ℝ) * kleinCoord a 0 - ((ε 2 : ℤ) : ℝ) * kleinCoord a 2) ^ 2) / 2 := by
  have h0 : ((ε 0 : ℤ) : ℝ) * kleinCoord b 0 = ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 := hab 0
  have h1 : ((ε 1 : ℤ) : ℝ) * kleinCoord b 1 = ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 := hab 1
  have h2 : ((ε 2 : ℤ) : ℝ) * kleinCoord b 2 = ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 := hab 2
  have hdet : ∀ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ, Matrix.det !![x₁, x₂, x₃; y₁, y₂, y₃; z₁, z₂, z₃] =
      x₁ * y₂ * z₃ - x₁ * y₃ * z₂ - x₂ * y₁ * z₃ + x₂ * y₃ * z₁ + x₃ * y₁ * z₂ - x₃ * y₂ * z₁ := by
    intros
    simp [Matrix.det_fin_three]
  have hb0 : kleinCoord b 0 = ((ε 0 : ℤ) : ℝ) * (((ε 1 : ℤ) : ℝ) * kleinCoord a 1) := by
    rw [← h0, ← mul_assoc, sign_mul_self, one_mul]
  have hb1 : kleinCoord b 1 = ((ε 1 : ℤ) : ℝ) * (((ε 2 : ℤ) : ℝ) * kleinCoord a 2) := by
    rw [← h1, ← mul_assoc, sign_mul_self, one_mul]
  have hb2 : kleinCoord b 2 = ((ε 2 : ℤ) : ℝ) * (((ε 0 : ℤ) : ℝ) * kleinCoord a 0) := by
    rw [← h2, ← mul_assoc, sign_mul_self, one_mul]
  rw [hdet, Fin.prod_univ_three, hb0, hb1, hb2]
  rcases sign_cast (ε 0) with e0 | e0 <;> rcases sign_cast (ε 1) with e1 | e1 <;>
    rcases sign_cast (ε 2) with e2 | e2 <;> rw [e0, e1, e2] <;> ring

/-! ### Examples of glued points -/

/-- The Klein coordinates of four points with rational coordinates in the upper half-space. -/
theorem kleinCoord_examples :
    kleinCoord (mk (3 / 4 + 1 / 4 * I) 1 one_pos) = ![4 / 7, 4 / 21, 5 / 21] ∧
    kleinCoord (mk (4 / 9 + 5 / 9 * I) (16 / 9) (by norm_num)) = ![4 / 21, 5 / 21, 4 / 7] ∧
    kleinCoord (mk (3 / 14 + 3 / 7 * I) (9 / 14) (by norm_num)) = ![6 / 23, 12 / 23, -5 / 23] ∧
    kleinCoord (mk (12 / 29 + 5 / 29 * I) (18 / 29) (by norm_num)) =
      ![12 / 23, 5 / 23, -6 / 23] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [kleinCoord_mk]
      funext j
      fin_cases j <;> norm_num [normSq_apply]

/-- The four points lie in the octahedron. -/
theorem mk_mem_idealOctahedron_examples :
    mk (3 / 4 + 1 / 4 * I) 1 one_pos ∈ idealOctahedron ∧
    mk (4 / 9 + 5 / 9 * I) (16 / 9) (by norm_num) ∈ idealOctahedron ∧
    mk (3 / 14 + 3 / 7 * I) (9 / 14) (by norm_num) ∈ idealOctahedron ∧
    mk (12 / 29 + 5 / 29 * I) (18 / 29) (by norm_num) ∈ idealOctahedron := by
  obtain ⟨h1, h2, h3, h4⟩ := kleinCoord_examples
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑ j, |kleinCoord _ j| ≤ 1
    rw [h1, Fin.sum_univ_three]
    change |(4 / 7 : ℝ)| + |(4 / 21 : ℝ)| + |(5 / 21 : ℝ)| ≤ 1
    norm_num [abs_of_pos]
  · change ∑ j, |kleinCoord _ j| ≤ 1
    rw [h2, Fin.sum_univ_three]
    change |(4 / 21 : ℝ)| + |(5 / 21 : ℝ)| + |(4 / 7 : ℝ)| ≤ 1
    norm_num [abs_of_pos]
  · change ∑ j, |kleinCoord _ j| ≤ 1
    rw [h3, Fin.sum_univ_three]
    change |(6 / 23 : ℝ)| + |(12 / 23 : ℝ)| + |(-5 / 23 : ℝ)| ≤ 1
    norm_num [abs_of_pos, abs_of_neg]
  · change ∑ j, |kleinCoord _ j| ≤ 1
    rw [h4, Fin.sum_univ_three]
    change |(12 / 23 : ℝ)| + |(5 / 23 : ℝ)| + |(-6 / 23 : ℝ)| ≤ 1
    norm_num [abs_of_pos, abs_of_neg]

/-- On the face of the three signs `1`, the ideal triangle with the vertices `1`, `i`, `∞`, the
gluing takes the point `(3/4 + i/4, 1)` of the first octahedron to the point
`(4/9 + 5i/9, 16/9)` of the second: the Klein coordinates `(12, 4, 5) / 21` are permuted
cyclically to `(4, 5, 12) / 21`. -/
theorem borromeanGluing_example_pos
    (ha : mk (3 / 4 + 1 / 4 * I) 1 one_pos ∈ idealOctahedron)
    (hb : mk (4 / 9 + 5 / 9 * I) (16 / 9) (by norm_num) ∈ idealOctahedron) :
    Gluing (⟨_, ha⟩, 0) (⟨_, hb⟩, 1) := by
  obtain ⟨h1, h2, -, -⟩ := kleinCoord_examples
  refine ⟨rfl, rfl, 1, ⟨ha, ?_⟩, fun j => ?_⟩
  · rw [h1, Fin.sum_univ_three]
    change (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 7) + (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 21) +
      (((1 : ℤˣ) : ℤ) : ℝ) * (5 / 21) = 1
    norm_num
  · change (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (mk (4 / 9 + 5 / 9 * I) (16 / 9) _) j =
      (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (mk (3 / 4 + 1 / 4 * I) 1 one_pos) (j + 1)
    rw [h1, h2]
    fin_cases j
    · change (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 21) = (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 21)
      rfl
    · change (((1 : ℤˣ) : ℤ) : ℝ) * (5 / 21) = (((1 : ℤˣ) : ℤ) : ℝ) * (5 / 21)
      rfl
    · change (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 7) = (((1 : ℤˣ) : ℤ) : ℝ) * (4 / 7)
      rfl

/-- On the face of the signs `(1, 1, -1)`, the ideal triangle with the vertices `1`, `i`, `0`,
the gluing takes the point `(3/14 + 3i/7, 9/14)` of the first octahedron to the point
`(12/29 + 5i/29, 18/29)` of the second: the Klein coordinates `(6, 12, -5) / 23` go to
`(12, 5, -6) / 23`. -/
theorem borromeanGluing_example_neg
    (ha : mk (3 / 14 + 3 / 7 * I) (9 / 14) (by norm_num) ∈ idealOctahedron)
    (hb : mk (12 / 29 + 5 / 29 * I) (18 / 29) (by norm_num) ∈ idealOctahedron) :
    Gluing (⟨_, ha⟩, 0) (⟨_, hb⟩, 1) := by
  obtain ⟨-, -, h3, h4⟩ := kleinCoord_examples
  refine ⟨rfl, rfl, ![1, 1, -1], ⟨ha, ?_⟩, fun j => ?_⟩
  · rw [h3, Fin.sum_univ_three]
    change (((1 : ℤˣ) : ℤ) : ℝ) * (6 / 23) + (((1 : ℤˣ) : ℤ) : ℝ) * (12 / 23) +
      (((-1 : ℤˣ) : ℤ) : ℝ) * (-5 / 23) = 1
    norm_num
  · change (((![1, 1, -1] : Fin 3 → ℤˣ) j : ℤ) : ℝ) *
        kleinCoord (mk (12 / 29 + 5 / 29 * I) (18 / 29) _) j =
      (((![1, 1, -1] : Fin 3 → ℤˣ) (j + 1) : ℤ) : ℝ) *
        kleinCoord (mk (3 / 14 + 3 / 7 * I) (9 / 14) _) (j + 1)
    rw [h3, h4]
    fin_cases j
    · change (((1 : ℤˣ) : ℤ) : ℝ) * (12 / 23) = (((1 : ℤˣ) : ℤ) : ℝ) * (12 / 23)
      rfl
    · change (((1 : ℤˣ) : ℤ) : ℝ) * (5 / 23) = (((-1 : ℤˣ) : ℤ) : ℝ) * (-5 / 23)
      norm_num
    · change (((-1 : ℤˣ) : ℤ) : ℝ) * (-6 / 23) = (((1 : ℤˣ) : ℤ) : ℝ) * (6 / 23)
      norm_num

/-- The gluing does not identify the point `(3/4 + i/4, 1)` of a face of the first octahedron
with the same point of the second octahedron: the face is turned. -/
theorem not_borromeanGluing_self (ha : mk (3 / 4 + 1 / 4 * I) 1 one_pos ∈ idealOctahedron) :
    ¬ Gluing (⟨_, ha⟩, 0) (⟨_, ha⟩, 1) := by
  obtain ⟨h1, -, -, -⟩ := kleinCoord_examples
  rintro ⟨-, -, ε, ⟨-, hs⟩, h⟩
  have h0 : ((ε 0 : ℤ) : ℝ) * kleinCoord (mk (3 / 4 + 1 / 4 * I) 1 one_pos) 0 =
      ((ε 1 : ℤ) : ℝ) * kleinCoord (mk (3 / 4 + 1 / 4 * I) 1 one_pos) 1 := h 0
  rw [h1] at h0
  change ((ε 0 : ℤ) : ℝ) * (4 / 7) = ((ε 1 : ℤ) : ℝ) * (4 / 21) at h0
  rcases sign_cast (ε 0) with e0 | e0 <;> rcases sign_cast (ε 1) with e1 | e1 <;>
    rw [e0, e1] at h0 <;> norm_num at h0

/-! ### The classes of the gluing -/

/-- Two points that an equivalence relation generated by a relation identifies are equal or
each is related to some point. -/
theorem eq_or_exists_of_eqvGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.EqvGen r a b) :
    a = b ∨ (∃ c, r a c ∨ r c a) ∧ ∃ c, r b c ∨ r c b := by
  induction h with
  | rel a b h => exact Or.inr ⟨⟨b, Or.inl h⟩, ⟨a, Or.inr h⟩⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, h1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h1'⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨-, h2⟩
      · exact Or.inr ⟨h1, h1'⟩
      · exact Or.inr ⟨h1, h2⟩

/-- A point in the interior of an octahedron, one with `|k₀| + |k₁| + |k₂| < 1`, is identified
with no other point. -/
theorem eqvGen_borromeanGluing_iff_eq {a : ↥idealOctahedron × Fin 2}
    (ha : ∑ j, |kleinCoord a.1 j| < 1) (b : ↥idealOctahedron × Fin 2) :
    Relation.EqvGen Gluing a b ↔ a = b := by
  constructor
  · intro h
    rcases eq_or_exists_of_eqvGen h with h | ⟨⟨c, hc | hc⟩, -⟩
    · exact h
    · obtain ⟨ε, h1, -⟩ := exists_mem_idealOctahedronFace_of_borromeanGluing hc
      exact absurd ((exists_mem_idealOctahedronFace_iff _).1 ⟨ε, h1⟩) ha.ne
    · obtain ⟨ε, -, h1⟩ := exists_mem_idealOctahedronFace_of_borromeanGluing hc
      exact absurd ((exists_mem_idealOctahedronFace_iff _).1 ⟨ε, h1⟩) ha.ne
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- **The edges are glued in fours.**  The points `(2/3 + i/3, 2/3)` and `(2/3 - i/3, 2/3)` of
two edges of the first octahedron, with the Klein coordinates `(2/3, 1/3, 0)` and
`(2/3, -1/3, 0)`, are identified: the gluing of the face of the signs `(1, 1, 1)` takes the first
and the gluing of the face of the signs `(1, -1, 1)` takes the second to the point `(1, 2)` of
the second octahedron, with the Klein coordinates `(1/3, 0, 2/3)`.  No gluing of one face
relates the two points: the equivalence relation generated by the gluing is needed. -/
theorem eqvGen_borromeanGluing_edge
    (ha : mk (2 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron)
    (ha' : mk (2 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron) :
    Relation.EqvGen Gluing (⟨_, ha⟩, 0) (⟨_, ha'⟩, 0) ∧
      ¬ Gluing (⟨_, ha⟩, 0) (⟨_, ha'⟩, 0) ∧
      mk (2 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ≠
        mk (2 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) := by
  have h1 : kleinCoord (mk (2 / 3 + 1 / 3 * I) (2 / 3) (by norm_num)) = ![2 / 3, 1 / 3, 0] := by
    rw [kleinCoord_mk]
    funext j
    fin_cases j <;> norm_num [normSq_apply]
  have h2 : kleinCoord (mk (2 / 3 - 1 / 3 * I) (2 / 3) (by norm_num)) = ![2 / 3, -1 / 3, 0] := by
    rw [kleinCoord_mk]
    funext j
    fin_cases j <;> norm_num [normSq_apply]
  have h3 : kleinCoord (mk 1 2 two_pos) = ![1 / 3, 0, 2 / 3] := by
    rw [kleinCoord_mk]
    funext j
    fin_cases j <;> norm_num
  have hb : mk 1 2 two_pos ∈ idealOctahedron := by
    change ∑ j, |kleinCoord _ j| ≤ 1
    rw [h3, Fin.sum_univ_three]
    change |(1 / 3 : ℝ)| + |(0 : ℝ)| + |(2 / 3 : ℝ)| ≤ 1
    norm_num [abs_of_pos]
  have g1 : Gluing (⟨_, ha⟩, 0) (⟨_, hb⟩, 1) := by
    refine ⟨rfl, rfl, 1, ⟨ha, ?_⟩, fun j => ?_⟩
    · rw [h1, Fin.sum_univ_three]
      change (((1 : ℤˣ) : ℤ) : ℝ) * (2 / 3) + (((1 : ℤˣ) : ℤ) : ℝ) * (1 / 3) +
        (((1 : ℤˣ) : ℤ) : ℝ) * 0 = 1
      norm_num
    · change (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (mk 1 2 two_pos) j =
        (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (mk (2 / 3 + 1 / 3 * I) (2 / 3) _) (j + 1)
      rw [h1, h3]
      fin_cases j <;> rfl
  have g2 : Gluing (⟨_, ha'⟩, 0) (⟨_, hb⟩, 1) := by
    refine ⟨rfl, rfl, ![1, -1, 1], ⟨ha', ?_⟩, fun j => ?_⟩
    · rw [h2, Fin.sum_univ_three]
      change (((1 : ℤˣ) : ℤ) : ℝ) * (2 / 3) + (((-1 : ℤˣ) : ℤ) : ℝ) * (-1 / 3) +
        (((1 : ℤˣ) : ℤ) : ℝ) * 0 = 1
      norm_num
    · change (((![1, -1, 1] : Fin 3 → ℤˣ) j : ℤ) : ℝ) * kleinCoord (mk 1 2 two_pos) j =
        (((![1, -1, 1] : Fin 3 → ℤˣ) (j + 1) : ℤ) : ℝ) *
          kleinCoord (mk (2 / 3 - 1 / 3 * I) (2 / 3) _) (j + 1)
      rw [h2, h3]
      fin_cases j
      · change (((1 : ℤˣ) : ℤ) : ℝ) * (1 / 3) = (((-1 : ℤˣ) : ℤ) : ℝ) * (-1 / 3)
        norm_num
      · change (((-1 : ℤˣ) : ℤ) : ℝ) * 0 = (((1 : ℤˣ) : ℤ) : ℝ) * 0
        norm_num
      · change (((1 : ℤˣ) : ℤ) : ℝ) * (2 / 3) = (((1 : ℤˣ) : ℤ) : ℝ) * (2 / 3)
        rfl
  refine ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ g1)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ g2)), fun h => ?_, fun h => ?_⟩
  · exact absurd h.2.1 (show ¬ (0 : Fin 2) = 1 by decide)
  · have h4 := congrFun (congrArg kleinCoord h) 1
    rw [h1, h2] at h4
    change (1 / 3 : ℝ) = -1 / 3 at h4
    norm_num at h4

/-! ### The hyperbolic structure on the complement of the Borromean rings -/

/-- **The complement of the Borromean rings has the hyperbolic structure obtained from two
regular ideal octahedra.**  The structure has the Borromean group, the octahedra are placed by
the identity and by `Hyperbolic.Borromean.place 1`, and the volume is `16 Λ(π/4)`, twice the
volume `8 Λ(π/4) = 3.66…` of the regular ideal octahedron: a number between `7.326` and
`7.332`. -/
theorem exists_isBorromeanStructure_place :
    ∃ S : CompleteStructure ↥Knot.borromeanRings.complement,
      S.Γ = group ∧ IsBorromeanStructure S place ∧
        S.volume = ENNReal.ofReal (16 * lobachevsky (π / 4)) ∧
        7.326 < 16 * lobachevsky (π / 4) ∧ 16 * lobachevsky (π / 4) < 7.332 := by
  obtain ⟨S, hS, h, hv⟩ := exists_isBorromeanStructure
  exact ⟨S, hS, h, hv, sixteen_mul_lobachevsky_pi_div_four_bounds⟩

/-- The notion holds of a structure and a placing of the octahedra. -/
theorem exists_structure_isBorromeanStructure :
    ∃ (S : CompleteStructure ↥Knot.borromeanRings.complement)
      (g : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace), IsBorromeanStructure S g := by
  obtain ⟨S, -, h, -⟩ := exists_isBorromeanStructure
  exact ⟨S, place, h⟩

/-- **The hyperbolic structure on the complement of the Borromean rings is unique.**  Every
complete hyperbolic structure on the complement is obtained from the two regular ideal octahedra,
suitably placed, and has the volume `16 Λ(π/4)`. -/
theorem exists_isBorromeanStructure_and_volume_eq
    (S : CompleteStructure ↥Knot.borromeanRings.complement) :
    (∃ g : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace, IsBorromeanStructure S g) ∧
      S.volume = ENNReal.ofReal (16 * lobachevsky (π / 4)) :=
  ⟨exists_isBorromeanStructure_of_completeStructure S,
    Knot.volume_eq_of_completeStructure_complement_borromeanRings S⟩

variable {S : CompleteStructure ↥Knot.borromeanRings.complement}
  {g : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- The projection maps the interiors of the two placed octahedra one to one into the
complement, with disjoint images: a point with `|k₀| + |k₁| + |k₂| < 1` has the same image as no
other point of the two octahedra. -/
theorem eq_of_proj_eq_of_isBorromeanStructure (h : IsBorromeanStructure S g)
    {a b : ↥idealOctahedron × Fin 2} (ha : ∑ j, |kleinCoord a.1 j| < 1)
    (hab : S.proj (g a.2 a.1) = S.proj (g b.2 b.1)) : a = b :=
  (eqvGen_borromeanGluing_iff_eq ha b).1 ((h.2 a b).1 hab)

/-- The projection glues the face of the three signs `1` of the first placed octahedron to the
same face of the second by the turn. -/
theorem proj_turn_of_isBorromeanStructure (h : IsBorromeanStructure S g) {a : UpperHalfSpace}
    (ha : a ∈ idealOctahedronFace 1) : S.proj (g 0 a) = S.proj (g 1 (turn a)) := by
  refine (h.2 (⟨a, ha.1⟩, 0) (⟨turn a, (turn_mem_idealOctahedron_iff a).2 ha.1⟩, 1)).2
    (Relation.EqvGen.rel _ _ ⟨rfl, rfl, 1, ha, fun j => ?_⟩)
  change (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (turn a) j = (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord a (j + 1)
  rw [kleinCoord_turn]

/-- The second octahedron is placed on the other side of the face of the three signs `1` of
the first: the place of the turned point of a point of the plane of this face is the point. -/
theorem place_one_turn {a : UpperHalfSpace} (ha : ∑ j, kleinCoord a j = 1) :
    place 1 (turn a) = a :=
  place_one_eq_of_kleinCoord ha fun j => kleinCoord_turn a j

/-- **Two octahedra in one place do not give the structure.**  No complete hyperbolic structure
on the complement is obtained from two octahedra placed by the same isometry: their centres
would have the same image, and the gluing does not identify them. -/
theorem not_isBorromeanStructure_same (S : CompleteStructure ↥Knot.borromeanRings.complement)
    (h₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ¬ IsBorromeanStructure S ![h₀, h₀] := by
  intro h
  have ha : ∑ j, |kleinCoord (mk 0 1 one_pos) j| < 1 := by
    rw [kleinCoord_mk_zero_one]
    simp
  have e := eq_of_proj_eq_of_isBorromeanStructure h
    (a := (⟨mk 0 1 one_pos, mk_zero_one_mem_idealOctahedron⟩, 0))
    (b := (⟨mk 0 1 one_pos, mk_zero_one_mem_idealOctahedron⟩, 1)) ha rfl
  exact absurd (congrArg Prod.snd e) (show ¬ (0 : Fin 2) = 1 by decide)

/-- **Without the turn the faces are not glued as in the structure.**  No complete hyperbolic
structure on the complement is obtained from the first octahedron and its mirror image in the
plane of the face of the three signs `1`: each point of this face would be glued to itself, and
the gluing turns the face. -/
theorem not_isBorromeanStructure_faceRefl (S : CompleteStructure ↥Knot.borromeanRings.complement) :
    ¬ IsBorromeanStructure S ![1, faceRefl] := by
  intro h
  have ha := mk_mem_idealOctahedron_examples.1
  have hk := kleinCoord_examples.1
  have hfix : faceRefl (mk (3 / 4 + 1 / 4 * I) 1 one_pos) = mk (3 / 4 + 1 / 4 * I) 1 one_pos := by
    rw [faceRefl_eq_self_iff, hk, Fin.sum_univ_three]
    change (4 / 7 : ℝ) + 4 / 21 + 5 / 21 = 1
    norm_num
  have h1 : S.proj ((![1, faceRefl] : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace) 0
      (mk (3 / 4 + 1 / 4 * I) 1 one_pos)) =
      S.proj ((![1, faceRefl] : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace) 1
        (mk (3 / 4 + 1 / 4 * I) 1 one_pos)) := by
    change S.proj (mk (3 / 4 + 1 / 4 * I) 1 one_pos) =
      S.proj (faceRefl (mk (3 / 4 + 1 / 4 * I) 1 one_pos))
    rw [hfix]
  have h2 := (h.2 (⟨_, ha⟩, 0) (⟨_, ha⟩, 1)).1 h1
  obtain ⟨γ, hγ, h3⟩ := (exists_mem_group_iff_eqvGen _ _).2 h2
  exact not_borromeanGluing_self ha (borromeanGluing_of_apply_eq_place_one hγ h3)

/-! ### The Borromean rings -/

/-- The three components of the link `Knot.borromeanRings`.  The component `i` lies in the great
sphere `x_i = 0` of the unit sphere of `ℝ⁴`.  On each of the three half great circles from the
pole `(0, 0, 0, 1)` to the opposite pole through the points `e₁`, `e₂`, `e₀` two of the
components cross, one at the height `-1/3` and the other at the height `1/3`: the components
`0` and `2` on the first, `1` and `0` on the second, `2` and `1` on the third.  So each component
passes on one side of the next and on the other side of the one before, in the cyclic pattern of
the Borromean rings. -/
theorem borromeanCurve_pattern :
    (∀ θ, Knot.borromeanCurve 0 θ 0 = 0) ∧ (∀ θ, Knot.borromeanCurve 1 θ 1 = 0) ∧
    (∀ θ, Knot.borromeanCurve 2 θ 2 = 0) ∧
    Knot.borromeanCurve 0 0 = !₂[0, √8 / 3, 0, -1 / 3] ∧
    Knot.borromeanCurve 2 (π / 2) = !₂[0, √8 / 3, 0, 1 / 3] ∧
    Knot.borromeanCurve 1 0 = !₂[0, 0, √8 / 3, -1 / 3] ∧
    Knot.borromeanCurve 0 (π / 2) = !₂[0, 0, √8 / 3, 1 / 3] ∧
    Knot.borromeanCurve 2 0 = !₂[√8 / 3, 0, 0, -1 / 3] ∧
    Knot.borromeanCurve 1 (π / 2) = !₂[√8 / 3, 0, 0, 1 / 3] := by
  have hh0 : Knot.borromeanHeight 0 = -1 / 3 := by
    rw [Knot.borromeanHeight, mul_zero, Real.cos_zero]
  have hh1 : Knot.borromeanHeight (π / 2) = 1 / 3 := by
    rw [Knot.borromeanHeight, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cos_pi]
    norm_num
  have hs : √(8 / 9 : ℝ) = √8 / 3 := by
    rw [Real.sqrt_div' _ (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr0 : Knot.borromeanRadius 0 = √8 / 3 := by
    rw [Knot.borromeanRadius, hh0, ← hs]
    norm_num
  have hr1 : Knot.borromeanRadius (π / 2) = √8 / 3 := by
    rw [Knot.borromeanRadius, hh1, ← hs]
    norm_num
  refine ⟨fun θ => rfl, fun θ => rfl, fun θ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Knot.borromeanCurve, hh0, hh1, hr0, hr1, Real.cos_zero, Real.sin_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]

end Hyperbolic

end
