/-
The map that winds the picture planes of a braid around the axis: cylindrical coordinates.
-/
import Canon.Lemmas.Braid.Straighten
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The winding map in cylindrical coordinates

The map `Braid.Straighten.cylMap n m` sends the point `p` of the picture plane of a braid on `n`
strands, at the depth `s`, to the point of space at distance `n - re p` from the vertical axis, at
height `-im p` and at the angle `2π s / m`. On the half-plane of the points of real part less
than `n` it is a system of cylindrical coordinates for the complement of the axis, in which `m`
units of depth make a full turn.

## Main results

* `Braid.Straighten.cylMap_eq_iff`: two points of the half-plane at two depths have the same
  image if and only if the points are equal and the depths differ by a multiple of `m`.
* `Braid.Straighten.continuous_cylMap`: the winding map is continuous.
* `Braid.Straighten.isOpenEmbedding_cylMap`: on the half-plane times an open interval of depths
  of length `m` the winding map is an open embedding.
* `Braid.Straighten.exists_cylMap_eq`: every point off the axis is the image of a point of the
  half-plane at a depth in any given half-open interval of length `m`.
* `Braid.Straighten.cylMap_sq_add_sq`: the distance of the image from the axis.

For the open embedding the winding map is written as the composite of an affine change of
coordinates `Braid.Straighten.cylPolar`, Mathlib's polar coordinates `polarCoord` and a turn
`Braid.Straighten.axisTurn` of space about the axis.
-/

open Set

namespace Braid

namespace Straighten

variable {n : ℕ}

/-- The square of the distance from the axis of the image of the point `p` is
`(n - re p) ^ 2`. -/
theorem cylMap_sq_add_sq (m : ℝ) (p : ℂ) (s : ℝ) :
    cylMap n m (p, s) 0 ^ 2 + cylMap n m (p, s) 1 ^ 2 = ((n : ℝ) - p.re) ^ 2 := by
  simp only [cylMap, ClosedBraid.cyl_apply_zero, ClosedBraid.cyl_apply_one, ClosedBraid.pagePos]
  linear_combination ((n : ℝ) - p.re) ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * s / m)

/-- The winding map is continuous. -/
theorem continuous_cylMap (n : ℕ) (m : ℝ) : Continuous (cylMap n m) :=
  (ClosedBraid.contDiff_cyl ((ClosedBraid.contDiff_pagePos n).comp contDiff_fst)
    (((contDiff_const.mul contDiff_const).mul contDiff_snd).div_const m)).continuous

/-- The winding map does not change when the depth grows by a multiple of `m`. -/
theorem cylMap_add_int_mul (m : ℝ) (hm : m ≠ 0) (p : ℂ) (s : ℝ) (j : ℤ) :
    cylMap n m (p, s + j * m) = cylMap n m (p, s) := by
  unfold cylMap
  have h : 2 * Real.pi * (s + j * m) / m = 2 * Real.pi * s / m + j * (2 * Real.pi) := by
    field_simp
  simp only [h, ClosedBraid.cyl_add_int_mul_two_pi]

/-- Two points of the half-plane of real part less than `n`, at the depths `s` and `s'`, have
the same image under the winding map if and only if they are equal and `s'` differs from `s` by
a multiple of `m`. -/
theorem cylMap_eq_iff {m : ℝ} (hm : 0 < m) {p p' : ℂ} {s s' : ℝ} (hp : p.re < n)
    (hp' : p'.re < n) :
    cylMap n m (p, s) = cylMap n m (p', s') ↔ p = p' ∧ ∃ j : ℤ, s' = s + j * m := by
  constructor
  · intro h
    obtain ⟨h1, k, hk⟩ := ClosedBraid.cyl_eq_cyl (p := ClosedBraid.pagePos n p)
      (p' := ClosedBraid.pagePos n p') (by simp only [ClosedBraid.pagePos]; linarith)
      (by simp only [ClosedBraid.pagePos]; linarith) h
    refine ⟨ClosedBraid.pagePos_injective n h1, -k, ?_⟩
    have hpi := Real.pi_pos
    push_cast
    field_simp at hk
    nlinarith [hk]
  · rintro ⟨rfl, j, rfl⟩
    exact (cylMap_add_int_mul m hm.ne' p s j).symm

/-- Every point of space off the vertical axis is the image under the winding map of a point of
the half-plane of real part less than `n`, at a depth in the interval `[a, a + m)`. -/
theorem exists_cylMap_eq {m : ℝ} (hm : 0 < m) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    ∃ (p : ℂ) (s : ℝ), p.re < n ∧ s ∈ Ico a (a + m) ∧ cylMap n m (p, s) = x := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [hz, Complex.zero_re, Complex.zero_im] at h0 h1
    rcases hx with hx | hx
    · exact hx h0
    · exact hx h1
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set s₁ : ℝ := m * Complex.arg z / (2 * Real.pi) with hs₁
  have hpi := Real.pi_pos
  have hθ : 2 * Real.pi * s₁ / m = Complex.arg z := by
    rw [hs₁]
    field_simp
  have key : cylMap n m (⟨(n : ℝ) - ‖z‖, -x 2⟩, s₁) = x := by
    ext i
    fin_cases i
    · show ClosedBraid.cyl _ _ 0 = x 0
      rw [ClosedBraid.cyl_apply_zero, hθ]
      simp [ClosedBraid.pagePos, hz, Complex.norm_mul_cos_arg]
    · show ClosedBraid.cyl _ _ 1 = x 1
      rw [ClosedBraid.cyl_apply_one, hθ]
      simp [ClosedBraid.pagePos, hz, Complex.norm_mul_sin_arg]
    · show ClosedBraid.cyl _ _ 2 = x 2
      rw [ClosedBraid.cyl_apply_two]
      simp [ClosedBraid.pagePos]
  refine ⟨⟨(n : ℝ) - ‖z‖, -x 2⟩, toIcoMod hm a s₁, by simp only; linarith,
    toIcoMod_mem_Ico hm a s₁, ?_⟩
  have h := cylMap_add_int_mul (n := n) m hm.ne' ⟨(n : ℝ) - ‖z‖, -x 2⟩ s₁ (-toIcoDiv hm a s₁)
  have e : toIcoMod hm a s₁ = s₁ + ((-toIcoDiv hm a s₁ : ℤ) : ℝ) * m := by
    rw [← self_sub_toIcoDiv_zsmul hm a s₁]
    simp [sub_eq_add_neg]
  rw [e, h, key]

/-- The polar coordinates of a point `p` of the picture plane at the depth `s`: the distance
`n - re p` from the axis, the angle `2π (s - a) / m - π`, measured from the middle of the window
of depths `(a, a + m)`, and the height `-im p`. -/
noncomputable def cylPolar (n : ℕ) (m a : ℝ) (q : ℂ × ℝ) : (ℝ × ℝ) × ℝ :=
  (((n : ℝ) - q.1.re, 2 * Real.pi * (q.2 - a) / m - Real.pi), -q.1.im)

/-- The point of the picture plane and the depth with given polar coordinates: the inverse of
`cylPolar n m a`. -/
noncomputable def cylPolarInv (n : ℕ) (m a : ℝ) (y : (ℝ × ℝ) × ℝ) : ℂ × ℝ :=
  ((((n : ℝ) - y.1.1 : ℝ) : ℂ) + ((-y.2 : ℝ) : ℂ) * Complex.I,
    (y.1.2 + Real.pi) * m / (2 * Real.pi) + a)

/-- The turn of space by the angle `c` about the vertical axis, applied to a point given by its
two horizontal coordinates and its height. -/
noncomputable def axisTurn (c : ℝ) (y : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y.1.1 * Real.cos c - y.1.2 * Real.sin c, y.1.1 * Real.sin c + y.1.2 * Real.cos c, y.2]

/-- The horizontal coordinates and the height of a point of space turned back by the angle `c`
about the vertical axis: the inverse of `axisTurn c`. -/
noncomputable def axisTurnInv (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((v 0 * Real.cos c + v 1 * Real.sin c, -(v 0 * Real.sin c) + v 1 * Real.cos c), v 2)

/-- The polar coordinates `cylPolar n m a` are an open map: an affine bijection. -/
theorem isOpenMap_cylPolar (n : ℕ) {m : ℝ} (hm : m ≠ 0) (a : ℝ) :
    IsOpenMap (cylPolar n m a) := by
  have hpi := Real.pi_pos
  refine IsOpenMap.of_inverse (f' := cylPolarInv n m a) ?_ ?_ ?_
  · unfold cylPolarInv
    fun_prop
  · intro y
    simp only [cylPolar, cylPolarInv]
    ext
    · simp
    · simp
      field_simp
      ring
    · simp
  · intro q
    simp only [cylPolar, cylPolarInv]
    refine Prod.ext (Complex.ext (by simp) (by simp)) ?_
    simp only
    field_simp
    ring

/-- A turn of space about the vertical axis is an open map. -/
theorem isOpenMap_axisTurn (c : ℝ) : IsOpenMap (axisTurn c) := by
  refine IsOpenMap.of_inverse (f' := axisTurnInv c) ?_ ?_ ?_
  · unfold axisTurnInv
    fun_prop
  · intro v
    ext i
    fin_cases i
    · show (v 0 * Real.cos c + v 1 * Real.sin c) * Real.cos c -
        (-(v 0 * Real.sin c) + v 1 * Real.cos c) * Real.sin c = v 0
      linear_combination v 0 * Real.cos_sq_add_sin_sq c
    · show (v 0 * Real.cos c + v 1 * Real.sin c) * Real.sin c +
        (-(v 0 * Real.sin c) + v 1 * Real.cos c) * Real.cos c = v 1
      linear_combination v 1 * Real.cos_sq_add_sin_sq c
    · rfl
  · intro y
    have h0 : axisTurn c y 0 = y.1.1 * Real.cos c - y.1.2 * Real.sin c := rfl
    have h1 : axisTurn c y 1 = y.1.1 * Real.sin c + y.1.2 * Real.cos c := rfl
    have h2 : axisTurn c y 2 = y.2 := rfl
    simp only [axisTurnInv, h0, h1, h2]
    ext
    · simp only
      linear_combination y.1.1 * Real.cos_sq_add_sin_sq c
    · simp only
      linear_combination y.1.2 * Real.cos_sq_add_sin_sq c
    · rfl

/-- The winding map is the composite of the polar coordinates `cylPolar n m a`, the passage from
polar to rectangular coordinates in the horizontal plane, and the turn of space by the angle
`2π a / m + π` of the middle of the window of depths `(a, a + m)`. -/
theorem cylMap_eq_axisTurn (n : ℕ) {m : ℝ} (hm : m ≠ 0) (a : ℝ) (q : ℂ × ℝ) :
    cylMap n m q = axisTurn (2 * Real.pi * a / m + Real.pi)
      (Prod.map polarCoord.symm id (cylPolar n m a q)) := by
  have hθ : 2 * Real.pi * q.2 / m =
      (2 * Real.pi * (q.2 - a) / m - Real.pi) + (2 * Real.pi * a / m + Real.pi) := by
    field_simp
    ring
  ext i
  fin_cases i
  · show ClosedBraid.cyl _ _ 0 = _
    rw [ClosedBraid.cyl_apply_zero, hθ, Real.cos_add]
    simp only [cylPolar, Prod.map, polarCoord_symm_apply, id, ClosedBraid.pagePos]
    show _ = (((n : ℝ) - q.1.re) * Real.cos (2 * Real.pi * (q.2 - a) / m - Real.pi)) *
        Real.cos (2 * Real.pi * a / m + Real.pi) -
      (((n : ℝ) - q.1.re) * Real.sin (2 * Real.pi * (q.2 - a) / m - Real.pi)) *
        Real.sin (2 * Real.pi * a / m + Real.pi)
    ring
  · show ClosedBraid.cyl _ _ 1 = _
    rw [ClosedBraid.cyl_apply_one, hθ, Real.sin_add]
    simp only [cylPolar, Prod.map, polarCoord_symm_apply, id, ClosedBraid.pagePos]
    show _ = (((n : ℝ) - q.1.re) * Real.cos (2 * Real.pi * (q.2 - a) / m - Real.pi)) *
        Real.sin (2 * Real.pi * a / m + Real.pi) +
      (((n : ℝ) - q.1.re) * Real.sin (2 * Real.pi * (q.2 - a) / m - Real.pi)) *
        Real.cos (2 * Real.pi * a / m + Real.pi)
    ring
  · rfl

/-- On the half-plane of the points of real part less than `n`, times an open interval of
depths of length `m`, the winding map is an open embedding: cylindrical coordinates on the
complement of a closed half-plane bounded by the axis. -/
theorem isOpenEmbedding_cylMap {m : ℝ} (hm : 0 < m) (a : ℝ) :
    Topology.IsOpenEmbedding fun x : {p : ℂ // p.re < n} × Ioo a (a + m) =>
      cylMap n m (x.1.1, x.2.1) := by
  have hpi := Real.pi_pos
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_cylMap n m).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨⟨p, hp⟩, ⟨s, hs⟩⟩ ⟨⟨p', hp'⟩, ⟨s', hs'⟩⟩ h
    obtain ⟨rfl, j, hj⟩ := (cylMap_eq_iff hm hp hp').1 h
    have h1 : (j : ℝ) * m < 1 * m := by linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h2 : (-1 : ℝ) * m < (j : ℝ) * m := by linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h3 : (j : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hm.le
    have h4 : (-1 : ℝ) < j := lt_of_mul_lt_mul_right h2 hm.le
    have h5 : j < 1 := by exact_mod_cast h3
    have h6 : -1 < j := by exact_mod_cast h4
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Int.cast_zero, zero_mul, add_zero] at hj
    subst hj
    rfl
  · intro O hO
    have hι : Topology.IsOpenEmbedding
        (Prod.map Subtype.val Subtype.val : {p : ℂ // p.re < n} × Ioo a (a + m) → ℂ × ℝ) :=
      ((isOpen_lt Complex.continuous_re continuous_const).isOpenEmbedding_subtypeVal).prodMap
        isOpen_Ioo.isOpenEmbedding_subtypeVal
    have hV := isOpenMap_cylPolar n hm.ne' a _ (hι.isOpenMap O hO)
    have hsub : cylPolar n m a '' (Prod.map Subtype.val Subtype.val '' O) ⊆
        (polarCoord.symm.prod (OpenPartialHomeomorph.refl ℝ)).source := by
      rintro _ ⟨_, ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, -, rfl⟩, rfl⟩
      simp only [OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.symm_source,
        polarCoord_target, OpenPartialHomeomorph.refl_source, Set.mem_prod, Set.mem_univ,
        and_true, cylPolar, Prod.map, Set.mem_Ioi, Set.mem_Ioo]
      have e1 : 2 * Real.pi * (s - a) / m = 2 * Real.pi * ((s - a) / m) := by ring
      have e2 : 0 < (s - a) / m := div_pos (by linarith [hs.1]) hm
      have e3 : (s - a) / m < 1 := (div_lt_one hm).2 (by linarith [hs.2])
      refine ⟨by linarith, ?_, ?_⟩
      · rw [e1]
        nlinarith
      · rw [e1]
        nlinarith
    have himg : (fun x : {p : ℂ // p.re < n} × Ioo a (a + m) => cylMap n m (x.1.1, x.2.1)) '' O =
        axisTurn (2 * Real.pi * a / m + Real.pi) ''
          ((polarCoord.symm.prod (OpenPartialHomeomorph.refl ℝ)) ''
            (cylPolar n m a '' (Prod.map Subtype.val Subtype.val '' O))) := by
      simp only [Set.image_image]
      refine Set.image_congr fun x _ => ?_
      exact cylMap_eq_axisTurn n hm.ne' a _
    rw [himg]
    exact isOpenMap_axisTurn _ _
      (OpenPartialHomeomorph.isOpen_image_of_subset_source _ hV hsub)

end Straighten

end Braid
