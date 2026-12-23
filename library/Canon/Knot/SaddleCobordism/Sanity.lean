/-
Tests for the edge cobordisms of a cube of resolutions.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.SaddleCobordism
import Canon.Lemmas.Knot.CubeOfResolutions.Square
import Canon.Lemmas.Knot.SaddleCobordism.SaddleTetra
import Canon.Lemmas.Knot.SaddleCobordism.SlabTangent

/-!
# Tests for `Knot.IsEdgeCobordism`

* The twisted rectangle: its corners are the vertices of the tetrahedron, its centre is the
  centre of the ball, it lies in the closed unit ball, and its four sides are the edges `v₀v₁`,
  `v₂v₃` (`a = ±1`) and `v₀v₃`, `v₁v₂` (`b = ±1`); its quarter turn is right-handed and that of
  the rectangle turned by a third, from `1` to `0`, left-handed, both measured along their
  common segment `δ`; seen in projection the picture `2` is a positive crossing, `0` its oriented
  smoothing and `1` the other one.
* The height: `0` on the sides `a = ±1`, `1` on the sides `b = ±1`, `1/2` at the centre, between
  `0` and `1` on the rectangle, and `0` or `1` nowhere else; exchanging the parameters exchanges
  the two ends.
* The model from the picture `j`: it lies in the unit ball times `[0, 1]`, its level `0` is the
  picture `j`, its level `1` is the picture `j - 1`, the four segments over the vertices lie on
  it, and the centre of the ball lies on it at the height `1/2`.
* An edge cobordism: with a ball, `M` has dimension three; it lies between the heights `0` and `1`; its two links agree outside the
  balls of the saddles and in every ball without a saddle; in a ball with a saddle the first
  link is a pair of arcs isotopic to the picture `v i`, the second to the picture `u i`, and
  every level is a level of the model up to an isotopy of the ball; the surface determines the
  index of each saddle and its two links; the two links are different sets.
* The surface `S_vv` is the product of `K v` with `[0, 1]`, and it is the surface of the product
  cobordism of links of `ℝ³`.
* With one ball, the edge cobordisms from `2` to `1` and from `1` to `0` make an unoriented
  skein triple.
* The model: for the three model links of `ℝ³`, the saddle squeezed into the unit ball by
  `Knot.saddleSqueeze`, a diffeomorphism near the centre, with the product over the common arcs
  outside is the edge cobordism from `j` to `j - 1`; the inverse
  stereographic projection carries edge cobordisms of `ℝ³` to edge cobordisms of the 3-sphere.
* The cube: the links of an edge cobordism are a cube of resolutions, and conversely a cube of
  resolutions is one attached to some balls; every link of the family, also one that is neither
  end, meets every ball in the pair of arcs of its index and agrees with the others outside.
* Two balls: in the square of nine links, the edge cobordisms with a saddle in one ball and with
  saddles in both.
* The surface: smooth, transverse to the ends; a horizontal disc is not such a surface, and the
  saddle squeezed by a homeomorphism that is singular at its centre is not one either, so it is
  no edge cobordism.
* What fails: a family of links that is no cube of resolutions, for all `v`, `u` and every set;
  the product of `K v` with `[0, 1]` when some `v i = u i + 1`; the model surface
  from `2` to `1` as a surface from `1` to `0`; any set when some `v i = u i + 2`.
-/

namespace Knot

namespace SaddleCobordismSanity

open Set Metric

open scoped Manifold ContDiff Topology

/-! ### The twisted rectangle -/

/-- The corners of the twisted rectangle are the four vertices of the tetrahedron. -/
theorem twistedRectangle_corner :
    twistedRectangle 1 1 = tetraVertex 0 ∧ twistedRectangle 1 (-1) = tetraVertex 1 ∧
      twistedRectangle (-1) (-1) = tetraVertex 2 ∧ twistedRectangle (-1) 1 = tetraVertex 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [twistedRectangle, tetraVertex]

/-- The centre of the twisted rectangle is the centre of the ball. -/
theorem twistedRectangle_zero : twistedRectangle 0 0 = 0 := by
  ext k
  fin_cases k <;> simp [twistedRectangle]

/-- The twisted rectangle lies in the closed unit ball. -/
theorem twistedRectangle_mem_closedBall {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    twistedRectangle a b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h3 : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha2 : a ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg a) ha
  have hb2 : b ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg b) hb
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, twistedRectangle]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, h3]
  simp
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b), sq_nonneg a, sq_nonneg b,
    mul_le_one₀ ha2 (sq_nonneg b) hb2]

/-- The side `a = 1` of the twisted rectangle is the edge `v₀v₁` of the tetrahedron. -/
theorem segment_zero_one :
    segment ℝ (tetraVertex 0) (tetraVertex 1) = (fun b => twistedRectangle 1 b) '' Icc (-1) 1 := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨1 - 2 * θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(1 - b) / 2, ⟨by linarith [hb.2], by linarith [hb.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring

/-- The side `a = -1` of the twisted rectangle is the edge `v₂v₃` of the tetrahedron. -/
theorem segment_two_three :
    segment ℝ (tetraVertex 2) (tetraVertex 3) =
      (fun b => twistedRectangle (-1) b) '' Icc (-1) 1 := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨2 * θ - 1, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(1 + b) / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring

/-- The side `b = 1` of the twisted rectangle is the edge `v₀v₃` of the tetrahedron. -/
theorem segment_zero_three :
    segment ℝ (tetraVertex 0) (tetraVertex 3) = (fun a => twistedRectangle a 1) '' Icc (-1) 1 := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨1 - 2 * θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(1 - a) / 2, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring

/-- The side `b = -1` of the twisted rectangle is the edge `v₁v₂` of the tetrahedron. -/
theorem segment_one_two :
    segment ℝ (tetraVertex 1) (tetraVertex 2) =
      (fun a => twistedRectangle a (-1)) '' Icc (-1) 1 := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨1 - 2 * θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(1 - a) / 2, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring

/-- The labelling of Figure 6 by the signs of the quarter turns (p.96).  The rectangle from the
picture `2` to the picture `1` contains the segment of the third axis; going up along it, the
direction across the rectangle turns anticlockwise, a right-handed quarter turn for the standard
orientation.  The rectangle from `1` to `0`, turned by a third, contains the same segment, and
there the direction turns clockwise: a left-handed one. -/
theorem twistedRectangle_quarterTurn {s t : ℝ} (h : s < t) :
    let d := fun r => twistedRectangle 1 r - twistedRectangle 0 r
    let d' := fun r => thirdTurn (twistedRectangle r 1) - thirdTurn (twistedRectangle r 0)
    twistedRectangle 0 t = thirdTurn (twistedRectangle t 0) ∧
      twistedRectangle 0 s 2 < twistedRectangle 0 t 2 ∧
      0 < d s 0 * d t 1 - d s 1 * d t 0 ∧ d' s 0 * d' t 1 - d' s 1 * d' t 0 < 0 := by
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    fin_cases k <;> simp [twistedRectangle, thirdTurn]
  all_goals simp [twistedRectangle, thirdTurn]
  · nlinarith
  · nlinarith [mul_pos (mul_pos h3 h3) (sub_pos.2 h)]
  · nlinarith [mul_pos (mul_pos h3 h3) (sub_pos.2 h)]

/-- **Figure 6 as a projection.**  Seen from a viewer far out on the first axis, in the second and
third coordinates, the picture `2` is a crossing with the edge `v₁v₀` on top.  Directed from `v₁`
to `v₀` and from `v₂` to `v₃` it is positive; the picture `0` joins the tail of each strand to the
head of the other, the oriented smoothing, which is the 0-smoothing of a positive crossing, and
the picture `1` is the other smoothing. -/
theorem skeinPicture_smoothings :
    let u := tetraVertex 0 - tetraVertex 1
    let w := tetraVertex 3 - tetraVertex 2
    0 < u 1 * w 2 - u 2 * w 1 ∧
      (∀ x ∈ segment ℝ (tetraVertex 0) (tetraVertex 1), 0 < x 0) ∧
      (∀ x ∈ segment ℝ (tetraVertex 2) (tetraVertex 3), x 0 < 0) ∧
      skeinPicture 2 =
        segment ℝ (tetraVertex 1) (tetraVertex 0) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3) ∧
      skeinPicture 0 =
        segment ℝ (tetraVertex 1) (tetraVertex 3) ∪ segment ℝ (tetraVertex 2) (tetraVertex 0) ∧
      skeinPicture 1 =
        segment ℝ (tetraVertex 1) (tetraVertex 2) ∪ segment ℝ (tetraVertex 0) (tetraVertex 3) := by
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tetraVertex]
    nlinarith [mul_pos h3 h3]
  · rw [segment_zero_one]
    rintro _ ⟨b, -, rfl⟩
    simp [twistedRectangle]
  · rw [segment_two_three]
    rintro _ ⟨b, -, rfl⟩
    simp [twistedRectangle]
  · rw [segment_symm ℝ (tetraVertex 1) (tetraVertex 0)]
    exact skeinPicture_eq_segment.1
  · rw [skeinPicture_eq_segment.2.2, segment_symm ℝ (tetraVertex 0) (tetraVertex 2),
      segment_symm ℝ (tetraVertex 3) (tetraVertex 1), union_comm]
  · rw [skeinPicture_eq_segment.2.1, union_comm]

/-- **Figure 9.**  The rectangle from `2` to `1` and the rectangle from `1` to `0`, its image under
the third of a turn, meet in the two arcs of the picture `1`, their common sides, and in the
segment `δ` of the third axis between the middle points of these arcs. -/
theorem twistedRectangle_inter :
    {x | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ x = twistedRectangle a b} ∩
        thirdTurn '' {x | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ x = twistedRectangle a b} =
      {x | ∃ t : ℝ, |t| ≤ 1 ∧ x = twistedRectangle 0 t} ∪ skeinPicture 1 := by
  have h3 : (√3)⁻¹ ≠ (0 : ℝ) := by positivity
  have hturn : ∀ a b : ℝ, thirdTurn (twistedRectangle a b) = (√3)⁻¹ • !₂[a * b, b, a] := by
    intro a b
    ext k
    fin_cases k <;> simp [twistedRectangle, thirdTurn]
  rw [skeinPicture_eq_segment.2.1, segment_zero_three, segment_one_two]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b, ha, hb, rfl⟩, _, ⟨c, d, -, -, rfl⟩, he⟩
    rw [hturn] at he
    have he' := smul_right_injective (EuclideanSpace ℝ (Fin 3)) h3 he
    have e0 : c * d = a := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he'
    have e1 : d = a * b := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he'
    have e2 : c = b := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he'
    have key : a * ((b - 1) * (b + 1)) = 0 := by
      rw [e1, e2] at e0
      linarith
    rcases mul_eq_zero.1 key with rfl | hb1
    · exact Or.inl ⟨b, hb, rfl⟩
    · rcases mul_eq_zero.1 hb1 with hb1 | hb1
      · exact Or.inr (Or.inl ⟨a, abs_le.1 ha, by rw [show b = 1 by linarith]⟩)
      · exact Or.inr (Or.inr ⟨a, abs_le.1 ha, by rw [show b = -1 by linarith]⟩)
  · rintro _ (⟨t, ht, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨⟨0, t, by norm_num, ht, rfl⟩, _, ⟨t, 0, ht, by norm_num, rfl⟩, ?_⟩
      rw [hturn]
      simp [twistedRectangle]
    · refine ⟨⟨a, 1, abs_le.2 ha, by norm_num, rfl⟩, _,
        ⟨1, a, by norm_num, abs_le.2 ha, rfl⟩, ?_⟩
      rw [hturn]
      simp [twistedRectangle]
    · refine ⟨⟨a, -1, abs_le.2 ha, by norm_num, rfl⟩, _,
        ⟨-1, -a, by norm_num, by rwa [abs_neg, abs_le], rfl⟩, ?_⟩
      rw [hturn]
      simp [twistedRectangle]

/-! ### The height function -/

/-- The height is `0` on the sides `a = ±1` of the rectangle, corners included. -/
theorem saddleHeight_of_sq_eq_one_left {a : ℝ} (ha : a ^ 2 = 1) (b : ℝ) : saddleHeight a b = 0 := by
  rw [saddleHeight, ha, sub_self, zero_div]

/-- The height is `1` on the sides `b = ±1` of the rectangle, without the corners. -/
theorem saddleHeight_of_sq_eq_one_right {a b : ℝ} (ha : a ^ 2 ≠ 1) (hb : b ^ 2 = 1) :
    saddleHeight a b = 1 := by
  rw [saddleHeight, hb, sub_self, add_zero, div_self (sub_ne_zero.2 (Ne.symm ha))]

/-- At the centre of the rectangle the height is `1/2`. -/
theorem saddleHeight_zero_zero : saddleHeight 0 0 = 1 / 2 := by
  norm_num [saddleHeight]

/-- Exchanging the two parameters exchanges the heights `0` and `1`: away from the corners the
heights of `(a, b)` and of `(b, a)` add up to `1`. -/
theorem saddleHeight_add_swap {a b : ℝ} (h : (1 - a ^ 2) + (1 - b ^ 2) ≠ 0) :
    saddleHeight a b + saddleHeight b a = 1 := by
  rw [saddleHeight, saddleHeight, add_comm (1 - b ^ 2), ← add_div, div_self h]

/-- On the rectangle the height lies between `0` and `1`. -/
theorem saddleHeight_mem_Icc {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    saddleHeight a b ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - a ^ 2 := by linarith
  have h2 : 0 ≤ 1 - b ^ 2 := by linarith
  refine ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩

/-- On the rectangle without its corners the height is `0` only on the sides `a = ±1`. -/
theorem saddleHeight_eq_zero_iff {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hab : ¬(a ^ 2 = 1 ∧ b ^ 2 = 1)) : saddleHeight a b = 0 ↔ a ^ 2 = 1 := by
  refine ⟨fun h => ?_, fun h => saddleHeight_of_sq_eq_one_left h b⟩
  rcases div_eq_zero_iff.1 h with h0 | h0
  · linarith
  · by_contra hne
    exact hab ⟨by linarith, by linarith⟩

/-- On the rectangle without its corners the height is `1` only on the sides `b = ±1`. -/
theorem saddleHeight_eq_one_iff {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hab : ¬(a ^ 2 = 1 ∧ b ^ 2 = 1)) : saddleHeight a b = 1 ↔ b ^ 2 = 1 := by
  have hD : (1 - a ^ 2) + (1 - b ^ 2) ≠ 0 := fun h0 => hab ⟨by linarith, by linarith⟩
  constructor
  · intro h
    rw [saddleHeight, div_eq_one_iff_eq hD] at h
    linarith
  · intro h
    exact saddleHeight_of_sq_eq_one_right (fun h1 => hab ⟨h1, h⟩) h

/-! ### The levels of the model -/

/-- The model of the saddle from the picture `2` to the picture `1`: the graph of the height
over the twisted rectangle without its corners, and the four segments over the corners. -/
theorem saddlePicture_two :
    saddlePicture 2 =
      {p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ¬(|a| = 1 ∧ |b| = 1) ∧
          p = (twistedRectangle a b, saddleHeight a b)} ∪
        range tetraVertex ×ˢ Icc (0 : ℝ) 1 :=
  image_id _

/-- The models of the saddles from the pictures `1` and `0` are the model from the picture `2`
turned by the third of a turn, once and twice. -/
theorem saddlePicture_one_zero :
    saddlePicture 1 = Prod.map thirdTurn id '' saddlePicture 2 ∧
      saddlePicture 0 = Prod.map (thirdTurn ∘ thirdTurn) id '' saddlePicture 2 := by
  rw [saddlePicture_two]
  exact ⟨rfl, rfl⟩

/-- A real number is at most `1` in absolute value when its square is at most `1`. -/
theorem abs_le_one_iff_sq {a : ℝ} : |a| ≤ 1 ↔ a ^ 2 ≤ 1 := by
  rw [← sq_abs, sq_le_one_iff₀ (abs_nonneg a)]

/-- A real number is `1` in absolute value when its square is `1`. -/
theorem abs_eq_one_iff_sq {a : ℝ} : |a| = 1 ↔ a ^ 2 = 1 := by
  rw [← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg a) two_ne_zero]

/-- The level `0` of the model from the picture `2` is the picture `2`: the pair of edges
`v₀v₁`, `v₂v₃`. -/
theorem saddlePicture_two_level_zero :
    {x | (x, (0 : ℝ)) ∈ saddlePicture 2} = skeinPicture 2 := by
  rw [skeinPicture_eq_segment.1, segment_zero_one, segment_two_three, saddlePicture_two]
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_prod, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro (⟨a, b, ha, hb, hab, rfl, h0⟩ | ⟨⟨k, rfl⟩, -⟩)
    · have h1 : a ^ 2 = 1 := (saddleHeight_eq_zero_iff (abs_le_one_iff_sq.1 ha)
        (abs_le_one_iff_sq.1 hb)
        (fun h => hab ⟨abs_eq_one_iff_sq.2 h.1, abs_eq_one_iff_sq.2 h.2⟩)).1 h0.symm
      rcases sq_eq_one_iff.1 h1 with rfl | rfl
      · exact Or.inl ⟨b, abs_le.1 hb, rfl⟩
      · exact Or.inr ⟨b, abs_le.1 hb, rfl⟩
    · fin_cases k
      · exact Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, twistedRectangle_corner.1⟩
      · exact Or.inl ⟨-1, ⟨le_rfl, by norm_num⟩, twistedRectangle_corner.2.1⟩
      · exact Or.inr ⟨-1, ⟨le_rfl, by norm_num⟩, twistedRectangle_corner.2.2.1⟩
      · exact Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, twistedRectangle_corner.2.2.2⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · by_cases hb2 : b ^ 2 = 1
      · refine Or.inr ⟨?_, le_rfl, zero_le_one⟩
        rcases sq_eq_one_iff.1 hb2 with rfl | rfl
        · exact ⟨0, twistedRectangle_corner.1.symm⟩
        · exact ⟨1, twistedRectangle_corner.2.1.symm⟩
      · exact Or.inl ⟨1, b, by norm_num, abs_le.2 hb, fun h => hb2 (abs_eq_one_iff_sq.1 h.2), rfl,
          (saddleHeight_of_sq_eq_one_left (by norm_num) b).symm⟩
    · by_cases hb2 : b ^ 2 = 1
      · refine Or.inr ⟨?_, le_rfl, zero_le_one⟩
        rcases sq_eq_one_iff.1 hb2 with rfl | rfl
        · exact ⟨3, twistedRectangle_corner.2.2.2.symm⟩
        · exact ⟨2, twistedRectangle_corner.2.2.1.symm⟩
      · exact Or.inl ⟨-1, b, by norm_num, abs_le.2 hb, fun h => hb2 (abs_eq_one_iff_sq.1 h.2),
          rfl, (saddleHeight_of_sq_eq_one_left (by norm_num) b).symm⟩

/-- The level `1` of the model from the picture `2` is the picture `1`: the pair of edges
`v₀v₃`, `v₁v₂`. -/
theorem saddlePicture_two_level_one :
    {x | (x, (1 : ℝ)) ∈ saddlePicture 2} = skeinPicture 1 := by
  rw [skeinPicture_eq_segment.2.1, segment_zero_three, segment_one_two, saddlePicture_two]
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_prod, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro (⟨a, b, ha, hb, hab, rfl, h0⟩ | ⟨⟨k, rfl⟩, -⟩)
    · have h1 : b ^ 2 = 1 := (saddleHeight_eq_one_iff (abs_le_one_iff_sq.1 ha)
        (abs_le_one_iff_sq.1 hb)
        (fun h => hab ⟨abs_eq_one_iff_sq.2 h.1, abs_eq_one_iff_sq.2 h.2⟩)).1 h0.symm
      rcases sq_eq_one_iff.1 h1 with rfl | rfl
      · exact Or.inl ⟨a, abs_le.1 ha, rfl⟩
      · exact Or.inr ⟨a, abs_le.1 ha, rfl⟩
    · fin_cases k
      · exact Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, twistedRectangle_corner.1⟩
      · exact Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, twistedRectangle_corner.2.1⟩
      · exact Or.inr ⟨-1, ⟨le_rfl, by norm_num⟩, twistedRectangle_corner.2.2.1⟩
      · exact Or.inl ⟨-1, ⟨le_rfl, by norm_num⟩, twistedRectangle_corner.2.2.2⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · by_cases ha2 : a ^ 2 = 1
      · refine Or.inr ⟨?_, zero_le_one, le_rfl⟩
        rcases sq_eq_one_iff.1 ha2 with rfl | rfl
        · exact ⟨0, twistedRectangle_corner.1.symm⟩
        · exact ⟨3, twistedRectangle_corner.2.2.2.symm⟩
      · exact Or.inl ⟨a, 1, abs_le.2 ha, by norm_num, fun h => ha2 (abs_eq_one_iff_sq.1 h.1), rfl,
          (saddleHeight_of_sq_eq_one_right ha2 (by norm_num)).symm⟩
    · by_cases ha2 : a ^ 2 = 1
      · refine Or.inr ⟨?_, zero_le_one, le_rfl⟩
        rcases sq_eq_one_iff.1 ha2 with rfl | rfl
        · exact ⟨1, twistedRectangle_corner.2.1.symm⟩
        · exact ⟨2, twistedRectangle_corner.2.2.1.symm⟩
      · exact Or.inl ⟨a, -1, abs_le.2 ha, by norm_num, fun h => ha2 (abs_eq_one_iff_sq.1 h.1),
          rfl, (saddleHeight_of_sq_eq_one_right ha2 (by norm_num)).symm⟩

/-- The level of the image of a set under a map that preserves the height is the image of the
level. -/
theorem level_image (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (t : ℝ) :
    {x | (x, t) ∈ Prod.map f id '' A} = f '' {y | (y, t) ∈ A} := by
  ext x
  constructor
  · rintro ⟨⟨y, s⟩, hy, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, t), hy, rfl⟩

/-- The level `0` of the model from the picture `j` is the picture `j`. -/
theorem saddlePicture_level_zero (j : ZMod 3) :
    {x | (x, (0 : ℝ)) ∈ saddlePicture j} = skeinPicture j := by
  have h1 := image_thirdTurn_skeinPicture 2
  have h0 := image_thirdTurn_skeinPicture 1
  fin_cases j
  · show {x | (x, (0 : ℝ)) ∈ saddlePicture 0} = skeinPicture 0
    rw [saddlePicture_one_zero.2, level_image, saddlePicture_two_level_zero, image_comp, h1]
    exact h0
  · show {x | (x, (0 : ℝ)) ∈ saddlePicture 1} = skeinPicture 1
    rw [saddlePicture_one_zero.1, level_image, saddlePicture_two_level_zero]
    exact h1
  · exact saddlePicture_two_level_zero

/-- The level `1` of the model from the picture `j` is the picture `j - 1`. -/
theorem saddlePicture_level_one (j : ZMod 3) :
    {x | (x, (1 : ℝ)) ∈ saddlePicture j} = skeinPicture (j - 1) := by
  have h1 := image_thirdTurn_skeinPicture 1
  have h0 := image_thirdTurn_skeinPicture 0
  fin_cases j
  · show {x | (x, (1 : ℝ)) ∈ saddlePicture 0} = skeinPicture (0 - 1)
    rw [saddlePicture_one_zero.2, level_image, saddlePicture_two_level_one, image_comp, h1]
    exact h0
  · show {x | (x, (1 : ℝ)) ∈ saddlePicture 1} = skeinPicture (1 - 1)
    rw [saddlePicture_one_zero.1, level_image, saddlePicture_two_level_one]
    exact h1
  · exact saddlePicture_two_level_one

/-- The saddle point: the centre of the ball at the height `1/2` lies on each of the three
models. -/
theorem zero_half_mem_saddlePicture (j : ZMod 3) :
    ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ saddlePicture j := by
  have h2 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ saddlePicture 2 := by
    rw [saddlePicture_two]
    exact Or.inl ⟨0, 0, by norm_num, by norm_num, by norm_num, by
      rw [twistedRectangle_zero, saddleHeight_zero_zero]⟩
  fin_cases j
  · show _ ∈ saddlePicture 0
    rw [saddlePicture_one_zero.2]
    exact ⟨(0, 1 / 2), h2, Prod.ext (by simp) rfl⟩
  · show _ ∈ saddlePicture 1
    rw [saddlePicture_one_zero.1]
    exact ⟨(0, 1 / 2), h2, Prod.ext (by simp) rfl⟩
  · exact h2

/-- The model lies in the closed unit ball times `[0, 1]`. -/
theorem saddlePicture_subset (j : ZMod 3) :
    saddlePicture j ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h2 : saddlePicture 2 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [saddlePicture_two]
    rintro ⟨x, t⟩ (⟨a, b, ha, hb, -, e⟩ | ⟨⟨k, rfl⟩, ht⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨twistedRectangle_mem_closedBall ha hb,
        saddleHeight_mem_Icc (abs_le_one_iff_sq.1 ha) (abs_le_one_iff_sq.1 hb)⟩
    · exact ⟨by rw [mem_closedBall_zero_iff, norm_tetraVertex], ht⟩
  have ht : ∀ A : Set (EuclideanSpace ℝ (Fin 3) × ℝ), A ⊆ closedBall 0 1 ×ˢ Icc (0 : ℝ) 1 →
      Prod.map thirdTurn id '' A ⊆ closedBall 0 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro A hA _ ⟨p, hp, rfl⟩
    have := hA hp
    refine ⟨?_, this.2⟩
    have h1 := this.1
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rwa [Prod.map_fst, thirdTurn.norm_map]
  fin_cases j
  · show saddlePicture 0 ⊆ _
    have e : Prod.map (thirdTurn ∘ thirdTurn) id '' saddlePicture 2 =
        Prod.map thirdTurn id '' (Prod.map thirdTurn id '' saddlePicture 2) := by
      rw [image_image]
      rfl
    rw [saddlePicture_one_zero.2, e]
    exact ht _ (ht _ h2)
  · show saddlePicture 1 ⊆ _
    rw [saddlePicture_one_zero.1]
    exact ht _ h2
  · exact h2

/-- The four segments over the vertices of the tetrahedron lie on each of the three models. -/
theorem tetraVertex_mem_saddlePicture (j : ZMod 3) (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (tetraVertex k, t) ∈ saddlePicture j := by
  have h2 : ∀ k, (tetraVertex k, t) ∈ saddlePicture 2 := fun k => by
    rw [saddlePicture_two]
    exact Or.inr ⟨mem_range_self k, ht⟩
  have h1 : ∀ k, (tetraVertex k, t) ∈ saddlePicture 1 := fun k => by
    obtain ⟨k', hk'⟩ := exists_thirdTurn_tetraVertex k
    rw [saddlePicture_one_zero.1]
    exact ⟨(tetraVertex k', t), h2 k', Prod.ext hk' rfl⟩
  fin_cases j
  · show _ ∈ saddlePicture 0
    obtain ⟨k', hk'⟩ := exists_thirdTurn_tetraVertex k
    obtain ⟨k'', hk''⟩ := exists_thirdTurn_tetraVertex k'
    rw [saddlePicture_one_zero.2]
    exact ⟨(tetraVertex k'', t), h2 k'', Prod.ext (by
      show thirdTurn (thirdTurn (tetraVertex k'')) = tetraVertex k
      rw [hk'', hk']) rfl⟩
  · exact h1 k
  · exact h2 k

/-! ### Edge cobordisms -/

/-- The three pictures lie in the closed unit ball. -/
theorem skeinPicture_subset_closedBall (j : ZMod 3) :
    skeinPicture j ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h2 : skeinPicture 2 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    tetraEdgePair_subset_closedBall
  have ht : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), A ⊆ closedBall 0 1 →
      thirdTurn '' A ⊆ closedBall 0 1 := by
    rintro A hA _ ⟨p, hp, rfl⟩
    have := hA hp
    rw [mem_closedBall_zero_iff] at this ⊢
    rwa [thirdTurn.norm_map]
  fin_cases j
  · exact ht _ (ht _ h2)
  · exact ht _ h2
  · exact h2

/-- Isotopy inside the unit ball of two sets to the same set makes them isotopic. -/
theorem isBallIsotopic_of_common {A B T : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsBallIsotopic A T) (hB : IsBallIsotopic B T) : IsBallIsotopic A B := by
  obtain ⟨f, hf, rfl⟩ := hA
  obtain ⟨g, hg, e⟩ := hB
  refine ⟨f.trans g.symm, fun p hp => ?_, ?_⟩
  · show g.symm (f p) = p
    rw [hf p hp, Homeomorph.symm_apply_eq, hg p hp]
  · show (fun p => g.symm (f p)) '' A = B
    rw [← image_image g.symm f, ← e, image_image]
    simp

/-- An index modulo `3` is not its successor. -/
theorem ne_add_one (j : ZMod 3) : j ≠ j + 1 := by
  revert j
  decide

section Edge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
  {K : ∀ v, Link I M (n v)} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → M}
  {v u : Fin N → ZMod 3} {S : Set (M × ℝ)}

/-- The balls of an edge cobordism are oriented coordinate balls. -/
theorem isOrientedBall (h : IsEdgeCobordism o K φ v u S) (i : Fin N) :
    Skein.IsOrientedBall o (φ i) :=
  h.1.1 i

/-- Edge cobordisms with at least one ball exist only in manifolds of dimension three. -/
theorem finrank_eq [Nonempty (Fin N)] (h : IsEdgeCobordism o K φ v u S) :
    Module.finrank ℝ E = 3 :=
  (h.1.1 (Classical.arbitrary (Fin N))).finrank_eq

/-- An edge cobordism lies between the heights `0` and `1`. -/
theorem subset_Icc (h : IsEdgeCobordism o K φ v u S) : S ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, t⟩ hp
  refine ⟨mem_univ _, ?_⟩
  by_cases hx : x ∈ ⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨F, hF, -, e⟩ := h.2.2.2.2.2.1 i hi
    have hm : (x, t) ∈ Prod.map (φ i) id '' (F '' saddlePicture (v i)) := by
      rw [← e]
      exact ⟨hp, hxi, mem_univ _⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, e2⟩ := hm
    have e3 : (F q).2 = t := congrArg Prod.snd e2
    rw [← e3, hF q]
    exact (saddlePicture_subset _ hq).2
  · have hm : (x, t) ∈ ((K v).carrier \ ⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1) ×ˢ
        Icc (0 : ℝ) 1 := by
      rw [← h.2.2.2.2.1]
      exact ⟨hp, fun hc => hx hc.1⟩
    exact hm.2

/-- The two links of an edge cobordism are the same set outside the balls of the saddles. -/
theorem carrier_diff (h : IsEdgeCobordism o K φ v u S) :
    (K v).carrier \ ⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1 =
      (K u).carrier \ ⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1 := by
  ext x
  have e := Set.ext_iff.1 h.2.2.2.2.1 (x, 1)
  have e1 : (x, (1 : ℝ)) ∈ S ↔ x ∈ (K u).carrier := Set.ext_iff.1 h.2.2.2.1 x
  simp only [mem_sdiff, mem_prod, mem_univ, and_true, mem_Icc, zero_le_one, le_refl] at e
  rw [mem_sdiff, mem_sdiff, ← e1]
  exact e.symm

/-- In a ball without a saddle, where `v i = u i`, the two links of an edge cobordism are the
same set. -/
theorem carrier_inter_eq (h : IsEdgeCobordism o K φ v u S) {i : Fin N} (hi : v i = u i) :
    (K v).carrier ∩ φ i '' closedBall 0 1 = (K u).carrier ∩ φ i '' closedBall 0 1 := by
  have hd : ∀ x ∈ φ i '' closedBall 0 1,
      x ∉ ⋃ k ∈ {k | v k = u k + 1}, φ k '' closedBall 0 1 := by
    intro x hx hU
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hU
    have hik : i ≠ k := by
      rintro rfl
      exact ne_add_one (u i) (hi.symm.trans hk)
    exact Set.disjoint_left.1 (h.1.2.1 hik) hx hxk
  have e := carrier_diff h
  ext x
  constructor
  · rintro ⟨hx, hB⟩
    have : x ∈ (K u).carrier \ ⋃ k ∈ {k | v k = u k + 1}, φ k '' closedBall 0 1 := by
      rw [← e]
      exact ⟨hx, hd x hB⟩
    exact ⟨this.1, hB⟩
  · rintro ⟨hx, hB⟩
    have : x ∈ (K v).carrier \ ⋃ k ∈ {k | v k = u k + 1}, φ k '' closedBall 0 1 := by
      rw [e]
      exact ⟨hx, hd x hB⟩
    exact ⟨this.1, hB⟩

/-- At each height, the part in a ball with a saddle of the level of an edge cobordism is the
image of the level of the model under a homeomorphism of `ℝ³` that fixes the points outside
the open unit ball. -/
theorem exists_level (h : IsEdgeCobordism o K φ v u S) {i : Fin N} (hi : v i = u i + 1) (t : ℝ) :
    ∃ T, IsBallIsotopic {y | (y, t) ∈ saddlePicture (v i)} T ∧
      {x | (x, t) ∈ S} ∩ φ i '' closedBall 0 1 = φ i '' T := by
  obtain ⟨F, hF, hfix, e⟩ := h.2.2.2.2.2.1 i hi
  have hsymm : ∀ q, (F.symm q).2 = q.2 := fun q => by
    have := hF (F.symm q)
    rw [F.apply_symm_apply] at this
    exact this.symm
  let G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => (F (y, t)).1
      invFun := fun y => (F.symm (y, t)).1
      left_inv := fun y => by
        have h1 : F (y, t) = ((F (y, t)).1, t) := Prod.ext rfl (hF (y, t))
        show (F.symm ((F (y, t)).1, t)).1 = y
        rw [← h1, F.symm_apply_apply]
      right_inv := fun y => by
        have h1 : F.symm (y, t) = ((F.symm (y, t)).1, t) := Prod.ext rfl (hsymm (y, t))
        show (F ((F.symm (y, t)).1, t)).1 = y
        rw [← h1, F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨G '' {y | (y, t) ∈ saddlePicture (v i)}, ⟨G, fun p hp => ?_, rfl⟩, ?_⟩
  · show (F (p, t)).1 = p
    rw [hfix (p, t) hp]
  · ext x
    have e' := Set.ext_iff.1 e (x, t)
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true] at e'
    rw [mem_inter_iff, mem_ofPred_eq, e']
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, e2⟩
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      have e5 : q = (q.1, t) := Prod.ext rfl ((hF q).symm.trans e4)
      refine ⟨_, ⟨q.1, ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, ← e5]
        exact hq
      · show φ i (F (q.1, t)).1 = x
        rw [← e5]
        exact e3
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨F (y, t), ⟨(y, t), hy, rfl⟩, Prod.ext rfl (hF (y, t))⟩

/-- In a ball with a saddle the first link of an edge cobordism is a pair of arcs isotopic to
the picture `v i`. -/
theorem exists_bottom (h : IsEdgeCobordism o K φ v u S) {i : Fin N} (hi : v i = u i + 1) :
    ∃ T, IsBallIsotopic (skeinPicture (v i)) T ∧
      (K v).carrier ∩ φ i '' closedBall 0 1 = φ i '' T := by
  obtain ⟨T, hT, e⟩ := exists_level h hi 0
  rw [saddlePicture_level_zero] at hT
  exact ⟨T, hT, by rw [← e, h.2.2.1]⟩

/-- In a ball with a saddle the second link of an edge cobordism is a pair of arcs isotopic to
the picture `u i`. -/
theorem exists_top (h : IsEdgeCobordism o K φ v u S) {i : Fin N} (hi : v i = u i + 1) :
    ∃ T, IsBallIsotopic (skeinPicture (u i)) T ∧
      (K u).carrier ∩ φ i '' closedBall 0 1 = φ i '' T := by
  obtain ⟨T, hT, e⟩ := exists_level h hi 1
  rw [saddlePicture_level_one, hi, add_sub_cancel_right] at hT
  exact ⟨T, hT, by rw [← e, h.2.2.2.1]⟩

/-- Two sets in the closed unit ball with the same image under an oriented coordinate ball are
equal. -/
theorem eq_of_image_eq {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : Skein.IsOrientedBall o ψ)
    {A B T T' : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ closedBall 0 1)
    (hB : B ⊆ closedBall 0 1) (hT : IsBallIsotopic A T) (hT' : IsBallIsotopic B T')
    (e : ψ '' T = ψ '' T') : T = T' :=
  (hψ.2.2.image_eq_image_iff ((hT.subset_closedBall hA).trans closedBall_subset_standardBall)
    ((hT'.subset_closedBall hB).trans closedBall_subset_standardBall)).1 e

/-- The surface and the balls determine the index of each saddle: if a set is an edge cobordism
in two ways, for two families of links, with a saddle in the ball `i` both times, then the
saddle goes from the same picture. -/
theorem index_unique {n' : (Fin N → ZMod 3) → ℕ} {K' : ∀ v, Link I M (n' v)}
    {v' u' : Fin N → ZMod 3} (h : IsEdgeCobordism o K φ v u S)
    (h' : IsEdgeCobordism o K' φ v' u' S) {i : Fin N} (hi : v i = u i + 1)
    (hi' : v' i = u' i + 1) : v i = v' i := by
  obtain ⟨T, hT, e⟩ := exists_level h hi 0
  obtain ⟨T', hT', e'⟩ := exists_level h' hi' 0
  rw [saddlePicture_level_zero] at hT hT'
  have hTT : T = T' := eq_of_image_eq (h.1.1 i) (skeinPicture_subset_closedBall _)
    (skeinPicture_subset_closedBall _) hT hT' (e.symm.trans e')
  subst hTT
  exact isBallIsotopic_skeinPicture_iff.1 (isBallIsotopic_of_common hT hT')

/-- The two links of an edge cobordism with a saddle are different sets. -/
theorem carrier_ne (h : IsEdgeCobordism o K φ v u S) {i : Fin N} (hi : v i = u i + 1) :
    (K v).carrier ≠ (K u).carrier := by
  intro heq
  obtain ⟨T, hT, e⟩ := exists_bottom h hi
  obtain ⟨T', hT', e'⟩ := exists_top h hi
  have hTT : T = T' := eq_of_image_eq (h.1.1 i) (skeinPicture_subset_closedBall _)
    (skeinPicture_subset_closedBall _) hT hT' (by rw [← e, ← e', heq])
  subst hTT
  have h1 := isBallIsotopic_skeinPicture_iff.1 (isBallIsotopic_of_common hT hT')
  exact ne_add_one (u i) (h1.symm.trans hi)

/-- **The product.**  The surface `S_vv` is the product of the link `K v` with the interval
`[0, 1]`: for `u = v` a set is an edge cobordism exactly when it is this product, the family
being a cube of resolutions attached to the balls. -/
theorem isEdgeCobordism_self_iff :
    IsEdgeCobordism o K φ v v S ↔
      IsCubeOfResolutionsWith o K φ ∧ S = (K v).carrier ×ˢ Icc (0 : ℝ) 1 := by
  have hU : (⋃ i ∈ {i | v i = v i + 1}, φ i '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ∅ := by
    simp
  constructor
  · rintro ⟨h1, -, -, -, h5, -, -⟩
    rw [hU, empty_prod, sdiff_empty, sdiff_empty] at h5
    exact ⟨h1, h5⟩
  · rintro ⟨h1, rfl⟩
    refine ⟨h1, fun i => Or.inl rfl, ?_, ?_, ?_, fun i hi => absurd hi (ne_add_one (v i)),
      isSlabSurface_carrier_prod (K v)⟩
    · ext x
      simp
    · ext x
      simp
    · rw [hU, empty_prod, sdiff_empty, sdiff_empty]

/-- What fails: when some `v i = u i + 1`, the product of `K v` with `[0, 1]` is not the edge
cobordism from `K v` to `K u`. -/
theorem not_isEdgeCobordism_prod {i : Fin N} (hi : v i = u i + 1) :
    ¬ IsEdgeCobordism o K φ v u ((K v).carrier ×ˢ Icc (0 : ℝ) 1) := by
  intro h
  refine carrier_ne h hi ?_
  rw [← h.2.2.2.1]
  ext x
  simp

/-- What fails: there is no edge cobordism when some coordinate of `v` is two steps after that
of `u`. -/
theorem not_isEdgeCobordism_of_add_two {i : Fin N} (hi : v i = u i + 2) :
    ¬ IsEdgeCobordism o K φ v u S := by
  intro h
  have key : ∀ a : ZMod 3, a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by decide
  rcases h.2.1 i with e | e
  · exact (key (u i)).1 (hi.symm.trans e)
  · exact (key (u i)).2 (hi.symm.trans e)

/-- **The cube.**  The links of an edge cobordism form a cube of resolutions. -/
theorem isCubeOfResolutions (h : IsEdgeCobordism o K φ v u S) : IsCubeOfResolutions o K := by
  obtain ⟨h1, h2, ⟨T, h3, h4⟩, h5⟩ := h.1
  exact ⟨φ, T, h1, h2, h3, h4, h5⟩

/-- The cubes of resolutions are exactly the families that are cubes attached to some balls. -/
theorem isCubeOfResolutions_iff :
    IsCubeOfResolutions o K ↔ ∃ φ, IsCubeOfResolutionsWith o K φ :=
  ⟨fun ⟨φ, T, h1, h2, h3, h4, h5⟩ => ⟨φ, h1, h2, ⟨T, h3, h4⟩, h5⟩,
    fun ⟨φ, h1, h2, ⟨T, h3, h4⟩, h5⟩ => ⟨φ, T, h1, h2, h3, h4, h5⟩⟩

/-- Outside the balls all the links of the family are one set, also those that are neither end. -/
theorem carrier_diff_all (h : IsEdgeCobordism o K φ v u S) (w w' : Fin N → ZMod 3) :
    (K w).carrier \ ⋃ i, φ i '' closedBall 0 1 = (K w').carrier \ ⋃ i, φ i '' closedBall 0 1 :=
  h.1.2.2.2 w w'

/-- In every ball, with or without a saddle, every link of the family is a pair of arcs isotopic
to the picture of its index there. -/
theorem exists_arcs (h : IsEdgeCobordism o K φ v u S) (w : Fin N → ZMod 3) (i : Fin N) :
    ∃ T, IsBallIsotopic (skeinPicture (w i)) T ∧
      (K w).carrier ∩ φ i '' closedBall 0 1 = φ i '' T := by
  obtain ⟨T, hT, e⟩ := h.1.2.2.1
  exact ⟨T i (w i), hT i (w i), e w i⟩

/-- What a link of the family is in a ball depends on its index there alone. -/
theorem carrier_inter_of_index_eq (h : IsEdgeCobordism o K φ v u S) {w w' : Fin N → ZMod 3}
    {i : Fin N} (hw : w i = w' i) :
    (K w).carrier ∩ φ i '' closedBall 0 1 = (K w').carrier ∩ φ i '' closedBall 0 1 := by
  obtain ⟨T, -, e⟩ := h.1.2.2.1
  rw [e, e, hw]

/-- An edge cobordism is a smooth surface in the slab, transverse to its ends. -/
theorem isSlabSurface (h : IsEdgeCobordism o K φ v u S) : IsSlabSurface I S :=
  h.2.2.2.2.2.2

end Edge

/-! ### One ball -/

/-- With one ball, the union of the balls with a saddle is the ball, for a vertex and the
vertex one step below. -/
theorem iUnion_one {X : Type*} (φ : Fin 1 → EuclideanSpace ℝ (Fin 3) → X) (j : ZMod 3) :
    ⋃ i ∈ {_i : Fin 1 | j = j - 1 + 1}, φ i '' closedBall 0 1 = φ 0 '' closedBall 0 1 := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, sub_add_cancel, exists_prop, true_and]
  exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim 0 i], fun hx => ⟨0, hx⟩⟩

section OneBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : (Fin 1 → ZMod 3) → ℕ}
  {K : ∀ v, Link I M (n v)} {φ : Fin 1 → EuclideanSpace ℝ (Fin 3) → M}

/-- **Edge cobordisms and skein triples.**  With one ball, if the links with the indices `2` and
`1`, and those with the indices `1` and `0`, are joined by edge cobordisms in the same ball,
then the three links form an unoriented skein triple. -/
theorem isUnorientedSkeinTriple_of_isEdgeCobordism {S S' : Set (M × ℝ)}
    (h : IsEdgeCobordism o K φ (fun _ => 2) (fun _ => 2 - 1) S)
    (h' : IsEdgeCobordism o K φ (fun _ => 1) (fun _ => 1 - 1) S') :
    IsUnorientedSkeinTriple o (K fun _ => 2) (K fun _ => 1) (K fun _ => 0) := by
  have e21 : (2 : ZMod 3) - 1 = 1 := by decide
  have e10 : (1 : ZMod 3) - 1 = 0 := by decide
  obtain ⟨T₂, hT₂, e₂⟩ := exists_bottom h (i := 0) (sub_add_cancel _ _).symm
  obtain ⟨T₁, hT₁, e₁⟩ := exists_top h (i := 0) (sub_add_cancel _ _).symm
  obtain ⟨T₀, hT₀, e₀⟩ := exists_top h' (i := 0) (sub_add_cancel _ _).symm
  have d₁ := carrier_diff h
  have d₀ := carrier_diff h'
  beta_reduce at hT₂ hT₁ hT₀ e₂ e₁ e₀ d₁ d₀
  rw [iUnion_one] at d₁ d₀
  simp only [e21] at hT₁ e₁ d₁
  simp only [e10] at hT₀ e₀ d₀
  exact ⟨φ 0, T₂, T₁, T₀, h.1.1 0, hT₂, hT₁, hT₀, e₂, e₁, e₀, d₁.symm, d₀.symm.trans d₁.symm⟩

end OneBall

/-! ### The product cobordism of links of `ℝ³` -/

/-- The surface `S_vv` of links of `ℝ³` is the surface of the product cobordism
`Knot.LinkCobordism.cylinder` of the link `K v`. -/
theorem isEdgeCobordism_surface_cylinder {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    (K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hK : IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) K φ)
    (v : Fin N → ZMod 3) :
    IsEdgeCobordism (Manifold.Orientation.euclidean 3) K φ v v
      (LinkCobordism.cylinder (K v)).surface := by
  refine isEdgeCobordism_self_iff.2 ⟨hK, ?_⟩
  ext p
  exact Iff.rfl

/-- **The surface determines its ends.**  If a set is an edge cobordism in two ways, for two cubes of
links of `ℝ³` attached to two families of balls, then it starts at the same link and ends at the
same link both times. -/
theorem ends_unique {N N' : ℕ} {n : (Fin N → ZMod 3) → ℕ} {n' : (Fin N' → ZMod 3) → ℕ}
    {K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    {K' : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n' v)}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ' : Fin N' → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v u : Fin N → ZMod 3} {v' u' : Fin N' → ZMod 3} {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (h : IsEdgeCobordism (Manifold.Orientation.euclidean 3) K φ v u S)
    (h' : IsEdgeCobordism (Manifold.Orientation.euclidean 3) K' φ' v' u' S) :
    (K v).carrier = (K' v').carrier ∧ (K u).carrier = (K' u').carrier :=
  ⟨h.2.2.1.symm.trans h'.2.2.1, h.2.2.2.1.symm.trans h'.2.2.2.1⟩

/-- With no ball there is one vertex, and the edge cobordism of any family of links is the
product of its link with `[0, 1]`. -/
theorem isEdgeCobordism_zero {n : (Fin 0 → ZMod 3) → ℕ}
    (K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (φ : Fin 0 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (v u : Fin 0 → ZMod 3) :
    IsEdgeCobordism (Manifold.Orientation.euclidean 3) K φ v u ((K v).carrier ×ˢ Icc (0 :
        ℝ) 1) := by
  obtain rfl : u = v := Subsingleton.elim _ _
  refine isEdgeCobordism_self_iff.2 ⟨⟨fun i => i.elim0, fun i => i.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩, fun w w' => ?_⟩, rfl⟩
  obtain rfl : w = w' := Subsingleton.elim _ _
  rfl

/-! ### The model -/

/-- As a set, the model link with the index `j` is the image under the squeeze of the picture
`j` together with the two arcs outside the ball. -/
theorem carrier_ofTriple_tetra (j : ZMod 3) :
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier =
      ballSqueeze '' skeinPicture j ∪ tetraOutside :=
  forall_zmod_three (P := fun j =>
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier =
      ballSqueeze '' skeinPicture j ∪ tetraOutside) carrier_tetraLinkZero carrier_tetraLinkOne
    carrier_tetraLinkTwo j

/-- The level of the model surface, the squeezed model of the saddle with the product of the two
arcs outside the ball and `[0, 1]`, at a height between `0` and `1`. -/
theorem level_tetra (j : ZMod 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    {x | (x, t) ∈ tetraSaddle j} =
      saddleSqueeze '' {y | (y, t) ∈ saddlePicture j} ∪ tetraOutside := by
  rw [← level_image]
  ext x
  simp only [tetraSaddle, mem_ofPred_eq, mem_union, mem_prod, ht, and_true]

/-- The part of the model surface over the closed unit ball is the squeezed model of the
saddle. -/
theorem tetra_inter (j : ZMod 3) :
    tetraSaddle j ∩ closedBall 0 1 ×ˢ univ = Prod.map saddleSqueeze id '' saddlePicture j := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hp | ⟨hx, ht⟩, hB, -⟩
    · exact hp
    · rcases exists_eq_tetraVertex_or_one_lt_norm hx with ⟨k, rfl⟩ | h1
      · refine ⟨(tetraVertex k, t), tetraVertex_mem_saddlePicture j k ht, Prod.ext ?_ rfl⟩
        exact saddleSqueeze_of_one_le_norm (norm_tetraVertex k).ge
      · rw [mem_closedBall_zero_iff] at hB
        exact absurd hB (not_le.2 h1)
  · rintro ⟨q, hq, e⟩
    refine ⟨Or.inl ⟨q, hq, e⟩, ?_, mem_univ _⟩
    have h1 := (saddlePicture_subset j hq).1
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [← congrArg Prod.fst e]
    exact norm_saddleSqueeze_le_one h1

/-- The part of the model surface outside the closed unit ball is the product of the two arcs
outside the ball with the interval `[0, 1]`. -/
theorem tetra_diff (j : ZMod 3) :
    tetraSaddle j \ closedBall 0 1 ×ˢ univ = (tetraOutside \ closedBall 0 1) ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hp | ⟨hx, ht⟩, hB⟩
    · exact absurd ((Set.ext_iff.1 (tetra_inter j) (x, t)).2 hp).2 hB
    · exact ⟨⟨hx, fun h => hB ⟨h, mem_univ _⟩⟩, ht⟩
  · rintro ⟨⟨hx, hB⟩, ht⟩
    exact ⟨Or.inr ⟨hx, ht⟩, fun h => hB h.1⟩

/-- The model links are a cube of resolutions attached to the unit ball. -/
theorem isCubeOfResolutionsWith_tetra :
    IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3)
      (fun v : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0))
      (fun _ => id) := by
  have hU : ⋃ _i : Fin 1,
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) '' closedBall 0 1 =
        closedBall 0 1 := by
    ext x
    simp
  refine ⟨fun _ => Skein.isOrientedBall_id, Subsingleton.pairwise,
    ⟨fun _ j => ballSqueeze '' skeinPicture j, fun _ j => isBallIsotopic_image_ballSqueeze _,
      fun w i => ?_⟩, fun w w' => ?_⟩
  · rw [Subsingleton.elim i 0, image_id, image_id]
    exact carrier_ofTriple_tetra_inter (w 0)
  · rw [hU]
    exact (carrier_ofTriple_tetra_diff (w 0)).trans (carrier_ofTriple_tetra_diff (w' 0)).symm

/-- **The model edge cobordism.**  For the three model links of `ℝ³`, a cube of resolutions with
one ball, the unit ball, the edge cobordism from the link with the index `j` to the link with
the index `j - 1` is the model of the saddle from the picture `j`, squeezed into the unit ball
as the model links are, together with the product of the two arcs that the links share outside
the ball and the interval `[0, 1]`. -/
theorem isEdgeCobordism_tetra (j : ZMod 3) :
    IsEdgeCobordism (Manifold.Orientation.euclidean 3)
      (fun v : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0))
      (fun _ => id) (fun _ => j) (fun _ => j - 1)
      (Prod.map saddleSqueeze id '' saddlePicture j ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1) := by
  have hU : ⋃ i ∈ {i : Fin 1 | j = j - 1 + 1},
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) '' closedBall 0 1 =
        closedBall 0 1 := by
    ext x
    simp
  refine ⟨isCubeOfResolutionsWith_tetra, fun _ => Or.inr (sub_add_cancel j 1).symm, ?_, ?_, ?_,
    fun _ _ => ?_, isSlabSurface_tetraSaddle j⟩ <;> beta_reduce <;> rw [← tetraSaddle]
  · rw [level_tetra j ⟨le_rfl, zero_le_one⟩, saddlePicture_level_zero,
      image_saddleSqueeze_skeinPicture]
    exact (carrier_ofTriple_tetra j).symm
  · rw [level_tetra j ⟨zero_le_one, le_rfl⟩, saddlePicture_level_one,
      image_saddleSqueeze_skeinPicture]
    exact (carrier_ofTriple_tetra (j - 1)).symm
  · rw [hU, tetra_diff, carrier_ofTriple_tetra,
      image_ballSqueeze_union_diff (skeinPicture_subset_closedBall j)]
  · refine ⟨saddleSqueeze.prodCongr (Homeomorph.refl ℝ), fun _ => rfl,
      fun q hq => Prod.ext (saddleSqueeze_of_one_le_norm hq) rfl, ?_⟩
    rw [image_id, Prod.map_id, image_id]
    exact tetra_inter j

/-- What fails: the model surface from the picture `2` to the picture `1` is not an edge
cobordism from the link with the index `1` to the link with the index `0`. -/
theorem not_isEdgeCobordism_tetra_two :
    ¬ IsEdgeCobordism (Manifold.Orientation.euclidean 3)
      (fun v : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0))
      (fun _ => id) (fun _ => 1) (fun _ => 1 - 1)
      (Prod.map saddleSqueeze id '' saddlePicture 2 ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1) := fun h => by
  have h2 := index_unique (isEdgeCobordism_tetra 2) h (i := 0) (sub_add_cancel _ _).symm
    (sub_add_cancel _ _).symm
  revert h2
  decide

/-- The edge cobordism from a model link to itself is unique: it is the product of the link
with the interval `[0, 1]`. -/
theorem eq_prod_of_isEdgeCobordism_tetra {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (h : IsEdgeCobordism (Manifold.Orientation.euclidean 3)
      (fun v : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0))
      (fun _ => id) (fun _ => 2) (fun _ => 2) S) :
    S = tetraLinkTwo.carrier ×ˢ Icc (0 : ℝ) 1 :=
  (isEdgeCobordism_self_iff.1 h).2

/-! ### Two balls -/

/-- The model surfaces stay within the bound of the model links. -/
theorem norm_le_of_mem_tetraSaddle {j : ZMod 3} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ tetraSaddle j) : ‖p.1‖ ≤ tetraReach := by
  have hout : ∀ x ∈ tetraOutside, ‖x‖ ≤ tetraReach := fun x hx =>
    norm_le_of_mem_carrier_ofTriple_tetra 2 x (by rw [carrier_ofTriple_tetra]; exact Or.inr hx)
  have h1 : 1 ≤ tetraReach := by
    have hv : tetraVertex 0 ∈ tetraLinkTwo.carrier := by
      rw [carrier_tetraLinkTwo]
      exact Or.inl ⟨tetraVertex 0, tetraVertex_mem_tetraEdgePair 0,
        ballSqueeze_of_one_le_norm (norm_tetraVertex 0).ge⟩
    have := norm_le_of_mem_carrier_ofTriple_tetra 2 _ hv
    rwa [norm_tetraVertex] at this
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · exact (norm_saddleSqueeze_le_one
      (mem_closedBall_zero_iff.1 (saddlePicture_subset j hq).1)).trans h1
  · exact hout _ hp.1

/-- A point within the bound of the model links and a point moved by the translation from within
that bound are different, and the second is outside the unit ball. -/
theorem two_lt_norm_add_shift {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ tetraReach) :
    tetraReach + 2 < ‖y + tetraShift‖ := by
  have h : ‖tetraShift‖ ≤ ‖y + tetraShift‖ + ‖y‖ := by
    have := norm_sub_le (y + tetraShift) y
    rwa [add_sub_cancel_left] at this
  rw [norm_tetraShift] at h
  linarith

/-- A bounded smooth surface and a moved bounded smooth surface together are a smooth surface. -/
theorem isSlabSurface_union_shift {A B : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hA : IsSlabSurface (𝓡 3) A) (hB : IsSlabSurface (𝓡 3) B)
    (hA' : ∀ p ∈ A, ‖p.1‖ ≤ tetraReach) (hB' : ∀ p ∈ B, ‖p.1‖ ≤ tetraReach) :
    IsSlabSurface (𝓡 3) (A ∪ Prod.map (fun x => x + tetraShift) id '' B) := by
  refine IsSlabSurface.of_locally (union_subset hA.1 hB.image_add_tetraShift.1) ?_
  rintro p (hp | hp)
  · refine ⟨{p | ‖p.1‖ < tetraReach + 1}, A, isOpen_lt continuous_fst.norm continuous_const,
      (by show ‖p.1‖ < _; linarith [hA' p hp]), hA, ?_⟩
    refine Subset.antisymm ?_ fun q hq => ⟨Or.inl hq.1, hq.2⟩
    rintro q ⟨hq | ⟨y, hy, rfl⟩, hqO⟩
    · exact ⟨hq, hqO⟩
    · have hy' : ‖y.1 + tetraShift‖ < tetraReach + 1 := hqO
      linarith [two_lt_norm_add_shift (hB' y hy)]
  · refine ⟨{p | ‖p.1 - tetraShift‖ < tetraReach + 1}, _,
      isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const, ?_,
      hB.image_add_tetraShift, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hp
      show ‖y.1 + tetraShift - tetraShift‖ < _
      rw [add_sub_cancel_right]
      linarith [hB' y hy]
    · refine Subset.antisymm ?_ fun q hq => ⟨Or.inr hq.1, hq.2⟩
      rintro q ⟨hq | hq, hqO⟩
      · have hq' : ‖q.1 - tetraShift‖ < tetraReach + 1 := hqO
        have h : ‖tetraShift‖ ≤ ‖q.1‖ + ‖q.1 - tetraShift‖ := by
          have := norm_sub_le q.1 (q.1 - tetraShift)
          rwa [sub_sub_cancel] at this
        rw [norm_tetraShift] at h
        linarith [hA' q hq, tetraReach_pos]
      · exact ⟨hq, hqO⟩

/-- The level of a moved set. -/
theorem level_union_shift (A B : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (t : ℝ) :
    {x | (x, t) ∈ A ∪ Prod.map (fun x => x + tetraShift) id '' B} =
      {x | (x, t) ∈ A} ∪ (fun x => x + tetraShift) '' {x | (x, t) ∈ B} := by
  ext x
  constructor
  · rintro (h | ⟨⟨y, u⟩, hy, e⟩)
    · exact Or.inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Or.inr ⟨y, hy, rfl⟩
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(y, t), hy, rfl⟩

/-- The nine links of the square are a cube of resolutions attached to the unit ball and the moved
unit ball. -/
theorem isCubeOfResolutionsWith_square :
    IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) tetraSquare
      ![id, fun p => p + tetraShift] := by
  have hU : ⋃ i : Fin 2, (![id, fun p => p + tetraShift] :
      Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) i '' closedBall 0 1 =
        closedBall 0 1 ∪ (fun p => p + tetraShift) '' closedBall 0 1 := by
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
    simp
  refine ⟨?_, ?_, ⟨fun _ j => ballSqueeze '' skeinPicture j,
    fun _ j => isBallIsotopic_image_ballSqueeze _, fun w => ?_⟩, fun w w' => ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Skein.isOrientedBall_id, isOrientedBall_add_tetraShift⟩
  · intro i i' hij
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hij
    · simpa using disjoint_closedBall_image_add_tetraShift
    · simpa using disjoint_closedBall_image_add_tetraShift.symm
    · exact absurd rfl hij
  · rw [Fin.forall_fin_two]
    exact ⟨by simpa using carrier_tetraSquare_inter w, carrier_tetraSquare_inter_image w⟩
  · rw [hU, carrier_tetraSquare_diff, carrier_tetraSquare_diff]

/-- **One saddle of two.**  In the square, the edge cobordism from the indices `(j, k)` to
`(j - 1, k)` is the model surface in the first ball with the product over the second link: in the
second ball it is the product, though that ball is one of the cube. -/
theorem isEdgeCobordism_square_one (j k : ZMod 3) :
    IsEdgeCobordism (Manifold.Orientation.euclidean 3) tetraSquare ![id, fun p => p + tetraShift]
      ![j, k] ![j - 1, k]
      (tetraSaddle j ∪ Prod.map (fun x => x + tetraShift) id ''
        ((Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k).carrier ×ˢ Icc (0 : ℝ) 1)) := by
  set L := fun i : ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo i with hL
  have hcase : ∀ i : Fin 2, (![j, k] : Fin 2 → ZMod 3) i = (![j - 1, k] : Fin 2 → ZMod 3) i + 1 ↔
      i = 0 := by
    intro i
    fin_cases i
    · simp
    · simp [ne_add_one k]
  have hset : {i : Fin 2 | (![j, k] : Fin 2 → ZMod 3) i = (![j - 1, k] : Fin 2 → ZMod 3) i + 1} =
      {0} := Set.ext hcase
  have hB : ∀ p ∈ (L k).carrier ×ˢ Icc (0 : ℝ) 1, ‖p.1‖ ≤ tetraReach := fun p hp =>
    norm_le_of_mem_carrier_ofTriple_tetra k _ hp.1
  refine ⟨isCubeOfResolutionsWith_square, ?_, ?_, ?_, ?_, ?_,
    isSlabSurface_union_shift (isSlabSurface_tetraSaddle j) (isSlabSurface_carrier_prod _)
      (fun p hp => norm_le_of_mem_tetraSaddle hp) hB⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Or.inr (by simp), Or.inl (by simp)⟩
  · rw [level_union_shift, level_tetra j ⟨le_rfl, zero_le_one⟩, saddlePicture_level_zero,
      image_saddleSqueeze_skeinPicture, ← carrier_ofTriple_tetra, carrier_tetraSquare]
    simp only [mem_prod, mem_Icc, le_refl, zero_le_one, and_true, Set.ofPred_mem_eq]
    rfl
  · rw [level_union_shift, level_tetra j ⟨zero_le_one, le_rfl⟩, saddlePicture_level_one,
      image_saddleSqueeze_skeinPicture, ← carrier_ofTriple_tetra, carrier_tetraSquare]
    simp only [mem_prod, mem_Icc, le_refl, zero_le_one, and_true, Set.ofPred_mem_eq]
    rfl
  · rw [hset, carrier_tetraSquare]
    simp only [mem_singleton_iff, iUnion_iUnion_eq_left, Matrix.cons_val_zero, image_id,
      Matrix.cons_val_one]
    rw [union_sdiff_distrib, tetra_diff, union_sdiff_distrib, union_prod,
      carrier_ofTriple_tetra_diff, carrier_tetraLinkTwo,
      image_ballSqueeze_union_diff tetraEdgePair_subset_closedBall]
    congr 1
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨⟨y, u⟩, ⟨hy, hu⟩, e⟩, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨⟨y, hy, rfl⟩, fun hc => hx ⟨hc, mem_univ _⟩⟩, hu⟩
    · rintro ⟨⟨⟨y, hy, rfl⟩, hx⟩, ht⟩
      exact ⟨⟨(y, t), ⟨hy, ht⟩, rfl⟩, fun hc => hx hc.1⟩
  · intro i hi
    obtain rfl := (hcase i).1 hi
    refine ⟨saddleSqueeze.prodCongr (Homeomorph.refl ℝ), fun _ => rfl,
      fun q hq => Prod.ext (saddleSqueeze_of_one_le_norm hq) rfl, ?_⟩
    simp only [Matrix.cons_val_zero, image_id, Prod.map_id]
    rw [union_inter_distrib_right, tetra_inter]
    refine union_eq_left.2 ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    have h2 : ‖y.1 + tetraShift‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
    linarith [two_lt_norm_add_shift (hB y hy), tetraReach_pos]

/-- **Two saddles.**  From the indices `(j, k)` to `(j - 1, k - 1)` there is a saddle in each of
the two balls. -/
theorem isEdgeCobordism_square_two (j k : ZMod 3) :
    IsEdgeCobordism (Manifold.Orientation.euclidean 3) tetraSquare ![id, fun p => p + tetraShift]
      ![j, k] ![j - 1, k - 1]
      (tetraSaddle j ∪ Prod.map (fun x => x + tetraShift) id '' tetraSaddle k) := by
  have hcase : ∀ i : Fin 2,
      (![j, k] : Fin 2 → ZMod 3) i = (![j - 1, k - 1] : Fin 2 → ZMod 3) i + 1 := by
    rw [Fin.forall_fin_two]
    simp
  have hset : {i : Fin 2 | (![j, k] : Fin 2 → ZMod 3) i = (![j - 1, k - 1] :
      Fin 2 → ZMod 3) i + 1} =
      univ := eq_univ_of_forall hcase
  have hinj : Function.Injective (Prod.map (fun x : EuclideanSpace ℝ (Fin 3) => x + tetraShift)
      (id : ℝ → ℝ)) := (add_left_injective tetraShift).prodMap Function.injective_id
  have hprod : ∀ (A : Set (EuclideanSpace ℝ (Fin 3))) (J : Set ℝ),
      ((fun x => x + tetraShift) '' A) ×ˢ J =
        Prod.map (fun x => x + tetraShift) id '' A ×ˢ J := by
    intro A J
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, ht⟩
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    · rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨y, hy, rfl⟩, hu⟩
  refine ⟨isCubeOfResolutionsWith_square, fun i => Or.inr (hcase i), ?_, ?_, ?_, ?_,
    isSlabSurface_union_shift (isSlabSurface_tetraSaddle j) (isSlabSurface_tetraSaddle k)
      (fun p hp => norm_le_of_mem_tetraSaddle hp) fun p hp => norm_le_of_mem_tetraSaddle hp⟩
  · rw [level_union_shift, level_tetra j ⟨le_rfl, zero_le_one⟩,
      level_tetra k ⟨le_rfl, zero_le_one⟩, saddlePicture_level_zero, saddlePicture_level_zero,
      image_saddleSqueeze_skeinPicture, image_saddleSqueeze_skeinPicture,
      ← carrier_ofTriple_tetra, ← carrier_ofTriple_tetra, carrier_tetraSquare]
    rfl
  · rw [level_union_shift, level_tetra j ⟨zero_le_one, le_rfl⟩,
      level_tetra k ⟨zero_le_one, le_rfl⟩, saddlePicture_level_one, saddlePicture_level_one,
      image_saddleSqueeze_skeinPicture, image_saddleSqueeze_skeinPicture,
      ← carrier_ofTriple_tetra, ← carrier_ofTriple_tetra, carrier_tetraSquare]
    rfl
  · rw [hset]
    have hU : ⋃ i ∈ (univ : Set (Fin 2)), (![id, fun p => p + tetraShift] :
        Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) i '' closedBall 0 1 =
          closedBall 0 1 ∪ (fun p => p + tetraShift) '' closedBall 0 1 := by
      ext x
      simp only [mem_iUnion, mem_univ, exists_const, mem_union, Fin.exists_fin_two]
      simp
    rw [hU, carrier_tetraSquare_diff, carrier_tetraLinkTwo,
      image_ballSqueeze_union_diff tetraEdgePair_subset_closedBall, union_prod, union_prod, hprod,
      hprod, union_sdiff_distrib]
    congr 1
    · rw [← tetra_diff j]
      refine Set.ext fun p => ⟨fun h => ⟨h.1, fun hc => h.2 (Or.inl hc)⟩, fun h => ⟨h.1, ?_⟩⟩
      rintro (hc | ⟨y, hy, e2⟩)
      · exact h.2 hc
      · have h1 := norm_le_of_mem_tetraSaddle h.1
        rw [← e2] at h1
        have h1' : ‖y.1 + tetraShift‖ ≤ tetraReach := h1
        have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.1
        have h3 : ‖tetraShift‖ ≤ ‖y.1 + tetraShift‖ + ‖y.1‖ := by
          have := norm_sub_le (y.1 + tetraShift) y.1
          rwa [add_sub_cancel_left] at this
        rw [norm_tetraShift] at h3
        linarith [tetraReach_pos]
    · rw [← tetra_diff k, image_sdiff hinj]
      refine Set.ext fun p => ⟨fun h => ⟨h.1, fun hc => h.2 (Or.inr hc)⟩, fun h => ⟨h.1, ?_⟩⟩
      rintro (hc | hc)
      · obtain ⟨q, hq, rfl⟩ := h.1
        have h2 : ‖q.1 + tetraShift‖ ≤ 1 := mem_closedBall_zero_iff.1 hc.1
        linarith [two_lt_norm_add_shift (norm_le_of_mem_tetraSaddle hq), tetraReach_pos]
      · exact h.2 hc
  · rw [Fin.forall_fin_two]
    refine ⟨fun _ => ⟨saddleSqueeze.prodCongr (Homeomorph.refl ℝ), fun _ => rfl,
        fun q hq => Prod.ext (saddleSqueeze_of_one_le_norm hq) rfl, ?_⟩,
      fun _ => ⟨saddleSqueeze.prodCongr (Homeomorph.refl ℝ), fun _ => rfl,
        fun q hq => Prod.ext (saddleSqueeze_of_one_le_norm hq) rfl, ?_⟩⟩
    · simp only [Matrix.cons_val_zero, image_id, Prod.map_id]
      rw [union_inter_distrib_right, tetra_inter]
      refine union_eq_left.2 ?_
      rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
      have h2 : ‖y.1 + tetraShift‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
      linarith [two_lt_norm_add_shift (norm_le_of_mem_tetraSaddle hy), tetraReach_pos]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [union_inter_distrib_right, hprod, ← image_inter hinj, tetra_inter]
      refine union_eq_right.2 ?_
      rintro p ⟨hp, y, hy, rfl⟩
      have h1 := norm_le_of_mem_tetraSaddle hp
      have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.1
      have h3 : ‖tetraShift‖ ≤ ‖y.1 + tetraShift‖ + ‖y.1‖ := by
        have := norm_sub_le (y.1 + tetraShift) y.1
        rwa [add_sub_cancel_left] at this
      rw [norm_tetraShift] at h3
      have h1' : ‖y.1 + tetraShift‖ ≤ tetraReach := h1
      linarith [tetraReach_pos]

/-! ### A family that is no cube -/

/-- What fails: when the link with the index `0` is replaced by that with the index `2`, the
family is no cube of resolutions and no set is an edge cobordism of it, not even the product. -/
theorem not_isEdgeCobordism_repeated (v u : Fin 1 → ZMod 3)
    (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    ¬ IsEdgeCobordism (Manifold.Orientation.euclidean 3)
      (fun w : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkTwo tetraLinkOne tetraLinkTwo (w 0))
      (fun _ => id) v u S := fun h => by
  obtain ⟨T, hT, e⟩ := exists_arcs h (fun _ => 0) 0
  obtain ⟨T', hT', e'⟩ := exists_arcs h (fun _ => 2) 0
  rw [image_id, image_id] at e e'
  have hTT : T = T' := e.symm.trans e'
  subst hTT
  have := isBallIsotopic_skeinPicture_iff.1 (isBallIsotopic_of_common hT hT')
  revert this
  decide

/-! ### Smoothness -/

/-- A horizontal disc at the height `0`: a smooth disc, tangent to the end of the slab. -/
theorem not_isSlabSurface_endDisc :
    ¬ IsSlabSurface (𝓡 3)
      ((ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {x | x 1 = 0}) ×ˢ ({0} : Set ℝ)) := fun h => by
  obtain ⟨p, hp, hpos⟩ := h.exists_height_pos
    (p := ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))) (by simp) rfl
  rw [show p.2 = 0 from hp.2] at hpos
  exact lt_irrefl 0 hpos

/-- The quotient of `e²` by the squeeze profile at `e` tends to `1` at `0`. -/
theorem tendsto_sq_div_ballProfile :
    Filter.Tendsto (fun e : ℝ => e ^ 2 / ballProfile e) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Filter.Tendsto (fun e : ℝ => (1 - e ^ 2) * (1 + e ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun e : ℝ => (1 - e ^ 2) * (1 + e ^ 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun e : ℝ => 1 + e ^ 2 / (1 - e ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun e : ℝ => 1 + e ^ 2 / (1 - e ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with e he <;>
    rw [ballProfile_of_lt_one he.1.le he.2] <;>
    have hδ : 0 < 1 - e ^ 2 := by nlinarith [he.1, he.2]
  all_goals
    have l1 : Real.log (1 - e ^ 2) ≤ -(e ^ 2) :=
      le_trans (Real.log_le_sub_one_of_pos hδ) (by linarith)
    have l2 : -Real.log (1 - e ^ 2) ≤ e ^ 2 / (1 - e ^ 2) := by
      have h := Real.one_sub_inv_le_log_of_pos hδ
      have : (1 - e ^ 2)⁻¹ - 1 = e ^ 2 / (1 - e ^ 2) := by field_simp; ring
      linarith
    have hL : 0 < 1 - Real.log (1 - e ^ 2) := by nlinarith
    have he2 : (0 : ℝ) < e ^ 2 := by nlinarith [he.1]
    have hB : 1 - (1 - Real.log (1 - e ^ 2))⁻¹ =
        -Real.log (1 - e ^ 2) / (1 - Real.log (1 - e ^ 2)) := by
      field_simp
      ring
    rw [hB, div_div_eq_mul_div]
  · have l3 : -Real.log (1 - e ^ 2) * (1 - e ^ 2) ≤ e ^ 2 := (le_div_iff₀ hδ).1 l2
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right l3 (show (0 : ℝ) ≤ 1 + e ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show 1 + e ^ 2 ≤ 1 - Real.log (1 - e ^ 2) by linarith) he2.le]
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left l2 he2.le,
      mul_le_mul_of_nonneg_left (show e ^ 2 ≤ -Real.log (1 - e ^ 2) by linarith)
        (show (0 : ℝ) ≤ 1 + e ^ 2 / (1 - e ^ 2) by positivity)]

/-- What fails: the saddle squeezed by `Knot.ballSqueeze`, a homeomorphism that is singular at
the centre of the ball, is not smooth at the saddle point: the directions along the two
diameters of the rectangle do not lie in one plane. -/
theorem not_isSlabSurface_kinked :
    ¬ IsSlabSurface (𝓡 3)
      (Prod.map ballSqueeze id '' saddlePicture 2 ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1) := fun h => by
  set c : ℝ := (√3)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / 3 := by
    rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set p : EuclideanSpace ℝ (Fin 3) × ℝ := (0, 1 / 2) with hp
  have hmem : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ¬(|a| = 1 ∧ |b| = 1) →
      (ballSqueeze (twistedRectangle a b), saddleHeight a b) ∈
        Prod.map ballSqueeze id '' saddlePicture 2 ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1 := by
    intro a b ha hb hcor
    refine Or.inl ⟨(twistedRectangle a b, saddleHeight a b), ?_, rfl⟩
    rw [saddlePicture_two]
    exact Or.inl ⟨a, b, ha, hb, hcor, rfl⟩
  have h0 : p ∈ Prod.map ballSqueeze id '' saddlePicture 2 ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1 := by
    have := hmem 0 0 (by norm_num) (by norm_num) (by norm_num)
    rwa [twistedRectangle_zero, saddleHeight_zero_zero,
      show ballSqueeze (0 : EuclideanSpace ℝ (Fin 3)) = 0 by simp [ballSqueeze_apply]] at this
  obtain ⟨T, hT, hlim⟩ := h.exists_tangentPlane h0
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹ with ha
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n < 1 := fun n =>
    inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hat : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set s : ℕ → ℝ := fun n => ballProfile (c * a n) with hs
  have hs0 : ∀ n, 0 < s n := fun n => ballProfile_pos (mul_pos hc0 (ha0 n))
  have hca : Filter.Tendsto (fun n => c * a n) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hat.const_mul c,
      Filter.Eventually.of_forall fun n => mul_pos hc0 (ha0 n)⟩
  have hst : Filter.Tendsto s Filter.atTop (𝓝 0) := by
    have := (continuous_ballProfile.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [ballProfile_zero] at this
    exact this.comp hca
  have hquot : Filter.Tendsto (fun n => (saddleHeight (a n) 0 - 1 / 2) / s n) Filter.atTop
      (𝓝 (-(3 / 4))) := by
    have h1 : Filter.Tendsto (fun n => -(3 / (2 * (2 - a n ^ 2)))) Filter.atTop (𝓝 (-(3 / 4))) := by
      have h : ContinuousAt (fun x : ℝ => -(3 / (2 * (2 - x ^ 2)))) 0 := by
        fun_prop (disch := norm_num)
      have := h.tendsto.comp hat
      norm_num at this
      exact this
    have h2 := h1.mul (tendsto_sq_div_ballProfile.comp hca)
    rw [mul_one] at h2
    refine h2.congr fun n => ?_
    have hd : 2 - a n ^ 2 ≠ 0 := by nlinarith [ha0 n, ha1 n]
    have hh : saddleHeight (a n) 0 - 1 / 2 = -(a n ^ 2 / (2 * (2 - a n ^ 2))) := by
      rw [saddleHeight, show (1 - a n ^ 2) + (1 - (0 : ℝ) ^ 2) = 2 - a n ^ 2 by ring]
      field_simp
      ring
    simp only [Function.comp_apply, hh, mul_pow, hc2, hs]
    ring
  have hquot' : Filter.Tendsto (fun n => (saddleHeight 0 (a n) - 1 / 2) / s n) Filter.atTop
      (𝓝 (3 / 4)) := by
    have h1 := hquot.neg
    rw [neg_neg] at h1
    refine h1.congr fun n => ?_
    have := saddleHeight_add_swap (a := a n) (b := (0 : ℝ)) (by nlinarith [ha0 n, ha1 n])
    rw [← neg_div]
    congr 1
    linarith
  -- a point on a diameter, in the direction of a unit vector
  have key : ∀ (α β : ℕ → ℝ) (e : EuclideanSpace ℝ (Fin 3)) (l : ℝ), ‖e‖ = 1 →
      (∀ n, |α n| ≤ 1 ∧ |β n| ≤ 1 ∧ ¬(|α n| = 1 ∧ |β n| = 1)) →
      (∀ n, twistedRectangle (α n) (β n) = (c * a n) • e) →
      Filter.Tendsto (fun n => (saddleHeight (α n) (β n) - 1 / 2) / s n) Filter.atTop (𝓝 l) →
      (e, l) ∈ T := by
    intro α β e l he hαβ hR hl
    refine hlim (fun n => (ballSqueeze (twistedRectangle (α n) (β n)), saddleHeight (α n) (β n))) s
      (e, l) (Filter.Eventually.of_forall fun n => hmem _ _ (hαβ n).1 (hαβ n).2.1 (hαβ n).2.2)
      hs0 hst ?_
    have hsq : ∀ n, ballSqueeze (twistedRectangle (α n) (β n)) = s n • e := fun n => by
      have hn : 0 < c * a n := mul_pos hc0 (ha0 n)
      rw [hR, ballSqueeze_apply, norm_smul, he, mul_one, Real.norm_of_nonneg hn.le, smul_smul,
        mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
    refine ((tendsto_const_nhds (x := e)).prodMk_nhds hl).congr fun n => ?_
    simp only [hp, hsq, Prod.mk_sub_mk, Prod.smul_mk, sub_zero, smul_smul,
      inv_mul_cancel₀ (hs0 n).ne', one_smul, smul_eq_mul, div_eq_inv_mul]
  have he : ∀ k : Fin 3, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k => by simp
  have hab : ∀ n, |a n| ≤ 1 ∧ |(0 : ℝ)| ≤ 1 := fun n =>
    ⟨by rw [abs_of_pos (ha0 n)]; exact (ha1 n).le, by norm_num⟩
  have v1 : (EuclideanSpace.single 0 1, -(3 / 4 : ℝ)) ∈ T :=
    key a (fun _ => 0) _ _ (he 0) (fun n => ⟨(hab n).1, (hab n).2, fun h => by norm_num at h⟩)
      (fun n => by ext k; fin_cases k <;> simp [twistedRectangle, hc]) hquot
  have v2 : (-EuclideanSpace.single 0 1, -(3 / 4 : ℝ)) ∈ T :=
    key (fun n => -a n) (fun _ => 0) _ _ (by rw [norm_neg, he])
      (fun n => ⟨by rw [abs_neg]; exact (hab n).1, (hab n).2, fun h => by norm_num at h⟩)
      (fun n => by ext k; fin_cases k <;> simp [twistedRectangle, hc])
      (by simpa [saddleHeight] using hquot)
  have v3 : (EuclideanSpace.single 2 1, (3 / 4 : ℝ)) ∈ T :=
    key (fun _ => 0) a _ _ (he 2) (fun n => ⟨(hab n).2, (hab n).1, fun h => by norm_num at h⟩)
      (fun n => by ext k; fin_cases k <;> simp [twistedRectangle, hc]) hquot'
  let w : Fin 3 → T := ![⟨_, v1⟩, ⟨_, v2⟩, ⟨_, v3⟩]
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e := congrArg Subtype.val hg
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Submodule.coe_add,
      SetLike.val_smul, ZeroMemClass.coe_zero, Prod.smul_mk, Prod.mk_add_mk] at e
    obtain ⟨ex, et⟩ := Prod.mk.inj e
    have k0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) ex
    have k2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) ex
    simp at k0 k2 et
    intro i
    fin_cases i <;> simp <;> linarith
  have := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- What fails: the singularly squeezed saddle meets every other condition and is no edge
cobordism. -/
theorem not_isEdgeCobordism_kinked :
    ¬ IsEdgeCobordism (Manifold.Orientation.euclidean 3)
      (fun v : Fin 1 → ZMod 3 => Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0))
      (fun _ => id) (fun _ => 2) (fun _ => 2 - 1)
      (Prod.map ballSqueeze id '' saddlePicture 2 ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1) :=
  fun h => not_isSlabSurface_kinked (isSlabSurface h)

/-! ### The 3-sphere -/

/-- **Edge cobordisms of `ℝ³` are edge cobordisms of the 3-sphere.**  The inverse stereographic
projection, applied at every height, carries the balls, the links and the surface along. -/
theorem isEdgeCobordism_toSphere {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    {K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {v u : Fin N → ZMod 3}
    {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (h : IsEdgeCobordism (Manifold.Orientation.euclidean 3) K φ v u S) :
    IsEdgeCobordism (Manifold.sphereOrientation 3) (fun v => (K v).toSphere)
      (fun i x => stereoInv (φ i x)) v u (Prod.map stereoInv id '' S) := by
  obtain ⟨⟨hφ, hd, ⟨T, hT, hTe⟩, hdiff⟩, hvu, h0, h1, ho, hs, hsl⟩ := h
  have hc : ∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.toSphere.carrier = stereoInv '' L.carrier :=
    fun L => Link.carrier_eq_image_of_apply_eq fun _ _ => rfl
  have hB : ∀ (i : Fin N) (A : Set (EuclideanSpace ℝ (Fin 3))),
      (fun x => stereoInv (φ i x)) '' A = stereoInv '' (φ i '' A) := fun i A =>
    (image_image stereoInv (φ i) A).symm
  have hU : ⋃ i ∈ {i | v i = u i + 1}, (fun x => stereoInv (φ i x)) '' closedBall 0 1 =
      stereoInv '' ⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1 := by
    rw [image_iUnion₂]
    exact iUnion₂_congr fun i _ => hB i _
  have hinj : Function.Injective (Prod.map stereoInv (id : ℝ → ℝ)) :=
    stereoInv_injective.prodMap Function.injective_id
  have hlev : ∀ t : ℝ, {y | (y, t) ∈ Prod.map stereoInv id '' S} =
      stereoInv '' {x | (x, t) ∈ S} := by
    intro t
    ext y
    constructor
    · rintro ⟨⟨x, s⟩, hx, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, t), hx, rfl⟩
  have hprod : ∀ (A : Set (EuclideanSpace ℝ (Fin 3))) (J : Set ℝ),
      (stereoInv '' A) ×ˢ J = Prod.map stereoInv id '' A ×ˢ J := by
    intro A J
    ext ⟨y, t⟩
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ht⟩
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨x, hx, rfl⟩, hs⟩
  have hU' : ⋃ i, (fun x => stereoInv (φ i x)) '' closedBall 0 1 =
      stereoInv '' ⋃ i, φ i '' closedBall 0 1 := by
    rw [image_iUnion]
    exact iUnion_congr fun i => hB i _
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, ⟨T, hT, fun w i => ?_⟩, fun w w' => ?_⟩, hvu, ?_, ?_,
    ?_, fun i hi => ?_, hsl.image isOpenEmbedding_stereoInv contMDiff_stereoInv
      mfderiv_stereoInv_injective⟩
  · exact (hφ i).comp_of_preservesAt (c := id) contDiff_id
      (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl) contMDiff_stereoInv
      (V := univ) stereoInv_injective.injOn (fun y _ => preserves_stereoInv y) fun _ => mem_univ _
  · show Disjoint ((fun x => stereoInv (φ i x)) '' closedBall 0 1)
      ((fun x => stereoInv (φ j x)) '' closedBall 0 1)
    rw [hB, hB]
    exact (hd hij).image stereoInv_injective.injOn (subset_univ _) (subset_univ _)
  · rw [hc, hB, hB, ← image_inter stereoInv_injective, hTe]
  · rw [hc, hc, hU', ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective,
      hdiff w w']
  · rw [hlev, h0, hc]
  · rw [hlev, h1, hc]
  · rw [hU, hc, ← image_sdiff stereoInv_injective, hprod, hprod, ← image_sdiff hinj, ho]
  · obtain ⟨F, hF, hfix, e⟩ := hs i hi
    refine ⟨F, hF, hfix, ?_⟩
    rw [hB, hprod, ← image_inter hinj, e, image_image]
    rfl

/-- The model edge cobordisms in the 3-sphere, a closed oriented 3-manifold. -/
theorem isEdgeCobordism_tetra_toSphere (j : ZMod 3) :
    IsEdgeCobordism (Manifold.sphereOrientation 3)
      (fun v : Fin 1 → ZMod 3 =>
        (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).toSphere)
      (fun _ x => stereoInv x) (fun _ => j) (fun _ => j - 1)
      (Prod.map stereoInv id ''
        (Prod.map saddleSqueeze id '' saddlePicture j ∪ tetraOutside ×ˢ Icc (0 : ℝ) 1)) :=
  isEdgeCobordism_toSphere (isEdgeCobordism_tetra j)

end SaddleCobordismSanity

end Knot
