import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Kuperberg.CircleReverse
import Canon.Lemmas.Kuperberg.CliffordCircles
import Canon.Lemmas.Kuperberg.FramedClifford
import Canon.Lemmas.Kuperberg.FramedCliffordReverse
import Canon.Lemmas.Kuperberg.FramedCliffordReverseLower
import Canon.Lemmas.Kuperberg.FramedCliffordTwist
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.FramedParaboloid
import Canon.Lemmas.Kuperberg.FramedSaddleCircle
import Canon.Lemmas.Kuperberg.FramedSideExchange
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Manifold.Framing.Sanity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for framed Heegaard diagrams

* Angles: the four coordinate directions have the angles `0`, `1/4`, `1/2` and `3/4`; the zero
  vector has no angle; a vector and its positive multiples have the same angles; two angles of
  one vector differ by an integer; two vectors whose angles differ by `n / 2 + 1 / 4` turns
  form a pair of the sign `(-1) ^ n`.
* On `ℝ³` with its standard frame the frame coordinates of a differential are the partial
  derivatives, and the frame velocity of a curve is its velocity.
* The identity is a straightening chart of the plane of the first two coordinates in `ℝ³`,
  also for a bounded function with this zero set; the reflection in this plane is not, and the
  identity is not one for the reversed orientation.
* The index of the combing around the unit circle of a chart is unique; for the standard frame
  of `ℝ³`, whose first vector field is constant, it is `0`.
* The closed unit disc of the plane; the zeros of the combing for the standard frame of `ℝ³`
  and a coordinate function; the angle at which a closed curve passes a point is unique and
  excludes the base point.
* The chart of the zero of index `2` of the combing of a diagram: the chart of the equator of
  the 3-sphere of unit quaternions is one, and there the projection of the first frame vector
  itself has two zeros in the disc; the identity chart of `ℝ³` with its standard frame, of
  index `0`, is not; such a chart is never a base chart. The field inside the disc is a
  harmless choice: for a framing it exists as soon as the chart straightens the surface and the
  index around its unit circle is `2`. Its disc holds exactly two zeros of the projection, each
  of index `1`, with the first frame vector pointing up at one and down at the other; on the
  equator of the 3-sphere they are `± i`, and no twist front ends at the disc.
* The integers of a crossing: `n = 0` when the lower circle is a quarter turn ahead of the upper
  one and `n = -1` when it is a quarter turn behind; `t` counts the integers passed by the twist
  of the lower circle negatively and those passed by the twist of the upper circle positively;
  both integers are unique and do not change when an integer is added to the twist of a circle;
  the sine of the difference of the two rotations, in radians, is `(-1) ^ n`, at every crossing
  of a framed Heegaard diagram.
* A framed Heegaard diagram has a framing and a code of a Heegaard diagram, in which a
  crossing has the sign `-1` when its first integer is even and `1` when it is odd; its manifold
  is compact and connected; the same frame field gives no framed diagram for the reversed
  orientation. So the Euclidean space and the empty manifold have no framed Heegaard diagram.
* In a framed Heegaard diagram the number of a circle is its total rotation, by the same rule
  for lower and for upper circles, and it is a half-integer; at the base points the first
  vector of the frame is normal to the surface and points into the handlebody of the circle;
  the crossings are perpendicular common points of a lower and an upper circle. The first
  integer of a crossing is even exactly when the tangent of the upper circle, the tangent of the
  lower circle and a normal pointing into the upper handlebody form a positive frame; for this,
  the velocity of a curve in a level surface is tangent to it.
* The total rotation of a lower or an upper circle is determined by the circle, and exchanging
  the two handlebodies changes its sign, since it turns the surface over. A chart of a saddle
  is a base chart for the standard frame of `ℝ³`.
* A circle with its base point: on a quartic surface which touches a paraboloid along a circle
  through its vertex and has a saddle there, the circle is an upper circle with the total
  rotation `1/2` and a chart at the base point is a base chart, of index `-1`. So the
  conditions on a circle and on its base point hold together. Exchanging the two sides turns an
  upper circle with its base chart into a lower circle with the opposite total rotation and a
  base chart for the opposite function; so the same circle is a lower circle with the total
  rotation `-1/2` for the opposite function.
* A circle run in the opposite direction has the opposite total rotation, with the same base
  chart. The model circle run backwards is an upper circle with the total rotation `-1/2`, and
  a lower circle with the total rotation `1/2` for the opposite function.
* A circle along which a twist front leaves its base point has no rotation and twist numbers:
  the model circle of the paraboloid after a quarter turn about the axis.
* Example: the 3-sphere of unit quaternions with the framing `x ↦ (x i, x j, x k)` has a framed
  Heegaard diagram of genus zero, the two hemispheres without circles and crossings. Here the
  projection of the first vector field to the Heegaard sphere has two zeros, in one disc
  around which its index is `2`; the combing of the diagram has one zero in this disc.
* Example with a crossing: the standard Heegaard diagram of genus one of the 3-sphere, on the
  Clifford torus, framed by the quaternion frame turned by an explicit rotation. Both circles
  have the total rotation `1/2`, and the one crossing has `n = -1` and `t = 0`; by the
  uniqueness of the numbers no other numbers are a code of this framed diagram. The same
  diagram with the upper circle run backwards has the total rotation `-1/2` on the upper circle
  and `n = 0`, `t = 0` at the crossing, and these numbers are forced as well; with the lower
  circle run backwards instead, the lower circle has the total rotation `-1/2` and the crossing
  has `n = -2`, `t = 0`.
* Twisting the framing about its first vector by `r` full turns, for a continuous function `r`
  with integer values at the base points and at the crossings, keeps the rotations of the circles
  and the first integers of the crossings and adds to the second integer of a crossing the value
  of `r` at the base point of its upper circle minus the value at the base point of its lower
  circle. Example: the diagram of genus one of the 3-sphere, twisted by `(x₀ - x₂) / √2`, has
  `t = -2` at its crossing: the twist of the lower circle goes from `-9/8` to `-1/2` and that
  of the upper circle from `11/8` to `1/2`.
* In a framed Heegaard diagram a chart off the circles shows the zero of index `2` of the
  combing, and the other zeros of the projection of the first vector field are the base points.
* The order of the circles carries no information: renumbering the lower and the upper circles
  by permutations renumbers the rotations of the circles and the lists of crossings.
* A framed Heegaard diagram reads the frame field on the Heegaard surface only: a framing of the
  manifold that agrees with the given one at all points of the surface gives the same numbers.
* The choices are harmless: along a circle the rotation is determined and the twist is
  determined up to one integer, also when the function of the surface is replaced by another
  one with the same sides; so two codes of one framed diagram, on a manifold modelled on `ℝ³`,
  differ by a bijection of the names of the crossings, with the same rotations of the circles
  and the same integers of the crossings. Along a lower circle the twist changes by the opposite
  of the total rotation, along an upper circle by the total rotation.
-/

namespace Kuperberg

open scoped Manifold ContDiff Real Topology
open Set Filter

section Angle

/-- Value. The first coordinate direction has the angle `0`. -/
theorem isAngle_one_zero : IsAngle 1 0 0 := by
  simp [IsAngle]

/-- Value. The second coordinate direction has the angle `1/4`: angles are measured in full
turns, from the first coordinate direction towards the second. -/
theorem isAngle_zero_one : IsAngle 0 1 (1 / 4) := by
  have h : 2 * π * (1 / 4) = π / 2 := by ring
  unfold IsAngle
  rw [h]
  simp

/-- Value. The opposite of the first coordinate direction has the angle `1/2`. -/
theorem isAngle_neg_one_zero : IsAngle (-1) 0 (1 / 2) := by
  have h : 2 * π * (1 / 2) = π := by ring
  unfold IsAngle
  rw [h]
  simp

/-- Value. The opposite of the second coordinate direction has the angle `3/4`, and not
`1/4`. -/
theorem isAngle_zero_neg_one : IsAngle 0 (-1) (3 / 4) ∧ ¬ IsAngle 0 (-1) (1 / 4) := by
  have h : 2 * π * (3 / 4) = π / 2 + π := by ring
  have h' : 2 * π * (1 / 4) = π / 2 := by ring
  unfold IsAngle
  rw [h, h']
  simp [Real.sin_add, Real.cos_add]

/-- Non-example. The zero vector has no angle. -/
theorem not_isAngle_zero (a : ℝ) : ¬ IsAngle 0 0 a := by
  simp [IsAngle]

/-- Property. A vector with the angle `a` is the positive multiple
`r (cos 2πa, sin 2πa)` of the unit vector in this direction. -/
theorem IsAngle.eq_mul {x y a : ℝ} (h : IsAngle x y a) :
    ∃ r : ℝ, 0 < r ∧ x = r * Real.cos (2 * π * a) ∧ y = r * Real.sin (2 * π * a) := by
  refine ⟨x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a), h.2, ?_, ?_⟩
  · linear_combination Real.sin (2 * π * a) * h.1 - x * Real.sin_sq_add_cos_sq (2 * π * a)
  · linear_combination (-Real.cos (2 * π * a)) * h.1 - y * Real.sin_sq_add_cos_sq (2 * π * a)

/-- Property. The positive multiples of a vector have the same angles. -/
theorem IsAngle.smul_pos {x y a r : ℝ} (h : IsAngle x y a) (hr : 0 < r) :
    IsAngle (r * x) (r * y) a := by
  refine ⟨by linear_combination r * h.1, ?_⟩
  have := mul_pos hr h.2
  linarith

/-- Property. Adding an integer to an angle gives an angle of the same vector. -/
theorem IsAngle.add_intCast {x y a : ℝ} (h : IsAngle x y a) (n : ℤ) : IsAngle x y (a + n) := by
  have e : 2 * π * (a + n) = 2 * π * a + n * (2 * π) := by ring
  unfold IsAngle
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact h

/-- Property. Two angles of one vector differ by an integer: the angle is unique up to full
turns. -/
theorem IsAngle.exists_sub_eq_intCast {x y a a' : ℝ} (h : IsAngle x y a) (h' : IsAngle x y a') :
    ∃ n : ℤ, a - a' = n := by
  obtain ⟨r, hr, hx, hy⟩ := h.eq_mul
  obtain ⟨r', hr', hx', hy'⟩ := h'.eq_mul
  have e : r = r' := by
    have h1 : r ^ 2 = r' ^ 2 := by
      have e1 : x ^ 2 + y ^ 2 = r ^ 2 := by
        rw [hx, hy]
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * a)
      have e2 : x ^ 2 + y ^ 2 = r' ^ 2 := by
        rw [hx', hy']
        linear_combination r' ^ 2 * Real.sin_sq_add_cos_sq (2 * π * a')
      rw [← e1, e2]
    exact (sq_eq_sq₀ hr.le hr'.le).1 h1
  have hc : Real.cos (2 * π * a) = Real.cos (2 * π * a') :=
    mul_left_cancel₀ hr.ne' (by rw [← hx, e, ← hx'])
  have hs : Real.sin (2 * π * a) = Real.sin (2 * π * a') :=
    mul_left_cancel₀ hr.ne' (by rw [← hy, e, ← hy'])
  have h1 : Real.cos (2 * π * a - 2 * π * a') = 1 := by
    rw [Real.cos_sub, hc, hs]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * a')
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
  refine ⟨n, ?_⟩
  have hπ : (2 * π) ≠ 0 := by positivity
  have h2 : (2 * π) * (a - a' - n) = 0 := by linear_combination -hn
  have h3 := (mul_eq_zero.1 h2).resolve_left hπ
  linarith

/-- Property. Two plane vectors whose angles differ by `n / 2 + 1 / 4` turns: the second
followed by the first is a positive pair when `n` is even and a negative pair when `n` is
odd. -/
theorem IsAngle.neg_one_zpow_mul_pos {x y a x' y' a' : ℝ} {n : ℤ} (h : IsAngle x y a)
    (h' : IsAngle x' y' a') (hn : (n : ℝ) = 2 * (a - a') - 1 / 2) :
    0 < (-1 : ℝ) ^ n * (x' * y - x * y') := by
  obtain ⟨r, hr, hx, hy⟩ := h.eq_mul
  obtain ⟨r', hr', hx', hy'⟩ := h'.eq_mul
  have e : 2 * π * a = 2 * π * a' + n * π + π / 2 := by
    rw [hn]
    ring
  have hc : Real.cos (2 * π * a) = -((-1 : ℝ) ^ n * Real.sin (2 * π * a')) := by
    rw [e, Real.cos_add_pi_div_two, Real.sin_add_int_mul_pi]
  have hs : Real.sin (2 * π * a) = (-1 : ℝ) ^ n * Real.cos (2 * π * a') := by
    rw [e, Real.sin_add_pi_div_two, Real.cos_add_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← mul_zpow]
    norm_num
  have key : (-1 : ℝ) ^ n * (x' * y - x * y') = r * r' := by
    rw [hx, hy, hx', hy', hc, hs]
    linear_combination (r * r' * (Real.cos (2 * π * a') ^ 2 + Real.sin (2 * π * a') ^ 2)) * hsq +
      r * r' * Real.sin_sq_add_cos_sq (2 * π * a')
  rw [key]
  exact mul_pos hr hr'

end Angle

section Euclidean

/-- Value. On `ℝ³` with its standard frame, the frame coordinates of the differential of a
function are its derivatives along the coordinate directions. -/
theorem frameGradient_euclidean_refl (h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) h p i =
      fderiv ℝ h p (EuclideanSpace.single i 1) := by
  unfold frameGradient
  rw [mfderiv_eq_fderiv]
  rfl

/-- Value. On `ℝ³` with its standard frame, the differential of the third coordinate has the
frame coordinates `(0, 0, 1)`. -/
theorem frameGradient_euclidean_refl_coord (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v => v 2) p i = if i = 2 then 1 else 0 := by
  rw [frameGradient_euclidean_refl]
  have h : (fun v : EuclideanSpace ℝ (Fin 3) => v 2) =
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]
  fin_cases i <;> simp

/-- Value. On `ℝ³` with its standard frame, the frame velocity of a closed curve `c` at the
angle `τ` is the velocity at `τ` of the curve `s ↦ c (exp (i s))`. -/
theorem frameVelocity_euclidean_refl {c : Circle → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (h : HasDerivAt (fun s : ℝ => c (Circle.exp s)) v τ) :
    frameVelocity (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        c τ = v := by
  unfold frameVelocity
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ v) 1 = v
  simp

/-- Example. The identity of `ℝ³` is a straightening chart of the plane of the first two
coordinates, for the standard orientation and the third coordinate function. The Heegaard
surface of a framed Heegaard diagram has a straightening chart, for a function whose two sides
are the two handlebodies. -/
theorem isSurfaceChart_id :
    IsSurfaceChart (Manifold.Orientation.euclidean 3) (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
        id ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ (f : M → ℝ) (χ : EuclideanSpace ℝ (Fin 3) → M),
          H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧ IsSurfaceChart o f χ := by
  refine ⟨⟨contMDiff_id, Function.injective_id, Manifold.Orientation.Preserves.id _,
    fun _ => rfl⟩, ?_⟩
  rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
    ⟨-, -, h, -, e₁, e₂, -, _, _, _, _, _, _, -, -, -, χ, hχ, -⟩
  exact ⟨h, χ, e₁, e₂, hχ.1⟩

/-- Example. The function may be bounded, as every continuous function on a compact manifold
is: the identity of `ℝ³` also straightens the zero set of the bounded function
`v ↦ v₂ / (1 + |v₂|)`. -/
theorem isSurfaceChart_id_bounded :
    IsSurfaceChart (Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / (1 + |v 2|)) id := by
  refine ⟨contMDiff_id, Function.injective_id, Manifold.Orientation.Preserves.id _, fun v => ?_⟩
  have hpos : 0 < 1 + |v 2| := by positivity
  simp only [id]
  rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hpos), mul_one]

/-- Non-example. The reflection of `ℝ³` in the plane of the first two coordinates is not a
straightening chart of this plane for the third coordinate function: its third coordinate
direction points to the negative side. -/
theorem not_isSurfaceChart_reflection (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSurfaceChart o (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (fun v => !₂[v 0, v 1, -v 2]) := by
  rintro ⟨-, -, -, h⟩
  have h1 := h (EuclideanSpace.single 2 1)
  simp at h1

/-- Non-example. For the reversed orientation of `ℝ³` the identity is not a straightening chart of
the plane of the first two coordinates: a chart has to preserve orientation. -/
theorem not_isSurfaceChart_id_neg :
    ¬ IsSurfaceChart (-Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => v 2) id :=
  fun h => (Manifold.Orientation.Preserves.id _ 0).not_neg (h.2.2.1 0)

/-- Value. For the standard frame of `ℝ³`, whose first vector field is constant, the combing
has index `0` around the unit circle of the identity chart. -/
theorem hasCombingIndex_euclidean_refl :
    HasCombingIndex (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) id 0 := by
  refine ⟨fun _ => 0, continuous_const, fun s => by simp, fun s => ?_⟩
  rw [mfderiv_id]
  have e0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
  have e1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
  change IsAngle ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0)
    ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) 0
  rw [e0, e1]
  exact isAngle_one_zero

end Euclidean

section Index

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Property. The index of the combing around the unit circle of a chart is unique: two
continuous angles of one loop of vectors differ by a constant integer. -/
theorem HasCombingIndex.unique {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {χ : EuclideanSpace ℝ (Fin 3) → M} {w w' : ℤ} (h : HasCombingIndex F χ w)
    (h' : HasCombingIndex F χ w') : w = w' := by
  obtain ⟨a, ha, hw, hang⟩ := h
  obtain ⟨a', ha', hw', hang'⟩ := h'
  have hint : ∀ s, ∃ n : ℤ, a s - a' s = n := fun s => (hang s).exists_sub_eq_intCast (hang' s)
  have hconst : a (0 + 2 * π) - a' (0 + 2 * π) = a 0 - a' 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := hint 0
    obtain ⟨m, hm⟩ := hint (0 + 2 * π)
    have hnm : n ≠ m := by
      rintro rfl
      exact hne (hm.trans hn.symm)
    have hcont : ContinuousOn (fun s => a s - a' s) (uIcc 0 (0 + 2 * π)) :=
      (ha.sub ha').continuousOn
    have hmem : ((min n m : ℤ) : ℝ) + 1 / 2 ∈
        uIcc (a 0 - a' 0) (a (0 + 2 * π) - a' (0 + 2 * π)) := by
      rw [hn, hm, mem_uIcc]
      rcases lt_or_gt_of_ne hnm with hlt | hlt
      · left
        rw [min_eq_left hlt.le]
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        constructor <;> linarith
      · right
        rw [min_eq_right hlt.le]
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont hmem
    obtain ⟨j, hj⟩ := hint t
    have ht' : a t - a' t = ((min n m : ℤ) : ℝ) + 1 / 2 := ht
    rw [hj] at ht'
    have h2 : (2 * j : ℝ) = 2 * (min n m : ℤ) + 1 := by linarith
    have h3 : 2 * j = 2 * min n m + 1 := by exact_mod_cast h2
    omega
  rw [hw 0, hw' 0] at hconst
  have : (w : ℝ) = w' := by linarith
  exact_mod_cast this

end Index

section Disc

/-- Example. The centre of the plane lies in its closed unit disc. So in a framed Heegaard
diagram the centre of the chart which shows the zero of index `2` of the combing lies on no
circle of the diagram. -/
theorem zero_mem_unitDisc :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ (f : M → ℝ) (χ : EuclideanSpace ℝ (Fin 3) → M), IsIndexTwoChart o F f χ ∧
          ∀ (i : Fin g) (z : Circle), χ 0 ≠ α i z ∧ χ 0 ≠ β i z := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := by simp [unitDisc]
  refine ⟨h0, ?_⟩
  rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
    ⟨-, -, h, -, -, -, -, _, _, _, _, _, _, -, -, -, χ, hχ, hoff, -⟩
  exact ⟨h, χ, hχ, hoff 0 h0⟩

/-- Example. The disc is closed: the point `(1, 0, 0)` of the unit circle lies in it. -/
theorem single_zero_one_mem_unitDisc : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ unitDisc := by
  simp [unitDisc]

/-- Non-example. The third coordinate direction does not lie in the disc: the disc lies in the
plane of the first two coordinates. So in a framed Heegaard diagram the chart which shows the
zero of index `2` of the combing sends the disc into the Heegaard surface, the intersection of
the two handlebodies. -/
theorem single_two_one_notMem_unitDisc :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∉ unitDisc ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ (f : M → ℝ) (χ : EuclideanSpace ℝ (Fin 3) → M), IsIndexTwoChart o F f χ ∧
          ∀ v ∈ unitDisc, χ v ∈ H₁ ∩ H₂ := by
  refine ⟨by simp [unitDisc], ?_⟩
  rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
    ⟨-, -, h, -, rfl, rfl, -, _, _, _, _, _, _, -, -, -, χ, hχ, -⟩
  refine ⟨h, χ, hχ, fun v hv => ?_⟩
  have e : h (χ v) = 0 := by
    have e₁ := hχ.1.2.2.2 v
    rw [hv.1, sign_zero] at e₁
    exact sign_eq_zero_iff.mp e₁
  exact ⟨e.le, e.ge⟩

/-- Non-example. The point `(2, 0, 0)` of the plane does not lie in the disc. -/
theorem single_zero_two_notMem_unitDisc :
    EuclideanSpace.single (0 : Fin 3) (2 : ℝ) ∉ unitDisc := by
  simp [unitDisc]

/-- Property. In coordinates: the third coordinate vanishes and the first two have a sum of
squares at most `1`. -/
theorem mem_unitDisc_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ unitDisc ↔ v 2 = 0 ∧ v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
  change v 2 = 0 ∧ ‖v‖ ≤ 1 ↔ _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    rw [Real.sqrt_le_iff] at h
    simpa [h2] using h.2
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    rw [Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    simpa [h2] using h

end Disc

section Zero

/-- Value. On `ℝ³` with its standard frame, the differential of the coordinate `j` has the
frame coordinates of the `j`-th basis vector. -/
theorem frameGradient_euclidean_refl_proj (j : Fin 3) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v => v j) p i = if i = j then 1 else 0 := by
  unfold frameGradient
  rw [mfderiv_eq_fderiv]
  have h : (fun v : EuclideanSpace ℝ (Fin 3) => v j) =
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  fin_cases i <;> fin_cases j <;> simp

/-- Example. On `ℝ³` with its standard frame and the first coordinate as function, every point
is a zero of the combing: the first coordinate direction is normal to the planes where the
first coordinate is constant. In a framed Heegaard diagram the base points of the lower and of
the upper circles are zeros of the combing, for a function whose two sides are the two
handlebodies. -/
theorem isCombingZero_euclidean_refl_proj_zero (p : EuclideanSpace ℝ (Fin 3)) :
    IsCombingZero (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v => v 0) p ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
          (∀ i, IsCombingZero F f (α i 1)) ∧ ∀ j, IsCombingZero F f (β j 1) := by
  refine ⟨?_, ?_⟩
  · unfold IsCombingZero
    rw [frameGradient_euclidean_refl_proj, frameGradient_euclidean_refl_proj]
    simp
  · rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
      ⟨-, -, h, -, e₁, e₂, -, _, _, _, _, _, _, hl, hu, -⟩
    refine ⟨h, e₁, e₂, fun i => ?_, fun j => ?_⟩
    · obtain ⟨⟨-, -, -, -, -, -, -, -, -, a₁, a₂, -⟩, -⟩ := hl i
      exact ⟨a₁, a₂⟩
    · obtain ⟨⟨-, -, -, -, -, -, -, -, -, a₁, a₂, -⟩, -⟩ := hu j
      exact ⟨a₁, a₂⟩

/-- Non-example. With the third coordinate as function no point is a zero of the combing: the
first coordinate direction is tangent to the planes where the third coordinate is constant. -/
theorem not_isCombingZero_euclidean_refl_proj_two (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsCombingZero (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v => v 2) p := by
  unfold IsCombingZero
  rw [frameGradient_euclidean_refl_proj, frameGradient_euclidean_refl_proj]
  simp

/-- Non-example. With the second coordinate as function no point is a zero of the combing. -/
theorem not_isCombingZero_euclidean_refl_proj_one (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsCombingZero (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v => v 1) p := by
  unfold IsCombingZero
  rw [frameGradient_euclidean_refl_proj, frameGradient_euclidean_refl_proj]
  simp

end Zero

section IndexTwo

/-- Example. On the 3-sphere of unit quaternions with the frame `x ↦ (x i, x j, x k)` and the
function `-x₀`, the chart `Kuperberg.equatorChart` of the equator `x₀ = 0` shows the zero of
index `2` of the combing of a diagram. On its unit circle the projection of `x i` has the
coordinates `-(4/25) (5 v₀² - 3 v₁²)` and `-(32/25) v₀ v₁`, a pair of quadratic forms whose
only common zero is the centre. -/
theorem isIndexTwoChart_sphere :
    IsIndexTwoChart (Manifold.sphereOrientation 3) Manifold.quatFrame
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        -(q : EuclideanSpace ℝ (Fin 4)) 0) equatorChart :=
  isIndexTwoChart_equatorChart

/-- Value. In the same example the projection of `x i` itself has two zeros in the closed unit
disc of the chart: the images `i` and `-i` of the points `(0, 1/2, 0)` and `(0, -1/2, 0)`. Where
the combing of the diagram has one zero of index `2`, the projection of the first vector of a
frame of the manifold has two zeros. -/
theorem isCombingZero_sphere_pair :
    (!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc ∧
      (!₂[0, -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc ∧
      IsCombingZero (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[0, 1 / 2, 0]) ∧
      IsCombingZero (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[0, -(1 / 2), 0]) := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1 →
      IsCombingZero (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart v) := by
    intro v h0 h1
    constructor
    · refine (frameGradient_quatFrame_neg_proj_zero (equatorChart v) 1).trans ?_
      rw [coe_equatorChart]
      change equatorChartMap v 2 = 0
      rw [equatorChartMap_apply_two, h0]
      simp
    · refine (frameGradient_quatFrame_neg_proj_zero (equatorChart v) 2).trans ?_
      rw [coe_equatorChart]
      change equatorChartMap v 3 = 0
      rw [equatorChartMap_apply_three, h1]
      simp
  refine ⟨?_, ?_, key _ (by simp) (by simp; norm_num), key _ (by simp) (by simp; norm_num)⟩
  · rw [mem_unitDisc_iff]
    exact ⟨by simp, by simp; norm_num⟩
  · rw [mem_unitDisc_iff]
    exact ⟨by simp, by simp; norm_num⟩

/-- Value. In the same example the two zeros are of opposite types and each has index `1`: the
disc of the equator holds a pair as in the definition, the upper one at `i`. -/
theorem isOppositePair_sphere :
    IsOppositePair (Manifold.sphereOrientation 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) equatorChart ∧
      0 < frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[0, 1 / 2, 0]) 0 := by
  refine ⟨isOppositePair_equatorChart, ?_⟩
  refine lt_of_lt_of_eq (?_ : (0 : ℝ) < equatorChartMap !₂[0, 1 / 2, 0] 1)
    (frameGradient_quatFrame_neg_proj_zero (equatorChart !₂[0, 1 / 2, 0]) 0).symm
  rw [equatorChartMap_apply_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Value. No twist front ends at the singularity of index `2`: around the unit circle of the
chart of the equator the direction of the normal in the plane of the second and the third
frame vector does not turn. -/
theorem exists_periodic_twist_sphere :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s) ∧ ∀ s, IsAngle
      (frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[Real.cos s, Real.sin s, 0]) 1)
      (frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[Real.cos s, Real.sin s, 0]) 2)
      (a s) := by
  refine ⟨fun s => 1 / 4 - Real.arctan (4 * Real.cos s / 3) / (2 * π), by fun_prop,
    fun s => by simp, fun s => ?_⟩
  have e1 : ∀ i, frameGradient (I := 𝓡 3) Manifold.quatFrame
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        -(q : EuclideanSpace ℝ (Fin 4)) 0) (equatorChart !₂[Real.cos s, Real.sin s, 0]) i =
      equatorChartMap !₂[Real.cos s, Real.sin s, 0] i.succ :=
    frameGradient_quatFrame_neg_proj_zero _
  rw [e1, e1]
  change IsAngle (equatorChartMap _ 2) (equatorChartMap _ 3) _
  rw [equatorChartMap_apply_two, equatorChartMap_apply_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.cos_sq_add_sin_sq]
  have hκ := Real.cos_arctan_pos (4 * Real.cos s / 3)
  have hsin : Real.sin (Real.arctan (4 * Real.cos s / 3)) =
      4 * Real.cos s / 3 * Real.cos (Real.arctan (4 * Real.cos s / 3)) := by
    have h := Real.tan_arctan (4 * Real.cos s / 3)
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hκ.ne'] at h
    exact h
  have e : 2 * π * (1 / 4 - Real.arctan (4 * Real.cos s / 3) / (2 * π)) =
      π / 2 - Real.arctan (4 * Real.cos s / 3) := by
    field_simp
    ring
  unfold IsAngle
  rw [e, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hsin]
  refine ⟨by ring, ?_⟩
  nlinarith [sq_nonneg (Real.cos s)]

/-- Non-example. For the standard frame of `ℝ³`, whose first vector field is constant, the
identity chart shows no zero of index `2`, whatever the orientation and the function: the index
around its unit circle is `0`. -/
theorem not_isIndexTwoChart_euclidean_refl
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ¬ IsIndexTwoChart o
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) h id := by
  rintro ⟨-, -, h2, -⟩
  exact absurd (hasCombingIndex_euclidean_refl.unique h2) (by norm_num)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Property. A chart which shows the zero of index `2` is not a base chart, whose index is
`-1`: the two kinds of zeros of the combing of a diagram cannot be confused. -/
theorem IsIndexTwoChart.not_isBaseChart {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsIndexTwoChart o F h χ) :
    ¬ IsBaseChart o F h χ := by
  rintro ⟨-, -, h1⟩
  exact absurd (hχ.2.2.1.unique h1) (by norm_num)

/-- Property. On the unit circle of a chart which shows the zero of index `2`, the combing of the
diagram is the projection of the first vector of the frame, and it has no zero there: the
centre is the only zero in the closed disc. -/
theorem IsIndexTwoChart.exists_combing {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsIndexTwoChart o F h χ) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ, ContinuousOn b unitDisc ∧ b 0 = 0 ∧
      ∀ s : ℝ, b !₂[Real.cos s, Real.sin s, 0] ≠ 0 ∧
        (b !₂[Real.cos s, Real.sin s, 0]).1 =
          (F (χ !₂[Real.cos s, Real.sin s, 0])).symm
            (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ)))
            0 := by
  obtain ⟨-, ⟨b, hb, hzero, hcirc⟩, -⟩ := hχ
  refine ⟨b, hb, (hzero 0 (by simp [unitDisc])).2 rfl, fun s => ⟨fun h0 => ?_, ?_⟩⟩
  · have hmem : (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := by
      rw [mem_unitDisc_iff]
      exact ⟨by simp, by simp⟩
    have hv := (hzero _ hmem).1 h0
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hv) 0
    have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hv) 1
    simp at h1 h2
    have := Real.cos_sq_add_sin_sq s
    rw [h1, h2] at this
    norm_num at this
  · rw [hcirc s]

/-- Choice proved harmless. For a framing, a chart shows the singularity of index `2` exactly when
it straightens the surface, the projection of the first vector of the frame has index `2`
around its unit circle, and the disc holds one pair of zeros of index `1` of opposite types. The
field inside the disc then always exists: the radial continuation `v ↦ ‖v‖ • P (v / ‖v‖)` of the
boundary values `P` is continuous and vanishes at the centre only. So nothing depends on the
choice of the field: it names the one singularity into which the pair collapses. -/
theorem isIndexTwoChart_iff {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hF : Manifold.IsFraming o F) :
    IsIndexTwoChart o F h χ ↔
      IsSurfaceChart o h χ ∧ HasCombingIndex F χ 2 ∧ IsOppositePair o F h χ :=
  ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩,
    fun ⟨h1, h3, h4⟩ => isIndexTwoChart_of_hasCombingIndex hF h1 h3 h4⟩

/-- Property. The disc of the singularity of index `2` contains exactly two zeros of the
projection of the first vector of the frame, no more and no fewer. -/
theorem IsIndexTwoChart.ncard_zeros {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsIndexTwoChart o F h χ) :
    (χ '' unitDisc ∩ {p | IsCombingZero F h p}).ncard = 2 := by
  obtain ⟨-, -, -, χu, χl, -, -, hu, hl, heq⟩ := hχ
  rw [heq, Set.ncard_pair]
  intro e
  rw [e] at hu
  exact lt_asymm hu hl

/-- Property. In the disc of the singularity of index `2` the first vector of the frame points
to the side `h > 0` at one zero of its projection and to the side `h < 0` at another, and at
every zero it is one or the other. -/
theorem IsIndexTwoChart.exists_opposite_zeros {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsIndexTwoChart o F h χ) :
    ∃! p, p ∈ χ '' unitDisc ∧ IsCombingZero F h p ∧ 0 < frameGradient F h p 0 := by
  obtain ⟨-, -, -, χu, χl, -, -, hu, hl, heq⟩ := hχ
  have key : ∀ p, (p ∈ χ '' unitDisc ∧ IsCombingZero F h p) ↔ p = χu 0 ∨ p = χl 0 :=
    fun p => Set.ext_iff.1 heq p
  refine ⟨χu 0, ⟨((key _).2 (Or.inl rfl)).1, ((key _).2 (Or.inl rfl)).2, hu⟩, ?_⟩
  rintro p ⟨hp, hz, hpos⟩
  rcases (key p).1 ⟨hp, hz⟩ with rfl | rfl
  · rfl
  · exact absurd hpos (lt_asymm hl)

end IndexTwo

section Parameter

/-- Example. The point `-1` of the circle is the point of the identity curve at the angle
`π`. -/
theorem isCircleParameter_id_pi :
    IsCircleParameter (id : Circle → Circle) π (Circle.exp π) :=
  ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩

/-- Non-example. The angle of a point is taken strictly between `0` and `2π`: the angle
`π/2 + 2π` is not an angle of the point `i` of the identity curve, although the curve passes
through `i` at this parameter. In a framed Heegaard diagram every crossing is the point at
such an angle of the lower circle whose list holds it, and the point at such an angle of the
upper circle whose list holds it. -/
theorem not_isCircleParameter_id_add_two_pi :
    ¬ IsCircleParameter (id : Circle → Circle) (π / 2 + 2 * π) (Circle.exp (π / 2)) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∀ x : X, ∃ (i j : Fin g) (s u : ℝ) (p : M), x ∈ (lower i).2 ∧ x ∈ (upper j).2 ∧
          IsCircleParameter (α i) s p ∧ IsCircleParameter (β j) u p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨-, h⟩, -⟩
    linarith [Real.pi_pos]
  · rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
      ⟨-, -, h, -, -, -, -, _, _, _, _, _, _, -, -, ⟨ε, i, j, s, u, hx, -, -, hlow, hup⟩, -⟩ x
    obtain ⟨⟨p, hp⟩, -⟩ := hx x
    exact ⟨i x, j x, s x, u x, p, ((hlow (i x)).2 x).2 rfl, ((hup (j x)).2 x).2 rfl, hp⟩

/-- Non-example. The angle `0` is excluded: the base point has no parameter. -/
theorem not_isCircleParameter_zero {X : Type*} (c : Circle → X) (p : X) :
    ¬ IsCircleParameter c 0 p := by
  rintro ⟨⟨h, -⟩, -⟩
  exact lt_irrefl _ h

/-- Property. A point with a parameter on an injective closed curve is not its base point. -/
theorem IsCircleParameter.ne_base {X : Type*} {c : Circle → X} {s : ℝ} {p : X}
    (h : IsCircleParameter c s p) (hc : Function.Injective c) : p ≠ c 1 := by
  obtain ⟨⟨h0, h1⟩, rfl⟩ := h
  intro he
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (hc he)
  have hπ := Real.pi_pos
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · simp at hm
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
    nlinarith

/-- Property. On an injective closed curve the parameter of a point is unique. -/
theorem IsCircleParameter.unique {X : Type*} {c : Circle → X} {s s' : ℝ} {p : X}
    (h : IsCircleParameter c s p) (h' : IsCircleParameter c s' p) (hc : Function.Injective c) :
    s = s' := by
  obtain ⟨⟨h0, h1⟩, rfl⟩ := h
  obtain ⟨⟨h0', h1'⟩, he⟩ := h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc he)
  have hπ := Real.pi_pos
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · simp at hm
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
    nlinarith

end Parameter

section Crossing

/-- Value. A crossing at which the rotation of the lower circle exceeds that of the upper
circle by a quarter turn, and no twist passes an integer, has the integers `n = 0` and
`t = 0`. -/
theorem isCrossingCount_quarter :
    IsCrossingCount (1 / 4) 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 0 := by
  refine ⟨by norm_num, fun z hz => ?_, by simp⟩
  have h2 : (2 * z : ℝ) = 1 := by linarith
  have h3 : 2 * z = 1 := by exact_mod_cast h2
  omega

/-- Value. With the opposite quarter turn the first integer is `n = -1`. -/
theorem isCrossingCount_neg_quarter :
    IsCrossingCount 0 (1 / 4) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (-1) 0 := by
  refine ⟨by norm_num, fun z hz => ?_, by simp⟩
  have h2 : (2 * z : ℝ) = 1 := by linarith
  have h3 : 2 * z = 1 := by exact_mod_cast h2
  omega

/-- Value. If the lower circle has turned a quarter more than the upper circle at a crossing,
the first integer is `n = 0`; and if the twist of the lower circle grows from `1/2` at its base
point to `3/2` at the crossing, passing the integer `1` once, while the twist of the upper circle
stays at `1/2`, the second integer is `t = -1`. In a framed Heegaard diagram the two integers of
every crossing are given by this rule, from the rotations and the twists of its lower and of its
upper circle at the crossing and the twists at their base points. -/
theorem isCrossingCount_lower_twist_up :
    IsCrossingCount (1 / 4) 0 (3 / 2) (1 / 2) (1 / 2) (1 / 2) 0 (-1) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t → ∀ x : X,
        ∃ (f : M → ℝ) (i j : Fin g) (s u : ℝ) (ϑl ψl ϑu ψu : ℝ → ℝ) (ψl₀ ψu₀ : ℝ),
          IsLowerCircle o F f (α i) (lower i).1 ϑl ψl ψl₀ ∧
          IsUpperCircle o F f (β j) (upper j).1 ϑu ψu ψu₀ ∧
          x ∈ (lower i).2 ∧ x ∈ (upper j).2 ∧ α i (Circle.exp s) = β j (Circle.exp u) ∧
          IsCrossingCount (ϑl s) (ϑu u) (ψl s) ψl₀ (ψu u) ψu₀ (n x) (t x) := by
  refine ⟨⟨by norm_num, fun z hz => ?_, ?_⟩, ?_⟩
  · have h2 : (2 * z : ℝ) = 3 := by linarith
    have h3 : 2 * z = 3 := by exact_mod_cast h2
    omega
  · have e1 : ⌊-(3 / 2 : ℝ)⌋ = -2 := by
      rw [Int.floor_eq_iff]
      norm_num
    have e2 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [e1, e2]
    norm_num
  · rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
      ⟨-, -, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, ⟨ε, i, j, s, u, hx, -, -, hlow, hup⟩, -⟩
      x
    obtain ⟨⟨p, ⟨-, hp⟩, ⟨-, hp'⟩⟩, -, -, hcount⟩ := hx x
    exact ⟨f, i x, j x, s x, u x, ϑl (i x), ψl (i x), ϑu (j x), ψu (j x), ψl₀ (i x), ψu₀ (j x),
      hl (i x), hu (j x), ((hlow (i x)).2 x).2 rfl, ((hup (j x)).2 x).2 rfl, hp.trans hp'.symm,
      hcount⟩

/-- Property (the parity of `n` is the side from which the lower circle crosses the upper one).
If `n` is the first integer of a crossing at which the two circles have the rotations `ϑ_l` and
`ϑ_u`, then `sin (2π (ϑ_l - ϑ_u)) = (-1)^n`: the tangent of the lower circle is a quarter turn
counterclockwise from the tangent of the upper circle when `n` is even, and a quarter turn
clockwise when `n` is odd. So it is at every crossing of a framed Heegaard diagram, for the
rotations of its lower and of its upper circle there. -/
theorem isCrossingCount_sin_rotation_sub :
    (∀ (ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ) (n t : ℤ), IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t →
      Real.sin (2 * π * (ϑl - ϑu)) = (-1) ^ n) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t → ∀ x : X,
        ∃ (f : M → ℝ) (i j : Fin g) (s u : ℝ) (ϑl ψl ϑu ψu : ℝ → ℝ) (ψl₀ ψu₀ : ℝ),
          IsLowerCircle o F f (α i) (lower i).1 ϑl ψl ψl₀ ∧
          IsUpperCircle o F f (β j) (upper j).1 ϑu ψu ψu₀ ∧
          x ∈ (lower i).2 ∧ x ∈ (upper j).2 ∧ α i (Circle.exp s) = β j (Circle.exp u) ∧
          Real.sin (2 * π * (ϑl s - ϑu u)) = (-1) ^ n x := by
  have key : ∀ (ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ) (n t : ℤ), IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t →
      Real.sin (2 * π * (ϑl - ϑu)) = (-1) ^ n := by
    intro ϑl ϑu ψl ψl₀ ψu ψu₀ n t h
    have h1 : 2 * π * (ϑl - ϑu) = n * π + π / 2 := by
      have := h.1
      linear_combination (-π) * this
    rw [h1, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  refine ⟨key, ?_⟩
  intro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t hcode x
  obtain ⟨f, i, j, s, u, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, hxl, hxu, hp, hcount⟩ :=
    isCrossingCount_lower_twist_up.2 hcode x
  exact ⟨f, i, j, s, u, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, hxl, hxu, hp, key _ _ _ _ _ _ _ _ hcount⟩

/-- Value. If the twist of the upper circle grows from `1/2` at its base point to `3/2` at the
crossing, the second integer is `t = 1`: the twists of the two circles count with opposite
signs. -/
theorem isCrossingCount_upper_twist_up :
    IsCrossingCount (1 / 4) 0 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 1 := by
  refine ⟨by norm_num, fun z hz => ?_, ?_⟩
  · have h2 : (2 * z : ℝ) = 1 := by linarith
    have h3 : 2 * z = 1 := by exact_mod_cast h2
    omega
  · have e1 : ⌊-(3 / 2 : ℝ)⌋ = -2 := by
      rw [Int.floor_eq_iff]
      norm_num
    have e2 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [e1, e2]
    norm_num

/-- Non-example. A crossing at which the twist of the lower circle is an integer has no
integers. -/
theorem not_isCrossingCount_intCast (ϑl ϑu ψl₀ ψu ψu₀ : ℝ) (k n t : ℤ) :
    ¬ IsCrossingCount ϑl ϑu k ψl₀ ψu ψu₀ n t :=
  fun h => h.2.1 k rfl

/-- Property. The two integers of a crossing are determined by the rotations and twists. -/
theorem IsCrossingCount.unique {ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ} {n t n' t' : ℤ}
    (h : IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t)
    (h' : IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n' t') : n = n' ∧ t = t' := by
  refine ⟨?_, h.2.2.trans h'.2.2.symm⟩
  have : (n : ℝ) = n' := h.1.trans h'.1.symm
  exact_mod_cast this

/-- Property. At a crossing with integers the two rotations differ by an odd number of quarter
turns: the two circles are perpendicular there. -/
theorem IsCrossingCount.rotation_sub {ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ} {n t : ℤ}
    (h : IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t) : ϑl - ϑu = (2 * n + 1) / 4 := by
  have := h.1
  linarith

/-- Property. The twist of a circle is an angle, defined up to one integer for the whole
circle: adding integers `k` and `k'` to the twists of the lower and of the upper circle, at the
crossing and at the base points, does not change the integers of the crossing. -/
theorem IsCrossingCount.add_intCast {ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ} {n t : ℤ}
    (h : IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t) (k k' : ℤ) :
    IsCrossingCount ϑl ϑu (ψl + k) (ψl₀ + k) (ψu + k') (ψu₀ + k') n t := by
  refine ⟨h.1, fun z hz => h.2.1 (z - k) ?_, ?_⟩
  · push_cast
    linarith
  · have e : ∀ (a : ℝ) (m : ℤ), ⌊-(a + m)⌋ = ⌊-a⌋ - m := by
      intro a m
      rw [neg_add, ← Int.cast_neg, Int.floor_add_intCast]
      ring
    rw [e, e, e, e, h.2.2]
    ring

end Crossing

section Tangent

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property. In frame coordinates the differential of a function pairs with a vector by the
scalar product with the column of its frame coordinates. -/
theorem sum_mul_frameGradient (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (f : M → ℝ) (p : M) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, v i * frameGradient F f p i = mfderiv I 𝓘(ℝ, ℝ) f p (F p v) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa using this.symm
  conv_rhs => rw [hv]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  rfl

/-- Property. The velocity of a closed curve in a level surface of a smooth function is tangent
to the surface: the frame coordinates `V` of the velocity and `N` of the differential of the
function satisfy `V₁ N₁ + V₂ N₂ + V₃ N₃ = 0`. -/
theorem sum_frameVelocity_mul_frameGradient
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {f : M → ℝ}
    {c : Circle → M} {a : ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) (h0 : ∀ z, f (c z) = a) (τ : ℝ) :
    ∑ i, frameVelocity F c τ i * frameGradient F f (c (Circle.exp τ)) i = 0 := by
  rw [sum_mul_frameGradient]
  unfold frameVelocity
  rw [LinearEquiv.apply_symm_apply]
  have hcomp : (f ∘ fun s : ℝ => c (Circle.exp s)) = fun _ => a := funext fun s => h0 _
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) τ
    (g := f) (f := fun s : ℝ => c (Circle.exp s))
    (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_const] at h1
  have h2 := congrArg (fun L => L (1 : ℝ)) h1
  exact h2.symm

end Tangent

section Code

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*}
  {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}

/-- Property. The frame field of a framed Heegaard diagram is a framing for the orientation of
the manifold. -/
theorem IsFramedHeegaardCode.isFraming
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) : Manifold.IsFraming o F :=
  h.1

/-- Property. Forgetting the numbers of a framed Heegaard diagram leaves a code of the
Heegaard diagram, for some signs of the crossings: the conditions which
`Kuperberg.IsFramedHeegaardCode` puts on the positions of the crossings are those of
`Manifold3.IsHeegaardCode`. -/
theorem IsFramedHeegaardCode.exists_isHeegaardCode
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ ε : X → ℤˣ, Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2)
      (fun j => (upper j).2) ε :=
  exists_isHeegaardCode_of_isFramedHeegaardCode h

/-- Property. The first integers of the crossings of a framed Heegaard diagram give their
signs: the lists of the circles form a code of the Heegaard diagram
(`Manifold3.IsHeegaardCode`) in which the crossing `x` has the sign `-1` when `n x` is even and
the sign `1` when `n x` is odd. So the signed code which Kuperberg's rule for involutory Hopf
algebras reads from a Heegaard diagram is determined by the numbers of the framed diagram. -/
theorem IsFramedHeegaardCode.isHeegaardCode
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2) (fun j => (upper j).2)
      (fun x => if Even (n x) then -1 else 1) :=
  isHeegaardCode_of_isFramedHeegaardCode h

/-- Property. In a framed Heegaard diagram every crossing lies exactly once on the lower
circles and exactly once on the upper circles. -/
theorem IsFramedHeegaardCode.count_eq_one [DecidableEq X]
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (x : X) :
    (List.ofFn fun i => (lower i).2).flatten.count x = 1 ∧
      (List.ofFn fun j => (upper j).2).flatten.count x = 1 := by
  obtain ⟨ε, hε⟩ := h.exists_isHeegaardCode
  exact ⟨hε.count_lower x, hε.count_upper x⟩

/-- Property. A framed Heegaard diagram of genus zero has no crossings. -/
theorem IsFramedHeegaardCode.isEmpty_of_genus_zero {α β : Fin 0 → Circle → M}
    {lower upper : Fin 0 → ℝ × List X}
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) : IsEmpty X := by
  obtain ⟨ε, hε⟩ := h.exists_isHeegaardCode
  exact hε.isEmpty_of_genus_zero

/-- Property. A manifold with a framed Heegaard diagram is compact. -/
theorem IsFramedHeegaardCode.compactSpace
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) : CompactSpace M := by
  obtain ⟨ε, hε⟩ := h.exists_isHeegaardCode
  exact hε.compactSpace

/-- Property. A manifold with a framed Heegaard diagram is connected. -/
theorem IsFramedHeegaardCode.connectedSpace
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) : ConnectedSpace M := by
  obtain ⟨ε, hε⟩ := h.exists_isHeegaardCode
  exact hε.1.isHeegaardSplitting.connectedSpace

/-- Property. In a framed Heegaard diagram the two handlebodies are the two sides of a smooth
function; along every lower circle the framing has a rotation and a twist with the sign `-1`
and the number of the circle is its total rotation; along every upper circle the sign is `1`
and the number is again the total rotation. -/
theorem IsFramedHeegaardCode.exists_isCircleRotation
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
      (∀ i, ∃ (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ), IsCircleRotation F f (α i) (-1) ϑ ψ (lower i).1 ψ₀) ∧
      ∀ j, ∃ (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ), IsCircleRotation F f (β j) 1 ϑ ψ (upper j).1 ψ₀ := by
  obtain ⟨-, -, f, -, h1, h2, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -⟩ := h
  exact ⟨f, h1, h2, fun i => ⟨ϑl i, ψl i, ψl₀ i, (hl i).1⟩,
    fun j => ⟨ϑu j, ψu j, ψu₀ j, (hu j).1⟩⟩

/-- Property. In a framed Heegaard diagram the total rotation of every circle is a
half-integer: twice the number of a lower or of an upper circle is an odd integer. So the
indices `θ(c)` and `-θ(c)` of the twisted integrals of Kuperberg's rule are half-integers. -/
theorem IsFramedHeegaardCode.exists_odd_two_mul
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    (∀ i, ∃ k : ℤ, Odd k ∧ 2 * (lower i).1 = k) ∧ ∀ j, ∃ k : ℤ, Odd k ∧ 2 * (upper j).1 = k := by
  obtain ⟨-, -, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -⟩ := h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨-, ⟨m, hm⟩, -⟩ := hl i
    exact ⟨2 * m + 1, odd_two_mul_add_one m, by rw [hm]; push_cast; ring⟩
  · obtain ⟨-, ⟨m, hm⟩, -⟩ := hu j
    exact ⟨2 * m + 1, odd_two_mul_add_one m, by rw [hm]; push_cast; ring⟩

/-- Property. In a framed Heegaard diagram, at the base point of a lower circle the first
vector of the frame is normal to the Heegaard surface and the function decreases along it: it
points into the lower handlebody. At the base point of an upper circle the function increases
along it. -/
theorem IsFramedHeegaardCode.exists_base_point
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
      (∀ i, IsCombingZero F f (α i 1) ∧ frameGradient F f (α i 1) 0 < 0) ∧
      ∀ j, IsCombingZero F f (β j 1) ∧ 0 < frameGradient F f (β j 1) 0 := by
  obtain ⟨-, -, f, -, h1, h2, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -⟩ := h
  refine ⟨f, h1, h2, fun i => ?_, fun j => ?_⟩
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, e1, e2, e3⟩, -⟩ := hl i
    exact ⟨⟨e1, e2⟩, by linarith⟩
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, e1, e2, e3⟩, -⟩ := hu j
    exact ⟨⟨e1, e2⟩, by linarith⟩

/-- Property. In a framed Heegaard diagram the two handlebodies are the two sides of a function
for which every lower circle, with its number, satisfies the conditions on a lower circle, and
every upper circle those on an upper circle: each has a rotation, a twist, and a base chart at
its base point. -/
theorem IsFramedHeegaardCode.exists_isLowerCircle_isUpperCircle
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ (f : M → ℝ) (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ) (ψl₀ ψu₀ : Fin g → ℝ),
      H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
      (∀ i, IsLowerCircle o F f (α i) (lower i).1 (ϑl i) (ψl i) (ψl₀ i)) ∧
      ∀ j, IsUpperCircle o F f (β j) (upper j).1 (ϑu j) (ψu j) (ψu₀ j) := by
  obtain ⟨-, -, f, -, h1, h2, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -⟩ := h
  exact ⟨f, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, h1, h2, hl, hu⟩

omit [T2Space M] in
/-- Property. Along a lower circle with the total rotation `θ` the rotation ends at `θ`, and
the twist, which starts at `ψ₀`, ends at `ψ₀ - θ`: along a lower circle the twist changes by the
opposite of the total rotation. -/
theorem IsLowerCircle.tendsto {f : M → ℝ} {c : Circle → M} {θ : ℝ}
    {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ} (hc : IsLowerCircle o F f c θ ϑ ψ ψ₀) :
    Tendsto ϑ (𝓝[<] (2 * π)) (𝓝 θ) ∧ Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀) ∧
      Tendsto ψ (𝓝[<] (2 * π)) (𝓝 (ψ₀ - θ)) := by
  obtain ⟨hθ, -⟩ := hc
  have e' : ψ₀ - θ = ψ₀ + -1 * θ := by ring
  rw [e']
  exact ⟨hθ.2.2.2.2.2.1, hθ.2.2.2.2.2.2.1, hθ.2.2.2.2.2.2.2.1⟩

omit [T2Space M] in
/-- Property. Along an upper circle with the total rotation `θ` the rotation ends at `θ`, and
the twist, which starts at `ψ₀`, ends at `ψ₀ + θ`: along an upper circle the twist changes by
the total rotation. -/
theorem IsUpperCircle.tendsto {f : M → ℝ} {c : Circle → M} {θ : ℝ}
    {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ} (hc : IsUpperCircle o F f c θ ϑ ψ ψ₀) :
    Tendsto ϑ (𝓝[<] (2 * π)) (𝓝 θ) ∧ Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀) ∧
      Tendsto ψ (𝓝[<] (2 * π)) (𝓝 (ψ₀ + θ)) := by
  obtain ⟨hθ, -⟩ := hc
  have e' : ψ₀ + θ = ψ₀ + 1 * θ := by ring
  rw [e']
  exact ⟨hθ.2.2.2.2.2.1, hθ.2.2.2.2.2.2.1, hθ.2.2.2.2.2.2.2.1⟩

/-- Property. In a framed Heegaard diagram every crossing is a common point of a lower and of
an upper circle, away from their base points, where the two circles are perpendicular in frame
coordinates; it lies in the lists of these two circles. -/
theorem IsFramedHeegaardCode.exists_crossing
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (x : X) :
    ∃ (i j : Fin g) (s u : ℝ), s ∈ Ioo 0 (2 * π) ∧ u ∈ Ioo 0 (2 * π) ∧
      α i (Circle.exp s) = β j (Circle.exp u) ∧ x ∈ (lower i).2 ∧ x ∈ (upper j).2 ∧
      inner ℝ (frameVelocity F (α i) s) (frameVelocity F (β j) u) = 0 := by
  obtain ⟨-, -, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, -, -,
    ⟨ε, i, j, s, u, hx, -, -, hlow, hup⟩, -⟩ := h
  obtain ⟨⟨p, ⟨hs, hp⟩, ⟨hu, hp'⟩⟩, -, hperp, -⟩ := hx x
  exact ⟨i x, j x, s x, u x, hs, hu, hp.trans hp'.symm, ((hlow (i x)).2 x).2 rfl,
    ((hup (j x)).2 x).2 rfl, hperp⟩

/-- Property. In a framed Heegaard diagram no base point is a crossing: the base point of a
lower circle lies on no upper circle, and the base point of an upper circle on no lower
circle. -/
theorem IsFramedHeegaardCode.base_point_ne
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (i₀ j₀ : Fin g) (z : Circle) :
    α i₀ 1 ≠ β j₀ z ∧ β j₀ 1 ≠ α i₀ z := by
  obtain ⟨ε, hε⟩ := h.exists_isHeegaardCode
  exact ⟨hε.lower_base_ne i₀ j₀ z, hε.symm.lower_base_ne j₀ i₀ z⟩

/-- Property. In a framed Heegaard diagram every crossing is recorded: a lower circle and an
upper circle which meet have a common label in their lists. -/
theorem IsFramedHeegaardCode.exists_mem_of_eq
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {i₀ j₀ : Fin g} {z w : Circle}
    (hzw : α i₀ z = β j₀ w) : ∃ x, x ∈ (lower i₀).2 ∧ x ∈ (upper j₀).2 := by
  obtain ⟨-, hd, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, -, -,
    ⟨ε, i, j, s, u, hx, -, hsurj, hlow, hup⟩, -⟩ := h
  obtain ⟨x, hx'⟩ := hsurj i₀ j₀ z w hzw
  have hi : i x = i₀ := by
    by_contra hne
    exact Set.disjoint_left.1 (hd.lower_disjoint hne) (mem_range_self (Circle.exp (s x)))
      ⟨z, hx'.symm⟩
  have hj : j x = j₀ := by
    by_contra hne
    refine Set.disjoint_left.1 (hd.upper_disjoint hne) (mem_range_self (Circle.exp (u x)))
      ⟨w, ?_⟩
    rw [← hzw, ← hx']
    exact (hx x).2.1.eq
  exact ⟨x, ((hlow i₀).2 x).2 hi, ((hup j₀).2 x).2 hj⟩

/-- Property. In a framed Heegaard diagram the parity of the first integer of a crossing tells
to which side the lower circle crosses the upper one. With `W` and `V` the velocities of the
upper and of the lower circle at the crossing and `N` the differential of the function, in
frame coordinates, the determinant with the rows `W`, `V`, `N` is positive when `n x` is even
and negative when `n x` is odd. So for even `n x` the tangent of the upper circle, the tangent
of the lower circle and a normal pointing into the upper handlebody form a positive frame. -/
theorem IsFramedHeegaardCode.neg_one_zpow_mul_det_pos
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (x : X) :
    ∃ (f : M → ℝ) (i j : Fin g) (s u : ℝ), H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
      x ∈ (lower i).2 ∧ x ∈ (upper j).2 ∧ s ∈ Ioo 0 (2 * π) ∧ u ∈ Ioo 0 (2 * π) ∧
      α i (Circle.exp s) = β j (Circle.exp u) ∧
      0 < (-1 : ℝ) ^ n x * Matrix.det
        !![frameVelocity F (β j) u 0, frameVelocity F (β j) u 1, frameVelocity F (β j) u 2;
          frameVelocity F (α i) s 0, frameVelocity F (α i) s 1, frameVelocity F (α i) s 2;
          frameGradient F f (α i (Circle.exp s)) 0, frameGradient F f (α i (Circle.exp s)) 1,
            frameGradient F f (α i (Circle.exp s)) 2] := by
  obtain ⟨-, hd, f, hf, h1, h2, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, -, -, hlow, hup⟩, -⟩ := h
  obtain ⟨⟨p, ⟨hs, hp⟩, ⟨hu', hp'⟩⟩, -, -, hcount⟩ := hx x
  have hpp : α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (u x)) := hp.trans hp'.symm
  refine ⟨f, i x, j x, s x, u x, h1, h2, ((hlow (i x)).2 x).2 rfl, ((hup (j x)).2 x).2 rfl, hs,
    hu', hpp, ?_⟩
  obtain ⟨hθl, -⟩ := hl (i x)
  obtain ⟨hθu, -⟩ := hu (j x)
  have al := (hθl.2.2.2.1 (s x) hs).1
  have au := (hθu.2.2.2.1 (u x) hu').1
  rw [← hpp] at au
  have hsurf : ∀ q ∈ H₁ ∩ H₂, f q = 0 := by
    intro q hq
    rw [h1, h2] at hq
    exact le_antisymm hq.1 hq.2
  have tl := sum_frameVelocity_mul_frameGradient (F := F) hf hθl.1
    (fun z => hsurf _ (hd.lower_subset (i x) (mem_range_self z))) (s x)
  have tu := sum_frameVelocity_mul_frameGradient (F := F) hf hθu.1
    (fun z => hsurf _ (hd.upper_subset (j x) (mem_range_self z))) (u x)
  rw [← hpp] at tu
  rw [Fin.sum_univ_three] at tl tu
  have key := IsAngle.neg_one_zpow_mul_pos al au hcount.1
  rw [Fin.sum_univ_three] at key
  set V := frameVelocity F (α (i x)) (s x)
  set W := frameVelocity F (β (j x)) (u x)
  set N := frameGradient F f (α (i x) (Circle.exp (s x)))
  have hdet : Matrix.det !![W 0, W 1, W 2; V 0, V 1, V 2; N 0, N 1, N 2] =
      W 0 * V 1 * N 2 - W 0 * V 2 * N 1 - W 1 * V 0 * N 2 + W 1 * V 2 * N 0 +
        W 2 * V 0 * N 1 - W 2 * V 1 * N 0 := by
    rw [Matrix.det_fin_three]
    rfl
  rw [hdet]
  set r := Real.sqrt (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := Real.mul_self_sqrt (by positivity)
  set c := (-1 : ℝ) ^ n x
  have hE : 0 < r * (c * (W 0 * (V 1 * N 2 - V 2 * N 1) - V 0 * (W 1 * N 2 - W 2 * N 1))) := by
    have e : r * (c * (W 0 * (V 1 * N 2 - V 2 * N 1) - V 0 * (W 1 * N 2 - W 2 * N 1))) =
        c * (W 0 * r * (V 1 * N 2 - V 2 * N 1) - V 0 * r * (W 1 * N 2 - W 2 * N 1)) := by ring
    rw [e]
    exact key
  have hrpos : 0 < r := by
    rcases hr0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hE
      exact absurd hE (lt_irrefl _)
    · exact h0
  have hE' : 0 < c * (W 0 * (V 1 * N 2 - V 2 * N 1) - V 0 * (W 1 * N 2 - W 2 * N 1)) :=
    (mul_pos_iff_of_pos_left hrpos).1 hE
  have hid : (N 1 ^ 2 + N 2 ^ 2) *
      (c * (W 0 * V 1 * N 2 - W 0 * V 2 * N 1 - W 1 * V 0 * N 2 + W 1 * V 2 * N 0 +
        W 2 * V 0 * N 1 - W 2 * V 1 * N 0)) =
      (r * r) * (c * (W 0 * (V 1 * N 2 - V 2 * N 1) - V 0 * (W 1 * N 2 - W 2 * N 1))) := by
    rw [hrr]
    linear_combination (-(c * N 0 * (V 1 * N 2 - V 2 * N 1))) * tu +
      (c * N 0 * (W 1 * N 2 - W 2 * N 1)) * tl
  have hpos : 0 < (N 1 ^ 2 + N 2 ^ 2) *
      (c * (W 0 * V 1 * N 2 - W 0 * V 2 * N 1 - W 1 * V 0 * N 2 + W 1 * V 2 * N 0 +
        W 2 * V 0 * N 1 - W 2 * V 1 * N 0)) := by
    rw [hid]
    exact mul_pos (mul_pos hrpos hrpos) hE'
  have hN : 0 ≤ N 1 ^ 2 + N 2 ^ 2 := by positivity
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at hpos
    exact absurd hpos (lt_irrefl _)
  · exact (mul_pos_iff_of_pos_left h0).1 hpos

/-- Property. In a framed Heegaard diagram a chart whose closed unit disc misses all circles
shows the zero of index `2` of the combing of the diagram, and every zero of the projection of
the first vector of the frame to the Heegaard surface is the base point of a lower circle, the
base point of an upper circle, or a point of this disc. -/
theorem IsFramedHeegaardCode.exists_isIndexTwoChart
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ (f : M → ℝ) (χ : EuclideanSpace ℝ (Fin 3) → M), H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
      IsIndexTwoChart o F f χ ∧
      (∀ v ∈ unitDisc, ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z) ∧
      ∀ p, f p = 0 → IsCombingZero F f p →
        (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' unitDisc := by
  obtain ⟨-, -, f, -, h1, h2, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, -, -, -, χ, hχ, hoff, hzero⟩ := h
  exact ⟨f, χ, h1, h2, hχ, hoff, hzero⟩

/-- Choice proved harmless. In a framed Heegaard diagram the field inside the disc of the zero of
index `2` is a choice on which nothing depends: for the frame field of the diagram, any function
`f` and any chart `χ`, the chart shows the zero of index `2` exactly when it straightens the
surface `f = 0`, the projection of the first vector of the frame has index `2` around its unit
circle and the disc holds a pair of zeros of opposite types. A field as in
`Kuperberg.IsIndexTwoChart` then always exists, the radial continuation of the boundary values;
it names the single singularity of the combing of the diagram. -/
theorem IsFramedHeegaardCode.isIndexTwoChart_iff
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {f : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} :
    IsIndexTwoChart o F f χ ↔
      IsSurfaceChart o f χ ∧ HasCombingIndex F χ 2 ∧ IsOppositePair o F f χ :=
  Kuperberg.isIndexTwoChart_iff h.1

/-- Non-example. The frame field of a framed Heegaard diagram gives no framed Heegaard diagram
for the reversed orientation of the manifold, whatever the circles and the integers: it is
not a framing for it. -/
theorem IsFramedHeegaardCode.not_neg
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {H₁' H₂' : Set M}
    {α' β' : Fin g → Circle → M} {lower' upper' : Fin g → ℝ × List X} {n' t' : X → ℤ} :
    ¬ IsFramedHeegaardCode (-o) F H₁' H₂' α' β' lower' upper' n' t' := by
  intro h'
  have := h.connectedSpace
  exact h.isFraming.not_neg h'.isFraming

/-- Non-example. The empty manifold has no framed Heegaard diagram. -/
theorem not_isFramedHeegaardCode_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (lower upper : Fin g → ℝ × List X) (n t : X → ℤ) :
    ¬ IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t := by
  intro h
  have := h.connectedSpace
  exact not_isEmpty_of_nonempty M ‹_›

/-- Non-example. The Euclidean space of dimension three is not compact, so it has no framed
Heegaard diagram. -/
theorem not_isFramedHeegaardCode_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (F : (p : EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (H₁ H₂ : Set (EuclideanSpace ℝ (Fin 3))) (α β : Fin g → Circle → EuclideanSpace ℝ (Fin 3))
    (lower upper : Fin g → ℝ × List X) (n t : X → ℤ) :
    ¬ IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t := by
  intro h
  have := h.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

omit [ChartedSpace H M] in
/-- Property. Renumbering the lower and the upper circles of a Heegaard diagram by permutations
gives a Heegaard diagram. -/
theorem isHeegaardDiagram_reindex (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β)
    (σ τ : Equiv.Perm (Fin g)) : Manifold3.IsHeegaardDiagram g H₁ H₂ (α ∘ σ) (β ∘ τ) where
  isHeegaardSplitting := h.isHeegaardSplitting
  lower_isEmbedding i := h.lower_isEmbedding (σ i)
  upper_isEmbedding j := h.upper_isEmbedding (τ j)
  lower_subset i := h.lower_subset (σ i)
  upper_subset j := h.upper_subset (τ j)
  lower_disjoint _ _ hne := h.lower_disjoint (σ.injective.ne hne)
  upper_disjoint _ _ hne := h.upper_disjoint (τ.injective.ne hne)
  lower_bounds i := h.lower_bounds (σ i)
  upper_bounds j := h.upper_bounds (τ j)
  lower_connected := by
    have e : (⋃ i, range ((α ∘ σ) i)) = ⋃ i, range (α i) :=
      σ.surjective.iUnion_comp fun i => range (α i)
    rw [e]
    exact h.lower_connected
  upper_connected := by
    have e : (⋃ j, range ((β ∘ τ) j)) = ⋃ j, range (β j) :=
      τ.surjective.iUnion_comp fun j => range (β j)
    rw [e]
    exact h.upper_connected

/-- Property. The order of the circles carries no information: renumbering the lower circles by
a permutation `σ` and the upper circles by a permutation `τ` turns a framed Heegaard diagram
with its numbers into a framed Heegaard diagram with the same numbers, renumbered in the same
way. The integers of the crossings do not change. -/
theorem IsFramedHeegaardCode.reindex
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (σ τ : Equiv.Perm (Fin g)) :
    IsFramedHeegaardCode o F H₁ H₂ (α ∘ σ) (β ∘ τ) (lower ∘ σ) (upper ∘ τ) n t := by
  obtain ⟨hF, hd, f, hf, h1, h2, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hup⟩, χ, hχ, hoff, hzero⟩ := h
  refine ⟨hF, isHeegaardDiagram_reindex hd σ τ, f, hf, h1, h2, hreg, ϑl ∘ σ, ψl ∘ σ, ϑu ∘ τ,
    ψu ∘ τ, ψl₀ ∘ σ, ψu₀ ∘ τ, fun i₀ => hl (σ i₀), fun j₀ => hu (τ j₀),
    ⟨ε, σ.symm ∘ i, τ.symm ∘ j, s, u, fun x => ?_, fun x y => ?_, fun i₀ j₀ a b hab => ?_,
      fun i₀ => ⟨(hlow (σ i₀)).1, fun x => ?_⟩, fun j₀ => ⟨(hup (τ j₀)).1, fun x => ?_⟩⟩,
    χ, hχ, fun v hv i₀ z => ⟨(hoff v hv (σ i₀) z).1, (hoff v hv (τ i₀) z).2⟩,
    fun p hp hz => ?_⟩
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hx x
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hinj x y
  · obtain ⟨x, hx'⟩ := hall (σ i₀) (τ j₀) a b hab
    refine ⟨x, ?_⟩
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hx'
  · rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq]
    exact (hlow (σ i₀)).2 x
  · rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq]
    exact (hup (τ j₀)).2 x
  · rcases hzero p hp hz with ⟨i₀, hi⟩ | ⟨j₀, hj⟩ | hd
    · exact Or.inl ⟨σ.symm i₀, by rw [Function.comp_apply, Equiv.apply_symm_apply]; exact hi⟩
    · exact Or.inr (Or.inl ⟨τ.symm j₀, by
        rw [Function.comp_apply, Equiv.apply_symm_apply]; exact hj⟩)
    · exact Or.inr (Or.inr hd)

omit [IsManifold I ∞ M] [T2Space M] in
/-- Two frame fields with the same value at the point `p` give the same frame coordinates to
the differential of a function at `p`. -/
theorem frameGradient_congr {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {p : M} (hp : F' p = F p) (f : M → ℝ) (i : Fin 3) :
    frameGradient F' f p i = frameGradient F f p i := by
  unfold frameGradient
  rw [hp]

omit [IsManifold I ∞ M] [T2Space M] in
/-- Two frame fields with the same value at a point of a closed curve give the same frame
coordinates to the velocity of the curve there. -/
theorem frameVelocity_congr {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {c : Circle → M} {τ : ℝ} (hc : F' (c (Circle.exp τ)) = F (c (Circle.exp τ))) :
    frameVelocity F' c τ = frameVelocity F c τ := by
  unfold frameVelocity
  rw [hc]

omit [IsManifold I ∞ M] [T2Space M] in
/-- Property. The rotation and the twist along a circle depend on the frame field only through
its values at the points of the circle. -/
theorem IsCircleRotation.congr
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {f : M → ℝ}
    {c : Circle → M} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ} (h : IsCircleRotation F f c σ ϑ ψ θ ψ₀)
    (hc : ∀ z, F' (c z) = F (c z)) : IsCircleRotation F' f c σ ϑ ψ θ ψ₀ := by
  have hv : ∀ τ, frameVelocity F' c τ = frameVelocity F c τ := fun τ =>
    frameVelocity_congr (hc _)
  have hg : ∀ z i, frameGradient F' f (c z) i = frameGradient F f (c z) i := fun z i =>
    frameGradient_congr (hc z) f i
  unfold IsCircleRotation
  simp only [hv, hg]
  exact h

omit [IsManifold I ∞ M] [T2Space M] in
/-- Property. The index of the combing around the unit circle of a chart depends on the frame
field only through its values on the plane of the first two coordinates of the chart. -/
theorem HasCombingIndex.congr
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {χ : EuclideanSpace ℝ (Fin 3) → M} {w : ℤ} (h : HasCombingIndex F χ w)
    (hχ : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → F' (χ v) = F (χ v)) :
    HasCombingIndex F' χ w := by
  obtain ⟨a, ha, hper, hang⟩ := h
  refine ⟨a, ha, hper, fun s => ?_⟩
  rw [hχ !₂[Real.cos s, Real.sin s, 0] (by simp)]
  exact hang s

omit [T2Space M] in
/-- A chart which straightens the surface `f = 0` sends the plane of the first two coordinates
into the surface. -/
theorem IsSurfaceChart.apply_eq_zero {f : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsSurfaceChart o f χ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) : f (χ v) = 0 :=
  sign_eq_zero_iff.1 (by rw [h.2.2.2 v, hv, sign_zero])

omit [T2Space M] in
/-- Property. A chart of a zero, of any index, depends on the frame field only through its
values on the surface. -/
theorem IsZeroChart.congr {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {f : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M} {w : ℤ} (h : IsZeroChart o F f χ w)
    (hs : ∀ p, f p = 0 → F' p = F p) : IsZeroChart o F' f χ w := by
  obtain ⟨hχ, hz, hidx⟩ := h
  refine ⟨hχ, fun v hv hzero => hz v hv ?_, hidx.congr fun v hv => hs _ (hχ.apply_eq_zero hv)⟩
  have e := hs _ (hχ.apply_eq_zero hv.1)
  exact ⟨(frameGradient_congr e f 1).symm.trans hzero.1,
    (frameGradient_congr e f 2).symm.trans hzero.2⟩

omit [T2Space M] in
/-- Property. A base chart depends on the frame field only through its values on the
surface. -/
theorem IsBaseChart.congr {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {f : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M} (h : IsBaseChart o F f χ)
    (hs : ∀ p, f p = 0 → F' p = F p) : IsBaseChart o F' f χ :=
  IsZeroChart.congr h hs

omit [T2Space M] in
/-- Property. The chart of the zero of index `2` depends on the frame field only through its
values on the surface. -/
theorem IsIndexTwoChart.congr {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {f : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M} (h : IsIndexTwoChart o F f χ)
    (hs : ∀ p, f p = 0 → F' p = F p) : IsIndexTwoChart o F' f χ := by
  obtain ⟨hχ, ⟨comb, hc1, hc2, hc3⟩, hidx, χu, χl, hu, hl, hup, hdown, heq⟩ := h
  have hχ0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → F' (χ v) = F (χ v) := fun v hv =>
    hs _ (hχ.apply_eq_zero hv)
  have hz : ∀ p, f p = 0 → (IsCombingZero F' f p ↔ IsCombingZero F f p) := fun p hp => by
    unfold IsCombingZero
    rw [frameGradient_congr (hs p hp) f 1, frameGradient_congr (hs p hp) f 2]
  refine ⟨hχ, ⟨comb, hc1, hc2, fun s => ?_⟩, hidx.congr hχ0, χu, χl, hu.congr hs, hl.congr hs,
    by rwa [frameGradient_congr (hs _ (hu.1.apply_eq_zero rfl)) f 0],
    by rwa [frameGradient_congr (hs _ (hl.1.apply_eq_zero rfl)) f 0], ?_⟩
  · rw [hχ0 !₂[Real.cos s, Real.sin s, 0] (by simp)]
    exact hc3 s
  · rw [← heq]
    ext p
    constructor <;> rintro ⟨⟨v, hv, rfl⟩, hp⟩ <;> refine ⟨⟨v, hv, rfl⟩, ?_⟩
    · exact (hz _ (hχ.apply_eq_zero hv.1)).1 hp
    · exact (hz _ (hχ.apply_eq_zero hv.1)).2 hp

/-- Property. A framed Heegaard diagram reads the frame field on the Heegaard surface only: a
framing `F'` of the manifold which agrees with `F` at every point of `H₁ ∩ H₂` gives the same
numbers to the diagram. So the numbers do not tell apart framings of the manifold which
differ inside the handlebodies only, whatever their homotopy classes: the relation is between
the numbers and the framing of the diagram, the restriction of the frame field to the
surface. -/
theorem IsFramedHeegaardCode.congr_of_eqOn
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF' : Manifold.IsFraming o F') (hFF' : ∀ p ∈ H₁ ∩ H₂, F' p = F p) :
    IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t := by
  obtain ⟨-, hd, f, hf, h1, h2, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hup⟩, χ, hχ, hoff, hzero⟩ := h
  have hs : ∀ p, f p = 0 → F' p = F p := fun p hp =>
    hFF' p ⟨by rw [h1]; exact le_of_eq hp, by rw [h2]; exact le_of_eq hp.symm⟩
  have hα : ∀ i₀ z, F' (α i₀ z) = F (α i₀ z) := fun i₀ z =>
    hFF' _ (hd.lower_subset i₀ (mem_range_self z))
  have hβ : ∀ j₀ z, F' (β j₀ z) = F (β j₀ z) := fun j₀ z =>
    hFF' _ (hd.upper_subset j₀ (mem_range_self z))
  refine ⟨hF', hd, f, hf, h1, h2, fun p hp => ?_, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀,
    fun i₀ => ?_, fun j₀ => ?_, ⟨ε, i, j, s, u, fun x => ?_, hinj, hall, hlow, hup⟩, χ,
    hχ.congr hs, hoff, fun p hp hz => hzero p hp ?_⟩
  · obtain ⟨k, hk⟩ := hreg p hp
    exact ⟨k, by rwa [frameGradient_congr (hs p hp)]⟩
  · obtain ⟨hθ, hm, χ₀, hχ₀, hc⟩ := hl i₀
    exact ⟨hθ.congr (hα i₀), hm, χ₀, hχ₀.congr hs, hc⟩
  · obtain ⟨hθ, hm, χ₀, hχ₀, hc⟩ := hu j₀
    exact ⟨hθ.congr (hβ j₀), hm, χ₀, hχ₀.congr hs, hc⟩
  · obtain ⟨hp, hcross, hperp, hcount⟩ := hx x
    refine ⟨hp, hcross, ?_, hcount⟩
    rw [frameVelocity_congr (hα _ _), frameVelocity_congr (hβ _ _)]
    exact hperp
  · have e := hs p hp
    exact ⟨(frameGradient_congr e f 1).symm.trans hz.1,
      (frameGradient_congr e f 2).symm.trans hz.2⟩

end Code

section Rotation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {c : Circle → M}
  {θ : ℝ} {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ}

omit [IsManifold I ∞ M] in
/-- Property. The rotation and the twist along a circle are determined: the rotation and the
total rotation by the circle, the frame field and the direction of the differential of the
function along the circle; the twist up to one integer for the whole circle. Here `f` and `f'`
are two functions whose differentials are positively proportional at the points of the
circle, as they are for two functions with the same two sides. -/
theorem IsCircleRotation.unique {f f' : M → ℝ} {σ σ' : ℝ} {ϑ' ψ' : ℝ → ℝ} {θ' ψ₀' : ℝ}
    (hc : IsCircleRotation F f c σ ϑ ψ θ ψ₀) (hc' : IsCircleRotation F f' c σ' ϑ' ψ' θ' ψ₀')
    (hff' : ∀ z, ∃ r : ℝ, 0 < r ∧
      ∀ i, frameGradient F f' (c z) i = r * frameGradient F f (c z) i) :
    θ' = θ ∧ (∀ τ ∈ Ioo 0 (2 * π), ϑ' τ = ϑ τ) ∧
      ∃ k : ℤ, ψ₀' = ψ₀ + k ∧ ∀ τ ∈ Ioo 0 (2 * π), ψ' τ = ψ τ + k := by
  obtain ⟨-, hϑ, hψ, hang, hϑ0, hϑ1, hψ0, -⟩ := hc
  obtain ⟨-, hϑ', hψ', hang', hϑ0', hϑ1', hψ0', -⟩ := hc'
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hπmem : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  -- the angles for `f'` are angles of the vectors for `f`
  have hang'' : ∀ τ ∈ Ioo 0 (2 * π),
      IsAngle
        (frameVelocity F c τ 0 * Real.sqrt (∑ i, frameGradient F f (c (Circle.exp τ)) i ^ 2))
        (frameVelocity F c τ 1 * frameGradient F f (c (Circle.exp τ)) 2 -
          frameVelocity F c τ 2 * frameGradient F f (c (Circle.exp τ)) 1) (ϑ' τ) ∧
      IsAngle (frameGradient F f (c (Circle.exp τ)) 1) (frameGradient F f (c (Circle.exp τ)) 2)
        (ψ' τ) := by
    intro τ hτ
    obtain ⟨r, hr, hN⟩ := hff' (Circle.exp τ)
    obtain ⟨a1, a2⟩ := hang' τ hτ
    simp only [hN] at a1 a2
    have hsq : Real.sqrt (∑ i, (r * frameGradient F f (c (Circle.exp τ)) i) ^ 2) =
        r * Real.sqrt (∑ i, frameGradient F f (c (Circle.exp τ)) i ^ 2) := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [hsq] at a1
    have b1 := a1.smul_pos (inv_pos.2 hr)
    have b2 := a2.smul_pos (inv_pos.2 hr)
    have hr' : r ≠ 0 := hr.ne'
    refine ⟨?_, ?_⟩
    · convert b1 using 1 <;> field_simp
    · convert b2 using 1 <;> field_simp
  -- the differences of the two rotations and of the two twists are constant integers
  have hdϑ : ∀ τ ∈ Ioo 0 (2 * π), ϑ' τ - ϑ τ = ϑ' π - ϑ π := fun τ hτ =>
    eq_of_continuousOn_of_forall_exists_intCast (hϑ'.sub hϑ)
      (fun s hs => (hang'' s hs).1.exists_sub_eq_intCast (hang s hs).1) hτ hπmem
  have hdψ : ∀ τ ∈ Ioo 0 (2 * π), ψ' τ - ψ τ = ψ' π - ψ π := fun τ hτ =>
    eq_of_continuousOn_of_forall_exists_intCast (hψ'.sub hψ)
      (fun s hs => (hang'' s hs).2.exists_sub_eq_intCast (hang s hs).2) hτ hπmem
  have hmem0 : Ioo 0 (2 * π) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hπ
  have hmem1 : Ioo 0 (2 * π) ∈ 𝓝[<] (2 * π) := Ioo_mem_nhdsLT hπ
  -- the rotations agree: both start at `0`
  have e0 : ϑ' π - ϑ π = 0 := by
    have t1 : Tendsto (fun τ => ϑ' τ - ϑ τ) (𝓝[>] 0) (𝓝 (0 - 0)) := hϑ0'.sub hϑ0
    have t2 : Tendsto (fun τ => ϑ' τ - ϑ τ) (𝓝[>] 0) (𝓝 (ϑ' π - ϑ π)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hmem0] with τ hτ using (hdϑ τ hτ).symm)
    rw [sub_zero] at t1
    exact tendsto_nhds_unique t2 t1
  have hϑeq : ∀ τ ∈ Ioo 0 (2 * π), ϑ' τ = ϑ τ := fun τ hτ => by
    have := hdϑ τ hτ
    linarith
  have hθ : θ' = θ := by
    have t1 : Tendsto ϑ (𝓝[<] (2 * π)) (𝓝 θ') :=
      hϑ1'.congr' (by filter_upwards [hmem1] with τ hτ using hϑeq τ hτ)
    exact tendsto_nhds_unique t1 hϑ1
  obtain ⟨k, hk⟩ := (hang'' π hπmem).2.exists_sub_eq_intCast (hang π hπmem).2
  refine ⟨hθ, hϑeq, k, ?_, fun τ hτ => ?_⟩
  · have t1 : Tendsto (fun τ => ψ' τ - ψ τ) (𝓝[>] 0) (𝓝 (ψ₀' - ψ₀)) := hψ0'.sub hψ0
    have t2 : Tendsto (fun τ => ψ' τ - ψ τ) (𝓝[>] 0) (𝓝 (ψ' π - ψ π)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hmem0] with τ hτ using (hdψ τ hτ).symm)
    have := tendsto_nhds_unique t1 t2
    linarith
  · have := hdψ τ hτ
    linarith

/-- Property (exchanging the two handlebodies). The conditions on a circle and on its base
point do not prefer one handlebody: an upper circle with the total rotation `θ` for the
function `f` is a lower circle with the total rotation `-θ` for the function `-f`, with the
opposite rotation, since the surface is now seen from the other side, and the twist moved by a
half turn, as soon as the new twist at the base point is not an integer. A base chart at its
base point, taken after the map `(v₀, v₁, v₂) ↦ (v₁, v₀, -v₂)` of `ℝ³`, which preserves
orientation and exchanges the two half spaces, is a base chart for `-f`: the zero of the
combing keeps its index `-1`. -/
theorem IsUpperCircle.isLowerCircle_neg {o : Manifold.Orientation I M}
    (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀) (hψ : ∀ z : ℤ, ψ₀ + 1 / 2 ≠ z) :
    IsLowerCircle o F (fun q => -h q) c (-θ) (fun s => -ϑ s)
      (fun s => ψ s + 1 / 2) (ψ₀ + 1 / 2) := by
  obtain ⟨hu, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hc
  refine ⟨hu.neg hψ, ⟨-m - 1, by rw [hm]; push_cast; ring⟩, _, hχ.neg, ?_⟩
  have e : (!₂[(0 : EuclideanSpace ℝ (Fin 3)) 1, (0 : EuclideanSpace ℝ (Fin 3)) 0,
      -(0 : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp
  change χ _ = c 1
  rw [e, hχ0]

omit [IsManifold I ∞ M] in
/-- Property (reversing a circle). If `ϑ` and `ψ` are the rotation and the twist of the framing
along the circle `c`, with the total rotation `θ`, a half-integer, then along the circle
`z ↦ c z⁻¹`, which runs through the same points in the opposite direction, the rotation is
`s ↦ ϑ (2π - s) - θ`, with the total rotation `-θ`, and the twist is `s ↦ ψ (2π - s)`, which
starts where the twist of `c` ends (this value must not be an integer). -/
theorem IsCircleRotation.inv {f : M → ℝ} {σ : ℝ} {k : ℤ}
    (hc : IsCircleRotation F f c σ ϑ ψ θ ψ₀) (hk : θ + 1 / 2 = k)
    (hψ : ∀ z : ℤ, ψ₀ + σ * θ ≠ z) :
    IsCircleRotation F f (fun z => c z⁻¹) σ (fun s => ϑ (2 * π - s) - θ)
      (fun s => ψ (2 * π - s)) (-θ) (ψ₀ + σ * θ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, h12⟩ := hc
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hmaps : MapsTo (fun s : ℝ => 2 * π - s) (Ioo 0 (2 * π)) (Ioo 0 (2 * π)) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub : Continuous fun s : ℝ => 2 * π - s := by fun_prop
  -- the reflection exchanges the two ends of the interval
  have t0 : Tendsto (fun s : ℝ => 2 * π - s) (𝓝[>] 0) (𝓝[<] (2 * π)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (hsub.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      change 2 * π - s < 2 * π
      linarith
  have t1 : Tendsto (fun s : ℝ => 2 * π - s) (𝓝[<] (2 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (hsub.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < 2 * π := hs
      change 0 < 2 * π - s
      linarith
  have hpt : ∀ τ : ℝ, (fun z : Circle => c z⁻¹) (Circle.exp τ) = c (Circle.exp (2 * π - τ)) :=
    fun τ => by simp only [Manifold3.circle_exp_two_pi_sub]
  refine ⟨?_, ?_, ?_, fun τ hτ => ?_, ?_, ?_, ?_, ?_, hψ, ?_, ?_, ?_⟩
  · have e : (fun s : ℝ => (fun z : Circle => c z⁻¹) (Circle.exp s)) =
        (fun u : ℝ => c (Circle.exp u)) ∘ fun s : ℝ => 2 * π - s := by
      funext s
      simp only [Function.comp_apply, Manifold3.circle_exp_two_pi_sub]
    rw [e]
    exact h1.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  · exact (h2.comp hsub.continuousOn hmaps).sub continuousOn_const
  · exact h3.comp hsub.continuousOn hmaps
  · obtain ⟨a1, a2⟩ := h4 (2 * π - τ) (hmaps hτ)
    rw [frameVelocity_inv (h1.mdifferentiableAt (by simp)), hpt τ]
    refine ⟨?_, a2⟩
    have b := (a1.neg_neg).add_intCast (-k)
    have e : ϑ (2 * π - τ) + 1 / 2 + ((-k : ℤ) : ℝ) = ϑ (2 * π - τ) - θ := by
      push_cast
      linarith
    rw [e] at b
    convert b using 1
    · simp
    · simp
      ring
  · have := (h6.comp t0).sub_const θ
    simpa using this
  · have := (h5.comp t1).sub_const θ
    simpa using this
  · exact h8.comp t0
  · have e : ψ₀ + σ * θ + σ * -θ = ψ₀ := by ring
    rw [e]
    exact h7.comp t1
  · change frameGradient F f (c (1 : Circle)⁻¹) 1 = 0
    rw [inv_one]
    exact h10
  · change frameGradient F f (c (1 : Circle)⁻¹) 2 = 0
    rw [inv_one]
    exact h11
  · change 0 < σ * frameGradient F f (c (1 : Circle)⁻¹) 0
    rw [inv_one]
    exact h12

/-- Property (reversing a circle of a framed diagram). The conditions on an upper circle with
the total rotation `θ` and on its base point hold for the same circle run in the opposite
direction, with the total rotation `-θ` and the same base chart. The twist of the reversed
circle starts at `ψ₀ + θ`, where the twist of the circle ends; this value must not be an
integer. So the number of a circle depends on its direction. -/
theorem IsUpperCircle.inv {o : Manifold.Orientation I M}
    (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀)
    (hψ : ∀ z : ℤ, ψ₀ + θ ≠ z) :
    IsUpperCircle o F h (fun z => c z⁻¹) (-θ)
      (fun s => ϑ (2 * π - s) - θ) (fun s => ψ (2 * π - s)) (ψ₀ + θ) := by
  obtain ⟨hu, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hc
  have h1 := hu.inv (k := m + 1) (by rw [hm]; push_cast; ring) (by simpa using hψ)
  rw [one_mul] at h1
  refine ⟨h1, ⟨-m - 1, by rw [hm]; push_cast; ring⟩, χ, hχ, ?_⟩
  change χ 0 = c (1 : Circle)⁻¹
  rw [inv_one, hχ0]

/-- Property (reversing a lower circle of a framed diagram). A lower circle with the total
rotation `θ` and a base chart at its base point, run in the opposite direction, is a lower
circle with the total rotation `-θ` and the same base chart. The twist of the reversed circle
starts at `ψ₀ - θ`, where the twist of the circle ends; this value must not be an integer. -/
theorem IsLowerCircle.inv {o : Manifold.Orientation I M}
    (hc : IsLowerCircle o F h c θ ϑ ψ ψ₀)
    (hψ : ∀ z : ℤ, ψ₀ - θ ≠ z) :
    IsLowerCircle o F h (fun z => c z⁻¹) (-θ)
      (fun s => ϑ (2 * π - s) - θ) (fun s => ψ (2 * π - s)) (ψ₀ - θ) := by
  obtain ⟨hl, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hc
  have e' : ψ₀ + -1 * θ = ψ₀ - θ := by ring
  have h1 := hl.inv (k := m + 1) (by rw [hm]; push_cast; ring) (by rw [e']; exact hψ)
  rw [e'] at h1
  refine ⟨h1, ⟨-m - 1, by rw [hm]; push_cast; ring⟩, χ, hχ, ?_⟩
  change χ 0 = c (1 : Circle)⁻¹
  rw [inv_one, hχ0]

end Rotation

section Unique

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {X Y : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
  {lower' upper' : Fin g → ℝ × List Y} {n' t' : Y → ℤ}

/-- Property (the choices are harmless). The numbers of a framed Heegaard diagram are
determined by the manifold, its orientation, the frame field, the two handlebodies and the
circles, up to the names of the crossings: two codes of one framed diagram, on a manifold
modelled on `ℝ³`, are carried to each other by a bijection `e` of their labels. Every circle has
the same total rotation in both, its list of crossings is carried by `e`, and a crossing has
the same two integers in both. So the function whose sides are the handlebodies, the continuous
choices of the angles and the charts, over which `Kuperberg.IsFramedHeegaardCode` quantifies,
do not enter the numbers. -/
theorem IsFramedHeegaardCode.exists_equiv
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (h' : IsFramedHeegaardCode o F H₁ H₂ α β lower' upper' n' t') :
    ∃ e : X ≃ Y, (∀ i, lower' i = ((lower i).1, (lower i).2.map e)) ∧
      (∀ j, upper' j = ((upper j).1, (upper j).2.map e)) ∧
      ∀ x, n' (e x) = n x ∧ t' (e x) = t x := by
  obtain ⟨-, hd, f, hf, h1, h2, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hsurj, hlow, hup⟩, -⟩ := h
  obtain ⟨-, -, f', hf', h1', h2', hreg', ϑl', ψl', ϑu', ψu', ψl₀', ψu₀', hl', hu',
    ⟨ε', i', j', s', u', hx', hinj', hsurj', hlow', hup'⟩, -⟩ := h'
  have hst : ∀ x, s x ∈ Ioo 0 (2 * π) ∧ u x ∈ Ioo 0 (2 * π) := fun x => by
    obtain ⟨⟨p, ⟨a, -⟩, ⟨b, -⟩⟩, -⟩ := hx x
    exact ⟨a, b⟩
  have hst' : ∀ y, s' y ∈ Ioo 0 (2 * π) ∧ u' y ∈ Ioo 0 (2 * π) := fun y => by
    obtain ⟨⟨p, ⟨a, -⟩, ⟨b, -⟩⟩, -⟩ := hx' y
    exact ⟨a, b⟩
  -- both lists of crossings are codes of the diagram, so a bijection of the labels carries
  -- one to the other
  have hε : Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2) (fun j => (upper j).2)
      ε := ⟨hd, i, j, s, u, hst, fun x => (hx x).2.1, hinj, hsurj, hlow, hup⟩
  have hε' : Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower' i).2)
      (fun j => (upper' j).2) ε' :=
    ⟨hd, i', j', s', u', hst', fun y => (hx' y).2.1, hinj', hsurj', hlow', hup'⟩
  obtain ⟨e, hle, hue, -⟩ := hε.exists_equiv hε'
  -- the circles and the angles of the crossings are the same in both codes
  have hB := crossing_data_eq (i := fun x => i' (e x)) (j := fun x => j' (e x))
    (s := fun x => s' (e x)) (u := fun x => u' (e x)) hd hst (fun x => (hx x).2.1.eq) hsurj hlow
    (fun j₁ => (hup j₁).2)
    (fun i₁ => by
      have a := (hlow' i₁).1
      rw [hle i₁] at a
      exact (List.pairwise_map (R := fun y y' : Y => s' y < s' y')).1 a)
    (fun x => by
      obtain ⟨⟨p, ⟨a3, a4⟩, ⟨a5, a6⟩⟩, -⟩ := hx' (e x)
      have a1 : e x ∈ (lower' (i' (e x))).2 := ((hlow' _).2 _).2 rfl
      have a2 : e x ∈ (upper' (j' (e x))).2 := ((hup' _).2 _).2 rfl
      rw [hle] at a1
      rw [hue] at a2
      exact ⟨(List.mem_map_of_injective e.injective).1 a1,
        (List.mem_map_of_injective e.injective).1 a2, a3, a5, a4.trans a6.symm⟩)
  -- the two functions have positively proportional differentials on the Heegaard surface
  have hsurf : ∀ q ∈ H₁ ∩ H₂, f q = 0 := by
    intro q hq
    rw [h1, h2] at hq
    exact le_antisymm hq.1 hq.2
  have hprop : ∀ q ∈ H₁ ∩ H₂, ∃ r : ℝ, 0 < r ∧
      ∀ k, frameGradient F f' q k = r * frameGradient F f q k := by
    intro q hq
    have hq0 := hsurf q hq
    have hq0' : f' q = 0 := by
      rw [h1', h2'] at hq
      exact le_antisymm hq.1 hq.2
    have d := (hf.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
    have d' := (hf'.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
    obtain ⟨r, hr, er⟩ := exists_pos_smul_of_hasMFDerivAt d d' (h1.symm.trans h1')
      (h2.symm.trans h2') hq0
      (fun h0 => by
        obtain ⟨k, hk⟩ := hreg q hq0
        apply hk
        unfold frameGradient
        rw [h0]
        rfl)
      (fun h0 => by
        obtain ⟨k, hk⟩ := hreg' q hq0'
        apply hk
        unfold frameGradient
        rw [h0]
        rfl)
    refine ⟨r, hr, fun k => ?_⟩
    unfold frameGradient
    rw [er]
    rfl
  -- the total rotations, the rotations and the twists of the circles
  have hL : ∀ i₁, (lower' i₁).1 = (lower i₁).1 ∧
      (∀ τ ∈ Ioo 0 (2 * π), ϑl' i₁ τ = ϑl i₁ τ) ∧
      ∃ k : ℤ, ψl₀' i₁ = ψl₀ i₁ + k ∧ ∀ τ ∈ Ioo 0 (2 * π), ψl' i₁ τ = ψl i₁ τ + k := by
    intro i₁
    obtain ⟨hθ, -⟩ := hl i₁
    obtain ⟨hθ', -⟩ := hl' i₁
    exact hθ.unique hθ' (fun z => hprop _ (hd.lower_subset i₁ (mem_range_self z)))
  have hU : ∀ j₁, (upper' j₁).1 = (upper j₁).1 ∧
      (∀ τ ∈ Ioo 0 (2 * π), ϑu' j₁ τ = ϑu j₁ τ) ∧
      ∃ k : ℤ, ψu₀' j₁ = ψu₀ j₁ + k ∧ ∀ τ ∈ Ioo 0 (2 * π), ψu' j₁ τ = ψu j₁ τ + k := by
    intro j₁
    obtain ⟨hθ, -⟩ := hu j₁
    obtain ⟨hθ', -⟩ := hu' j₁
    exact hθ.unique hθ' (fun z => hprop _ (hd.upper_subset j₁ (mem_range_self z)))
  refine ⟨e, fun i₁ => Prod.ext (hL i₁).1 (hle i₁), fun j₁ => Prod.ext (hU j₁).1 (hue j₁),
    fun x => ?_⟩
  obtain ⟨⟨p, ⟨hs, -⟩, ⟨hu₀, -⟩⟩, -, -, hc⟩ := hx x
  obtain ⟨-, -, -, hc'⟩ := hx' (e x)
  obtain ⟨ei, ej, es, eu⟩ := hB x
  have ei : i' (e x) = i x := ei
  have ej : j' (e x) = j x := ej
  have es : s' (e x) = s x := es
  have eu : u' (e x) = u x := eu
  rw [ei, ej, es, eu] at hc'
  obtain ⟨-, hϑl, k, hk0, hk⟩ := hL (i x)
  obtain ⟨-, hϑu, k', hk0', hk'⟩ := hU (j x)
  rw [hϑl _ hs, hϑu _ hu₀, hk _ hs, hk0, hk' _ hu₀, hk0'] at hc'
  obtain ⟨en, et⟩ := (hc.add_intCast k k').unique hc'
  exact ⟨en.symm, et.symm⟩

end Unique

section Paraboloid

/-- Example. A base chart for the standard frame of `ℝ³`: the map
`v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` straightens the saddle `x₀ = (x₁² - x₂²) / 2`; the
projection of the first frame vector to the saddle vanishes at the origin only, and it has index
`-1` around the unit circle of the chart. In a framed Heegaard diagram the base point of every
lower and of every upper circle is the centre of a base chart, for a function whose two sides
are the two handlebodies. -/
theorem isBaseChart_saddle :
    IsBaseChart (Manifold.Orientation.euclidean 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2)
        (fun v : EuclideanSpace ℝ (Fin 3) => !₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1]) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
          (∀ i, ∃ χ, IsBaseChart o F f χ ∧ χ 0 = α i 1) ∧
          ∀ j, ∃ χ, IsBaseChart o F f χ ∧ χ 0 = β j 1 := by
  refine ⟨⟨isSurfaceChart_saddle,
    fun _ hv hz => eq_zero_of_frameGradient_saddle_eq_zero hv.1 hz.1 hz.2,
    hasCombingIndex_saddle⟩, ?_⟩
  rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
    ⟨-, -, h, -, e₁, e₂, -, _, _, _, _, _, _, hl, hu, -⟩
  exact ⟨h, e₁, e₂, fun i => (hl i).2.2, fun j => (hu j).2.2⟩

/-- The function `x₀ - q (x₁, x₂)` on `ℝ³` with the quartic polynomial
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`: its zero set is the surface `x₀ = q (x₁, x₂)`,
which has a saddle at the origin, and it is positive above the surface. -/
noncomputable def quarticSaddle (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4

/-- Example. A base chart at a saddle of a quartic surface, for the standard frame of `ℝ³`.
With `q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`, the map
`v ↦ (v₂ + q (v₀ / 4, v₁ / 4), v₀ / 4, v₁ / 4)` straightens the surface `x₀ = q (x₁, x₂)`, which
has a saddle at the origin; the projection of the first frame vector to the surface vanishes in
the closed unit disc of the chart at the origin only, and it has index `-1` around the unit
circle of the chart. -/
theorem isBaseChart_quarticSaddle :
    IsBaseChart (Manifold.Orientation.euclidean 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      quarticSaddle
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        !₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4]) :=
  ⟨isSurfaceChart_quarticSaddle,
    fun _ hv hz => eq_zero_of_frameGradient_quarticSaddle_eq_zero hv hz.1 hz.2,
    hasCombingIndex_quarticSaddle⟩

/-- Example (a circle with its base point). For the standard frame of `ℝ³` the conditions of a
framed Heegaard diagram on an upper circle (`Kuperberg.IsUpperCircle`)
hold together on the quartic surface
`x₀ = (x₁² + x₂²) / 2 - (x₁² + x₂² + 2 x₁)² / 4`, the zero set of `Kuperberg.quarticSaddle`.
The circle `z ↦ (1 - Re z, Re z - 1, Im z)`
lies on this surface, which touches the paraboloid `x₀ = (x₁² + x₂²) / 2` along it to second
order: so the circle is an upper circle with the rotation and the twist which it has on the
paraboloid, `arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π` and `s / 4π - 1 / 4`: its
tangent turns by `1 / 2` relative to the combing, and the twist goes from `-1 / 4` to `1 / 4`.
Its base point, the origin, is now a saddle of the surface, and a chart there is a base chart:
the projection of the first frame vector has an isolated zero of index `-1`. In a framed
Heegaard diagram every upper circle satisfies these conditions, with its number as the total
rotation, for a function whose two sides are the two handlebodies. -/
theorem IsFramedHeegaardCode.isUpperCircle_quarticSaddle :
    IsUpperCircle (Manifold.Orientation.euclidean 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        quarticSaddle
        (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) (1 / 2)
        (fun s => Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ /
          (2 * π))
        (fun s => s / (4 * π) - 1 / 4) (-1 / 4) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
          ∀ j, ∃ (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ), IsUpperCircle o F f (β j) (upper j).1 ϑ ψ ψ₀ := by
  refine ⟨⟨isCircleRotation_quarticSaddle, ⟨0, by norm_num⟩, _, isBaseChart_quarticSaddle, ?_⟩,
    ?_⟩
  · ext i
    fin_cases i <;> simp
  · rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
      ⟨-, -, f, -, e₁, e₂, -, _, ψl, ϑu, ψu, _, ψu₀, -, hu, -⟩
    exact ⟨f, e₁, e₂, fun j => ⟨ϑu j, ψu j, ψu₀ j, hu j⟩⟩

/-- Example (a lower circle with its base point). The same circle on the same quartic surface,
when the side `x₀ > (x₁² + x₂²) / 2 - (x₁² + x₂² + 2 x₁)² / 4` above the surface is the negative
side: for the opposite function the conditions of a framed Heegaard diagram on a lower circle
(`Kuperberg.IsLowerCircle`) hold together. The circle is a lower circle
with the total rotation `-1 / 2`: the rotation is the opposite one, which ends at `-1 / 2`,
the twist is `s / 4π + 1 / 4`, from `1 / 4` to `3 / 4`, and a chart at the saddle, its base
point, is a base chart. In a framed Heegaard diagram every lower circle satisfies these
conditions, with its number as the total rotation, for a function whose two sides are the two
handlebodies. -/
theorem IsFramedHeegaardCode.isLowerCircle_quarticSaddle :
    IsLowerCircle (Manifold.Orientation.euclidean 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v => -quarticSaddle v)
        (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) (-1 / 2)
        (fun s => -(Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ /
          (2 * π)))
        (fun s => s / (4 * π) + 1 / 4) (1 / 4) ∧
      ∀ {H : Type*} [TopologicalSpace H]
        {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
        {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
        {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
        {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
        ∃ f : M → ℝ, H₁ = {p | f p ≤ 0} ∧ H₂ = {p | 0 ≤ f p} ∧
          ∀ i, ∃ (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ), IsLowerCircle o F f (α i) (lower i).1 ϑ ψ ψ₀ := by
  refine ⟨?_, ?_⟩
  · have h := IsFramedHeegaardCode.isUpperCircle_quarticSaddle.{0, 0, 0}.1.isLowerCircle_neg (by
      intro z hz
      have h4 : (4 : ℝ) * z = 1 := by linarith
      have h5 : (4 * z : ℤ) = 1 := by exact_mod_cast h4
      omega)
    have e2 : (fun s : ℝ => s / (4 * π) + 1 / 4) = fun s => s / (4 * π) - 1 / 4 + 1 / 2 := by
      funext s
      ring
    rw [e2]
    convert h using 1 <;> norm_num
  · rintro H _ I M _ _ _ _ o F g H₁ H₂ α β X lower upper n t
      ⟨-, -, f, -, e₁, e₂, -, ϑl, ψl, _, _, ψl₀, _, hl, -⟩
    exact ⟨f, e₁, e₂, fun i => ⟨ϑl i, ψl i, ψl₀ i, hl i⟩⟩

/-- Example (a circle with a negative total rotation). The model circle run in the opposite
direction, `z ↦ (1 - Re z, Re z - 1, -Im z)`, on the quartic surface
`x₀ = (x₁² + x₂²) / 2 - (x₁² + x₂² + 2 x₁)² / 4`, for the standard frame of `ℝ³`: an upper
circle with the total rotation `-1 / 2`. Its rotation, the rotation of the model circle
read backwards minus `1 / 2`, ends at `-1 / 2`; its twist `(2π - s) / 4π - 1 / 4` goes from
`1 / 4` to `-1 / 4`; its base point is the same saddle, with the same base chart. -/
theorem IsFramedHeegaardCode.isUpperCircle_quarticSaddle_inv :
    IsUpperCircle (Manifold.Orientation.euclidean 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      quarticSaddle
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, -(z : ℂ).im]) (-1 / 2)
      (fun s => Complex.arg ⟨Real.sin (2 * π - s) * Real.sqrt (3 - 2 * Real.cos (2 * π - s)),
        1 - Real.cos (2 * π - s)⟩ / (2 * π) - 1 / 2)
      (fun s => (2 * π - s) / (4 * π) - 1 / 4) (1 / 4) := by
  have h := IsFramedHeegaardCode.isUpperCircle_quarticSaddle.{0, 0, 0}.1.inv (by
    intro z hz
    have h4 : (4 : ℝ) * z = 1 := by linarith
    have h5 : (4 * z : ℤ) = 1 := by exact_mod_cast h4
    omega)
  have e1 : (fun z : Circle => (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, -(z : ℂ).im] :
      EuclideanSpace ℝ (Fin 3))) = fun z : Circle => (fun z : Circle =>
      (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im] : EuclideanSpace ℝ (Fin 3))) z⁻¹ := by
    funext z
    simp
  rw [e1]
  convert h using 1 <;> norm_num

/-- Example (a lower circle with a positive total rotation). The model circle run in the
opposite direction, for the opposite function: a lower circle with the total rotation `1 / 2`.
Its rotation ends at `1 / 2`, its twist `(2π - s) / 4π + 1 / 4` goes from `3 / 4` to `1 / 4`,
and its base point is the same saddle. -/
theorem IsFramedHeegaardCode.isLowerCircle_quarticSaddle_inv :
    IsLowerCircle (Manifold.Orientation.euclidean 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v => -quarticSaddle v)
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, -(z : ℂ).im]) (1 / 2)
      (fun s => 1 / 2 - Complex.arg ⟨Real.sin (2 * π - s) *
        Real.sqrt (3 - 2 * Real.cos (2 * π - s)), 1 - Real.cos (2 * π - s)⟩ / (2 * π))
      (fun s => (2 * π - s) / (4 * π) + 1 / 4) (3 / 4) := by
  have h := IsFramedHeegaardCode.isLowerCircle_quarticSaddle.{0, 0, 0}.1.inv (by
    intro z hz
    have h4 : (4 : ℝ) * z = 3 := by linarith
    have h5 : (4 * z : ℤ) = 3 := by exact_mod_cast h4
    omega)
  have e1 : (fun z : Circle => (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, -(z : ℂ).im] :
      EuclideanSpace ℝ (Fin 3))) = fun z : Circle => (fun z : Circle =>
      (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im] : EuclideanSpace ℝ (Fin 3))) z⁻¹ := by
    funext z
    simp
  rw [e1]
  convert h using 1 <;> first | (funext s; ring) | norm_num

/-- Non-example (a twist front along the circle at its base point). The circle
`z ↦ (1 - Re z, -Im z, Re z - 1)` of the paraboloid `x₀ = (x₁² + x₂²) / 2`, the model circle
after a quarter turn about the axis of the paraboloid, has no rotation and twist numbers for the
standard frame of `ℝ³`: where it leaves its base point, the normal of the surface turns into the
second frame vector, so the twist tends to an integer there, and it is not determined whether the
circle starts before or behind this twist front. -/
theorem not_isCircleRotation_paraboloid_front (ϑ ψ : ℝ → ℝ) (θ ψ₀ : ℝ) :
    ¬ IsCircleRotation (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2)
      (fun z : Circle => !₂[1 - (z : ℂ).re, -(z : ℂ).im, (z : ℂ).re - 1]) 1 ϑ ψ θ ψ₀ := by
  rintro ⟨-, -, hψ, hang, -, -, h0, -, hz, -⟩
  have hπ : 0 < π := Real.pi_pos
  have hmem : π ∈ Ioo 0 (2 * π) := ⟨hπ, by linarith⟩
  -- the angle of the normal at the angle `τ` of the circle is `τ / 4π`
  have hang' : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (Real.sin τ) (1 - Real.cos τ) (τ / (4 * π)) := by
    intro τ hτ
    have e : 2 * π * (τ / (4 * π)) = τ / 2 := by
      field_simp
      ring
    have hs : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    have hc : Real.cos τ = 2 * Real.cos (τ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      ring
    have hpos : 0 < Real.sin (τ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
    have hcs := Real.sin_sq_add_cos_sq (τ / 2)
    unfold IsAngle
    rw [e, hs, hc]
    constructor
    · linear_combination 2 * Real.cos (τ / 2) * hcs
    · have : 2 * Real.sin (τ / 2) * Real.cos (τ / 2) * Real.cos (τ / 2) +
          (1 - (2 * Real.cos (τ / 2) ^ 2 - 1)) * Real.sin (τ / 2) = 2 * Real.sin (τ / 2) := by
        ring
      rw [this]
      linarith
  have hint : ∀ τ ∈ Ioo 0 (2 * π), ∃ n : ℤ, ψ τ - τ / (4 * π) = n := by
    intro τ hτ
    have h := (hang τ hτ).2
    rw [frameGradient_refl, frameGradient_refl, fderiv_paraboloid_single,
      fderiv_paraboloid_single] at h
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    refine IsAngle.exists_sub_eq_intCast (x := Real.sin τ) (y := 1 - Real.cos τ) ?_ (hang' τ hτ)
    convert h using 1 <;> simp
  obtain ⟨k, hk⟩ := hint π hmem
  have hcont : ContinuousOn (fun τ => ψ τ - τ / (4 * π)) (Ioo 0 (2 * π)) :=
    hψ.sub (by fun_prop : Continuous fun τ : ℝ => τ / (4 * π)).continuousOn
  have hconst : ∀ τ ∈ Ioo 0 (2 * π), ψ τ = τ / (4 * π) + k := by
    intro τ hτ
    have := eq_of_continuousOn_of_forall_exists_intCast hcont hint hτ hmem
    linarith
  have hlim : Tendsto ψ (𝓝[>] 0) (𝓝 (0 / (4 * π) + k)) := by
    have h1 : Tendsto (fun τ : ℝ => τ / (4 * π) + (k : ℝ)) (𝓝[>] 0) (𝓝 (0 / (4 * π) + k)) :=
      ((by fun_prop : Continuous fun τ : ℝ => τ / (4 * π) + (k : ℝ)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * π)] with τ hτ
    exact (hconst τ hτ).symm
  have e := tendsto_nhds_unique h0 hlim
  exact hz k (by rw [e]; simp)

end Paraboloid

section Sphere

/-- The quaternion product `x (a₀ i + a₁ j + a₂ k)` in coordinates, for a point
`x = x₀ + x₁ i + x₂ j + x₃ k` of `ℝ⁴` and a vector `a` of `ℝ³`. -/
def quatMulIm (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 - x 3 * a 1 + x 2 * a 2,
    x 3 * a 0 + x 0 * a 1 - x 1 * a 2, -x 2 * a 0 + x 1 * a 1 + x 0 * a 2]

/-- Example (the 3-sphere, genus zero). On the 3-sphere of unit quaternions with its standard
orientation there is a frame field `F` whose three vector fields are `x ↦ x i`, `x j`, `x k`
(seen in `ℝ⁴`, the tangent vector `F x a` is the quaternion product `quatMulIm x a`, that is
`x (a₀ i + a₁ j + a₂ k)`) for which the two hemispheres `x₀ ≥ 0` and `x₀ ≤ 0`, without circles
and without crossings, form a framed Heegaard diagram. The function is `h = -x₀`; the projection
of `x i` to the Heegaard sphere `x₀ = 0` vanishes at the two points `i` and `-i` only, and both
lie in one disc around which it has index `2`, in which the combing of the diagram has one
zero. -/
theorem exists_isFramedHeegaardCode_sphere :
    ∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ (x : EuclideanSpace ℝ (Fin 4))
          (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a : EuclideanSpace ℝ (Fin 3)),
        mvfderiv (𝓡 3) (Subtype.val :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            ⟨x, hx⟩ (F ⟨x, hx⟩ a) = quatMulIm x a) ∧
      ∀ (α β : Fin 0 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (lower upper : Fin 0 → ℝ × List (Fin 0)) (n t : Fin 0 → ℤ),
        IsFramedHeegaardCode (Manifold.sphereOrientation 3) F
          {p | 0 ≤ inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
          {p | inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0}
          α β lower upper n t :=
  ⟨Manifold.quatFrame, fun x hx a => Manifold.mvfderiv_coe_quatFrame ⟨x, hx⟩ a,
    fun α β lower upper n t => isFramedHeegaardCode_sphere α β lower upper n t⟩

end Sphere

section GenusOne

open Metric

/-- The lower handlebody of the standard Heegaard splitting of genus one of the 3-sphere: the
solid torus `x₀² + x₁² ≤ x₂² + x₃²`. -/
def cliffordLowerTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The upper handlebody of the standard Heegaard splitting of genus one of the 3-sphere: the
solid torus `x₂² + x₃² ≤ x₀² + x₁²`. -/
def cliffordUpperTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The lower circle `u ↦ (u, -1) / √2` of the standard Heegaard diagram of genus one of the
3-sphere, on the Clifford torus; its base point is `(1, -1) / √2`. -/
noncomputable def cliffordLowerCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0], cliffordLower_mem_sphere u⟩

/-- The upper circle `u ↦ (-1, u) / √2` of the standard Heegaard diagram of genus one of the
3-sphere, on the Clifford torus; its base point is `(-1, 1) / √2`. -/
noncomputable def cliffordUpperCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2], cliffordUpper_mem_sphere u⟩

/-- The two real polynomials `(v₁, v₂)` in the coordinates of a point `x` of `ℝ⁴` by which the
quaternion frame is turned: `v₁ + v₂ i = 2 i (x₂ + x₃ i) (x₀ - x₁ i) w` with
`w = (x₀ - x₂) / √2 + (5 / 6) (x₁ x₂ + x₀ x₃) + (5 √2 / 12) (x₁ + x₃) i`. -/
noncomputable def cliffordTurnPoly (x : EuclideanSpace ℝ (Fin 4)) : ℝ × ℝ :=
  (-(((x 0 - x 2) / √2 + 5 / 6 * (x 1 * x 2 + x 0 * x 3)) * (2 * (x 0 * x 3 - x 1 * x 2)) +
      5 * √2 / 12 * (x 1 + x 3) * (2 * (x 0 * x 2 + x 1 * x 3))),
    ((x 0 - x 2) / √2 + 5 / 6 * (x 1 * x 2 + x 0 * x 3)) * (2 * (x 0 * x 2 + x 1 * x 3)) -
      5 * √2 / 12 * (x 1 + x 3) * (2 * (x 0 * x 3 - x 1 * x 2)))

/-- The rotation of `ℝ³` which is conjugation with the quaternion `1 + v₁ j + v₂ k`, applied to
the vector `a`, in coordinates. -/
noncomputable def quatTurn (v : ℝ × ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + v.1 ^ 2 + v.2 ^ 2)⁻¹ •
    !₂[(1 - v.1 ^ 2 - v.2 ^ 2) * a 0 - 2 * v.2 * a 1 + 2 * v.1 * a 2,
      2 * v.2 * a 0 + (1 + v.1 ^ 2 - v.2 ^ 2) * a 1 + 2 * v.1 * v.2 * a 2,
      -(2 * v.1) * a 0 + 2 * v.1 * v.2 * a 1 + (1 - v.1 ^ 2 + v.2 ^ 2) * a 2]

/-- Example (genus one, one crossing). The standard Heegaard diagram of genus one of the
3-sphere: the two solid tori `x₀² + x₁² ≤ x₂² + x₃²` and `x₂² + x₃² ≤ x₀² + x₁²`, the lower
circle `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2` on the Clifford torus, which
cross once, at `(-1, -1) / √2`. It is a framed Heegaard diagram for the framing
`Kuperberg.cliffordFrame` of the 3-sphere. Seen in `ℝ⁴`, the three vector fields of this framing
are the quaternion products `x (a₀ i + a₁ j + a₂ k)` of the quaternion frame, turned at every
point `x` by the rotation of `ℝ³` that is conjugation with the quaternion `1 + v₁ j + v₂ k`, for
the two polynomials `(v₁, v₂)` of `Kuperberg.cliffordTurnPoly`.

The function is `h = x₀² + x₁² - x₂² - x₃²`. The first frame vector is normal to the torus at
four points: the base points `(1, -1) / √2` and `(-1, 1) / √2` of the two circles, where the
combing has index `-1`, and two more points in a disc off the circles, around which the combing
has index `2`. Along each circle the tangent turns by half a turn against the combing, so
both circles have the total rotation `1/2`. At the crossing
`θ_l = 1/8` and `θ_u = 3/8`, so `n = 2 (θ_l - θ_u) - 1/2 = -1`; the twists go from `-1/8` to
`-1/2` on the lower circle and from `3/8` to `1/2` on the upper circle and pass no integer, so
`t = 0`. -/
theorem isFramedHeegaardCode_cliffordFrame :
    (∀ (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a : EuclideanSpace ℝ (Fin 3)),
      mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          ⟨x, hx⟩ (cliffordFrame ⟨x, hx⟩ a) = quatMulIm x (quatTurn (cliffordTurnPoly x) a)) ∧
      IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -1)
        (fun _ => 0) := by
  refine ⟨fun x hx a => ?_, isFramedHeegaardCode_clifford (fun _ _ => rfl) (fun _ _ => rfl)⟩
  have e : cliffordTurn (cliffordV1 x) (cliffordV2 x) a = quatTurn (cliffordTurnPoly x) a := by
    ext i
    rw [cliffordTurn_apply]
    fin_cases i <;>
      simp [cliffordTurnMatrix, quatTurn, cliffordTurnPoly, cliffordV1, cliffordV2, cliffordW1,
        cliffordW2, Fin.sum_univ_three] <;> ring
  rw [← e]
  exact Manifold.mvfderiv_coe_quatFrame ⟨x, hx⟩ _

/-- Value (genus one, one crossing). The numbers of the framed diagram of genus one of the
3-sphere of `Kuperberg.isFramedHeegaardCode_cliffordFrame` are forced: whatever the names of
the crossings, a code of this diagram for the frame `Kuperberg.cliffordFrame` has the total
rotation `1/2` on the lower circle and on the upper circle, and every crossing has `n = -1` and
`t = 0`. So the same diagram with, say, the rotation `-1/2` on one of the circles, or with
`n = 0` or `t = 1` at the crossing, is not a framed Heegaard diagram for this frame. -/
theorem IsFramedHeegaardCode.cliffordFrame_integers {X : Type*}
    {lower upper : Fin 1 → ℝ × List X} {n t : X → ℤ}
    (h : IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ => cliffordLowerCircle) (fun _ => cliffordUpperCircle) lower
      upper n t) :
    (lower 0).1 = 1 / 2 ∧ (upper 0).1 = 1 / 2 ∧ ∀ x, n x = -1 ∧ t x = 0 := by
  obtain ⟨e, hl, hu, hx⟩ := isFramedHeegaardCode_cliffordFrame.2.exists_equiv h
  refine ⟨by rw [hl 0], by rw [hu 0], fun x => ?_⟩
  have h1 := hx (e.symm x)
  rw [e.apply_symm_apply] at h1
  exact h1

/-- Example (genus one, the upper circle reversed). The diagram of
`Kuperberg.isFramedHeegaardCode_cliffordFrame` with its upper circle run in the opposite
direction, `u ↦ (-1, u⁻¹) / √2`, is a framed Heegaard diagram for the same frame
`Kuperberg.cliffordFrame`. The lower circle keeps the total rotation `1/2`; the upper circle
now has the total rotation `-1/2`, the opposite one; and at the crossing `θ_l = 1/8` and
`θ_u = 3/8 - 1/2 = -1/8`, so `n = 2 (θ_l - θ_u) - 1/2 = 0`, and `t = 0`. -/
theorem isFramedHeegaardCode_cliffordFrame_upper_inv :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
      (fun _ u => cliffordUpperCircle u⁻¹) (fun _ => (1 / 2, [(0 : Fin 1)]))
      (fun _ => (-1 / 2, [(0 : Fin 1)])) (fun _ => 0) (fun _ => 0) :=
  isFramedHeegaardCode_clifford_upper_inv (α := fun _ => cliffordLowerCircle)
    (β := fun _ => cliffordUpperCircle) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Value (genus one, the upper circle reversed). The numbers of the framed diagram of
`Kuperberg.isFramedHeegaardCode_cliffordFrame_upper_inv` are forced: whatever the names of the
crossings, the lower circle has the total rotation `1/2`, the reversed upper circle has the
total rotation `-1/2`, and every crossing has `n = 0` and `t = 0`. So reversing the upper circle
changes the sign of its total rotation and the parity of the first integer of the crossing, as
it changes the sign of the crossing. -/
theorem IsFramedHeegaardCode.cliffordFrame_upper_inv_integers {X : Type*}
    {lower upper : Fin 1 → ℝ × List X} {n t : X → ℤ}
    (h : IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ => cliffordLowerCircle) (fun _ u => cliffordUpperCircle u⁻¹)
      lower upper n t) :
    (lower 0).1 = 1 / 2 ∧ (upper 0).1 = -1 / 2 ∧ ∀ x, n x = 0 ∧ t x = 0 := by
  obtain ⟨e, hl, hu, hx⟩ := isFramedHeegaardCode_cliffordFrame_upper_inv.exists_equiv h
  refine ⟨by rw [hl 0], by rw [hu 0], fun x => ?_⟩
  have h1 := hx (e.symm x)
  rw [e.apply_symm_apply] at h1
  exact h1

/-- Example (genus one, the lower circle reversed). The diagram of
`Kuperberg.isFramedHeegaardCode_cliffordFrame` with its lower circle run in the opposite
direction, `u ↦ (u⁻¹, -1) / √2`, is a framed Heegaard diagram for the same frame
`Kuperberg.cliffordFrame`. The upper circle keeps the total rotation `1/2`; the lower circle
now has the total rotation `-1/2`; and at the crossing `θ_l = 1/8 - 1/2 = -3/8` and
`θ_u = 3/8`, so `n = 2 (θ_l - θ_u) - 1/2 = -2`; the twist of the reversed lower circle goes
from `-5/8` to `-1/2` and passes no integer, so again `t = 0`. -/
theorem isFramedHeegaardCode_cliffordFrame_lower_inv :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
      (fun _ => cliffordUpperCircle) (fun _ => (-1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -2) (fun _ => 0) :=
  isFramedHeegaardCode_clifford_lower_inv (α := fun _ => cliffordLowerCircle)
    (β := fun _ => cliffordUpperCircle) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Value (genus one, the lower circle reversed). The numbers of the framed diagram of
`Kuperberg.isFramedHeegaardCode_cliffordFrame_lower_inv` are forced: whatever the names of the
crossings, the reversed lower circle has the total rotation `-1/2`, the upper circle has the
total rotation `1/2`, and every crossing has `n = -2` and `t = 0`. So reversing a lower circle
of total rotation `θ` changes the sign of `θ` and takes `2 θ` from the first integers of its
crossings, where reversing an upper circle adds `2 θ`. -/
theorem IsFramedHeegaardCode.cliffordFrame_lower_inv_integers {X : Type*}
    {lower upper : Fin 1 → ℝ × List X} {n t : X → ℤ}
    (h : IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ u => cliffordLowerCircle u⁻¹) (fun _ => cliffordUpperCircle)
      lower upper n t) :
    (lower 0).1 = -1 / 2 ∧ (upper 0).1 = 1 / 2 ∧ ∀ x, n x = -2 ∧ t x = 0 := by
  obtain ⟨e, hl, hu, hx⟩ := isFramedHeegaardCode_cliffordFrame_lower_inv.exists_equiv h
  refine ⟨by rw [hl 0], by rw [hu 0], fun x => ?_⟩
  have h1 := hx (e.symm x)
  rw [e.apply_symm_apply] at h1
  exact h1

end GenusOne

section Twist

open Metric

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The vector `a` of `ℝ³` turned by `r` full turns in the plane of its last two coordinates,
from the second coordinate vector towards the third. -/
noncomputable def planeTurnVec (r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0, Real.cos (2 * π * r) * a 1 - Real.sin (2 * π * r) * a 2,
    Real.sin (2 * π * r) * a 1 + Real.cos (2 * π * r) * a 2]

/-- Property (the second integer of a crossing counts twists of the framing). Let a framed
Heegaard diagram have the numbers `lower`, `upper`, `n`, `t` for the framing `F = (b₁, b₂, b₃)`,
and let `r` be a continuous function on the manifold which takes the integer values `a i` and
`b j` at the base points of the lower and of the upper circles, and integer values at the
crossings. Twist the framing about its first vector by `r` full turns: `F'` is
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`. Then the same diagram is
framed by the twisted framing, with the same rotations of the circles and the same first
integers of the crossings, and the second integer of a crossing of the lower circle `i` and the
upper circle `j` is `t x + b j - a i`: it changes by the number of turns of `b₂` about `b₁`
between the two base points. -/
theorem IsFramedHeegaardCode.exists_twistFrame {o : Manifold.Orientation I M}
    {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) {r : M → ℝ}
    (hr : Continuous r) {a b : Fin g → ℤ} (ha : ∀ i, r (α i 1) = a i)
    (hb : ∀ j, r (β j 1) = b j) (hx : ∀ i j z w, α i z = β j w → ∃ k : ℤ, r (α i z) = k)
    (hF' : ∀ p v, F' p v = F p (planeTurnVec (r p) v)) :
    ∃ t' : X → ℤ, IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t' ∧
      ∀ x i j, x ∈ (lower i).2 → x ∈ (upper j).2 → t' x = t x + b j - a i := by
  have e : F' = twistFrame F r := funext fun p => LinearEquiv.ext fun v => by
    rw [hF']
    change _ = F p (planeTurn (r p) v)
    rw [planeTurn_apply]
    rfl
  rw [e]
  exact hcode.twist hr ha hb hx

/-- Example (genus one, a crossing with `t = -2`). The framed diagram of genus one of the
3-sphere of `Kuperberg.isFramedHeegaardCode_cliffordFrame`, with its framing twisted about the
first vector by `r = (x₀ - x₂) / √2` full turns: `r` is `1` at the base point `(1, -1) / √2` of
the lower circle, `-1` at the base point `(-1, 1) / √2` of the upper circle and `0` at the
crossing. The total rotations of the circles are again `1/2` and the crossing has again
`n = -1`, but now `t = 0 + (-1) - 1 = -2`. -/
theorem exists_isFramedHeegaardCode_cliffordFrame_twist :
    ∃ F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ p v, F' p v = cliffordFrame p (planeTurnVec
        (((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2) v)) ∧
      IsFramedHeegaardCode (Manifold.sphereOrientation 3) F' cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -1)
        (fun _ => -2) := by
  refine ⟨twistFrame cliffordFrame cliffordTwist, fun p v => ?_,
    isFramedHeegaardCode_clifford_twist (fun _ _ => rfl) (fun _ _ => rfl)⟩
  change cliffordFrame p (planeTurn (cliffordTwist p) v) = _
  rw [planeTurn_apply]
  rfl

/-- Value (the two integers of a crossing, from the rotations and twists of its circles). For
the twisted framing of the diagram of genus one of the 3-sphere, the lower circle and the
upper circle, both with the total rotation `1/2`, have rotations and twists with these values
at the crossing, at the angle `π` on both circles: the rotations are `θ_l = 1/8` and
`θ_u = 3/8`, so `n = 2 (θ_l - θ_u) - 1/2 = -1`; the twist of the lower circle goes from `-9/8`
at the base point to `-1/2` and passes the integer `-1` upwards, so `φ_l = -1`; the twist of the
upper circle goes from `11/8` to `1/2` and passes the integer `1` downwards, so `φ_u = 1`; hence
`t = φ_l - φ_u = -2`, and not `2`. -/
theorem IsFramedHeegaardCode.clifford_twist_crossing
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ∃ ϑl ψl ϑu ψu : ℝ → ℝ,
      IsLowerCircle (Manifold.sphereOrientation 3)
        (twistFrame cliffordFrame cliffordTwist) cliffordHeight (α 0) (1 / 2) ϑl ψl (-9 / 8) ∧
      IsUpperCircle (Manifold.sphereOrientation 3)
        (twistFrame cliffordFrame cliffordTwist) cliffordHeight (β 0) (1 / 2) ϑu ψu (11 / 8) ∧
      ϑl π = 1 / 8 ∧ ϑu π = 3 / 8 ∧ ψl π = -1 / 2 ∧ ψu π = 1 / 2 ∧
      IsCrossingCount (ϑl π) (ϑu π) (ψl π) (-9 / 8) (ψu π) (11 / 8) (-1) (-2) := by
  obtain ⟨ϑl, ψl, ϑu, ψu, hl, hu, e1, e2, e3, e4⟩ := exists_clifford_twist_rotations hα hβ
  refine ⟨ϑl, ψl, ϑu, ψu, ⟨hl.1, ⟨0, by norm_num⟩, hl.2⟩, ⟨hu.1, ⟨0, by norm_num⟩, hu.2⟩, e1, e2,
    e3, e4, ?_, fun z hz => ?_, ?_⟩
  · rw [e1, e2]
    norm_num
  · rw [e3] at hz
    have h8 : (2 * z : ℤ) = -1 := by
      have h9 : (2 : ℝ) * z = -1 := by linarith
      exact_mod_cast h9
    omega
  · rw [e3, e4]
    have f1 : ⌊-(-1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
    have f2 : ⌊-(-9 / 8 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
    have f3 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
    have f4 : ⌊-(11 / 8 : ℝ)⌋ = -2 := by norm_num [Int.floor_eq_iff]
    rw [f1, f2, f3, f4]
    norm_num

end Twist

end Kuperberg
