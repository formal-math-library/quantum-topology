/-
Tests for the four-ball genus.
-/
import Canon.Knot.FourBallGenus
import Canon.Knot.Slice.Sanity
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Lee.KnotValues

/-!
# Tests for `Knot.fourBallGenus`

Throughout, `unknot.toSphere` is the unknot of the three-sphere and `torusKnot p q h` is the
torus knot `T(p, q)` of the three-sphere.

* The surfaces that a knot bounds in the ball, in the sense of `Knot.IsSurfaceInBall`, are its
  slice surfaces; the flat disc is such a surface for the unknot.
* The four-ball genus is the least genus of a slice surface, and it is attained: every knot of
  the three-sphere has slice surfaces, so the value is the genus of one of them.
* Values: the unknot has four-ball genus zero; the trefoil `T(2, 3)` has four-ball genus one;
  for coprime positive `p` and `q`, twice the four-ball genus of `T(p, q)` is
  `(p - 1)(q - 1)`, so the four-ball genus takes every value `T(2, 2 g + 1) ↦ g`.
* The four-ball genus is at most the genus of the knot, and it can be smaller: the folded
  trefoil and the square knots are not trivial, and their four-ball genus is zero.  For a
  positive knot the two numbers agree.
* The three conditions on the surfaces.  The cone on the trefoil is a disc in the ball that
  ends on the trefoil, but it is not smooth; the flat disc is a smooth properly embedded disc,
  but it ends on the unknot; a disc that touches the sphere along the unknot is not properly
  embedded; a surface of genus one that the unknot bounds is a slice surface of greater genus.
  None of them changes the value.
* It is an isotopy invariant, it does not depend on the orientation of the knot, and a knot and
  its mirror image have the same four-ball genus.
* A knot concordant to the unknot has four-ball genus zero, and so has every connected sum of a
  knot with its reversed mirror image.
* Rasmussen's invariant of a diagram of the knot is at most twice the four-ball genus in
  absolute value.
-/

namespace Knot

open scoped Manifold

variable {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The surfaces and the slice surfaces -/

/-- The surfaces that a knot bounds in the ball are its slice surfaces. -/
theorem isSurfaceInBall_iff_isSliceSurface {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} :
    IsSurfaceInBall K S g ↔ IsSliceSurface K S g :=
  Iff.rfl

/-- The four-ball genus of a knot is the slice genus of the knot. -/
theorem fourBallGenus_eq_sliceGenus : fourBallGenus K = sliceGenus K :=
  rfl

/-- **The flat disc.**  The closed unit disc of the plane `x₂ = x₃ = 0` is a surface of genus
zero that the unknot of the three-sphere bounds in the ball, and the four-ball genus of the
unknot is zero. -/
theorem isSurfaceInBall_flatDisc :
    IsSurfaceInBall unknot.toSphere {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 ∧
      fourBallGenus unknot.toSphere = 0 :=
  isSliceSurface_flatDisc

/-! ### The least genus of a surface in the ball -/

/-- **The four-ball genus is the least genus of a slice surface, and it is attained.**  Every
knot of the three-sphere has a slice surface whose genus is the four-ball genus, and no slice
surface of the knot has smaller genus. -/
theorem isLeast_fourBallGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsLeast {g | ∃ S, IsSurfaceInBall K S g} (fourBallGenus K) :=
  ⟨(exists_isSliceSurface_sliceGenus_and_le_genus K).1,
    fun _ ⟨_, h⟩ => sliceGenus_le_of_isSliceSurface h⟩

/-- A knot has four-ball genus `g` exactly when it has a slice surface of genus `g` and none of
smaller genus. -/
theorem fourBallGenus_eq_iff {g : ℕ} :
    fourBallGenus K = g ↔ (∃ S, IsSurfaceInBall K S g) ∧
      ∀ g' S', IsSurfaceInBall K S' g' → g ≤ g' := by
  obtain ⟨S, h⟩ := (isLeast_fourBallGenus K).1
  exact sliceGenus_eq_iff h

/-! ### Values -/

/-- The unknot of the three-sphere bounds the flat disc in the ball: its four-ball genus is
zero. -/
theorem fourBallGenus_unknot : fourBallGenus unknot.toSphere = 0 :=
  isSliceSurface_flatDisc.2

/-- **The four-ball genus of the trefoil is one.**  The trefoil `T(2, 3)` bounds a Milnor fibre
of genus one pushed into the ball, and it bounds no disc in the ball. -/
theorem fourBallGenus_trefoil (h : Int.gcd 2 3 = 1) : fourBallGenus (torusKnot 2 3 h) = 1 :=
  sliceGenus_torusKnot_two_three h

/-- **The four-ball genus of a torus knot.**  For coprime positive `p` and `q`, twice the
four-ball genus of the torus knot `T(p, q)` is `(p - 1)(q - 1)`. -/
theorem two_mul_fourBallGenus_torusKnot {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    2 * fourBallGenus (torusKnot (p : ℤ) (q : ℤ) h) = (p - 1) * (q - 1) :=
  two_mul_sliceGenus_torusKnot hp hq h

/-- Every natural number is a four-ball genus: the torus knot `T(2, 2 g + 1)` has four-ball
genus `g`. -/
theorem fourBallGenus_torusKnot_two (g : ℕ)
    (h : Int.gcd ((2 : ℕ) : ℤ) ((2 * g + 1 : ℕ) : ℤ) = 1) :
    fourBallGenus (torusKnot ((2 : ℕ) : ℤ) ((2 * g + 1 : ℕ) : ℤ) h) = g := by
  have h2 := two_mul_fourBallGenus_torusKnot (p := 2) (q := 2 * g + 1) (by norm_num)
    (by omega) h
  have h3 : (2 - 1) * (2 * g + 1 - 1) = 2 * g := by
    rw [Nat.add_sub_cancel]
    norm_num
  omega

/-- The four-ball genus of `T(2, 5)` is two and that of `T(3, 4)` is three. -/
theorem fourBallGenus_torusKnot_values (h₁ : Int.gcd 2 5 = 1) (h₂ : Int.gcd 3 4 = 1) :
    fourBallGenus (torusKnot 2 5 h₁) = 2 ∧ fourBallGenus (torusKnot 3 4 h₂) = 3 := by
  have h25 := two_mul_fourBallGenus_torusKnot (p := 2) (q := 5) (by norm_num) (by norm_num) h₁
  have h34 := two_mul_fourBallGenus_torusKnot (p := 3) (q := 4) (by norm_num) (by norm_num) h₂
  exact ⟨Nat.eq_of_mul_eq_mul_left two_pos h25, Nat.eq_of_mul_eq_mul_left two_pos h34⟩

/-- The left and the right trefoil of `ℝ³`, seen in the three-sphere, have four-ball genus
one: the right trefoil is isotopic to the torus knot `T(3, 2)`, and the left trefoil is its
mirror image. -/
theorem fourBallGenus_leftTrefoil :
    fourBallGenus leftTrefoil.toSphere = 1 ∧ fourBallGenus rightTrefoil.toSphere = 1 := by
  have hr : fourBallGenus rightTrefoil.toSphere = 1 := by
    rw [fourBallGenus_eq_sliceGenus, sliceGenus_eq_of_isotopic
      (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      ← sliceGenus_torusKnot_swap 2 3 (by decide) (by decide)]
    exact sliceGenus_torusKnot_two_three (by decide)
  exact ⟨(sliceGenus_mirror_toSphere leftTrefoil).symm.trans hr, hr⟩

/-! ### The three conditions on the surfaces -/

/-- **The surfaces are smooth.**  The cone on the trefoil `T(2, 3)`, the union of the segments
from the origin to the points of the knot, is a disc in the ball whose points on the unit sphere
are the points of the knot.  It is not counted, because it is not smooth at the origin: the
four-ball genus of the trefoil is not zero. -/
theorem cone_trefoil_isOfType_and_fourBallGenus_ne_zero (h : Int.gcd 2 3 = 1)
    {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {y | ∃ x ∈ (torusKnot 2 3 h).carrier, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y = t • (x : EuclideanSpace ℝ (Fin 4))}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' (torusKnot 2 3 h).carrier ∧
      Surface.IsOfType ↥S 0 1 0 ∧ fourBallGenus (torusKnot 2 3 h) ≠ 0 := by
  subst hS
  refine ⟨cone_inter_sphere _, isOfType_cone _, ?_⟩
  rw [fourBallGenus_trefoil h]
  exact one_ne_zero

/-- **The surfaces end on the knot.**  The flat disc, the closed unit disc of the plane
`x₂ = x₃ = 0`, is a smooth properly embedded disc of the ball: it gives the unknot the four-ball
genus zero.  It ends on the unknot and not on the trefoil `T(2, 3)`, and it is not counted for
the trefoil, whose four-ball genus is not zero. -/
theorem isSurfaceInBall_flatDisc_fourBallGenus_unknot (h : Int.gcd 2 3 = 1)
    {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}) :
    IsSurfaceInBall unknot.toSphere S (fourBallGenus unknot.toSphere) ∧
      (∀ g, ¬ IsSurfaceInBall (torusKnot 2 3 h) S g) ∧
      fourBallGenus unknot.toSphere < fourBallGenus (torusKnot 2 3 h) := by
  subst hS
  rw [fourBallGenus_unknot, fourBallGenus_trefoil h]
  refine ⟨isSliceSurface_flatDisc.1, fun g hS => ?_, Nat.zero_lt_one⟩
  -- the point of parameter `0` of the trefoil is not in the plane `x₂ = x₃ = 0`
  have hmem : (torusKnot 2 3 h 0 0 : EuclideanSpace ℝ (Fin 4)) ∈
      Subtype.val '' (torusKnot 2 3 h).carrier :=
    ⟨_, Link.apply_mem_carrier _ 0 0, rfl⟩
  rw [← hS.2.1] at hmem
  have h2 : (torusKnot 2 3 h 0 0 : EuclideanSpace ℝ (Fin 4)) 2 = 0 := hmem.1.1
  have hs : ((√2)⁻¹ : ℝ) ≠ 0 := by positivity
  simp [coe_torusKnot, torusPoint] at h2

/-- **The surfaces are properly embedded.**  The half `x₂ ≥ 0` of the ellipsoid
`x₀² + x₁² + 2 x₂² = 1` of the hyperplane `x₃ = 0` is a disc whose points on the unit sphere are
the points of the unknot, a surface whose genus is the four-ball genus of the unknot.  But it is
tangent to the sphere along the unknot: it is not a slice surface of the unknot for any genus,
and a surface that lies in the sphere is not one either. -/
theorem not_isSurfaceInBall_fourBallGenus_of_tangent {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' unknot.toSphere.carrier ∧
      Surface.IsOfType ↥S (fourBallGenus unknot.toSphere) 1 0 ∧
      (∀ g, ¬ IsSurfaceInBall unknot.toSphere S g) ∧
      ∀ T : Set (EuclideanSpace ℝ (Fin 4)), T ⊆ Metric.sphere 0 1 →
        ¬ IsSurfaceInBall K T (fourBallGenus K) :=
  ⟨(not_isSliceSurface_tangentDisc hS).1, (not_isSliceSurface_tangentDisc hS).2.1,
    (not_isSliceSurface_tangentDisc hS).2.2, fun _ hT => not_isSliceSurface_of_subset_sphere hT⟩

/-- **The genus is the genus of the surface, and the least one is taken.**  The unknot also
bounds a slice surface of genus one, while its four-ball genus is zero; and a slice surface of
genus `g` of a knot has the four-ball genus of the knot as its genus only if `g` is the
four-ball genus. -/
theorem fourBallGenus_unknot_lt_one_and_exists_isSurfaceInBall :
    (∃ S, IsSurfaceInBall unknot.toSphere S 1) ∧ fourBallGenus unknot.toSphere < 1 ∧
      ∀ (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ), IsSurfaceInBall K S g →
        (IsSurfaceInBall K S (fourBallGenus K) ↔ g = fourBallGenus K) :=
  ⟨exists_isSliceSurface_unknot_genus_one.1, exists_isSliceSurface_unknot_genus_one.2,
    fun _ _ h => isSliceSurface_sliceGenus_iff h⟩

/-! ### The four-ball genus and the genus -/

/-- The four-ball genus of a knot is at most its genus: a Seifert surface of the least genus,
pushed into the ball, is a slice surface. -/
theorem fourBallGenus_le_genus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    fourBallGenus K ≤ genus K :=
  (exists_isSliceSurface_sliceGenus_and_le_genus K).2

/-- **The four-ball genus can be less than the genus.**  The folded trefoil is not isotopic to
the unknot, so its genus is not zero, but it bounds a disc in the ball: its four-ball genus is
zero. -/
theorem fourBallGenus_foldedTrefoil :
    fourBallGenus foldedTrefoil.toSphere = 0 ∧
      fourBallGenus foldedTrefoil.toSphere < genus foldedTrefoil.toSphere ∧
      ¬ foldedTrefoil.toSphere.IsotopicB unknot.toSphere :=
  ⟨sliceGenus_foldedTrefoil.2.2.1, sliceGenus_foldedTrefoil_lt_genus,
    sliceGenus_foldedTrefoil.2.2.2.1⟩

/-- The square knots, the connected sums of the left and the right trefoil, are not isotopic to
the unknot, and their four-ball genus is zero. -/
theorem fourBallGenus_squareKnot
    (J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum leftTrefoil rightTrefoil J) :
    fourBallGenus J.toSphere = 0 ∧ ¬ J.toSphere.IsotopicB unknot.toSphere :=
  sliceGenus_squareKnot.2 J h

/-- For a positive knot the four-ball genus is the genus. -/
theorem fourBallGenus_eq_genus_of_isPositive (hK : IsPositive K) :
    fourBallGenus K = genus K := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  exact (KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere hK hD).2

/-! ### Invariance -/

/-- The four-ball genus is an isotopy invariant. -/
theorem fourBallGenus_eq_of_isotopic (h : K.IsotopicB K') :
    fourBallGenus K = fourBallGenus K' :=
  sliceGenus_eq_of_isotopic h

/-- The four-ball genus does not depend on the orientation of the knot. -/
theorem fourBallGenus_reverse : fourBallGenus K.reverse = fourBallGenus K :=
  sliceGenus_reverse

/-- A knot of `ℝ³` and its mirror image, seen in the three-sphere, have the same four-ball
genus. -/
theorem fourBallGenus_mirror_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    fourBallGenus L.mirror.toSphere = fourBallGenus L.toSphere :=
  sliceGenus_mirror_toSphere L

/-! ### Concordance and connected sums -/

/-- A knot of the three-sphere that is concordant to the unknot has four-ball genus zero. -/
theorem fourBallGenus_eq_zero_of_concordant (h : Concordant K unknot.toSphere) :
    fourBallGenus K = 0 :=
  (sliceGenus_eq_zero_of_concordant h).2

/-- Every connected sum of a knot of `ℝ³` with its reversed mirror image has four-ball genus
zero, whatever the four-ball genus of the knot is. -/
theorem fourBallGenus_eq_zero_of_isConnectedSum_mirror_reverse
    {k J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k k.mirror.reverse J) : fourBallGenus J.toSphere = 0 :=
  (sliceGenus_eq_zero_of_isConnectedSum_mirror_reverse h).2

/-- The four-ball genus is not additive under connected sum: the left and the right trefoil
have four-ball genus one, and every connected sum of them has four-ball genus zero. -/
theorem fourBallGenus_squareKnot_lt_add
    (J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum leftTrefoil rightTrefoil J) :
    fourBallGenus J.toSphere <
      fourBallGenus leftTrefoil.toSphere + fourBallGenus rightTrefoil.toSphere := by
  rw [(fourBallGenus_squareKnot J h).1, fourBallGenus_leftTrefoil.1, fourBallGenus_leftTrefoil.2]
  exact Nat.zero_lt_two

/-! ### Rasmussen's bound -/

/-- Rasmussen's invariant of an oriented diagram of a knot is at most twice the four-ball genus
of the knot in absolute value. -/
theorem abs_rasmussenS_le_two_mul_fourBallGenus {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) :
    |KhovanovB.rasmussenS D o| ≤ 2 * (fourBallGenus K : ℤ) :=
  KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hD

end Knot
