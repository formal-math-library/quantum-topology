/-
Tests for slice knots.
-/
import Canon.Knot.SliceKnot
import Canon.Knot.Concordance.Sanity
import Canon.Knot.FourBallGenus
import Canon.Knot.Slice.Sanity
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Lee.KnotValues

/-!
# Tests for `Knot.IsSlice`

Throughout, `unknot.toSphere` is the unknot of the three-sphere and `torusKnot p q h` is the
torus knot `T(p, q)` of the three-sphere.

* The surfaces of `Knot.IsSlice.IsSurface` are the slice surfaces of `Knot.IsSliceSurface`, so
  being slice is having slice genus zero, and four-ball genus zero; the flat disc is such a
  surface for the unknot.
* A knot is slice exactly when it bounds a slice surface of genus zero, a smooth disc properly
  embedded in the ball; every knot has slice surfaces, so a slice knot is never slice for want
  of surfaces.
* The three conditions on the surfaces.  The cone on the trefoil is a disc in the ball that
  ends on the trefoil, but it is not smooth; the flat disc is a smooth properly embedded disc,
  but it ends on the unknot; a disc that touches the sphere along the unknot is not properly
  embedded; the trefoil bounds a slice surface of genus one.  None of them makes the trefoil
  slice.
* Examples: the unknot and every knot isotopic to it; the folded trefoil and the square knots,
  which are not trivial; every connected sum of a knot with its reversed mirror image; every
  knot concordant to the unknot.
* Knots that are not slice: the trefoil `T(2, 3)`; more generally, for coprime positive `p` and
  `q` the torus knot `T(p, q)` is slice only if `p = 1` or `q = 1`; a positive knot is slice only
  if its genus is zero; a knot with a diagram whose invariant `s` is not zero.
* Being slice is invariant under isotopy and under the change of orientation, and a knot of
  `ℝ³` is slice exactly when its mirror image is.
-/

namespace Knot

open scoped Manifold

variable {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The slice genus and the slice discs -/

/-- The surfaces of the definition are the slice surfaces of the knot. -/
theorem isSurface_iff_isSliceSurface {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} :
    IsSlice.IsSurface K S g ↔ IsSliceSurface K S g :=
  Iff.rfl

/-- **Being slice is having slice genus zero**: the least genus of a slice surface is the slice
genus. -/
theorem isSlice_iff_sliceGenus_eq_zero : IsSlice K ↔ sliceGenus K = 0 :=
  Iff.rfl

/-- **The flat disc.**  The closed unit disc of the plane `x₂ = x₃ = 0` is a slice surface of
genus zero of the unknot of the three-sphere, and the unknot is slice. -/
theorem isSurface_flatDisc :
    IsSlice.IsSurface unknot.toSphere {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 ∧
      IsSlice unknot.toSphere :=
  isSliceSurface_flatDisc

/-- Being slice is having four-ball genus zero. -/
theorem isSlice_iff_fourBallGenus_eq_zero : IsSlice K ↔ fourBallGenus K = 0 :=
  Iff.rfl

/-- **A knot is slice exactly when it bounds a disc in the ball**: a slice surface of genus
zero.  Every knot of the three-sphere has a slice surface whose genus is the slice genus, so a
knot whose slice genus is zero does bound such a disc. -/
theorem isSlice_iff_exists_isSliceSurface : IsSlice K ↔ ∃ S, IsSliceSurface K S 0 := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := (exists_isSliceSurface_sliceGenus_and_le_genus K).1
    exact ⟨S, isSlice_iff_sliceGenus_eq_zero.1 h ▸ hS⟩
  · rintro ⟨S, hS⟩
    exact Nat.le_zero.1 (sliceGenus_le_of_isSliceSurface hS)

/-! ### Examples -/

/-- The unknot of the three-sphere is slice: it bounds the flat disc. -/
theorem isSlice_unknot : IsSlice unknot.toSphere :=
  isSliceSurface_flatDisc.2

/-- Every knot isotopic to the unknot is slice. -/
theorem isSlice_of_isotopic_unknot (h : K.IsotopicB unknot.toSphere) : IsSlice K :=
  (sliceGenus_eq_zero_of_isotopic_unknot h).2

/-- **A slice knot that is not trivial.**  The folded trefoil is slice, and it is not isotopic
to the unknot. -/
theorem isSlice_foldedTrefoil :
    IsSlice foldedTrefoil.toSphere ∧ ¬ foldedTrefoil.toSphere.IsotopicB unknot.toSphere :=
  ⟨sliceGenus_foldedTrefoil.2.2.1, sliceGenus_foldedTrefoil.2.2.2.1⟩

/-- **The square knots are slice.**  Every connected sum of the left and the right trefoil is
slice, and it is not isotopic to the unknot. -/
theorem isSlice_squareKnot (J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum leftTrefoil rightTrefoil J) :
    IsSlice J.toSphere ∧ ¬ J.toSphere.IsotopicB unknot.toSphere :=
  sliceGenus_squareKnot.2 J h

/-- Every connected sum of a knot of `ℝ³` with its reversed mirror image is slice. -/
theorem isSlice_of_isConnectedSum_mirror_reverse
    {k J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k k.mirror.reverse J) : IsSlice J.toSphere :=
  (sliceGenus_eq_zero_of_isConnectedSum_mirror_reverse h).2

/-- A knot that is concordant to the unknot is slice. -/
theorem isSlice_of_concordant_unknot (h : Concordant K unknot.toSphere) : IsSlice K :=
  (sliceGenus_eq_zero_of_concordant h).2

/-! ### Knots that are not slice -/

/-- **The trefoil is not slice.**  The slice genus of the torus knot `T(2, 3)` is one. -/
theorem not_isSlice_trefoil (h : Int.gcd 2 3 = 1) : ¬ IsSlice (torusKnot 2 3 h) := fun hs =>
  one_ne_zero ((sliceGenus_torusKnot_two_three h).symm.trans hs)

/-- For coprime positive `p` and `q`, the torus knot `T(p, q)` is slice exactly when `p = 1` or
`q = 1`, that is, when it is the unknot. -/
theorem isSlice_torusKnot_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    IsSlice (torusKnot (p : ℤ) (q : ℤ) h) ↔ p = 1 ∨ q = 1 := by
  have h2 := two_mul_sliceGenus_torusKnot hp hq h
  constructor
  · intro hs
    rw [show sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) = 0 from hs, mul_zero] at h2
    rcases Nat.mul_eq_zero.1 h2.symm with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro hpq
    have h0 : (p - 1) * (q - 1) = 0 := by
      rcases hpq with rfl | rfl <;> simp
    show sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) = 0
    omega

/-- The invariant `s` of every oriented diagram of a slice knot is zero; so a knot with a
diagram whose invariant is not zero is not slice. -/
theorem IsSlice.rasmussenS_eq_zero (h : IsSlice K) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) : KhovanovB.rasmussenS D o = 0 := by
  have hb := KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hD
  rw [show sliceGenus K = 0 from h] at hb
  exact abs_eq_zero.1 (le_antisymm (by simpa using hb) (abs_nonneg _))

/-- A positive knot is slice exactly when its genus is zero. -/
theorem isSlice_iff_genus_eq_zero_of_isPositive (hK : IsPositive K) :
    IsSlice K ↔ genus K = 0 := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have h := (KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere hK hD).2
  show sliceGenus K = 0 ↔ genus K = 0
  rw [h]

/-! ### The three conditions on the surfaces -/

/-- **The surfaces are smooth.**  The cone on the trefoil `T(2, 3)`, the union of the segments
from the origin to the points of the knot, is a disc in the ball whose points on the unit sphere
are the points of the knot.  It is not smooth at the origin: it is not a slice surface of the
trefoil, and it does not make the trefoil slice. -/
theorem cone_trefoil_isOfType_and_not_isSlice (h : Int.gcd 2 3 = 1)
    {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {y | ∃ x ∈ (torusKnot 2 3 h).carrier, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y = t • (x : EuclideanSpace ℝ (Fin 4))}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' (torusKnot 2 3 h).carrier ∧
      Surface.IsOfType ↥S 0 1 0 ∧ (∀ g, ¬ IsSlice.IsSurface (torusKnot 2 3 h) S g) ∧
      ¬ IsSlice (torusKnot 2 3 h) := by
  subst hS
  refine ⟨cone_inter_sphere _, isOfType_cone _, fun g hg => ?_, not_isSlice_trefoil h⟩
  have h0 : g = 0 := hg.2.2.genus_eq_of_isOfType (isOfType_cone _)
  exact not_isSlice_trefoil h (isSlice_iff_exists_isSliceSurface.2 ⟨_, h0 ▸ hg⟩)

/-- **The surfaces end on the knot.**  The flat disc, the closed unit disc of the plane
`x₂ = x₃ = 0`, is a smooth properly embedded disc of the ball.  It ends on the unknot, which is
slice; it does not end on the trefoil `T(2, 3)`, of which it is not a slice surface, and it does
not make the trefoil slice. -/
theorem isSurface_flatDisc_unknot_not_trefoil (h : Int.gcd 2 3 = 1)
    {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}) :
    IsSlice.IsSurface unknot.toSphere S 0 ∧ IsSlice unknot.toSphere ∧
      (∀ g, ¬ IsSlice.IsSurface (torusKnot 2 3 h) S g) ∧ ¬ IsSlice (torusKnot 2 3 h) := by
  subst hS
  refine ⟨isSurface_flatDisc.1, isSlice_unknot, fun g hS => ?_, not_isSlice_trefoil h⟩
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
the points of the unknot.  It is tangent to the sphere along the unknot, and it is not a slice
surface of the unknot for any genus; the unknot is slice for another reason, the flat disc. -/
theorem not_isSurface_of_tangent {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S = {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' unknot.toSphere.carrier ∧
      (∀ g, ¬ IsSlice.IsSurface unknot.toSphere S g) ∧ IsSlice unknot.toSphere :=
  ⟨(not_isSliceSurface_tangentDisc hS).1, (not_isSliceSurface_tangentDisc hS).2.2, isSlice_unknot⟩

/-- **The genus of the surface is zero.**  The trefoil `T(2, 3)` bounds a slice surface of
genus one and is not slice; the unknot also bounds a slice surface of genus one, and it is
slice, because the least genus counts. -/
theorem exists_isSurface_genus_one_and_not_isSlice_trefoil (h : Int.gcd 2 3 = 1) :
    (∃ S, IsSlice.IsSurface (torusKnot 2 3 h) S 1) ∧ ¬ IsSlice (torusKnot 2 3 h) ∧
      (∃ S, IsSlice.IsSurface unknot.toSphere S 1) ∧ IsSlice unknot.toSphere := by
  obtain ⟨S, hS⟩ := (exists_isSliceSurface_sliceGenus_and_le_genus (torusKnot 2 3 h)).1
  rw [sliceGenus_torusKnot_two_three h] at hS
  exact ⟨⟨S, hS⟩, not_isSlice_trefoil h, exists_isSliceSurface_unknot_genus_one.1, isSlice_unknot⟩

/-! ### Invariance -/

/-- Being slice is invariant under isotopy. -/
theorem IsSlice.of_isotopic (h : IsSlice K) (hi : K.IsotopicB K') : IsSlice K' :=
  (sliceGenus_eq_of_isotopic hi).symm.trans h

/-- A knot is slice exactly when the knot with the opposite orientation is. -/
theorem isSlice_reverse : IsSlice K.reverse ↔ IsSlice K := by
  show sliceGenus K.reverse = 0 ↔ sliceGenus K = 0
  rw [sliceGenus_reverse]

/-- A knot of `ℝ³` is slice exactly when its mirror image is. -/
theorem isSlice_mirror_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsSlice L.mirror.toSphere ↔ IsSlice L.toSphere := by
  show sliceGenus L.mirror.toSphere = 0 ↔ sliceGenus L.toSphere = 0
  rw [sliceGenus_mirror_toSphere]

end Knot
