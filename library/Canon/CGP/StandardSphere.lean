/-
The standard decorated spheres `S²_U`.
-/
import Canon.Lemmas.CGP.PairLoop
import Canon.Lemmas.CGP.PlaneVector

/-!
# The standard decorated spheres `S²_U`

For a finite sequence `U = ((U₁, ε₁), …, (Uₙ, εₙ))` of homogeneous weight modules of the unrolled
quantum group with signs, such that `F(U)` has degree `0̄`, Blanchet, Costantino, Geer and
Patureau-Mirand consider the sphere `S² = ℂ ∪ {∞}` with the framed points `p_k` at the complex
numbers `k = 1, …, n`, framed along the positive imaginary axis and coloured by `(U_k, ε_k)`,
with the zero Lagrangian subspace and the class compatible with the colours.  The state spaces
of these spheres are described by the morphisms of the category of weight modules, and the
decorated spheres `Ŝ_k` are the spheres of the sequences `((V_0, +), (σ^k, +), (V_0, -))` and
`((V_0, +), (V_0, -))`.

## Main definitions

* `CGP.DecoratedSurface.IsStandardSphere.planeVector s z`: the point of the unit sphere of space
  given by the complex number `z`, at the scale `s`.
* `CGP.DecoratedSurface.standardSphere U d hd h0`: the sphere `S²_U`, for degrees `d` of the
  modules of `U` which add up, with the signs, to zero.
* `CGP.DecoratedSurface.IsStandardSphere U S`: the decorated surface `S` is the sphere `S²_U`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

namespace DecoratedSurface

variable {r : ℕ}

/-- The point of the sphere `S² = ℂ ∪ {∞}` given by the complex number `z`, at the scale `s`, as
a vector of space: the unit vector `(2a, 2b, 1 - a² - b²) / (1 + a² + b²)`, where
`a + i b = s (z - 1) - 1`.  Its stereographic projection from the point `(0, 0, -1)`, which is
the point `∞`, is `s (z - 1) - 1`: the real axis is the great circle `y = 0`, the number `1` is
the point `(-1, 0, 0)` and the number `1 + 2 / s` is the point `(1, 0, 0)`. -/
def IsStandardSphere.planeVector (s : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq (s * (z - 1) - 1))⁻¹ •
    !₂[2 * (s * (z - 1) - 1).re, 2 * (s * (z - 1) - 1).im, 1 - Complex.normSq (s * (z - 1) - 1)]

/-- The point given by the complex number `z` at the scale `s` is the point of the sphere of
stereographic coordinates `(s (Re z - 1) - 1, s Im z)`. -/
theorem IsStandardSphere.planeVector_eq (s : ℝ) (z : ℂ) :
    IsStandardSphere.planeVector s z = stereoVector (s * (z.re - 1) - 1) (s * z.im) := by
  refine (stereoVector_re_im _).trans ?_
  simp

/-- The scale of the plane for a sequence of `n` terms: `2 / (n - 1)` for `n ≥ 2`, at which the
numbers `1` and `n` are the points `(-1, 0, 0)` and `(1, 0, 0)`, and `2` for `n ≤ 1`. -/
def IsStandardSphere.scale (n : ℕ) : ℝ :=
  2 / max ((n : ℝ) - 1) 1

theorem IsStandardSphere.scale_pos (n : ℕ) : 0 < IsStandardSphere.scale n :=
  div_pos (by norm_num) (lt_max_of_lt_right one_pos)

/-- The place of the point `p_{k+1}` of the standard sphere of a sequence of `n` terms: the
point of the sphere given by the complex number `k + 1`, at the scale of `n`. -/
def IsStandardSphere.point (n k : ℕ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨IsStandardSphere.planeVector (IsStandardSphere.scale n) ((k : ℂ) + 1),
    mem_sphere_zero_iff_norm.2 (by
      rw [IsStandardSphere.planeVector_eq]
      exact norm_stereoVector _ _)⟩

/-- The places of the points are on the great circle `y = 0`. -/
theorem IsStandardSphere.point_apply_one (n k : ℕ) : (IsStandardSphere.point n k).1 1 = 0 := by
  change IsStandardSphere.planeVector _ _ 1 = 0
  rw [IsStandardSphere.planeVector_eq, stereoVector_apply_one]
  simp

/-- Distinct points have distinct places. -/
theorem IsStandardSphere.point_injective (n : ℕ) :
    Function.Injective (IsStandardSphere.point n) := by
  intro k j h
  have h' := congrArg Subtype.val h
  change IsStandardSphere.planeVector _ _ = IsStandardSphere.planeVector _ _ at h'
  rw [IsStandardSphere.planeVector_eq, IsStandardSphere.planeVector_eq, stereoVector_inj] at h'
  have h1 := sub_left_injective (mul_left_cancel₀ (IsStandardSphere.scale_pos n).ne'
    (sub_left_injective h'.1))
  exact_mod_cast (by simpa using h1 : (k : ℝ) = j)

/-- The point `∞ = (0, 0, -1)` is not the place of a point. -/
theorem IsStandardSphere.bottomPole_ne_point (n k : ℕ) :
    bottomPole ≠ IsStandardSphere.point n k := by
  intro h
  have h' := congrArg Subtype.val h
  change EuclideanSpace.single 2 (-1 : ℝ) = IsStandardSphere.planeVector _ _ at h'
  rw [IsStandardSphere.planeVector_eq] at h'
  exact stereoVector_ne_bottom _ _ h'.symm

/-- The marked point `p_{k+1}` of the standard sphere of the sequence `U`, whose modules have the
degrees `d`: the point at the complex number `k + 1`, framed by the vector `(0, 1, 0)` of space,
with the colour and the sign of the term of `U` of index `k`. -/
def IsStandardSphere.mark (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) (k : Fin U.length) :
    MarkedPoint r (ClosedOrientedManifold.sphere 2) :=
  sphereMark r (IsStandardSphere.point U.length k) (IsStandardSphere.point_apply_one _ _)
    U[k].2 U[k].1 (d k) (hd k)

/-- The places of the marked points of the standard sphere. -/
theorem IsStandardSphere.point_mem (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) (k : Fin U.length) :
    IsStandardSphere.point U.length k ∈
      MarkedPoint.pt '' Set.range (IsStandardSphere.mark U d hd) :=
  ⟨_, Set.mem_range_self k, rfl⟩

/-- The class of the standard sphere of the sequence `U`, whose modules have the degrees `d`:
the sum over `k ≥ 2` of the classes of the pairs `(p₁, p_k)` with the values `-ε_k d_k`, in the
complement of the marked points, relative to the base point `(0, 0, -1)`. -/
def IsStandardSphere.sphereClass (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) :
    relativeCohomology ℤ ↥(MarkedPoint.pt '' Set.range (IsStandardSphere.mark U d hd))ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range fun _ : Fin 1 => bottomPole) 1 :=
  anchoredClass (MarkedPoint.pt '' Set.range (IsStandardSphere.mark U d hd))
    (fun k : Fin U.length => IsStandardSphere.point U.length k)
    (fun k => IsStandardSphere.point_apply_one _ _)
    (fun _ _ h => Fin.ext (IsStandardSphere.point_injective _ h))
    (IsStandardSphere.point_mem U d hd) _ (subsingleton_preimage_range_const bottomPole)
    fun k => if U[k].2 then -d k else d k

/-- When the degree `∑ ε_k d_k` of `F(U)` is zero, the class of the standard sphere takes the
value `-ε_k d_k` on every loop that runs once, in the positive sense, along the boundary of a
disc around the point `p_k` containing no other marked point. -/
theorem IsStandardSphere.evalLoop_sphereClass (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) (k : Fin U.length)
    {y : ↥(MarkedPoint.pt '' Set.range (IsStandardSphere.mark U d hd))ᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (MarkedPoint.pt '' Set.range (IsStandardSphere.mark U d hd))
      (IsStandardSphere.point U.length k) γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (IsStandardSphere.sphereClass U d hd) = if U[k].2 then -d k else d k := by
  by_cases hk : (k : ℕ) = 0
  · refine (h.evalLoop_anchoredClass_zero _ (subsingleton_preimage_range_const bottomPole)
      _ _ _ _ _ k hk).trans ?_
    have hneg : ∑ j : Fin U.length, (if U[j].2 then -d j else d j) = 0 := by
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h0]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have key : ∀ j : Fin U.length,
        (if (j : ℕ) = 0 then 0 else if U[j].2 then -d j else d j) =
          (if U[j].2 then -d j else d j) -
            if j = k then (if U[k].2 then -d k else d k) else 0 := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp [hk]
      · have hj0 : (j : ℕ) ≠ 0 := fun hj0 => hj (Fin.ext (hj0.trans hk.symm))
        simp [hj, hj0]
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib, hneg,
      Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), zero_sub, neg_neg]
  · exact h.evalLoop_anchoredClass_of_ne_zero _ (subsingleton_preimage_range_const bottomPole)
      _ _ _ _ _ k hk

/-- The **standard decorated sphere `S²_U`** of the sequence `U = ((U₁, ε₁), …, (Uₙ, εₙ))` of
weight modules with signs, where `U_k` is homogeneous of degree `d k` and the degree
`∑ ε_k d_k` of `F(U)` is zero: the sphere `S²` with the base point `∞ = (0, 0, -1)` and the zero
Lagrangian subspace, the marked points `p₁, …, pₙ`, where `p_k` is at the complex number `k`, is
framed by the vector `(0, 1, 0)`, the image of the positive imaginary direction, and has the
colour `U_k` and the sign `ε_k`, and the class which is the sum over `k ≥ 2` of the classes of
the pairs `(p₁, p_k)` with the values `-ε_k d_k`: the pull-backs of the class of the circle along
the direction, around the line through `p₁` and `p_k`, of the points of the sphere.  This class
takes the value `-ε_k d_k` on every meridian of `p_k`; for `k = 1` this holds because the degree
of `F(U)` is zero. -/
def standardSphere (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  marks := Set.range (IsStandardSphere.mark U d hd)
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro - ⟨k, rfl⟩ - ⟨j, rfl⟩ h
    rw [Fin.ext (IsStandardSphere.point_injective _ h)]
  base_notMem := by
    rintro - ⟨-, ⟨k, rfl⟩, h⟩
    exact IsStandardSphere.bottomPole_ne_point _ _ h.symm
  cohomologyClass := IsStandardSphere.sphereClass U d hd
  exists_loop := by
    rintro - ⟨k, rfl⟩
    obtain ⟨y, γ, h⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      ((Set.finite_range (IsStandardSphere.mark U d hd)).image MarkedPoint.pt)
      (IsStandardSphere.point_mem U d hd k)
    exact ⟨y, γ, h, IsStandardSphere.evalLoop_sphereClass U d hd h0 k h⟩

/-- The decorated surface `S` at level `r` is the **standard decorated sphere `S²_U`** of the
sequence `U = ((U₁, ε₁), …, (Uₙ, εₙ))` of weight modules with signs: the modules `U_k` are
homogeneous, of degrees `d k` such that the degree `∑ ε_k d_k` of `F(U)` is zero, and `S` is the
sphere `S²` with the zero Lagrangian subspace whose marked points are `n` points `p₁, …, pₙ`,
where `p_k` is at the complex number `k` of `S² = ℂ ∪ {∞}`, is framed by the vector `(0, 1, 0)`,
which is directed along the positive imaginary axis, and has the colour `U_k` and the sign
`ε_k`, with the base point `∞` and the class compatible with the colours.

Here the sphere is the unit sphere of space, and the complex number `z` is its point
`planeVector s z` at the scale `s = 2 / (n - 1)` (`s = 2` for `n ≤ 1`): the points `1, …, n`
divide the half `z ≥ 0` of the great circle `y = 0` from `(-1, 0, 0)` to `(1, 0, 0)`, the points
`1, 2, 3` of a sequence of three terms are `(-1, 0, 0), (0, 0, 1), (1, 0, 0)` and the point `∞`
is `(0, 0, -1)`.  The class is the explicit class of `standardSphere`, which takes on every
meridian of `p_k` the degree of `U_k`, with the sign of `CGP.DecoratedSurface`.

See more: bcgp-non-semisimple-tqft p.17
Convention: `S² = ℂ ∪ {∞}` by the conformal chart `z ↦ σ⁻¹(s (z - 1) - 1)` of the unit sphere, `σ` the stereographic projection from `∞ = (0, 0, -1)`, `s = 2 / (n - 1)` (`2` for `n ≤ 1`); framings `(0, 1, 0)`; the base point is `∞`; the degrees of the `U_k` are data, as in `CGP.MarkedPoint`. -/
def IsStandardSphere (U : List (WeightModuleB r × Bool)) (S : DecoratedSurface r) : Prop :=
  ∃ (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0),
    S = standardSphere U d hd h0

end DecoratedSurface

end CGP
