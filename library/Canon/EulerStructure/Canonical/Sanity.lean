/-
Tests of the canonical correspondence between combinatorial and smooth Euler structures.
-/
import Canon.EulerStructure.Canonical
import Canon.EulerStructure.MaximalAbelianTorsion.Sanity
import Canon.Lemmas.EulerStructure.AddCycle
import Canon.Lemmas.EulerStructure.AnnulusCanonical
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.CanonicalSum
import Canon.Lemmas.EulerStructure.CircleBall
import Canon.Lemmas.EulerStructure.CircleLoop
import Canon.Lemmas.EulerStructure.Correspondence.Unique
import Canon.Lemmas.EulerStructure.IntegralityClosed
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.EulerStructure.TorusGridCanonical
import Canon.Lemmas.EulerStructure.TorusGridCorrespondence
import Canon.Lemmas.EulerStructure.TriangulatedCircleChain
import Canon.Lemmas.EulerStructure.TriangulatedCircleTorsion
import Canon.Lemmas.EulerStructure.TriangulatedCircleUnique
import Canon.Lemmas.EulerStructure.UnitCircleChain
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Triangulation.Interval
import Canon.Lemmas.Triangulation.IntervalCorner
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the singular field of a triangulation and the canonical correspondence

* The class of a triangulation is at least one, and a triangulation of class `C^r` is of every
  lower class: a smooth triangulation is a `C¹`-triangulation.  For `r = ∞` the notion is that
  of a smooth triangulation: the restriction to every closed simplex is smooth, with injective
  differential.
* The unit interval with one edge `(1 - t, t) ↦ t` is a triangulation of every class of a
  manifold with boundary, in particular smooth; the triangulation `(1 - t, t) ↦ t ^ 2` is of no
  class, its differential vanishes at a vertex.
* The class matters: the triangulation `(1 - t, t) ↦ F (t) / F (1)` of the unit interval, for
  the primitive `F` of `1 + |s - 1 / 2|`, is of class `C¹` and not of class `C²`.
* The field `TriangulationB.barycentreField` is tangent to the standard simplex and to its faces,
  vanishes on the simplex exactly at the barycentres of the faces, and the sum of the squares of
  the coordinates does not increase along it.
* Barycentres of simplices of a triangulation exist and are unique.
* On a `C¹` triangulation the singular field is determined by the triangulation, and its zeros
  are exactly the barycentres of the simplices.  On the unit interval with one edge it exists and
  is the field `t (1 - t) (1 - 2 t) d/dt`.
* For corresponding Euler structures the barycentres lie in closed balls, one in each component:
  elsewhere the nonsingular field is not opposite to the singular field, which vanishes at the
  barycentres.
* On every compact smooth manifold, with or without boundary, at most one combinatorial Euler
  structure of a triangulation corresponds to a smooth Euler structure.
* The closed connected manifolds: there the correspondence is that of the fields without zeros
  that are equal to the singular field outside an open ball.
* A manifold with boundary: on the unit interval, whose Euler characteristic is not zero, no
  combinatorial and smooth Euler structures correspond.
* A manifold with two components: on two circles the correspondence is the one on each circle.
* The circle `ℝ / ℤ` triangulated by the boundary of a triangle is a `C¹` triangulation of a
  closed manifold; its singular field is `t (1 - t) (1 - 2 t) / 3` times the unit field, for the
  fractional part `t` of three times the angle; and the Euler structure of the three half-edges
  running from the midpoints of the edges to their end points, in the direction of increasing
  angles, corresponds to the class of the unit field in this direction, and no other Euler
  structure corresponds to this class: not the one obtained by adding to the three half-edges
  the loop running once around the circle.
* The torsion of a smooth Euler structure needs a triangulation: the real line, which is not
  compact, has none, so no element is its torsion.  The torsion changes sign with the homology
  orientation, and at most one element is the torsion.
* Equivariance, `τ(M, h e, ω) = h τ(M, e, ω)`: if the combinatorial Euler structures `e'` and
  `h +ᵥ e'` of one triangulation correspond to the smooth Euler structures `e` and `e₂`, the
  torsion of `e₂` is `h` times the torsion of `e`.
* Integrality on closed connected orientable 3-manifolds: a torsion of a smooth Euler structure
  lies in the group ring `ℤ[H₁]` when `b₁ ≥ 2`, and in the second term of the filtration of
  `Q(H₁)` when `b₁ = 1`.
* On the circle `ℝ / ℤ` every `C¹` triangulation, with every combinatorial Euler structure
  corresponding to the smooth Euler structure of the unit vector field in the direction of
  increasing angles, computes the same torsion: that of the circle with one vertex and one edge.
* So this smooth Euler structure has a torsion.  For the homology orientation of the class of a
  point and the fundamental class an element is the torsion if and only if it is
  `- t (t - 1)⁻¹`, where `t` is the generator of `H₁(S¹)` of winding number `1`; for the opposite
  orientation the torsion is `t (t - 1)⁻¹`; and `- (t - 1)⁻¹`, the torsion of the combinatorial
  Euler structures one turn away, is not the torsion.
* On the circle the correspondence is a map: for each `C¹` triangulation at most one
  combinatorial Euler structure corresponds to this smooth Euler structure, and for the boundary
  of a triangle exactly one.
* The spheres: the triangulation of the sphere `Sⁿ` by the boundary of the `(n + 1)`-simplex,
  projected radially, is a smooth triangulation of a closed manifold of dimension `n`.
* A closed 3-manifold: on the 3-sphere of unit quaternions triangulated by the boundary of the
  4-simplex the singular field is written out in the frame `x i`, `x j`, `x k` and is continuous
  across the simplices; the combinatorial and the smooth Euler structures correspond, and the
  correspondence is a bijection, each set being a single point.  The torsion of the 3-sphere is `0`.
* A closed surface which is not simply connected: the torus `ℝ² / ℤ²` triangulated by the grid
  of nine squares cut along diagonals is smoothly triangulated, its singular field is continuous
  across the triangles and vanishes exactly at the fifty-four barycentres, and a combinatorial
  and a smooth Euler structure of the torus correspond.
* On this torus, in the domain of Turaev's theorem, the correspondence is a bijection between two
  infinite sets, and it is equivariant for `H₁ = ℤ²`: the class of the loop with direction
  `(a, b)` adds `(-b, a)` to the winding numbers of the field.  In particular a corresponding
  pair, moved by a coordinate loop on the combinatorial side alone, corresponds no more.
* Another manifold with boundary: on the triangulated annulus the class of the field along the
  circle, directed outwards at the boundary, corresponds to a combinatorial Euler structure.
-/

namespace TriangulationB

open scoped Manifold ContDiff
open AbstractSimplicialComplex

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The class of a triangulation is at least one. -/
theorem IsOfClass.one_le {r : WithTop ℕ∞} [IsManifold I r M] {T : TriangulationB M}
    (h : T.IsOfClass I r) : 1 ≤ r :=
  h.1

/-- Fails.  No triangulation is of class `C⁰`: a differential is asked for. -/
theorem not_isOfClass_zero [IsManifold I 0 M] (T : TriangulationB M) : ¬ T.IsOfClass I 0 :=
  fun h => absurd h.1 (by norm_num)

/-- A triangulation of class `C^r` is of class `C^r'` for `1 ≤ r' ≤ r`.  In particular a smooth
triangulation of a smooth manifold, the case `r = ∞`, is a `C¹`-triangulation. -/
theorem IsOfClass.of_le {r r' : WithTop ℕ∞} [IsManifold I r M] [IsManifold I r' M]
    {T : TriangulationB M} (h : T.IsOfClass I r) (h1 : 1 ≤ r') (hle : r' ≤ r) :
    T.IsOfClass I r' := by
  refine ⟨h1, fun s hs => ?_⟩
  obtain ⟨g, hg, hC, hinj⟩ := h.2 s hs
  exact ⟨g, hg, hC.of_le hle, hinj⟩

/-- The smooth triangulations.  For the class `r = ∞` the condition on the class is empty, and
the notion is that of a smooth triangulation of a smooth manifold: for every simplex `s`, the
homeomorphism restricted to the closed simplex is smooth, through a function `g` agreeing with
it there, and the differential of the restriction is injective on the directions of the
simplex. -/
theorem isOfClass_infty_iff [IsManifold I ∞ M] (T : TriangulationB M) :
    T.IsOfClass I ∞ ↔ ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → M,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) y L →
        ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 :=
  ⟨fun h => h.2, fun h => ⟨mod_cast le_top, h⟩⟩

/-- A smooth triangulation of a smooth manifold is a `C¹`-triangulation. -/
theorem IsOfClass.isOfClass_one [IsManifold I ∞ M] [IsManifold I 1 M] {T : TriangulationB M}
    (h : T.IsOfClass I ∞) : T.IsOfClass I 1 :=
  h.of_le le_rfl (mod_cast le_top)

end Class

section Interval

/-- Example.  The unit interval, a manifold with boundary, is triangulated by one edge through
the map sending the point with barycentric coordinates `(1 - t, t)` to `t`, and this
triangulation is of every class `C^r`, `r ≥ 1`: it is a smooth triangulation, and a
`C¹`-triangulation. -/
theorem exists_isOfClass_unitInterval :
    ∃ h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval,
      (∀ y, (h y : ℝ) = (y : Fin 2 → ℝ) 1) ∧
        ∀ r : WithTop ℕ∞, 1 ≤ r → (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) r := by
  refine ⟨(Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval,
    fun y => rfl, fun r hr => ⟨hr, fun s hs => ?_⟩⟩
  refine ⟨fun w : Fin 2 → ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one (w 1), ?_, ?_, ?_⟩
  · intro y hy
    exact Subtype.ext (congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hy.1 (1 : Fin 2))))
  · exact unitInterval.contMDiffOn_projIcc_comp (F := Fin 2 → ℝ) (contDiff_apply ℝ ℝ (1 : Fin 2))
      fun w hw => mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)
  · intro y hy L hL v hv hsum hLv
    exact eq_zero_of_hasMFDerivWithinAt_coord (s := s)
      (fun w hw => congrArg Subtype.val
        (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2))))
      hy hL hv hsum hLv

/-- Non-example.  The map sending the point with barycentric coordinates `(1 - t, t)` to `t ^ 2`
is a triangulation of the unit interval by one edge which is smooth on the edge, but it is of
no class `C^r`: its differential vanishes at the vertex `t = 0`. -/
theorem exists_not_isOfClass_unitInterval :
    ∃ h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval,
      (∀ y, (h y : ℝ) = (y : Fin 2 → ℝ) 1 ^ 2) ∧
        ∀ r : WithTop ℕ∞, ¬ (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) r := by
  refine ⟨((Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval).trans
    unitInterval.sqHomeomorph, fun y => rfl, fun r h => ?_⟩
  obtain ⟨g, hg, hC, hinj⟩ := h.2 (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
  have hr : r ≠ 0 := fun h0 => absurd (h0 ▸ h.1) (by norm_num)
  have hy : (Pi.single 0 1 : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
    single_mem_closedFace (Finset.mem_univ _)
  have hL := ((hC _ hy).mdifferentiableWithinAt hr).hasMFDerivWithinAt
  have hgw : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = w 1 ^ 2 := fun w hw =>
    congrArg Subtype.val (hg ⟨w, closedFace_subset_realization _ Finset.univ_nonempty hw⟩ hw)
  have h0 := hasMFDerivWithinAt_sq_apply_eq_zero hgw hL
  have hv : (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ) = 0 :=
    hinj _ hy _ hL _ (fun i hi => absurd (Finset.mem_univ i) hi)
      (show ∑ i : Fin 2, (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ) i = 0 by simp) h0
  have := congrFun hv 1
  simp at this

/-- Example.  **The class matters.**  Let `F (t) = ∫₀ᵗ (1 + |s - 1 / 2|) ds`.  The map sending the
point with barycentric coordinates `(1 - t, t)` to `F (t) / F (1)` is a triangulation of the unit
interval by one edge which is of class `C¹` and not of class `C²`: the derivative of `F` is
positive and continuous, with a corner at `t = 1 / 2`. -/
theorem exists_isOfClass_one_not_isOfClass_two_unitInterval :
    ∃ h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval,
      (∀ y, (h y : ℝ) = (∫ s in (0 : ℝ)..(y : Fin 2 → ℝ) 1, (1 + |s - 1 / 2|)) /
        ∫ s in (0 : ℝ)..1, (1 + |s - 1 / 2|)) ∧
      (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) 1 ∧
        ¬ (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) 2 := by
  have hmem : ∀ w ∈ stdSimplex ℝ (Fin 2),
      unitInterval.cornerPrimitive (w 1) / unitInterval.cornerPrimitive 1 ∈ Set.Icc (0 : ℝ) 1 :=
    fun w hw => unitInterval.cornerPrimitive_div_mem (mem_Icc_of_mem_stdSimplex hw (1 : Fin 2))
  have hφ : ∀ t : ℝ, HasDerivAt
      (fun t => unitInterval.cornerPrimitive t / unitInterval.cornerPrimitive 1)
      ((1 + |t - 1 / 2|) / unitInterval.cornerPrimitive 1) t := fun t =>
    (unitInterval.hasDerivAt_cornerPrimitive t).div_const _
  refine ⟨((Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval).trans
    unitInterval.cornerHomeomorph, fun y => rfl, ⟨le_rfl, fun s hs => ?_⟩, fun h => ?_⟩
  · refine ⟨fun w : Fin 2 → ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one
      (unitInterval.cornerPrimitive (w 1) / unitInterval.cornerPrimitive 1), ?_, ?_, ?_⟩
    · intro y hy
      exact Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem _ hy.1)))
    · exact unitInterval.contMDiffOn_projIcc_comp (F := Fin 2 → ℝ)
        ((unitInterval.contDiff_cornerPrimitive.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).div_const _)
        fun w hw => hmem w hw.1
    · intro y hy L hL v hv hsum hLv
      exact eq_zero_of_hasMFDerivWithinAt_comp_coord (s := s) hφ
        (fun t => div_ne_zero (by positivity) unitInterval.cornerPrimitive_one_pos.ne')
        (fun w hw => congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem w hw.1)))
        hy hL hv hsum hLv
  · obtain ⟨g, hg, hC, -⟩ := h.2 (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
    have hgw : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)),
        (g w : ℝ) = unitInterval.cornerPrimitive (w 1) / unitInterval.cornerPrimitive 1 :=
      fun w hw =>
        congrArg Subtype.val (hg ⟨w, closedFace_subset_realization _ Finset.univ_nonempty hw⟩ hw)
    have hd := differentiableAt_deriv_of_contMDiffOn_two
      (φ := fun t => unitInterval.cornerPrimitive t / unitInterval.cornerPrimitive 1) hgw hC
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hderiv : deriv (fun t => unitInterval.cornerPrimitive t / unitInterval.cornerPrimitive 1)
        = fun t => deriv unitInterval.cornerPrimitive t / unitInterval.cornerPrimitive 1 :=
      funext fun t => deriv_div_const _
    rw [hderiv] at hd
    have hne := unitInterval.cornerPrimitive_one_pos.ne'
    have hcancel : (fun t => deriv unitInterval.cornerPrimitive t /
        unitInterval.cornerPrimitive 1 * unitInterval.cornerPrimitive 1) =
          deriv unitInterval.cornerPrimitive := funext fun t => div_mul_cancel₀ _ hne
    exact unitInterval.not_differentiableAt_deriv_cornerPrimitive
      (hcancel ▸ hd.mul_const (unitInterval.cornerPrimitive 1))

end Interval

section Field

variable {ι : Type*} [Fintype ι]

/-- On the hyperplane of coordinates of sum one the components of the field have sum zero: the
field is tangent to the standard simplex. -/
theorem sum_barycentreField (y : ι → ℝ) (hy : ∑ i, y i = 1) :
    ∑ i, barycentreField y i = 0 := by
  simp only [barycentreField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul]
  simp [sq]

/-- A component of the field vanishes where the coordinate does: the field is tangent to every
face of the standard simplex. -/
theorem barycentreField_apply_of_eq_zero (y : ι → ℝ) (i : ι) (h : y i = 0) :
    barycentreField y i = 0 := by
  simp [barycentreField, h]

/-- The field vanishes at the barycentre of every face. -/
theorem barycentreField_barycentre [DecidableEq ι] (s : Finset ι) :
    barycentreField (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) = 0 := by
  funext i
  simp only [barycentreField, Pi.zero_apply]
  by_cases hi : i ∈ s
  · have hs : (s.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    have h1 : ∑ j, (if j ∈ s then (s.card : ℝ)⁻¹ else 0) ^ 2 = (s.card : ℝ)⁻¹ := by
      have : ∀ j, (if j ∈ s then (s.card : ℝ)⁻¹ else 0) ^ 2
          = if j ∈ s then ((s.card : ℝ)⁻¹) ^ 2 else 0 := by
        intro j; split_ifs <;> simp
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [h1, if_pos hi, sub_self, mul_zero]
  · simp [hi]

/-- On the standard simplex the field vanishes exactly at the barycentres of the faces. -/
theorem barycentreField_eq_zero_iff [DecidableEq ι] (y : ι → ℝ) (hy : y ∈ stdSimplex ℝ ι) :
    barycentreField y = 0 ↔
      ∃ s : Finset ι, ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun i => y i ≠ 0, fun i => ?_⟩
    set S := ∑ j, y j ^ 2 with hS
    have hi : ∀ i, y i = 0 ∨ y i = S := by
      intro i
      have := congrFun h i
      simp only [barycentreField, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at this
      rcases this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1.symm
    have hsum : ∑ i, y i = 1 := hy.2
    have hcard : ((Finset.univ.filter fun i => y i ≠ 0).card : ℝ) * S = 1 := by
      rw [← hsum, ← Finset.sum_filter_ne_zero (s := Finset.univ) (f := y)]
      rw [Finset.sum_congr rfl (g := fun _ => S)]
      · simp
      · intro j hj
        rcases hi j with h0 | h1
        · exact absurd h0 (Finset.mem_filter.mp hj).2
        · exact h1
    by_cases h0 : y i = 0
    · simp [h0]
    · rw [if_pos (by simp [h0])]
      rcases hi i with h0' | h1
      · exact absurd h0' h0
      · rw [h1]
        exact eq_inv_of_mul_eq_one_right hcard
  · rintro ⟨s, hs⟩
    have : y = fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 := funext hs
    rw [this]
    exact barycentreField_barycentre s

/-- The function `∑ j, y j ^ 2` does not increase along the field on the standard simplex: its
derivative along the field, `2 * ∑ i, y i * barycentreField y i`, is not positive. -/
theorem sum_mul_barycentreField_nonpos (y : ι → ℝ) (hy : y ∈ stdSimplex ℝ ι) :
    ∑ i, y i * barycentreField y i ≤ 0 := by
  have h0 : ∀ i, 0 ≤ y i := hy.1
  have h1 : ∑ i, y i = 1 := hy.2
  have key : (∑ i, y i ^ 2) ^ 2 ≤ ∑ i, y i ^ 3 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (y i)) (fun i => Real.sqrt (y i) * y i)
    have e1 : ∀ i, Real.sqrt (y i) * (Real.sqrt (y i) * y i) = y i ^ 2 := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (h0 i), sq]
    have e2 : ∀ i, Real.sqrt (y i) ^ 2 = y i := fun i => Real.sq_sqrt (h0 i)
    have e3 : ∀ i, (Real.sqrt (y i) * y i) ^ 2 = y i ^ 3 := by
      intro i
      rw [mul_pow, e2]
      ring
    simp only [e1, e2, e3, h1, one_mul] at cs
    exact cs
  have : ∑ i, y i * barycentreField y i = (∑ i, y i ^ 2) ^ 2 - ∑ i, y i ^ 3 := by
    simp only [barycentreField]
    have : ∀ i, y i * (y i * (∑ j, y j ^ 2 - y i)) = y i ^ 2 * (∑ j, y j ^ 2) - y i ^ 3 := by
      intro i; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [this]
  linarith

end Field

/-- The unit interval is triangulated by one edge of class `C¹`, and along the singular field of
that edge, in the barycentric coordinates, the sum of squares decreases: the flow runs to the
barycentre of the edge. -/
theorem exists_isOfClass_unitInterval_and_sum_mul_barycentreField_nonpos :
    (∃ h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval,
      (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) 1) ∧
      ∀ y : Fin 2 → ℝ, y ∈ stdSimplex ℝ (Fin 2) → ∑ i, y i * barycentreField y i ≤ 0 :=
  ⟨exists_isOfClass_unitInterval.imp fun _ h => h.2 1 le_rfl,
    fun y hy => sum_mul_barycentreField_nonpos y hy⟩

section Barycentre

variable {M : Type*} [TopologicalSpace M]

/-- The barycentre of a vertex set is unique. -/
theorem IsBarycentre.unique (T : TriangulationB M) {s : Finset (Fin T.numVertices)} {x x' : M}
    (h : T.IsBarycentre s x) (h' : T.IsBarycentre s x') : x = x' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  have : y = y' := Subtype.ext (funext fun i => (hy i).trans (hy' i).symm)
  rw [this]

/-- Every simplex of a triangulation has a barycentre, and it lies in the closed simplex. -/
theorem exists_isBarycentre (T : TriangulationB M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : ∃ x, T.IsBarycentre s x ∧ x ∈ T.simplex s := by
  classical
  have hne : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hmem : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
    · beta_reduce
      split_ifs
      · positivity
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hcard]
  have hreal : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ T.complex.stdRealization :=
    Set.mem_biUnion hs hmem
  exact ⟨T.toHomeomorph ⟨_, hreal⟩, ⟨⟨_, hreal⟩, fun i => rfl, rfl⟩, ⟨_, hreal⟩, hmem, rfl⟩

/-- A point is the barycentre of at most one vertex set: the set is the support of its
coordinates. -/
theorem IsBarycentre.eq_of_nonempty (T : TriangulationB M) {s s' : Finset (Fin T.numVertices)}
    (hs : s.Nonempty) (hs' : s'.Nonempty) {x : M} (h : T.IsBarycentre s x)
    (h' : T.IsBarycentre s' x) : s = s' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', hyy⟩ := h'
  have e : y' = y := T.toHomeomorph.injective hyy
  subst e
  have hc : (s.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hs.card_pos.ne')
  have hc' : (s'.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hs'.card_pos.ne')
  ext i
  have h1 := hy i
  have h2 := hy' i
  constructor
  · intro hi
    by_contra hi'
    rw [if_pos hi] at h1
    rw [if_neg hi'] at h2
    exact hc (h1.symm.trans h2)
  · intro hi
    by_contra hi'
    rw [if_neg hi'] at h1
    rw [if_pos hi] at h2
    exact hc' (h2.symm.trans h1)

end Barycentre

section SingularField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a `C¹` triangulation the singular field vanishes at the image of a point `y` exactly
when the field `barycentreField` vanishes at `y`: the differential of the triangulation is
injective on the vectors tangent to a closed simplex. -/
theorem IsCanonicalFieldOn.eq_zero_iff_field {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {u : ∀ x : M, TangentSpace I x} {A : Set M} (hu : T.IsCanonicalFieldOn I u A)
    (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ A) :
    u (T.toHomeomorph y) = 0 ↔ barycentreField (y : Fin T.numVertices → ℝ) = 0 := by
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
  obtain ⟨g, hg, hcd, hinj⟩ := hT.2 s hs
  have hdiff := ((hcd _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hval := hu s hs g hg y hys hy _ hdiff
  constructor
  · intro h0
    refine hinj _ hys _ hdiff _ (fun i hi => ?_) (sum_barycentreField _ hys.1.2) ?_
    · exact barycentreField_apply_of_eq_zero _ i (hys.2 i hi)
    · rw [← hval]
      exact h0
  · intro h0
    rw [hval, h0]
    exact map_zero _

/-- On a `C¹` triangulation the zeros of the singular field are exactly the barycentres of the
simplices. -/
theorem IsCanonicalFieldOn.eq_zero_iff_isBarycentre {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {u : ∀ x : M, TangentSpace I x} {A : Set M} (hu : T.IsCanonicalFieldOn I u A)
    {x : M} (hx : x ∈ A) : u x = 0 ↔ ∃ s, T.IsBarycentre s x := by
  classical
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  have hy : (y : Fin T.numVertices → ℝ) ∈ stdSimplex ℝ (Fin T.numVertices) := by
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
    exact hys.1
  rw [IsCanonicalFieldOn.eq_zero_iff_field hT hu y hx, barycentreField_eq_zero_iff _ hy]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, y, hs, rfl⟩
  · rintro ⟨s, y', hy', hyy⟩
    have e : y' = y := T.toHomeomorph.injective hyy
    subst e
    exact ⟨s, hy'⟩

/-- On a `C¹` triangulation the singular field is determined by the triangulation: two fields
which are the singular field on a set agree on this set. -/
theorem IsCanonicalFieldOn.eq_on {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {u u' : ∀ x : M, TangentSpace I x} {A : Set M} (hu : T.IsCanonicalFieldOn I u A)
    (hu' : T.IsCanonicalFieldOn I u' A) {x : M} (hx : x ∈ A) : u x = u' x := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
  obtain ⟨g, hg, hcd, -⟩ := hT.2 s hs
  have hdiff := ((hcd _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  rw [hu s hs g hg y hys hx _ hdiff, hu' s hs g hg y hys hx _ hdiff]

/-- Value.  On the unit interval triangulated by one edge through `(1 - t, t) ↦ t`, the singular
field of the triangulation is `t (1 - t) (1 - 2 t) d/dt`, read in the real line: it vanishes at
the two vertices and at the barycentre `1 / 2` of the edge, and between a vertex and the
barycentre of the edge it points towards the barycentre of the edge. -/
theorem IsCanonicalFieldOn.unitInterval_apply
    {h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval}
    (hh : ∀ y, (h y : ℝ) = (y : Fin 2 → ℝ) 1)
    (hT : (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) 1)
    {u : ∀ x : unitInterval, TangentSpace (𝓡∂ 1) x} {A : Set unitInterval}
    (hu : (TriangulationB.ofHomeomorph ⊤ h).IsCanonicalFieldOn (𝓡∂ 1) u A)
    {t : unitInterval} (ht : t ∈ A) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t (u t) =
      (t : ℝ) * (1 - (t : ℝ)) * (1 - 2 * (t : ℝ)) := by
  obtain ⟨y, rfl⟩ := h.surjective t
  have hys : (y : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := (Set.ext_iff.1 realization_top _).1 y.2
  have hyS : (y : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
    ⟨hys, fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨g, hg, hcd, -⟩ := hT.2 (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
  have hL := ((hcd _ hyS).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hval := hu (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty g hg y hyS ht _ hL
  have hgw : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = w 1 := fun w hw =>
    (congrArg Subtype.val (hg ⟨w, closedFace_subset_realization _ Finset.univ_nonempty hw⟩
      hw)).trans (hh _)
  have hsum : barycentreField (y : Fin 2 → ℝ) 0 + barycentreField (y : Fin 2 → ℝ) 1 = 0 := by
    have := sum_barycentreField (y : Fin 2 → ℝ) hys.2
    rwa [Fin.sum_univ_two] at this
  have key := mfderiv_val_apply_of_sum_eq_zero hgw hyS hL hsum
  have e : g (y : Fin 2 → ℝ) = h y := hg y hyS
  have hy2 : (y : Fin 2 → ℝ) 0 = 1 - (y : Fin 2 → ℝ) 1 := by
    have := hys.2
    rw [Fin.sum_univ_two] at this
    linarith
  have aux : ∀ (p : unitInterval) (w : TangentSpace (𝓡∂ 1) p), g (y : Fin 2 → ℝ) = p →
      w = mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g (closedFace (Finset.univ : Finset (Fin 2)))
        (y : Fin 2 → ℝ) (barycentreField (y : Fin 2 → ℝ)) →
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p w =
        barycentreField (y : Fin 2 → ℝ) 1 := by
    rintro p w rfl rfl
    exact key
  refine (aux _ _ e hval).trans ?_
  change (barycentreField (y : Fin 2 → ℝ) 1 : ℝ) =
    (h y : ℝ) * (1 - (h y : ℝ)) * (1 - 2 * (h y : ℝ))
  rw [hh y]
  simp only [barycentreField, Fin.sum_univ_two, hy2]
  ring

/-- Example.  On the unit interval triangulated by one edge through `(1 - t, t) ↦ t` the
singular field of the triangulation exists on the whole interval, and it is the field
`t (1 - t) (1 - 2 t) d/dt`. -/
theorem exists_isCanonicalFieldOn_unitInterval :
    ∃ (h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval)
      (u : ∀ x : unitInterval, TangentSpace (𝓡∂ 1) x),
      (∀ y, (h y : ℝ) = (y : Fin 2 → ℝ) 1) ∧
      (TriangulationB.ofHomeomorph ⊤ h).IsOfClass (𝓡∂ 1) 1 ∧
      (TriangulationB.ofHomeomorph ⊤ h).IsCanonicalFieldOn (𝓡∂ 1) u Set.univ ∧
      ∀ t : unitInterval, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t (u t) =
        (t : ℝ) * (1 - (t : ℝ)) * (1 - 2 * (t : ℝ)) := by
  obtain ⟨h, hh, hT'⟩ := exists_isOfClass_unitInterval
  have hT := hT' 1 le_rfl
  let g₀ : (Fin 2 → ℝ) → unitInterval := fun w => Set.projIcc (0 : ℝ) 1 zero_le_one (w 1)
  have hg₀ : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g₀ w : ℝ) = w 1 := fun w hw =>
    congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)))
  have hd₀ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) 1 g₀ (closedFace (Finset.univ : Finset (Fin 2))) :=
    unitInterval.contMDiffOn_projIcc_comp (F := Fin 2 → ℝ) (contDiff_apply ℝ ℝ (1 : Fin 2))
      fun w hw => mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)
  let u : ∀ x : unitInterval, TangentSpace (𝓡∂ 1) x := fun x =>
    mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g₀ (closedFace (Finset.univ : Finset (Fin 2)))
      (h.symm x : Fin 2 → ℝ) (barycentreField (h.symm x : Fin 2 → ℝ))
  have hu : (TriangulationB.ofHomeomorph ⊤ h).IsCanonicalFieldOn (𝓡∂ 1) u Set.univ := by
    intro s hs g hg y hys _ L hL
    have hy : (y : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := hys.1
    have hy2 : (y : Fin 2 → ℝ) 0 + (y : Fin 2 → ℝ) 1 = 1 := by
      have := hy.2
      rwa [Fin.sum_univ_two] at this
    have hyU : (y : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
      ⟨hy, fun i hi => absurd (Finset.mem_univ i) hi⟩
    show mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g₀ (closedFace (Finset.univ : Finset (Fin 2)))
      (h.symm (h y) : Fin 2 → ℝ) (barycentreField (h.symm (h y) : Fin 2 → ℝ)) =
        L (barycentreField (y : Fin 2 → ℝ))
    rw [h.symm_apply_apply]
    by_cases hcase : s = (Finset.univ : Finset (Fin 2))
    · subst hcase
      have hsum : barycentreField (y : Fin 2 → ℝ) 0 + barycentreField (y : Fin 2 → ℝ) 1 = 0 := by
        have := sum_barycentreField (y : Fin 2 → ℝ) hy.2
        rwa [Fin.sum_univ_two] at this
      have hgw : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = w 1 := fun w hw =>
        (congrArg Subtype.val (hg ⟨w, closedFace_subset_realization _ Finset.univ_nonempty hw⟩
          hw)).trans (hh _)
      have h1 := mfderiv_val_apply_of_sum_eq_zero hgw hys hL hsum
      have h2 := mfderiv_val_apply_of_sum_eq_zero hg₀ hyU
        ((hd₀ _ hyU).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt hsum
      have hpq : g₀ (y : Fin 2 → ℝ) = g (y : Fin 2 → ℝ) :=
        Subtype.ext ((hg₀ _ hyU).trans (hgw _ hyU).symm)
      exact unitInterval.eq_of_mfderiv_val_eq hpq _ _ h2 h1
    · have hF : barycentreField (y : Fin 2 → ℝ) = 0 := by
        have hex : ∃ i : Fin 2, i ∉ s := by
          by_contra hall
          exact hcase (Finset.eq_univ_of_forall fun i => not_not.1 fun hi => hall ⟨i, hi⟩)
        obtain ⟨i, hi⟩ := hex
        have hi0 := hys.2 i hi
        funext k
        fin_cases i <;> fin_cases k <;>
          simp_all [barycentreField, Fin.sum_univ_two]
      have e1 := congrArg (mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g₀
        (closedFace (Finset.univ : Finset (Fin 2))) (y : Fin 2 → ℝ)) hF
      have e2 := congrArg L hF
      exact e1.trans ((ContinuousLinearMap.map_zero _).trans
        ((ContinuousLinearMap.map_zero L).symm.trans e2.symm))
  exact ⟨h, u, hh, hT, hu, fun t => IsCanonicalFieldOn.unitInterval_apply hh hT hu (Set.mem_univ t)⟩

end SingularField

end TriangulationB

namespace SmoothEulerStructure

open scoped Manifold
open Topology Topology.CWComplex

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Corresponding Euler structures need a `C¹` triangulation. -/
theorem IsCanonical.isOfClass {T : TriangulationB M}
    [cw : CWComplex (Set.univ : Set M)] [fin : CWComplex.Finite (Set.univ : Set M)]
    {e' : EulerStructure M} {e : SmoothEulerStructure I M} (h : IsCanonical I T e' e) :
    T.IsOfClass I 1 :=
  h.1

/-- For corresponding Euler structures the barycentres of all simplices lie in closed balls, one in
each component of the manifold, and even in the interiors of these balls: elsewhere the nonsingular
field of the smooth Euler structure is not opposite to the singular field of the triangulation,
which vanishes at the barycentres. -/
theorem IsCanonical.exists_ball {T : TriangulationB M}
    [cw : CWComplex (Set.univ : Set M)] [fin : CWComplex.Finite (Set.univ : Set M)]
    {e' : EulerStructure M} {e : SmoothEulerStructure I M} (h : IsCanonical I T e' e) (x : M) :
    ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
      ∀ (s : Finset (Fin T.numVertices)), ∀ y ∈ connectedComponent x, T.IsBarycentre s y →
        y ∈ interior (Set.range φ) := by
  obtain ⟨hT, -, -, ξ, -, -, B, hB, -, u, v, hu, -, hv, hne⟩ := h
  obtain ⟨φ, hφ, hφB⟩ := hB x
  refine ⟨φ, hφ, fun s y hy hs => hφB ▸ ⟨?_, hy⟩⟩
  by_contra hmem
  refine hne y hmem ?_
  have h0 : (v y : E) = 0 :=
    (TriangulationB.IsCanonicalFieldOn.eq_zero_iff_isBarycentre hT hv hmem).mpr ⟨s, hs⟩
  change SameRay ℝ (u y : E) (-(v y : E))
  rw [h0, neg_zero]
  exact SameRay.zero_right _

/-- **The closed connected manifolds.**  On a manifold without boundary and with one component the
correspondence is the one of Turaev's construction with an open ball: the image of the unit ball
under an open embedding `φ` of the model vector space contains the Euler chain of barycentres, and
outside this ball the vector field without zeros is equal to the singular field. -/
theorem isCanonical_iff_exists_openBall [BoundarylessManifold I M] [ConnectedSpace M]
    {T : TriangulationB M} [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] {e' : EulerStructure M}
    {e : SmoothEulerStructure I M} :
    IsCanonical I T e' e ↔ T.IsOfClass I 1 ∧
      (∀ n (i : cell (Set.univ : Set M) n), ∃ s ∈ T.complex.faces,
        s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
      (∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (Set.univ : Set M) n),
        s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
      ∃ ξ : EulerChain M, EulerStructure.mk ξ = e' ∧
        (∀ (c : Σ n, cell (Set.univ : Set M) n) (s : Finset (Fin T.numVertices)),
          s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s →
            T.IsBarycentre s (ξ.point c)) ∧
        ∃ φ : E → M, IsOpenEmbedding φ ∧
          (∃ ζ : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
                (TopCat.of ↥(φ '' Metric.ball (0 : E) 1))).X 1,
            ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
                (⟨Subtype.val, continuous_subtype_val⟩ :
                  C(↥(φ '' Metric.ball (0 : E) 1), M)))).f 1).hom ζ = ξ.chain) ∧
          ∃ (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u),
            SmoothEulerStructure.mk u hu = e ∧
              T.IsCanonicalFieldOn I u (φ '' Metric.ball (0 : E) 1)ᶜ :=
  isCanonical_iff_exists_ball

/-- Failing case.  **The unit interval.**  On the interval `[0, 1]`, a manifold with boundary of
Euler characteristic one, no Euler structures correspond: every continuous vector field directed
outwards at both ends has a zero. -/
theorem not_isCanonical_unitInterval (T : TriangulationB unitInterval)
    [cw : CWComplex (Set.univ : Set unitInterval)]
    [fin : CWComplex.Finite (Set.univ : Set unitInterval)] (e' : EulerStructure unitInterval)
    (e : SmoothEulerStructure (𝓡∂ 1) unitInterval) : ¬ IsCanonical (𝓡∂ 1) T e' e :=
  fun _ => Quotient.inductionOn e fun u => not_isRelativeVectorField_unitInterval u.1 u.2

/-- **At most one combinatorial Euler structure corresponds.**  On a compact smooth manifold, which
may have boundary and several components, at most one combinatorial Euler structure of a
triangulation corresponds to a smooth Euler structure, whatever balls and vector fields are
taken. -/
theorem IsCanonical.left_unique {n : ℕ} [NeZero n] {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ((⊤ : ℕ∞) : WithTop ℕ∞) N]
    {T : TriangulationB N}
    [cw : CWComplex (Set.univ : Set N)] [fin : CWComplex.Finite (Set.univ : Set N)]
    {e₁ e₂ : EulerStructure N} {e : SmoothEulerStructure (𝓡∂ n) N}
    (h₁ : IsCanonical (𝓡∂ n) T e₁ e) (h₂ : IsCanonical (𝓡∂ n) T e₂ e) : e₁ = e₂ :=
  h₁.eq_left (ℓ := EuclideanSpace.proj 0) (range_modelWithCornersEuclideanHalfSpace n) h₂

open AbstractSimplicialComplex in
/-- The torsion of a smooth Euler structure exists only on compact manifolds. -/
theorem IsMaximalAbelianTorsion.compactSpace [T2Space M]
    {e : SmoothEulerStructure I M} {ω : AlgebraicTopology.HomologyOrientation M}
    {q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (h : IsMaximalAbelianTorsion I e ω q) : CompactSpace M := by
  obtain ⟨⟨T, -⟩, -⟩ := h
  have hstd : IsCompact (stdSimplex ℝ (Fin T.numVertices)) :=
    isCompact_iff_compactSpace.2 inferInstance
  have hface : ∀ s : Finset (Fin T.numVertices), IsCompact (closedFace s) := fun s => by
    have hcl : IsClosed {w : Fin T.numVertices → ℝ | ∀ i, i ∉ s → w i = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have heq : closedFace s = stdSimplex ℝ (Fin T.numVertices) ∩
        {w : Fin T.numVertices → ℝ | ∀ i, i ∉ s → w i = 0} :=
      Set.ext fun w => ⟨fun hw => ⟨hw.1, hw.2⟩, fun hw => ⟨hw.1, hw.2⟩⟩
    rw [heq]
    exact hstd.inter_right hcl
  have hK := (Set.toFinite T.complex.faces).isCompact_biUnion fun s _ => hface s
  have : CompactSpace T.complex.stdRealization := isCompact_iff_compactSpace.1 hK
  exact T.toHomeomorph.compactSpace

/-- The real line has no triangulation, since it is not compact, so no element is the torsion
of a smooth Euler structure on it. -/
theorem not_isMaximalAbelianTorsion_real (e : SmoothEulerStructure 𝓘(ℝ) ℝ)
    (ω : AlgebraicTopology.HomologyOrientation ℝ)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ))))) :
    ¬ IsMaximalAbelianTorsion 𝓘(ℝ) e ω q := by
  intro h
  exact not_compactSpace_iff.2 inferInstance h.compactSpace

/-- The torsion of a smooth Euler structure changes sign when the homology orientation is
reversed: `τ(M, e, -ω) = -τ(M, e, ω)`. -/
theorem IsMaximalAbelianTorsion.neg [T2Space M]
    {e : SmoothEulerStructure I M} {ω : AlgebraicTopology.HomologyOrientation M}
    {q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (h : IsMaximalAbelianTorsion I e ω q) : IsMaximalAbelianTorsion I e (-ω) (-q) := by
  obtain ⟨⟨T, cw, fin, e', hcan, hq⟩, hall⟩ := h
  exact ⟨⟨T, cw, fin, e', hcan, MaximalAbelianTorsionSanity.neg e' ω q hq⟩,
    fun T cw fin e' hcan => MaximalAbelianTorsionSanity.neg e' ω q (hall T cw fin e' hcan)⟩

/-- **The torsion of a smooth Euler structure is unique**: at most one element of `Q(H₁(M))` is
the maximal abelian torsion `τ(M, e, ω)`.  An element that is the torsion is the torsion in
every triangulation, and the torsion of a connected CW complex is unique. -/
theorem IsMaximalAbelianTorsion.unique [T2Space M]
    {e : SmoothEulerStructure I M} {ω : AlgebraicTopology.HomologyOrientation M}
    {q q' : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (h : IsMaximalAbelianTorsion I e ω q) (h' : IsMaximalAbelianTorsion I e ω q') : q = q' := by
  obtain ⟨⟨T, cw, fin, e', hcan, hq⟩, -⟩ := h
  have hq' := h'.2 T cw fin e' hcan
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (MaximalAbelianTorsionSanity.QH M)
  let 𝔪 : MaximalSpectrum (MaximalAbelianTorsionSanity.QH M) := ⟨J, hJ⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  have := Topology.CWComplex.IsEulerTorsion.pathConnectedSpace (hq 𝔪)
  exact (MaximalAbelianTorsionSanity.existsUnique e' ω).unique hq hq'

/-- **The torsion is that of a finite CW complex.**  Let `X` be the finite CW complex of a `C¹`
triangulation of `M`, and let its combinatorial Euler structure `e'` correspond to the smooth
Euler structure `e`.  If `e` has a torsion, an element is the torsion `τ(M, e, ω)` exactly if it
is the maximal abelian torsion `τ(X, e', ω)`. -/
theorem IsMaximalAbelianTorsion.iff_of_isCanonical [T2Space M]
    {T : TriangulationB M} [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] {e' : EulerStructure M}
    {e : SmoothEulerStructure I M} (hc : IsCanonical I T e' e)
    {ω : AlgebraicTopology.HomologyOrientation M}
    (h : ∃ q, IsMaximalAbelianTorsion I e ω q) (q : MaximalAbelianTorsionSanity.QH M) :
    IsMaximalAbelianTorsion I e ω q ↔ Topology.CWComplex.IsMaximalAbelianTorsion e' ω q := by
  refine ⟨fun hq => hq.2 T cw fin e' hc, fun hq => ?_⟩
  obtain ⟨q₀, h₀⟩ := h
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (MaximalAbelianTorsionSanity.QH M)
  let 𝔪 : MaximalSpectrum (MaximalAbelianTorsionSanity.QH M) := ⟨J, hJ⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  have := Topology.CWComplex.IsEulerTorsion.pathConnectedSpace (hq 𝔪)
  exact (MaximalAbelianTorsionSanity.existsUnique e' ω).unique (h₀.2 T cw fin e' hc) hq ▸ h₀

/-- **Equivariance of the torsion of smooth Euler structures**: `τ(M, h e, ω) = h τ(M, e, ω)`.
Let the combinatorial Euler structures `e'` and `h +ᵥ e'` of one triangulation, for a class `h`
of `H₁(M)`, correspond to the smooth Euler structures `e` and `e₂`, so that `e₂` is `h e` for
the action of `H₁(M)` carried over from the combinatorial Euler structures.  If `q` and `q₂` are
the torsions of `e` and `e₂`, then `q₂ = h q`. -/
theorem IsMaximalAbelianTorsion.eq_mul_of_isCanonical_vadd [T2Space M]
    {T : TriangulationB M} [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] {e' : EulerStructure M}
    {e e₂ : SmoothEulerStructure I M} (h : MaximalAbelianTorsionSanity.H₁ M)
    (hc : IsCanonical I T e' e) (hc₂ : IsCanonical I T (h +ᵥ e') e₂)
    {ω : AlgebraicTopology.HomologyOrientation M} {q q₂ : MaximalAbelianTorsionSanity.QH M}
    (hq : IsMaximalAbelianTorsion I e ω q) (hq₂ : IsMaximalAbelianTorsion I e₂ ω q₂) :
    q₂ = algebraMap (MonoidAlgebra ℤ (Multiplicative (MaximalAbelianTorsionSanity.H₁ M)))
      (MaximalAbelianTorsionSanity.QH M) (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd h)) * q := by
  have h1 := MaximalAbelianTorsionSanity.vadd h e' ω q (hq.2 T cw fin e' hc)
  have h2 := hq₂.2 T cw fin (h +ᵥ e') hc₂
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (MaximalAbelianTorsionSanity.QH M)
  let 𝔪 : MaximalSpectrum (MaximalAbelianTorsionSanity.QH M) := ⟨J, hJ⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  have := Topology.CWComplex.IsEulerTorsion.pathConnectedSpace (h1 𝔪)
  exact (MaximalAbelianTorsionSanity.existsUnique (h +ᵥ e') ω).unique h2 h1

/-- **Integrality of the torsion of a closed 3-manifold with `b₁ ≥ 2`** (Turaev, Lemma 7.3.1 and
the first claim of (12.1.a)).  Let `N` be a closed connected orientable 3-manifold with
`b₁(N) ≥ 2`.  A torsion `τ(N, e, ω)` of a smooth Euler structure `e` lies in the image of the
group ring `ℤ[H₁(N)]` in `Q(H₁(N))`: it is the torsion of a triangulation of `N`, a finite CW
structure on a closed 3-manifold. -/
theorem IsMaximalAbelianTorsion.mem_range_of_two_le_bettiNumber {N : Type u}
    [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ((⊤ : ℕ∞) : WithTop ℕ∞) N] [BoundarylessManifold (𝓡∂ 3) N]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) N) {e : SmoothEulerStructure (𝓡∂ 3) N}
    {ω : AlgebraicTopology.HomologyOrientation N} {q : MaximalAbelianTorsionSanity.QH N}
    (h : IsMaximalAbelianTorsion (𝓡∂ 3) e ω q) (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 N) :
    q ∈ (algebraMap (MonoidAlgebra ℤ (Multiplicative (MaximalAbelianTorsionSanity.H₁ N)))
      (MaximalAbelianTorsionSanity.QH N)).range := by
  have := h.compactSpace
  obtain ⟨⟨T, cw, fin, e', -, hq⟩, -⟩ := h
  exact Topology.CWComplex.IsMaximalAbelianTorsion.mem_range_of_boundary_eq_empty hor
    ModelWithCorners.Boundaryless.boundary_eq_empty e' ω q hq hb

/-- **Integrality of the torsion of a closed 3-manifold with `b₁ = 1`** (Turaev, Lemma 7.3.1).
Let `N` be a closed connected orientable 3-manifold with `b₁(N) = 1`.  A torsion `τ(N, e, ω)` of
a smooth Euler structure `e` lies in the second term `(ℤ[H₁(N)])₂` of the filtration of
`Q(H₁(N))`: its products with `(g - 1) (g' - 1)`, for `g` and `g'` in `H₁(N)`, lie in the group
ring. -/
theorem IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_bettiNumber_eq_one {N : Type u}
    [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ((⊤ : ℕ∞) : WithTop ℕ∞) N] [BoundarylessManifold (𝓡∂ 3) N]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) N) {e : SmoothEulerStructure (𝓡∂ 3) N}
    {ω : AlgebraicTopology.HomologyOrientation N} {q : MaximalAbelianTorsionSanity.QH N}
    (h : IsMaximalAbelianTorsion (𝓡∂ 3) e ω q) (hb : AlgebraicTopology.bettiNumber 1 N = 1) :
    q ∈ GroupRing.fractionFiltration (Multiplicative (MaximalAbelianTorsionSanity.H₁ N)) 2 := by
  have := h.compactSpace
  obtain ⟨⟨T, cw, fin, e', -, hq⟩, -⟩ := h
  exact Topology.CWComplex.IsMaximalAbelianTorsion.mem_fractionFiltration_two_of_boundary_eq_empty
    hor ModelWithCorners.Boundaryless.boundary_eq_empty e' ω q hq hb.ge

end SmoothEulerStructure

namespace TriangulationB

open scoped Manifold
open AbstractSimplicialComplex Manifold.FlatTorus

section Circle

/-- Example.  The circle `ℝ / ℤ`, a closed manifold, triangulated by the boundary of a triangle
with vertices at the angles `0`, `1 / 3` and `2 / 3`, each edge running linearly over a third of
the circle: this is a `C¹` triangulation. -/
theorem isOfClass_hollowTriangleCircle : hollowTriangleCircle.IsOfClass (𝓡 1) 1 :=
  ⟨le_rfl, fun _ hs => hollowTriangleHomeomorph_c1 hs⟩

/-- Value.  The singular field of the circle triangulated by the boundary of a triangle is
`t (1 - t) (1 - 2 t) / 3` times the unit field in the direction of increasing angles, where `t`
is the fractional part of three times the angle: on every edge it vanishes at the two vertices
and at the midpoint, and it points from the vertices towards the midpoint. -/
theorem exists_isCanonicalFieldOn_hollowTriangleCircle :
    ∃ f : Manifold.FlatTorus 1 → ℝ,
      (∀ θ : ℝ, f (angle θ) =
        Int.fract (3 * θ) * (1 - Int.fract (3 * θ)) * (1 - 2 * Int.fract (3 * θ)) / 3) ∧
      hollowTriangleCircle.IsCanonicalFieldOn (𝓡 1)
        (fun q => f q • torusFrame (0 : Fin 1) q) Set.univ :=
  ⟨circleProfile, circleProfile_angle, fun _ hs _ hg y hy _ _ hL =>
    (hollowTriangle_hasMFDerivWithinAt_field hs hg y hy hL).symm⟩

end Circle

end TriangulationB

namespace SmoothEulerStructure

open scoped Manifold
open AbstractSimplicialComplex Manifold.FlatTorus Topology.CWComplex

section Circle

attribute [local instance] hollowTriangleCircleCW finite_hollowTriangleCircleCW
  Manifold.FlatTorus.connectedSpace Topology.CWComplex.sum Topology.CWComplex.finite_sum

/-- Example.  On the circle `ℝ / ℤ` triangulated by the boundary of a triangle, with the CW
structure of its three vertices and three edges, the combinatorial Euler structure of the Euler
chain formed by the three paths running from the midpoint of each edge to the end point of the
edge, in the direction of increasing angles, corresponds to the smooth Euler structure of the
unit vector field in the direction of increasing angles.

The ball is the open arc of angles from `1 / 8` to `25 / 24`, which contains the three paths.
Its complement lies in the first half of the edge from the vertex `0` to the vertex `1`, where
the singular field points in the direction of increasing angles and its coefficient is at least
`1 / 200`; the nonsingular field is the unit field times the larger of this coefficient and
`1 / 200`. -/
theorem isCanonical_hollowTriangleCircle :
    IsCanonical (𝓡 1) hollowTriangleCircle (EulerStructure.mk hollowTriangleEulerChain)
      (SmoothEulerStructure.mk (torusFrame (0 : Fin 1)) (isRelativeVectorField_torusFrame 0)) := by
  have ha : Continuous fun q : Manifold.FlatTorus 1 => max (circleProfile q) (1 / 200) :=
    continuous_circleProfile.max continuous_const
  have hpos : ∀ q : Manifold.FlatTorus 1, 0 < max (circleProfile q) (1 / 200) := fun q =>
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine isCanonical_iff_exists_ball.2 ⟨⟨le_rfl, fun _ hs => hollowTriangleHomeomorph_c1 hs⟩, ?_,
    ?_, hollowTriangleEulerChain, rfl, ?_, circleBallMap, isOpenEmbedding_circleBallMap, ?_,
    fun q => max (circleProfile q) (1 / 200) • torusFrame (0 : Fin 1) q,
    (isRelativeVectorField_torusFrame 0).smul_pos ha hpos, ?_, ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, by omega⟩, by omega,
      TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨hollowTriangleCircle.barycentreCoord t.1 t.2.1, fun i => rfl, rfl⟩
  · exact AlgebraicTopology.exists_map_eq_sum_simplexChain _ _ fun j => by
      rintro _ ⟨w, rfl⟩
      exact image_Icc_subset_image_circleBallMap (hollowTriangleHalfEdge_mem j w)
  · exact Quotient.sound (Homologous.smul_pos (isRelativeVectorField_torusFrame 0) ha hpos)
  · intro s hs g hg y hy hA L hL
    have h := hollowTriangle_hasMFDerivWithinAt_field hs hg y hy hL
    have h2 := le_circleProfile_of_mem_circleGap (compl_image_circleBallMap_subset hA)
    show max (circleProfile (hollowTriangleHomeomorph y)) (1 / 200) • torusFrame (0 : Fin 1) _ = _
    rw [max_eq_left h2]
    exact h.symm

/-- Value.  On the circle `ℝ / ℤ` triangulated by the boundary of a triangle, the only
combinatorial Euler structure which corresponds to the class of the unit vector field in the
direction of increasing angles is that of the three paths running from the midpoint of each edge
to the end point of the edge in this direction; no other Euler structure corresponds to it.

Outside the ball the nonsingular field is the singular field, so a point outside the ball lies in
the first half of an edge, where the singular field points in the direction of increasing angles.
The Euler chain lies in the ball, hence in the complement of this point, which is contractible
and contains the three paths. -/
theorem isCanonical_hollowTriangleCircle_iff (e' : EulerStructure (Manifold.FlatTorus 1)) :
    IsCanonical (𝓡 1) hollowTriangleCircle e'
        (SmoothEulerStructure.mk (torusFrame (0 : Fin 1)) (isRelativeVectorField_torusFrame 0)) ↔
      e' = EulerStructure.mk hollowTriangleEulerChain := by
  constructor
  · intro h
    obtain ⟨-, -, -, ξ, rfl, hbary, φ, hφ, hζ, u, hu, hmk, hcan⟩ :=
      isCanonical_iff_exists_ball.1 h
    have hpB : φ (EuclideanSpace.single 0 1) ∉
        φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rintro ⟨x, hx, hxp⟩
      rw [hφ.injective hxp] at hx
      simp at hx
    obtain ⟨y, hy⟩ := hollowTriangleHomeomorph.surjective (φ (EuclideanSpace.single 0 1))
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
    obtain ⟨j, hj⟩ := exists_notMem_of_mem_hollowTriangle hs
    have hg : ∀ z : hollowTriangle.stdRealization, (z : Fin 3 → ℝ) ∈ closedFace s →
        angle (hollowTriangleEdgeAngle j z) = hollowTriangleHomeomorph z :=
      fun z hz => (hollowTriangleHomeomorph_eq hj z hz).symm
    have hL := (((contMDiff_angle_hollowTriangleEdgeAngle j) (y : Fin 3 → ℝ)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt (s := closedFace s)
    have hval := (hcan s hs _ hg y hys (by rw [hy]; exact hpB) _ hL).trans
      (hollowTriangle_hasMFDerivWithinAt_field hs hg y hys hL)
    rw [hy] at hval
    have hhom : Homologous (𝓡 1) u (torusFrame (0 : Fin 1)) := Quotient.exact hmk
    have hpos : ∀ v : EuclideanSpace ℝ (Fin 1), u (φ (EuclideanSpace.single 0 1)) = v →
        0 < v 0 := by
      rintro v rfl
      exact apply_zero_pos_of_homologous_torusFrame hhom (φ (EuclideanSpace.single 0 1))
    have hpos' : 0 < circleProfile (φ (EuclideanSpace.single 0 1)) := by
      simpa using hpos _ hval
    have hpt : ξ.point = hollowTriangleEulerChain.point := by
      funext c
      obtain ⟨y', hy', hyc⟩ := hbary c c.2.down.1 c.2.down.2.1
        (TriangulationB.closedCell_cwComplex c.2.down)
      rw [← hyc]
      show _ = hollowTriangleCircle.toHomeomorph _
      congr 1
      exact Subtype.ext (funext hy')
    exact mk_eq_mk_hollowTriangleEulerChain hpt hpos' hpB hζ
  · rintro rfl
    exact isCanonical_hollowTriangleCircle

/-- Failing case.  On the triangulated circle, the three paths running from the midpoint of each
edge to its end point, together with the loop running once around the circle, form an Euler chain
with the same points whose Euler structure does not correspond to the class of the unit vector
field in the direction of increasing angles: the loop is not a boundary, so this Euler structure
is not that of the three paths alone. -/
theorem exists_not_isCanonical_hollowTriangleCircle :
    ∃ z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 1))).cycles 1,
      ¬ IsCanonical (𝓡 1) hollowTriangleCircle
        (EulerStructure.mk (hollowTriangleEulerChain.addCycle z))
        (SmoothEulerStructure.mk (torusFrame (0 : Fin 1))
          (isRelativeVectorField_torusFrame 0)) := by
  obtain ⟨z, hz⟩ := exists_cycles_notMem_range_d
  exact ⟨z, fun h => hz (EulerStructure.iCycles_mem_range_d_of_mk_addCycle_eq
    ((isCanonical_hollowTriangleCircle_iff _).1 h))⟩

/-- Value.  **A manifold with two components.**  On the disjoint union of two circles `ℝ / ℤ`, each
triangulated by the boundary of a triangle, the only combinatorial Euler structure which corresponds
to the class of the unit vector field in the direction of increasing angles on both circles is that
of the three half-edges on each circle. -/
theorem isCanonical_hollowTriangleCircle_sum_iff
    (e' : EulerStructure (Manifold.FlatTorus 1 ⊕ Manifold.FlatTorus 1)) :
    IsCanonical (𝓡 1) (hollowTriangleCircle.sum hollowTriangleCircle) e'
        ((SmoothEulerStructure.mk (torusFrame (0 : Fin 1)) (isRelativeVectorField_torusFrame 0)).sum
          (SmoothEulerStructure.mk (torusFrame (0 : Fin 1))
            (isRelativeVectorField_torusFrame 0))) ↔
      e' = (EulerStructure.mk hollowTriangleEulerChain).sum
        (EulerStructure.mk hollowTriangleEulerChain) := by
  obtain ⟨a, b, rfl⟩ := EulerStructure.exists_eq_sum e'
  rw [isCanonical_sum_iff, isCanonical_hollowTriangleCircle_iff,
    isCanonical_hollowTriangleCircle_iff, EulerStructure.sum_eq_sum_iff]

end Circle

section UnitCircle

open UnitAddCircle AlgebraicTopology Topology.CWComplex.MaximalAbelianTorsionSanity

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold
  triangulationCW finite_triangulationCW

/-- Example.  The same correspondence on Mathlib's circle `ℝ / ℤ`, with the local sections of
the projection of the line as charts and the triangulation by the boundary of a triangle, with
vertices at `0`, `1 / 3` and `2 / 3`: the combinatorial Euler structure of the three paths
running from the midpoint of each edge to the end point of the edge, in the direction of
increasing angles, corresponds to the smooth Euler structure of the unit vector field in the
direction of increasing angles. -/
theorem isCanonical_unitAddCircle :
    IsCanonical (𝓡 1) UnitAddCircle.triangulation (EulerStructure.mk triangulationEulerChain)
      (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        isRelativeVectorField_unitAddCircle) := by
  have ha : Continuous fun x : UnitAddCircle => max (circleProfile (toFlatTorus x)) (1 / 200) :=
    (continuous_circleProfile.comp toFlatTorus.continuous).max continuous_const
  have hpos : ∀ x : UnitAddCircle, 0 < max (circleProfile (toFlatTorus x)) (1 / 200) := fun x =>
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine isCanonical_iff_exists_ball.2 ⟨⟨le_rfl, fun _ hs => triangulation_c1 hs⟩, ?_, ?_,
    triangulationEulerChain, rfl, ?_, ballMap, isOpenEmbedding_ballMap, ?_,
    fun x => max (circleProfile (toFlatTorus x)) (1 / 200) •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
    isRelativeVectorField_unitAddCircle.smul_pos ha hpos, ?_, ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, by omega⟩, by omega,
      TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨UnitAddCircle.triangulation.barycentreCoord t.1 t.2.1, fun i => rfl, rfl⟩
  · exact AlgebraicTopology.exists_map_eq_sum_simplexChain _ _ fun j => by
      rintro _ ⟨w, rfl⟩
      exact triangulationHalfEdge_mem j w
  · exact Quotient.sound (Homologous.smul_pos isRelativeVectorField_unitAddCircle ha hpos)
  · intro s hs g hg y hy hA L hL
    have h := triangulation_hasMFDerivWithinAt_field hs hg y hy hL
    have h2 := le_circleProfile_of_notMem_image_ballMap hA
    show max (circleProfile (toFlatTorus (toFlatTorus.symm (hollowTriangleHomeomorph y))))
      (1 / 200) • _ = _
    rw [toFlatTorus.apply_symm_apply, max_eq_left (by simpa using h2)]
    exact h.symm

end UnitCircle

section UnitCircleTorsion

open UnitAddCircle AlgebraicTopology Topology.CWComplex.MaximalAbelianTorsionSanity

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold

/-- **Every `C¹` triangulation of the circle computes the same torsion.**  On the circle `ℝ / ℤ`,
let `T` be a `C¹` triangulation, with a CW structure whose closed cells are the closed simplices
of `T`, and let the combinatorial Euler structure `e'` correspond to the smooth Euler structure
of the unit vector field in the direction of increasing angles.  Then the maximal abelian
torsions of `e'` are those of the Euler structure of `spiderEulerChain` on the circle with one
vertex and one edge.

The ball of the correspondence misses a point on the first half of an edge; the triangulation
subdivides the circle with one vertex at the starting point of this edge; and the torsion is
invariant under subdivision (`UnitAddCircle.isEulerTorsion_mk_iff_of_singularField`). -/
theorem IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff {T : TriangulationB UnitAddCircle}
    [cw : Topology.CWComplex (Set.univ : Set UnitAddCircle)]
    [fin : Topology.RelCWComplex.Finite (Set.univ : Set UnitAddCircle)]
    {e' : EulerStructure UnitAddCircle}
    (h : IsCanonical (𝓡 1) T e' (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      isRelativeVectorField_unitAddCircle))
    (ω : HomologyOrientation UnitAddCircle) (q : QH UnitAddCircle) :
    Topology.CWComplex.IsMaximalAbelianTorsion e' ω q ↔
      Topology.CWComplex.IsMaximalAbelianTorsion (cw := cwComplex) (fin := finite_cwComplex)
        (EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex) spiderEulerChain) ω q := by
  obtain ⟨hC1, hcells, hfaces, ξ, rfl, hbary, φb, hφ, hζ, u, hu, hmk, hfield⟩ :=
    isCanonical_iff_exists_ball.1 h
  have hpos := apply_zero_pos_of_homologous_unit (Quotient.exact hmk)
  have hC1' : ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → UnitAddCircle,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) 1 g (closedFace s) := fun s hs => by
    obtain ⟨g, hg, hsm, -⟩ := hC1.2 s hs
    exact ⟨g, hg, hsm⟩
  constructor
  · intro hq 𝔪
    let _ := Ideal.Quotient.field 𝔪.asIdeal
    exact (isEulerTorsion_mk_iff_of_singularField T hC1' hcells hfaces ξ hbary φb hφ hζ u hpos
      hfield _ ω _).1 (hq 𝔪)
  · intro hq 𝔪
    let _ := Ideal.Quotient.field 𝔪.asIdeal
    exact (isEulerTorsion_mk_iff_of_singularField T hC1' hcells hfaces ξ hbary φb hφ hζ u hpos
      hfield _ ω _).2 (hq 𝔪)

/-- Value.  **The torsion of the circle is exactly `- t (t - 1)⁻¹`.**  On the circle `ℝ / ℤ`, let
`e` be the smooth Euler structure of the unit vector field in the direction of increasing
angles, `ω` the homology orientation determined by the class of a point and the fundamental
class, and `t` the generator of `H₁(S¹)` of winding number `1`.  An element `q` of `Q(H₁(S¹))`
is the maximal abelian torsion `τ(S¹, e, ω)` if and only if `q (t - 1) = - t`.

In the triangulation by the boundary of a triangle, `e` corresponds to the Euler structure of the
three half-edges.  Every triangulation computes the torsion of the circle with one vertex and
one edge for the fundamental family of cells of the line formed by the vertex `1` and the edge
`[0, 1]`, which is `- t ^ (1 - 0) (t - 1)⁻¹`. -/
theorem isMaximalAbelianTorsion_unitAddCircle_iff {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle) :
    IsMaximalAbelianTorsion (𝓡 1)
        (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
          isRelativeVectorField_unitAddCircle) ω q ↔
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          circleGenerator := by
  have key : Topology.CWComplex.IsMaximalAbelianTorsion (cw := cwComplex)
      (fin := finite_cwComplex)
      (EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex) spiderEulerChain) ω q ↔
      q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          (circleGenerator - 1) =
        -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
          circleGenerator := by
    have h2 := isMaximalAbelianTorsion_circle_iff 1 0 isFamilyOf_spiderEulerChain hS h0 h1 hω q
    rwa [sub_zero] at h2
  constructor
  · rintro ⟨⟨T, cw, fin, e', hcan, hq⟩, -⟩
    exact key.1 ((IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff hcan ω q).1 hq)
  · intro hq
    exact ⟨⟨UnitAddCircle.triangulation, triangulationCW, finite_triangulationCW,
      EulerStructure.mk (cw := triangulationCW) (fin := finite_triangulationCW)
        triangulationEulerChain, isCanonical_unitAddCircle,
      (IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff (cw := triangulationCW)
        (fin := finite_triangulationCW) isCanonical_unitAddCircle ω q).2 (key.2 hq)⟩,
      fun T cw fin e' hcan =>
        (IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff hcan ω q).2 (key.2 hq)⟩

/-- Value.  **The torsion of the circle.**  The element `q = - t (t - 1)⁻¹` of `Q(H₁(S¹))`, given
by `q (t - 1) = - t`, is the maximal abelian torsion `τ(S¹, e, ω)` of the smooth Euler structure
`e` of the unit vector field in the direction of increasing angles, for the homology orientation
`ω` determined by the class of a point and the fundamental class. -/
theorem isMaximalAbelianTorsion_unitAddCircle {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle)
    (hq : q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) =
      -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        circleGenerator) :
    IsMaximalAbelianTorsion (𝓡 1)
      (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        isRelativeVectorField_unitAddCircle) ω q :=
  (isMaximalAbelianTorsion_unitAddCircle_iff hS h0 h1 hω q).2 hq

/-- Value.  With the opposite homology orientation the torsion of the circle `ℝ / ℤ`, for the
smooth Euler structure of the unit vector field in the direction of increasing angles, is
`t (t - 1)⁻¹`. -/
theorem isMaximalAbelianTorsion_unitAddCircle_neg {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle)
    (hq : q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        circleGenerator) :
    IsMaximalAbelianTorsion (𝓡 1)
      (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        isRelativeVectorField_unitAddCircle) (-ω) q := by
  have h := (isMaximalAbelianTorsion_unitAddCircle hS h0 h1 hω (-q)
    (by rw [neg_mul, hq])).neg
  rwa [neg_neg] at h

/-- Example.  **The circle has exactly one torsion.**  For the smooth Euler structure of the unit
vector field in the direction of increasing angles and every homology orientation of the circle
`ℝ / ℤ`, exactly one element of `Q(H₁(S¹))` is the maximal abelian torsion. -/
theorem existsUnique_isMaximalAbelianTorsion_unitAddCircle
    (ω : HomologyOrientation UnitAddCircle) :
    ∃! q : QH UnitAddCircle, IsMaximalAbelianTorsion (𝓡 1)
      (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        isRelativeVectorField_unitAddCircle) ω q := by
  obtain ⟨hS, ω₀, h0, h1, hω₀⟩ := UnitAddCircle.exists_isPositive
  obtain ⟨u, hu⟩ := GroupRing.isUnit_algebraMap_of_sub_one (R := ℤ)
    not_isOfFinOrder_generator
  have hq : -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        circleGenerator * (↑u⁻¹ : QH UnitAddCircle) *
      algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) =
      -algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        circleGenerator := by
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  have h := isMaximalAbelianTorsion_unitAddCircle hS h0 h1 hω₀ _ hq
  rcases hω₀.eq_or_eq_neg ω with rfl | rfl
  · exact ⟨_, h, fun q' hq' => hq'.unique h⟩
  · exact ⟨_, h.neg, fun q' hq' => hq'.unique h.neg⟩

/-- Fails.  On the circle `ℝ / ℤ`, for the smooth Euler structure of the unit vector field in the
direction of increasing angles and the homology orientation of the class of a point and the
fundamental class, the element `- (t - 1)⁻¹` is not the maximal abelian torsion.  It is the
torsion of the combinatorial Euler structures that differ by one turn around the circle from
those corresponding to the smooth one. -/
theorem not_isMaximalAbelianTorsion_unitAddCircle_of_mul_eq_neg_one
    {ω : HomologyOrientation UnitAddCircle}
    (hS : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, hS 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = fundamentalClass ℝ) (hω : ω.IsPositive hS)
    (q : QH UnitAddCircle)
    (hq : q * algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) (QH UnitAddCircle)
        (circleGenerator - 1) = -1) :
    ¬ IsMaximalAbelianTorsion (𝓡 1)
      (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        isRelativeVectorField_unitAddCircle) ω q := by
  intro h
  have e1 := (isMaximalAbelianTorsion_unitAddCircle_iff hS h0 h1 hω q).1 h
  rw [hq, neg_inj, ← map_one (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
    (QH UnitAddCircle))] at e1
  have e2 : (1 : MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle))) = circleGenerator :=
    IsFractionRing.injective _ _ e1
  have e3 : (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)) 1) = circleGenerator := by
    rw [map_one]
    exact e2
  have e4 := Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective e3).symm
  have e5 : (1 : ℤ) = 0 := by simpa using congrArg homologyOneEquiv e4
  exact one_ne_zero e5

/-- **On the circle the correspondence is a map from smooth to combinatorial Euler structures.**
For each `C¹` triangulation `T` of the circle `ℝ / ℤ`, with a CW structure whose closed cells
are the closed simplices of `T`, at most one combinatorial Euler structure corresponds to the
smooth Euler structure of the unit vector field in the direction of increasing angles.

Two of them differ by a class `g` of `H₁(S¹)`, so that their torsions differ by the factor `g`;
both have the torsion `- t (t - 1)⁻¹` of the circle with one vertex and one edge, so `g = 0`. -/
theorem IsCanonical.unique_unitAddCircle {T : TriangulationB UnitAddCircle}
    [cw : Topology.CWComplex (Set.univ : Set UnitAddCircle)]
    [fin : Topology.RelCWComplex.Finite (Set.univ : Set UnitAddCircle)]
    {e' e'' : EulerStructure UnitAddCircle}
    (h' : IsCanonical (𝓡 1) T e' (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      isRelativeVectorField_unitAddCircle))
    (h'' : IsCanonical (𝓡 1) T e'' (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      isRelativeVectorField_unitAddCircle)) : e' = e'' := by
  obtain ⟨hS, ω, h0, h1, hω⟩ := UnitAddCircle.exists_isPositive
  obtain ⟨g, rfl⟩ := EulerStructure.exists_vadd_eq e' e''
  obtain ⟨q, hq, -⟩ := MaximalAbelianTorsionSanity.existsUnique e' ω
  have hq' := MaximalAbelianTorsionSanity.vadd g e' ω q hq
  have k1 := (IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff h' ω q).1 hq
  have k2 := (IsCanonical.isMaximalAbelianTorsion_unitAddCircle_iff h'' ω _).1 hq'
  have v1 :=
    (isMaximalAbelianTorsion_circle_iff 1 0 isFamilyOf_spiderEulerChain hS h0 h1 hω q).1 k1
  have v2 :=
    (isMaximalAbelianTorsion_circle_iff 1 0 isFamilyOf_spiderEulerChain hS h0 h1 hω _).1 k2
  rw [sub_zero] at v1 v2
  rw [mul_assoc, v1, mul_neg, neg_inj] at v2
  have hu : IsUnit (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
      (QH UnitAddCircle) circleGenerator) :=
    ((Group.isUnit _).map (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)))).map _
  have e1 := hu.mul_left_injective (v2.trans (one_mul _).symm)
  rw [← map_one (algebraMap (MonoidAlgebra ℤ (Multiplicative (H₁ UnitAddCircle)))
    (QH UnitAddCircle))] at e1
  have e2 := IsFractionRing.injective _ _ e1
  rw [← map_one (MonoidAlgebra.of ℤ (Multiplicative (H₁ UnitAddCircle)))] at e2
  have e3 : g = 0 := Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective e2)
  rw [e3, zero_vadd]

/-- Example.  **Exactly one combinatorial Euler structure corresponds.**  For the triangulation of
the circle `ℝ / ℤ` by the boundary of a triangle, exactly one combinatorial Euler structure
corresponds to the smooth Euler structure of the unit vector field in the direction of
increasing angles: the Euler structure of the three half-edges. -/
theorem existsUnique_isCanonical_unitAddCircle :
    ∃! e' : EulerStructure (cw := triangulationCW) (fin := finite_triangulationCW) UnitAddCircle,
      IsCanonical (cw := triangulationCW) (fin := finite_triangulationCW) (𝓡 1)
        UnitAddCircle.triangulation e'
        (SmoothEulerStructure.mk (fun _ : UnitAddCircle =>
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
          isRelativeVectorField_unitAddCircle) :=
  ⟨_, isCanonical_unitAddCircle, fun _ h =>
    IsCanonical.unique_unitAddCircle (cw := triangulationCW) (fin := finite_triangulationCW)
      h isCanonical_unitAddCircle⟩

end UnitCircleTorsion

end SmoothEulerStructure

namespace TriangulationB

open scoped Manifold ContDiff
open AbstractSimplicialComplex

section Sphere

open Manifold

/-- Example.  **The spheres.**  The triangulation of the sphere `Sⁿ` by the boundary of the
`(n + 1)`-simplex, projected radially from a point inside the simplex, is a smooth triangulation
of a closed manifold of dimension `n`: the radial projection is smooth on every closed simplex
and its differential is injective on the directions of the simplex. -/
theorem isOfClass_sphereTriangulation (n : ℕ) : (sphereTriangulation n).IsOfClass (𝓡 n) ∞ :=
  ⟨mod_cast le_top, fun _ hs => ⟨sphereTriangulationMap n, fun y _ => sphereTriangulationMap_eq y,
    contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
      simplexPoint_ne_zero (closedFace_subset_simplexBoundary hs hw),
    fun _ hy _ hL _ hv hsum hLv => eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩

/-- Example.  **The singular field of a triangulated 3-sphere.**  The triangulation of the
3-sphere of unit quaternions by the boundary of the 4-simplex is a `C¹`-triangulation, and its
singular field is defined on the whole sphere: a vector field which is continuous across the
simplices, is on every closed simplex the image of the field `barycentreField`, and vanishes
exactly at the barycentres of the thirty simplices.  In the frame `x i`, `x j`, `x k` its
coefficients are `Manifold.sphereSingularCoeff`. -/
theorem exists_isCanonicalFieldOn_sphereTriangulation :
    (sphereTriangulation 3).IsOfClass (𝓡 3) 1 ∧
      ∃ u : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x,
        Continuous (fun x => (⟨x, u x⟩ :
          TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧
        (sphereTriangulation 3).IsCanonicalFieldOn (𝓡 3) u Set.univ ∧
        ∀ x, u x = 0 ↔ ∃ s, (sphereTriangulation 3).IsBarycentre s x := by
  have hT := (isOfClass_sphereTriangulation 3).isOfClass_one
  have hu : (sphereTriangulation 3).IsCanonicalFieldOn (𝓡 3)
      (fun x => quatFrame x (sphereSingularCoeff x)) Set.univ := by
    intro s hs g hg y hy _ L hL
    have h := quatFrame_sphereSingularCoeff hs hg y hy hL
    rw [hg y hy] at h
    exact h
  exact ⟨hT, _, continuous_quatFrame.comp (continuous_id.prodMk continuous_sphereSingularCoeff),
    hu, fun x => IsCanonicalFieldOn.eq_zero_iff_isBarycentre hT hu (Set.mem_univ x)⟩

end Sphere

end TriangulationB

namespace SmoothEulerStructure

open scoped Manifold
open AbstractSimplicialComplex Topology.CWComplex

section Sphere

open Manifold

attribute [local instance] sphereTriangulationCW finite_sphereTriangulationCW
  connectedSpace_sphere

/-- Example.  **A closed 3-manifold.**  On the 3-sphere triangulated by the boundary of the
4-simplex, with the CW structure of its five vertices, ten edges, ten triangles and five
tetrahedra, the combinatorial and the smooth Euler structures correspond.  The sphere has one
Euler structure of each kind, since its first homology vanishes and its vector fields without
zeros are all homologous.

The ball is the complement, read in the stereographic projection, of a neighbourhood of a point
where the singular field of the triangulation does not vanish; it contains the thirty
barycentres and a spider of arcs joining them to one point.  The nonsingular field is the
singular field plus a multiple of a field of constant coefficients in the quaternion frame,
which vanishes outside the ball. -/
theorem isCanonical_sphereTriangulation
    (e' : EulerStructure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (e : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsCanonical (𝓡 3) (sphereTriangulation 3) e' e := by
  obtain ⟨ξ, φ, c, hξ, hφ, hζ, hc, hc0, hout⟩ := exists_eulerChain_sphereTriangulation
  have hu : IsRelativeVectorField (𝓡 3) (fun x => quatFrame x (c x)) :=
    ⟨continuous_quatFrame.comp (continuous_id.prodMk hc),
      fun x h => hc0 x ((quatFrame x).map_eq_zero_iff.1 h), fun x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact absurd hx (Set.notMem_empty x)⟩
  refine isCanonical_iff_exists_ball.2
    ⟨(TriangulationB.isOfClass_sphereTriangulation 3).isOfClass_one, ?_, ?_, ξ,
      eulerStructure_eq_sphere_three _ _, ?_, φ, hφ, hζ, _, hu, ?_, ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨(sphereTriangulation 3).barycentreCoord t.1 t.2.1, fun i => rfl, (hξ ⟨n, ⟨t⟩⟩).symm⟩
  · exact Quotient.inductionOn e fun v => Quotient.sound (homologous_sphere_three hu v.2)
  · intro s hs g hg y hy hA L hL
    show quatFrame _ (c _) = _
    rw [hout _ hA]
    have h := quatFrame_sphereSingularCoeff hs hg y hy hL
    rw [hg y hy] at h
    exact h

/-- **On the 3-sphere the correspondence is a bijection**, as Turaev's theorem says in dimension
at least two: for the triangulation by the boundary of the 4-simplex, exactly one combinatorial
Euler structure corresponds to each smooth Euler structure, and exactly one smooth Euler
structure to each combinatorial one. -/
theorem existsUnique_isCanonical_sphereTriangulation :
    (∀ e : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∃! e' : EulerStructure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsCanonical (𝓡 3) (sphereTriangulation 3) e' e) ∧
    ∀ e' : EulerStructure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∃! e : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsCanonical (𝓡 3) (sphereTriangulation 3) e' e := by
  obtain ⟨ξ, -⟩ := exists_eulerChain_sphereTriangulation
  refine ⟨fun e => ⟨EulerStructure.mk ξ, isCanonical_sphereTriangulation _ e, fun e'' _ =>
    eulerStructure_eq_sphere_three _ _⟩, fun e' => ⟨SmoothEulerStructure.mk _
      Manifold3.isRelativeVectorField_quatFrame_single, isCanonical_sphereTriangulation e' _,
      fun e _ => ?_⟩⟩
  exact Quotient.inductionOn e fun v => Quotient.sound
    (homologous_sphere_three v.2 Manifold3.isRelativeVectorField_quatFrame_single)

/-- Value.  **The torsion of the 3-sphere is zero**, and nothing else: since `H₁` vanishes, every
homomorphism of its group ring `ℤ` is an augmentation, and a complex twisted by an augmentation is
not acyclic. -/
theorem isMaximalAbelianTorsion_sphere_iff
    (e : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ω : AlgebraicTopology.HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (q : MaximalAbelianTorsionSanity.QH (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsMaximalAbelianTorsion (𝓡 3) e ω q ↔ q = 0 := by
  have := AlgebraicTopology.subsingleton_singularHomology_sphere (R := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 1) (d := 3) one_ne_zero (by norm_num)
  have key := fun (cw : Topology.CWComplex _) (fin : Topology.CWComplex.Finite _) e' =>
    MaximalAbelianTorsionSanity.iff_eq_of_forall_isEulerTorsion_iff (cw := cw) (fin := fin) e' ω 0
      (fun 𝔪 t => by
        let _ := Ideal.Quotient.field 𝔪.asIdeal
        rw [map_zero]
        exact IsEulerTorsion.Sanity.iff_eq_zero_of_forall_map_of_eq_one _
          (fun h => by rw [Subsingleton.elim h 0]; exact map_one _) e' ω t) q
  obtain ⟨ξ, -⟩ := exists_eulerChain_sphereTriangulation
  exact ⟨fun h => let ⟨_, cw, fin, e', _, h'⟩ := h.1; (key cw fin e').1 h', fun h =>
    ⟨⟨_, _, _, EulerStructure.mk ξ, isCanonical_sphereTriangulation _ e, (key _ _ _).2 h⟩,
      fun _ cw fin e' _ => (key cw fin e').2 h⟩⟩

end Sphere

end SmoothEulerStructure

namespace TriangulationB

open scoped Manifold ContDiff
open AbstractSimplicialComplex

section Torus

open Manifold

/-- Example.  **A torus.**  The triangulation of the torus `ℝ² / ℤ²` by the grid of nine
squares, each cut along a diagonal, is a smooth triangulation of a closed surface: on every
closed triangle the homeomorphism is an affine map of the plane followed by the covering
projection, and its differential is injective on the directions of the triangle. -/
theorem isOfClass_torusGridTriangulation : torusGridTriangulation.IsOfClass (𝓡 2) ∞ :=
  ⟨mod_cast le_top, fun _ hs => torusGridHomeomorph_smooth ∞ hs⟩

/-- Example.  **The singular field of a triangulated torus.**  The triangulation of the torus
`ℝ² / ℤ²` by the grid is a `C¹`-triangulation, and its singular field is defined on the whole
torus: a vector field which is continuous across the simplices, is on every closed simplex the
image of the field `barycentreField`, and vanishes exactly at the barycentres of the fifty-four
simplices.  In the coordinate frame its coefficients are `Manifold.torusGridSingularCoeff`. -/
theorem exists_isCanonicalFieldOn_torusGridTriangulation :
    torusGridTriangulation.IsOfClass (𝓡 2) 1 ∧
      ∃ u : ∀ x : FlatTorus 2, TangentSpace (𝓡 2) x,
        Continuous (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 2) (FlatTorus 2))) ∧
        torusGridTriangulation.IsCanonicalFieldOn (𝓡 2) u Set.univ ∧
        ∀ x, u x = 0 ↔ ∃ s, torusGridTriangulation.IsBarycentre s x := by
  have hT := isOfClass_torusGridTriangulation.isOfClass_one
  have hu : torusGridTriangulation.IsCanonicalFieldOn (𝓡 2)
      (fun x => (torusGridSingularCoeff x : TangentSpace (𝓡 2) x)) Set.univ := by
    intro s hs g hg y hy _ L hL
    have h := torusGridSingularCoeff_eq hs hg y hy hL
    rw [hg y hy] at h
    exact h
  exact ⟨hT, _, continuous_tangent_flatTorus_two continuous_torusGridSingularCoeff, hu,
    fun x => IsCanonicalFieldOn.eq_zero_iff_isBarycentre hT hu (Set.mem_univ x)⟩

end Torus

end TriangulationB

namespace SmoothEulerStructure

open scoped Manifold
open AbstractSimplicialComplex Topology.CWComplex

section Torus

open Manifold

attribute [local instance] torusGridCW finite_torusGridCW Manifold.FlatTorus.connectedSpace

/-- Example.  **A closed surface which is not simply connected.**  On the torus `ℝ² / ℤ²`
triangulated by the grid of nine squares cut along diagonals, with the CW structure of its nine
vertices, twenty-seven edges and eighteen triangles, a combinatorial and a smooth Euler structure
correspond.

The ball is the image of a disc of the plane; it contains the fifty-four barycentres and a
spider of arcs joining them to one point.  Outside the ball the nonsingular field is the
singular field of the triangulation; it is extended without zeros over the ball, which is
possible since the singular field does not turn around a square frame in the ball enclosing
the barycentres. -/
theorem exists_isCanonical_torusGridTriangulation :
    ∃ (e' : EulerStructure (FlatTorus 2)) (e : SmoothEulerStructure (𝓡 2) (FlatTorus 2)),
      IsCanonical (𝓡 2) torusGridTriangulation e' e := by
  obtain ⟨ξ, φ, c, hξ, hφ, hζ, hc, hc0, hout⟩ := exists_eulerChain_torusGridTriangulation
  have hu := isRelativeVectorField_flatTorus_two hc hc0
  refine ⟨EulerStructure.mk ξ, SmoothEulerStructure.mk _ hu, isCanonical_iff_exists_ball.2
    ⟨TriangulationB.isOfClass_torusGridTriangulation.isOfClass_one, ?_, ?_, ξ, rfl, ?_, φ, hφ, hζ,
      _, hu, rfl, ?_⟩⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨torusGridTriangulation.barycentreCoord t.1 t.2.1, fun i => rfl, (hξ ⟨n, ⟨t⟩⟩).symm⟩
  · intro s hs g hg y hy hA L hL
    show c _ = _
    rw [hout _ hA]
    have h := torusGridSingularCoeff_eq hs hg y hy hL
    rw [hg y hy] at h
    exact h

open Manifold.FlatTorus AlgebraicTopology CategoryTheory

/-- Value.  **The correspondence on the torus is a bijection**, as Turaev's theorem says in
dimension at least two: to each of the infinitely many smooth Euler structures of the torus
exactly one combinatorial Euler structure of the triangulation corresponds, and to each
combinatorial one exactly one smooth one. -/
theorem existsUnique_isCanonical_torusGridTriangulation :
    (∀ e' : EulerStructure (FlatTorus 2), ∃! e : SmoothEulerStructure (𝓡 2) (FlatTorus 2),
      IsCanonical (𝓡 2) torusGridTriangulation e' e) ∧
    ∀ e : SmoothEulerStructure (𝓡 2) (FlatTorus 2), ∃! e' : EulerStructure (FlatTorus 2),
      IsCanonical (𝓡 2) torusGridTriangulation e' e := by
  obtain ⟨D, hD⟩ := exists_isDisplacement
  obtain ⟨K, hK⟩ := exists_isCanonical_iff_displacement hD
  have hsurj : ∀ e : SmoothEulerStructure (𝓡 2) (FlatTorus 2), ∃ n : Fin 2 → ℤ,
      e = mk (windingField n) (isRelativeVectorField_windingField n) := fun e =>
    Quotient.inductionOn e fun u => by
      obtain ⟨n, hn⟩ := exists_homologous_windingField u.2
      exact ⟨n, Quotient.sound hn⟩
  refine ⟨fun e' => ?_, fun e => ?_⟩
  · obtain ⟨ξ, rfl, hpt⟩ := exists_mk_barycentre e'
    obtain ⟨hiff, n, hn⟩ := hK ξ hpt
    refine ⟨_, (hiff n).2 hn, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := hsurj e
    have hm := (hiff m).1 he
    congr 1
    congr 1
    funext i
    fin_cases i
    · exact_mod_cast (hm.1.trans hn.1.symm : (m 0 : ℝ) = n 0)
    · exact_mod_cast (hm.2.trans hn.2.symm : (m 1 : ℝ) = n 1)
  · obtain ⟨n, rfl⟩ := hsurj e
    obtain ⟨e₀, -, -⟩ := exists_isCanonical_torusGridTriangulation
    obtain ⟨ξ, -, hpt⟩ := exists_mk_barycentre e₀
    obtain ⟨hiff, m, hm⟩ := hK ξ hpt
    -- a loop moving the displacement of `ξ` to the one of `n`
    obtain ⟨z₀, hz₀⟩ := exists_iCycles_eq_coordSimplex 0
    obtain ⟨z₁, hz₁⟩ := exists_iCycles_eq_coordSimplex 1
    let η := ξ.addCycle ((n 1 - m 1) • z₀ + (m 0 - n 0) • z₁)
    have hη : D η.chain = D ξ.chain + ((n 1 - m 1) • EuclideanSpace.single 0 (1 : ℝ) +
        (m 0 - n 0) • EuclideanSpace.single 1 (1 : ℝ)) := by
      show D (ξ.chain + _) = _
      rw [map_add, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul, hz₀, hz₁,
        hD.coordSimplex, hD.coordSimplex]
    have hcor : IsCanonical (𝓡 2) torusGridTriangulation (EulerStructure.mk η)
        (mk (windingField n) (isRelativeVectorField_windingField n)) := by
      refine ((hK η hpt).1 n).2 ⟨?_, ?_⟩ <;> simp [hη] <;> linarith [hm.1, hm.2]
    refine ⟨_, hcor, fun e' he' => ?_⟩
    obtain ⟨ξ', rfl, hpt'⟩ := exists_mk_barycentre e'
    have h1 := ((hK ξ' hpt').1 n).1 he'
    have h2 := ((hK η hpt).1 n).1 hcor
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range
      (funext fun j => (hpt' j).trans (hpt j).symm) (hD.mem_boundariesOne _ ?_ ?_))
    · have hp : ξ'.point = η.point := funext fun j => (hpt' j).trans (hpt j).symm
      rw [map_sub, ξ'.d_chain, η.d_chain, hp, sub_self]
    · rw [map_sub, sub_eq_zero]
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta]
        linarith [h1.2, h2.2]
      · simp only [Fin.isValue, Fin.mk_one]
        linarith [h1.1, h2.1]

/-- Value.  **Equivariance on the torus.**  If the combinatorial Euler structure `e'` corresponds
to the field with winding numbers `n`, then `e'` moved by the first coordinate loop corresponds
to the field with the winding numbers `n + (0, 1)`, and moved by the second coordinate loop to
the one with `n + (-1, 0)`: along every loop `γ` the field gains as many turns as the intersection
number with `γ` of the loop added to `e'`. -/
theorem isCanonical_vadd_coordinateLoop (j : Fin 2)
    {z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).cycles 1}
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).iCycles 1).hom z =
        simplexChain (coordSimplex j 0))
    {h₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))}
    (hh : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).homologyπ 1).hom z = h₁)
    {e' : EulerStructure (FlatTorus 2)} {n : Fin 2 → ℤ}
    (h : IsCanonical (𝓡 2) torusGridTriangulation e'
      (mk (windingField n) (isRelativeVectorField_windingField n))) :
    IsCanonical (𝓡 2) torusGridTriangulation
      (h₁ +ᵥ e')
      (mk (windingField (n + ![![0, 1], ![-1, 0]] j))
        (isRelativeVectorField_windingField (n + ![![0, 1], ![-1, 0]] j))) := by
  obtain ⟨D, hD⟩ := exists_isDisplacement
  obtain ⟨K, hK⟩ := exists_isCanonical_iff_displacement hD
  obtain ⟨ξ, rfl, hpt⟩ := exists_mk_barycentre e'
  rw [EulerStructure.vadd_mk ξ z hh]
  have hn := ((hK ξ hpt).1 n).1 h
  have hd : D (ξ.addCycle z).chain = D ξ.chain + EuclideanSpace.single j (1 : ℝ) := by
    show D (ξ.chain + _) = _
    rw [map_add, hz, hD.coordSimplex]
  refine ((hK (ξ.addCycle z) hpt).1 _).2 ⟨?_, ?_⟩ <;> fin_cases j <;> simp [hd] <;>
    linarith [hn.1, hn.2]

/-- Fails.  If `e'` and `e` correspond on the torus, `e'` moved by a coordinate loop does not
correspond to `e`. -/
theorem not_isCanonical_vadd_coordinateLoop (j : Fin 2)
    {z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).cycles 1}
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).iCycles 1).hom z =
        simplexChain (coordSimplex j 0))
    {h₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))}
    (hh : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).homologyπ 1).hom z = h₁)
    {e' : EulerStructure (FlatTorus 2)} {e : SmoothEulerStructure (𝓡 2) (FlatTorus 2)}
    (h : IsCanonical (𝓡 2) torusGridTriangulation e' e) :
    ¬ IsCanonical (𝓡 2) torusGridTriangulation
      (h₁ +ᵥ e')
      e := by
  intro h'
  obtain ⟨n, rfl⟩ : ∃ n : Fin 2 → ℤ,
      e = mk (windingField n) (isRelativeVectorField_windingField n) :=
    Quotient.inductionOn e fun u => by
      obtain ⟨n, hn⟩ := exists_homologous_windingField u.2
      exact ⟨n, Quotient.sound hn⟩
  have h1 := (existsUnique_isCanonical_torusGridTriangulation.1 _).unique
    (isCanonical_vadd_coordinateLoop j hz hh h) h'
  have h2 := eq_of_homologous_windingField (Quotient.exact h1)
  have h3 := congrFun h2
  fin_cases j
  · simpa using h3 1
  · simpa using h3 0

end Torus

end SmoothEulerStructure

namespace SmoothEulerStructure

open scoped Manifold
open AbstractSimplicialComplex Manifold.FlatTorus Topology.CWComplex

section Annulus

attribute [local instance] hollowTriangleAnnulusCW finite_hollowTriangleAnnulusCW

/-- Example.  **A manifold with boundary.**  On the annulus `ℝ / ℤ × [0, 1]`, triangulated by the
prism over the boundary of a triangle, the class of the vector field with the unit component along
the circle, directed outwards at the boundary, corresponds to a combinatorial Euler structure.

All vertices lie on the boundary, and the singular field vanishes there, so the ball touches the
boundary: it is the product of an open arc and the interval. -/
theorem exists_isCanonical_annulus :
    ∃ e' : EulerStructure (Manifold.FlatTorus 1 × unitInterval),
      IsCanonical ((𝓡 1).prod (𝓡∂ 1)) hollowTriangleAnnulus e'
        (mk (cylinderField (torusFrame (0 : Fin 1)))
          (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0))) :=
  exists_isCanonical_hollowTriangleAnnulus

end Annulus

end SmoothEulerStructure
