/-
The collars of a cylinder `[0, 1] × X` and orientations.
-/
import Canon.Bordism.HalfLine
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Orientation of the collars of a cylinder

Let `X` be an oriented manifold.  The cylinder `[0, 1] × X` carries the product of the standard
orientation of the segment with the orientation of `X`, and `[0, ∞) × X` the product of the
standard orientation of the half line with the orientation of `X`.  For these orientations the
collar `BordismB.cylinderInCollar X` of the end `{0} × X` preserves orientation and the collar
`BordismB.cylinderOutCollar X` of the end `{1} × X` reverses it: the first moves along the segment
in the direction of increasing parameter, the second in the opposite direction.

## Main results

* `BordismB.preserves_collarProfile`, `BordismB.reverses_one_sub_collarProfile`: the statements
  for the maps `t ↦ t / (1 + 2 t)` and `t ↦ 1 - t / (1 + 2 t)` from the half line to the segment.
* `BordismB.preserves_cylinderInCollar`, `BordismB.reverses_cylinderOutCollar`: the statements for
  the collars of the cylinder.
* `BordismB.isLocalDiffeomorph_cylinderInCollar_halfSpace`,
  `BordismB.preserves_cylinderInCollar_halfSpace`, `BordismB.boundary_cylinder_halfSpace` and their
  companions for the other collar: the properties of the two collars as maps into the cylinder
  charted over the half-space of dimension `m + 1`, `Manifold.ProdOverHalfSpace`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace BordismB

/-- The derivative of the collar profile `t ↦ t / (1 + 2 t)` is positive on `[0, ∞)`. -/
theorem exists_hasDerivAt_collarProfile {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt collarProfile d t := by
  have hne : (1 : ℝ) + 2 * t ≠ 0 := by positivity
  have h0 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) (2 * 1) t :=
    HasDerivAt.const_add 1 (HasDerivAt.const_mul 2 h0)
  have h2 : HasDerivAt collarProfile ((1 * (1 + 2 * t) - t * (2 * 1)) / (1 + 2 * t) ^ 2) t :=
    HasDerivAt.div h0 h1 hne
  refine ⟨_, ?_, h2⟩
  have hnum : (1 : ℝ) * (1 + 2 * t) - t * (2 * 1) = 1 := by ring
  rw [hnum]
  positivity

/-- The real coordinate of the image of a point of the half line under the profile map
`t ↦ t / (1 + 2 t)` into the segment. -/
theorem coe_projIcc_collarProfile (t : EuclideanHalfSpace 1) :
    ((projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t)) : Icc (0 : ℝ) 1) : ℝ) =
      collarProfile (halfLineCoord t) :=
  cylinderInCollar_fst (X := Unit) (t, ())

/-- The real coordinate of the image of a point of the half line under the reversed profile map
`t ↦ 1 - t / (1 + 2 t)` into the segment. -/
theorem coe_projIcc_one_sub_collarProfile (t : EuclideanHalfSpace 1) :
    ((projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord t)) : Icc (0 : ℝ) 1) : ℝ) =
      (fun s => 1 - collarProfile s) (halfLineCoord t) :=
  cylinderOutCollar_fst (X := Unit) (t, ())

/-- The profile map `t ↦ t / (1 + 2 t)` from the half line to the segment `[0, 1]` is
differentiable as a map of manifolds. -/
theorem mdifferentiable_collarProfile :
    MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) := by
  intro t
  obtain ⟨d, -, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
  exact mdifferentiableAt_halfLine_icc coe_projIcc_collarProfile hφ

/-- The reversed profile map `t ↦ 1 - t / (1 + 2 t)` from the half line to the segment `[0, 1]`
is differentiable as a map of manifolds. -/
theorem mdifferentiable_one_sub_collarProfile :
    MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord t))) := by
  intro t
  obtain ⟨d, -, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
  exact mdifferentiableAt_halfLine_icc coe_projIcc_one_sub_collarProfile (hφ.const_sub 1)

/-- The profile map `t ↦ t / (1 + 2 t)` from the half line to the segment `[0, 1]` preserves the
standard orientations. -/
theorem preserves_collarProfile :
    halfLine.Preserves (Manifold.Orientation.icc 0 1) (fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) := by
  intro t
  obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
  exact Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos coe_projIcc_collarProfile hφ hd

/-- The reversed profile map `t ↦ 1 - t / (1 + 2 t)` from the half line to the segment `[0, 1]`
reverses the standard orientations. -/
theorem reverses_one_sub_collarProfile :
    halfLine.Reverses (Manifold.Orientation.icc 0 1) (fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord t))) := by
  intro t
  obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
  exact Manifold.Orientation.preservesAt_neg_icc_of_hasDerivAt_neg
    coe_projIcc_one_sub_collarProfile (hφ.const_sub 1) (by linarith)

section Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- The collar of the end `{0} × X` of the cylinder `[0, 1] × X` preserves orientation, from the
product orientation of `[0, ∞) × X` to the product orientation of `[0, 1] × X`. -/
theorem preserves_cylinderInCollar (o : Manifold.Orientation I X) :
    (halfLine.prod o).Preserves ((Manifold.Orientation.icc 0 1).prod o) (cylinderInCollar X) :=
  Manifold.Orientation.Preserves.prodMap preserves_collarProfile
    (fun x => o.preservesAt_id x) mdifferentiable_collarProfile mdifferentiable_id

/-- The collar of the end `{1} × X` of the cylinder `[0, 1] × X` reverses orientation, from the
product orientation of `[0, ∞) × X` to the product orientation of `[0, 1] × X`. -/
theorem reverses_cylinderOutCollar (o : Manifold.Orientation I X) :
    (halfLine.prod o).Reverses ((Manifold.Orientation.icc 0 1).prod o) (cylinderOutCollar X) := by
  have h : (halfLine.prod o).Preserves ((-Manifold.Orientation.icc 0 1).prod o)
      (cylinderOutCollar X) :=
    Manifold.Orientation.Preserves.prodMap reverses_one_sub_collarProfile
      (fun x => o.preservesAt_id x) mdifferentiable_one_sub_collarProfile mdifferentiable_id
  rw [Manifold.Orientation.neg_prod] at h
  exact h

end Cylinder

section HalfSpace

variable (m : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X]

/-- The collar of the end `{0} × X` is a local diffeomorphism into the cylinder `[0, 1] × X`
charted over the half-space of dimension `m + 1`. -/
theorem isLocalDiffeomorph_cylinderInCollar_halfSpace :
    IsLocalDiffeomorph (N := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X))
      ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (cylinderInCollar X) :=
  (Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × X)
    ∞).isLocalDiffeomorph_diffeomorph_comp_iff.2 isLocalDiffeomorph_cylinderInCollar

/-- The collar of the end `{1} × X` is a local diffeomorphism into the cylinder `[0, 1] × X`
charted over the half-space of dimension `m + 1`. -/
theorem isLocalDiffeomorph_cylinderOutCollar_halfSpace :
    IsLocalDiffeomorph (N := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X))
      ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (cylinderOutCollar X) :=
  (Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × X)
    ∞).isLocalDiffeomorph_diffeomorph_comp_iff.2 isLocalDiffeomorph_cylinderOutCollar

/-- The collar of the end `{0} × X` preserves orientation, into the cylinder charted over the
half-space of dimension `m + 1` with the orientation that corresponds to the product
orientation. -/
theorem preserves_cylinderInCollar_halfSpace (o : Manifold.Orientation (𝓡 m) X) :
    (halfLine.prod o).Preserves
      (Manifold.ProdOverHalfSpace.orientation m ((Manifold.Orientation.icc 0 1).prod o))
      (cylinderInCollar X) :=
  (Manifold.ModelChange.preserves_equiv_comp_iff _ _
    (isLocalDiffeomorph_cylinderInCollar.mdifferentiable (by simp))).2
    (preserves_cylinderInCollar o)

/-- The collar of the end `{1} × X` reverses orientation, into the cylinder charted over the
half-space of dimension `m + 1` with the orientation that corresponds to the product
orientation. -/
theorem reverses_cylinderOutCollar_halfSpace (o : Manifold.Orientation (𝓡 m) X) :
    (halfLine.prod o).Reverses
      (Manifold.ProdOverHalfSpace.orientation m ((Manifold.Orientation.icc 0 1).prod o))
      (cylinderOutCollar X) :=
  (Manifold.ModelChange.reverses_equiv_comp_iff _ _
    (isLocalDiffeomorph_cylinderOutCollar.mdifferentiable (by simp))).2
    (reverses_cylinderOutCollar o)

/-- The boundary of the cylinder `[0, 1] × X`, charted over the half-space of dimension `m + 1`,
consists of the images of `{0} × X` under its two collars. -/
theorem boundary_cylinder_halfSpace :
    (𝓡∂ (m + 1)).boundary (Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X)) =
      cylinderInCollar X '' {p | p.1.1 0 = 0} ∪ cylinderOutCollar X '' {p | p.1.1 0 = 0} := by
  rw [Manifold.ProdOverHalfSpace.boundary_eq, boundary_cylinder]
  exact Set.image_id _

end HalfSpace

end BordismB
