/-
Maps of degree one and admissible data give degree-one ideal triangulations.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EdgePoints
import Canon.Lemmas.Hyperbolic.LiftDeformation
import Canon.Lemmas.FurtherNotions.IdealDegree.CountOfDegreeOne
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization

/-!
# Degree-one ideal triangulations of maps of degree one

If a map to the cusp compactification of an oriented manifold of finite volume has degree one, then
the ideal simplices of every idealization cover almost every point once. When the vertices are moved
to their points at infinity, this gives a degree-one ideal triangulation. So do admissible data.

## Main definitions and results

* `Hyperbolic.IdealizationData.exists_straight`
* `Hyperbolic.HasDegreeOne.toDegreeOne`, `Hyperbolic.AdmissibleData.toDegreeOne`
* `Hyperbolic.HasDegreeOne.isStraightening_toDegreeOne`
* `Hyperbolic.HasDegreeOne.exists_isStrongFlattening`
* `Hyperbolic.DegreeOneTriangulation.isAdmissible_of_isStrongFlattening`
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

section

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {f f' : K.Space → CuspCompactification Γ} {I : IdealizationData Γ K f}
  {I' : IdealizationData Γ K f'}

/-- The shapes of the tetrahedra depend on their points at infinity alone. -/
theorem IdealizationData.shape_eq_of_point_eq (h : I.point = I'.point) : I.shape = I'.shape := by
  obtain ⟨_, _, _, _, v, _, _, _⟩ := I
  obtain ⟨_, _, _, _, v', _, _, _⟩ := I'
  obtain rfl : v = v' := h
  rfl

/-- The number of ideal simplices over a point depends on their vertices alone. -/
theorem IdealizationData.coveringDegree_eq_of_point_eq (h : I.point = I'.point) :
    I.coveringDegree = I'.coveringDegree := by
  unfold IdealizationData.coveringDegree
  rw [shape_eq_of_point_eq h, h]

end

/-- **The vertices of an idealization moved to their points at infinity.** There is an idealization
with the same points at infinity whose lifts go to the ideal simplices on these points and tend to
them at the vertices. Its map need not extend to the vertices. -/
theorem IdealizationData.exists_straight (hΓ : S.IsOriented) {K : OrderedGluing}
    {f : K.Space → CuspCompactification S.Γ} (D : IdealizationData S.Γ K f) :
    ∃ (f' : K.Space → CuspCompactification S.Γ) (I : IdealizationData S.Γ K f'),
      I.point = D.point ∧
      (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → I.lift t x ∈ idealSimplex (I.point t)) ∧
      ∀ t i, Tendsto (I.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (I.point t i)) := by
  obtain ⟨f', I, hI, h⟩ := FurtherNotions.IdealDegree.exists_idealizationData hΓ D.distinct
    (y := fun t i j => D.lift t (stdSimplex.edgeMiddle i j)) (D.exists_glue_edgeMiddle hΓ)
  exact ⟨f', I, hI, by rwa [hI]⟩

/-- The degree-one ideal triangulation of a map of degree one with an idealization, whose vertices
are moved to their points at infinity. -/
def HasDegreeOne.toDegreeOne {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (I : IdealizationData S.Γ K φ) :
    DegreeOneTriangulation S.Γ where
  gluing := K
  sign := ε
  isOrientation := hφ.isOrientation
  map := _
  idealization := (I.exists_straight hΓ).choose_spec.choose
  lift_mem := (I.exists_straight hΓ).choose_spec.choose_spec.2.1
  tendsto_lift := (I.exists_straight hΓ).choose_spec.choose_spec.2.2
  degree_one := by
    rw [IdealizationData.coveringDegree_eq_of_point_eq
      (I.exists_straight hΓ).choose_spec.choose_spec.1]
    exact FurtherNotions.IdealDegree.ae_coveringDegree_eq_one hΓ h hvol hφ I

/-- It has the points at infinity of the idealization. -/
theorem HasDegreeOne.point_toDegreeOne {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (I : IdealizationData S.Γ K φ) :
    (hφ.toDegreeOne hΓ h hvol I).idealization.point = I.point :=
  (I.exists_straight hΓ).choose_spec.choose_spec.1

/-- It arises from the idealization. -/
theorem HasDegreeOne.isStraightening_toDegreeOne {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (I : IdealizationData S.Γ K φ) :
    (hφ.toDegreeOne hΓ h hvol I).IsStraightening ε I := by
  have e := hφ.point_toDegreeOne hΓ h hvol I
  exact ⟨_, I.exists_deformation (hφ.toDegreeOne hΓ h hvol I).idealization e.symm, by rw [← e]; rfl⟩

/-- **There is a strong flattening** of its shapes. -/
theorem HasDegreeOne.exists_isStrongFlattening {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (I : IdealizationData S.Γ K φ) :
    ∃ F : Fin K.numTet → FlattenedBloch.Flattening,
      (∀ t, (F t).z = (hφ.toDegreeOne hΓ h hvol I).idealization.shape t) ∧
      FlattenedBloch.IsStrongFlattening K ε F := by
  rw [IdealizationData.shape_eq_of_point_eq (hφ.point_toDegreeOne hΓ h hvol I)]
  exact h.exists_flattenings hΓ φ.continuous I hφ.isOrientation

/-- The degree-one ideal triangulation of admissible data. -/
def AdmissibleData.toDegreeOne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume < ⊤) (D : AdmissibleData S.Γ) : DegreeOneTriangulation S.Γ :=
  (D.hasDegreeOne hΓ h).toDegreeOne hΓ h hvol D.idealization

/-- It has the class of the data. -/
theorem AdmissibleData.blochClass_toDegreeOne (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (D : AdmissibleData S.Γ) :
    (D.toDegreeOne hΓ h hvol).blochClass = D.idealization.blochClass := by
  have e := IdealizationData.shape_eq_of_point_eq
    ((D.hasDegreeOne hΓ h).point_toDegreeOne hΓ h hvol D.idealization)
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (fun z => D.sign t • PreBloch.Group.symbol z) (congrFun e t)

/-- A strong flattening of the shapes is admissible. -/
theorem DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {R : DegreeOneTriangulation Γ}
    {F : Fin R.gluing.numTet → FlattenedBloch.Flattening}
    (hz : ∀ t, (F t).z = R.idealization.shape t)
    (hF : FlattenedBloch.IsStrongFlattening R.gluing R.sign F) : R.IsAdmissible F := by
  refine ⟨⟨hF.1, hz, hF.2.1, fun m γ hγ hne => ?_⟩, fun m γ a hγ _ => hF.2.2.1 m γ a hγ⟩
  cases m with
  | zero => exact Finset.sum_empty
  | succ m => exact hF.2.2.2 m γ hγ hne

end Hyperbolic

end
