/-
Representatives of triangles over a point.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.HeegaardFloer.PointOrientation

/-!
# Triangles in dimension zero

On the sections of the zero bundle the operators on the triangle are the null operator and their
framings are those on the strip.  Over a point every representative lies over the constant
triangle and is static.

## Main results

* `FarFloer.ContactIndependence.TrianglePoint.isFraming_triangle_iff`: the framings.
* `FarFloer.ContactIndependence.TrianglePoint.isOverTriangle_point`: the representatives.
-/

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePoint

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton HeegaardFloer.PointOrientation

/-- Every section of the zero bundle is a right-hand side. -/
theorem triangleTargets_zero : triangleTargets 0 = univ :=
  eq_univ_of_forall fun f => ⟨fun _ _ => Subsingleton.elim _ _,
    contDiffOn_const.congr fun p _ => Subsingleton.elim (f p) 0,
    convergesAtEnd_subsingleton _ _ _, convergesAtEnd_subsingleton _ _ _,
    convergesAtEnd_subsingleton _ _ _⟩

/-- The right-hand sides are those of the strip. -/
theorem triangleTargets_eq : triangleTargets 0 = stripTargets 0 := by
  rw [triangleTargets_zero, stripTargets_zero]

/-- The unknowns are those of the strip. -/
theorem triangleSections_eq : triangleSections 0 = stripSections 0 := by
  rw [stripSections_zero]
  exact eq_univ_of_forall fun _ => ⟨triangleTargets_zero ▸ mem_univ _,
    fun _ => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩

/-- The forms are those of the strip. -/
theorem triangleForms_eq : triangleForms 0 = stripForms 0 := by
  have h : ((1, 0) : ℝ × ℝ) ∈ triangleStrip :=
    ⟨by simp [strip], fun h => by simp at h⟩
  ext q
  constructor
  · rintro ⟨p, ℓ, hp, rfl⟩
    exact ⟨p, ℓ, hp.1, rfl⟩
  · intro hq
    exact ⟨(1, 0), 0, h, funext fun ξ => by simp [eq_zero_form hq]⟩

/-- Every operator on the triangle is the null operator. -/
theorem triangleOperator_eq {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
    (r : StripRep 0 X) (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) X) :
    triangleOperator r K = nullOperator :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

/-- The framings on the triangle are the framings on the strip. -/
theorem isFraming_triangle_iff {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
    (r : StripRep 0 X) (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) X) (b : StripBorder 0) :
    b.IsFraming (triangleOperator r K) (triangleSections 0) (triangleTargets 0)
        (triangleForms 0) ↔
      b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) := by
  rw [triangleOperator_eq, triangleSections_eq, triangleTargets_eq, triangleForms_eq]

/-- The space with one point. -/
abbrev Point : Type := Fin 0 → ℂ

instance : Subsingleton (StripRep 0 Point) :=
  inferInstanceAs (Subsingleton ((ℝ × ℝ → Point) × _ × _ × _))

variable (x : ↥((univ : Set Point) ∩ univ))

/-- The class of the constant triangle. -/
def pointClass : TriangleClass (univ : Set Point) univ univ (x : Point) x x :=
  Quot.mk _ ⟨ContinuousMap.const _ x, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩

/-- Every representative over the point lies over the constant triangle. -/
theorem isOverTriangle_point (r : StripRep 0 Point)
    (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) Point) : IsOverTriangle r K (pointClass x) := by
  have hv : ∀ (T : Set Point) (q : Point), q ∈ T → tangentVectors (d := 0) T q = univ :=
    fun T q hq => eq_univ_of_forall fun v =>
      ⟨fun _ => q, contMDiff_const, by simp [hq], rfl, Subsingleton.elim _ _⟩
  have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = univ := fun A =>
    eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have he : ∀ (r : StripRep 0 Point) σ, r.HasEnd (x : Point) σ := fun r σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
      ⟨0, fun _ _ _ => by simp only [extChartAt_source, chartAt_self_eq]; exact mem_univ _⟩,
      convergesAtEnd_subsingleton _ _ σ, convergesAtEnd_subsingleton _ _ σ,
      convergesAtEnd_subsingleton _ _ σ⟩
  refine ⟨⟨_, _, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_,
    contDiffOn_const.congr fun a _ => show _ = (0 : _ →L[ℝ] _) from Subsingleton.elim _ _,
    fun t => ⟨by rw [hi, hv _ _ (mem_univ _)], fun _ => by rw [hi, hv _ _ (mem_univ _)],
      fun _ => by rw [hi, hv _ _ (mem_univ _)]⟩, he _ _, he _ _, he _ _⟩
  exact contMDiffOn_const.congr fun a _ =>
    show _ = (⟨0, 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) Point) from
      Bundle.TotalSpace.ext (Subsingleton.elim _ _)
        (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))

/-- A family for the point. -/
def pointFamily : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) Point := fun _ _ => 0


/-- The class of the constant disk. -/
def pointDiskClass : WhitneyClass (univ : Set Point) univ (x : Point) x :=
  Quot.mk _ ⟨ContinuousMap.const _ x, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

/-- Every representative over the point lies over the constant disk. -/
theorem isOver_pointDisk (r : StripRep 0 Point) : r.IsOver (pointDiskClass x) := by
  obtain ⟨-, -, -, h4, h5, h6, h7, -⟩ := isOverTriangle_point x r pointFamily
  refine ⟨⟨_, _, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    contMDiffOn_const.congr fun a _ =>
      show _ = (⟨0, 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) Point) from
        Bundle.TotalSpace.ext (Subsingleton.elim _ _)
          (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _)),
    contDiffOn_const.congr fun a _ => show _ = (0 : _ →L[ℝ] _) from Subsingleton.elim _ _,
    fun t => ⟨(h5 t).1, ?_⟩, h6, h7⟩
  have h := (h5 (-1)).2.1 (by norm_num)
  rwa [Subsingleton.elim (r.frame (0, -1)) (r.frame (0, t)),
    Subsingleton.elim (r.map (0, -1)) (r.map (0, t))] at h

/-- Every representative over the point is static. -/
theorem static_point (r : StripRep 0 Point) : r.IsStaticBeyond 1 ∧
    IsTriangleStatic r pointFamily (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 1 :=
  ⟨fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    le_rfl, fun _ _ _ _ => ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      rfl⟩, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩⟩


end FarFloer.ContactIndependence.TrianglePoint

end
