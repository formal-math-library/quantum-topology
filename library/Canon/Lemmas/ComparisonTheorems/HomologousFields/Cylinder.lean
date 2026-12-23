/-
Homotopic relative vector fields of cylinders.
-/
import Canon.FurtherNotions.HomologousFields
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Homotopic fields of a cylinder

A homotopy of fields without zeros on a manifold `N` without boundary gives a homotopy of relative
vector fields on the cylinder `N × [0, 1]`.  On the two-torus the unit field along the first circle
can be turned into its opposite, so on the compact three-manifold `T² × [0, 1]`, with its two
boundary tori, the relative vector fields over these two fields are homotopic.

## Main results

* `ComparisonTheorems.HomologousFields.areHomotopicOn_cylinderField`
* `ComparisonTheorems.HomologousFields.areHomotopicOn_thickTorus`
-/

open Set SmoothEulerStructure
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HomologousFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N]

/-- Fields of `N` that are homotopic through fields without zeros give homotopic relative vector
fields on the cylinder `N × [0, 1]`. -/
theorem areHomotopicOn_cylinderField [J.Boundaryless] {w w' : ∀ x : N, TangentSpace J x}
    (h : AreHomotopicOn J univ w w') :
    AreHomotopicOn (J.prod (𝓡∂ 1)) univ (cylinderField w) (cylinderField w') := by
  obtain ⟨F, hF, hF', h01⟩ := h
  refine ⟨fun s y => cylinderField (fun x => F s ⟨x, mem_univ x⟩) y.1, ?_, fun s y => ?_,
    fun y => ⟨?_, ?_⟩⟩
  · have h2 : Continuous fun t : unitInterval =>
        (⟨t, (2 * (t : ℝ) - 1) • (1 : TangentSpace (𝓡∂ 1) t)⟩ :
          TangentBundle (𝓡∂ 1) unitInterval) := by
      have h := Manifold.continuous_tangent_smul_add_smul (p := fun t : unitInterval => t)
        (a := fun t : unitInterval => 2 * (t : ℝ) - 1) (b := fun _ => (0 : ℝ))
        continuous_unitInterval_one continuous_unitInterval_one (by fun_prop) continuous_const
      simpa using h
    have h1 : Continuous fun p : unitInterval × (univ : Set (N × unitInterval)) =>
        (⟨p.2.1.1, F p.1 ⟨p.2.1.1, mem_univ _⟩⟩ : TangentBundle J N) :=
      hF.comp (f := fun p : unitInterval × (univ : Set (N × unitInterval)) =>
        (p.1, (⟨p.2.1.1, mem_univ _⟩ : (univ : Set N)))) (by fun_prop)
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (h1.prodMk (h2.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  · have hs : IsRelativeVectorField J fun x => F s ⟨x, mem_univ x⟩ :=
      ⟨hF.comp (f := fun x : N => (s, (⟨x, mem_univ x⟩ : (univ : Set N)))) (by fun_prop),
        fun x => (hF' s ⟨x, mem_univ x⟩).1, fun x hx => ((hF' s ⟨x, mem_univ x⟩).2 hx).2⟩
    have hc := isRelativeVectorField_cylinderField hs
    exact ⟨hc.2.1 _, fun hb => ⟨hb, hc.2.2 _ hb⟩⟩
  · exact Prod.ext (h01 ⟨y.1.1, mem_univ _⟩).1 rfl
  · exact Prod.ext (h01 ⟨y.1.1, mem_univ _⟩).2 rfl

open Manifold.FlatTorus in
/-- **Two homotopic relative vector fields of the thickened torus.**  On `T² × [0, 1]` the relative
vector fields over the unit field along the first circle and over its opposite are homotopic: turn
the unit field by a half turn in the plane of the torus. -/
theorem areHomotopicOn_thickTorus :
    AreHomotopicOn ((𝓡 2).prod (𝓡∂ 1)) univ (cylinderField (torusFrame (0 : Fin 2)))
      (cylinderField fun q => -torusFrame (0 : Fin 2) q) := by
  refine areHomotopicOn_cylinderField ⟨fun s q => Real.cos (Real.pi * s) • torusFrame 0 (q : _) +
    Real.sin (Real.pi * s) • torusFrame 1 (q : _), ?_, fun s q => ⟨fun h => ?_, fun hb => ?_⟩,
    fun q => ⟨?_, ?_⟩⟩
  · exact Manifold.continuous_tangent_smul_add_smul
      ((contMDiff_torusFrame 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
      ((contMDiff_torusFrame 1).continuous.comp (continuous_subtype_val.comp continuous_snd))
      (by fun_prop) (by fun_prop)
  · have h1 : Real.cos (Real.pi * s) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        Real.sin (Real.pi * s) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 := h
    have hc : Real.cos (Real.pi * s) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have hs : Real.sin (Real.pi * s) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    have := Real.sin_sq_add_cos_sq (Real.pi * s)
    rw [hc, hs] at this
    norm_num at this
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty _)
  · simp
  · simp

end ComparisonTheorems.HomologousFields
