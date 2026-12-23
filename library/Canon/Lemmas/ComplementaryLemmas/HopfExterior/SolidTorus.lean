/-
The solid torus as a smooth manifold with boundary, and its vector fields.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Disc
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.Manifold.TangentSection

/-!
# The solid torus as a manifold with boundary

The solid torus is the product of the circle `ℝ / ℤ` and the closed unit disc.  A vector field on it
has a component along the circle, which is a real function, and a component along the disc, which is
a complex function.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.SolidTorus`, `ComplementaryLemmas.HopfExterior.solidModel`: the manifold and
  its model.
* `ComplementaryLemmas.HopfExterior.solidField`: the vector field with given components.
* `ComplementaryLemmas.HopfExterior.backwardField`: the field that runs backwards along the circle and
  radially outwards along the disc.
* `ComplementaryLemmas.HopfExterior.isRelativeVectorField_backwardField`: it has no zeros and is directed
  outwards on the boundary.
-/

open Set Metric Topology Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The solid torus: the product of the circle and the closed unit disc. -/
abbrev SolidTorus : Type := Manifold.FlatTorus 1 × Disc

/-- The model with corners of the solid torus. -/
abbrev solidModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) Disc) :=
  (𝓡 1).prod discModel

/-- The vector field of the solid torus with the component `a` along the circle and the component
`f` along the disc. -/
def solidField (a : SolidTorus → ℝ) (f : SolidTorus → ℂ) (x : SolidTorus) :
    TangentSpace solidModel x :=
  ((a x • torusFrame (0 : Fin 1) x.1, f x) :
    TangentSpace (𝓡 1) x.1 × TangentSpace discModel x.2)

/-- A vector field with continuous components is continuous. -/
theorem continuous_solidField {a : SolidTorus → ℝ} {f : SolidTorus → ℂ} (ha : Continuous a)
    (hf : Continuous f) :
    Continuous fun x => (⟨x, solidField a f x⟩ : TangentBundle solidModel SolidTorus) := by
  have h1 : Continuous fun x : SolidTorus =>
      (⟨x.1, a x • torusFrame (0 : Fin 1) x.1⟩ : TangentBundle (𝓡 1) (Manifold.FlatTorus 1)) := by
    have h0 : Continuous fun x : SolidTorus =>
        (⟨x.1, torusFrame (0 : Fin 1) x.1⟩ : TangentBundle (𝓡 1) (Manifold.FlatTorus 1)) :=
      (contMDiff_torusFrame (0 : Fin 1)).continuous.comp continuous_fst
    have h := Manifold.continuous_tangent_smul_add_smul h0 h0 ha (continuous_const (y := (0 : ℝ)))
    simpa using h
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (h1.prodMk (continuous_discSection continuous_snd hf))

/-- The vector field that runs backwards along the circle and radially outwards along the disc. -/
def backwardField : (x : SolidTorus) → TangentSpace solidModel x :=
  solidField (fun _ => -1) fun x => x.2

/-- The component of the backward field along the circle is not zero. -/
theorem fst_backwardField (x : SolidTorus) :
    (backwardField x).1 = (-1 : ℝ) • torusFrame (0 : Fin 1) x.1 := rfl

/-- The backward field has no zeros and is directed outwards on the boundary. -/
theorem isRelativeVectorField_backwardField :
    SmoothEulerStructure.IsRelativeVectorField solidModel backwardField := by
  refine ⟨continuous_solidField continuous_const (continuous_subtype_val.comp continuous_snd),
    fun x h => ?_, fun x hx => ?_⟩
  · have h1 : (-1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
      congrArg Prod.fst h
    simp at h1
  · have hd : x.2 ∈ discModel.boundary Disc := by
      rw [ModelWithCorners.boundary_of_boundaryless_left] at hx
      exact hx.2
    have h := isOutward_disc (norm_eq_one_of_mem_boundary hd)
    unfold SmoothEulerStructure.IsOutward at h ⊢
    rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq, (𝓡 1).range_eq_univ,
      interior_univ]
    filter_upwards [h] with s hs
    exact ⟨mem_univ _, hs⟩

end ComplementaryLemmas.HopfExterior
