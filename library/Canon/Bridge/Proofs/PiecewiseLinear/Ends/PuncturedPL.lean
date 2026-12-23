/-
The Hauptvermutung for finite polyhedra without some of their vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Punctured
import Canon.Topology.ThreeManifold.Moise.Proofs

/-!
# Homeomorphic punctured polyhedra

Two finite polyhedra that are homeomorphic 3-manifolds once some of their vertices are removed
are matched there by a bijection that is piecewise affine in both directions.

## Main results

* `Canon.Ends.exists_piecewiseAffine_bijection_off`
-/

open Set Geometry

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {V : Finset E} {V' : Finset F}

/-- Finite polyhedra that are homeomorphic 3-manifolds off some vertices are matched off these
vertices by a bijection which is piecewise affine in both directions. -/
theorem exists_piecewiseAffine_bijection_off (hK : K.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ K.faces)
    (hK' : K'.faces.Finite) (hV' : ∀ v ∈ V', {v} ∈ K'.faces)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(K.space \ (V : Set E))]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(K'.space \ (V' : Set F))]
    (e : ↥(K.space \ (V : Set E)) ≃ₜ ↥(K'.space \ (V' : Set F))) :
    ∃ (g : E → F) (g' : F → E), BijOn g (K.space \ V) (K'.space \ V') ∧
      InvOn g' g (K.space \ V) (K'.space \ V') ∧
      IsPiecewiseAffineOn g (K.space \ V) ∧ IsPiecewiseAffineOn g' (K'.space \ V') := by
  obtain ⟨T, -, hT, -, -, hTloc⟩ := exists_triangulation_off hK hV
  obtain ⟨S, -, hS, -, -, hSloc⟩ := exists_triangulation_off hK' hV'
  obtain ⟨-, f, hf⟩ := Manifold3.hauptvermutung_proved e T S
  obtain ⟨g, g', h⟩ := exists_piecewiseAffine_bijection hTloc hSloc hf
  rw [hT, hS] at h
  exact ⟨g, g', h⟩

end Canon.Ends
