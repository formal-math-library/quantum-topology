/-
Extra pairs of basepoints on a Heegaard diagram of a knot in the three-sphere: statement.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves
import Canon.FloerAnalysis.TensorV
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Adding pairs of basepoints

A diagram with `k` pairs of basepoints of a knot in the three-sphere computes the filtered hat
complex of a doubly pointed diagram of the knot, tensored with `k - 1` copies of the
two-dimensional complex `V`.

## Main statements

* `FloerAnalysis.hatComplex_equivalent_tensor_vPower`
-/

open scoped Manifold ContDiff

open Metric (sphere)

namespace FloerAnalysis

open GridConcordance

/-- **Adding pairs of basepoints.**  Let `K` be an oriented knot in the three-sphere, `(D, z)` an
admissible diagram of `K` with `k = D.k` pairs of basepoints and `(D', z')` any admissible doubly
pointed diagram of `K`, each with data for nearly symmetric almost complex structures.  For
generic paths `J` and `J'` the following holds.  The hat complexes exist as filtered complexes
with a Maslov grading and an Alexander level, that of `D'` with its homology equal to `F₂` in
Maslov degree `0` and zero elsewhere.  For all such lifts `C` and `C'` of the gradings, `C'`
normalised in this way, there are shifts `m` of the Maslov grading and `a` of the Alexander level
such that `C` is filtered chain homotopy equivalent to `C' ⊗ V^{⊗(k-1)}` shifted by `(m, a)`, and,
with the same shifts, the homology of the associated graded complex of `C` is the bigraded tensor
product of that of `C'`, which is `HFK^(K)` up to a shift of the Alexander grading, with
`V^{⊗(k-1)}`, and the homology of `C` is the graded space `V^{⊗(k-1)}` with its top in Maslov
degree `m`.  Here `k ≥ 1`, because every component of the surface off the lower circles holds a
basepoint, and the paths act on the tangent spaces of the holomorphic structure `Sym^d(j)`.

Catalogue: qt-thm-w-step-floer-adding-a-pair-of-basepoints

Convention: the two sets of generic paths are chosen each for its own diagram; the gradings of a complex are any lifts of the relative ones, so each equivalence is claimed up to one shift of each grading. -/
theorem hatComplex_equivalent_tensor_vPower
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (hD : D.IsAdmissible)
    (data : AnalyticData D) (D' : PointedDiagram) (hk' : D'.k = 1) (z' : Fin D'.k → D'.Surface)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (data' : AnalyticData D') :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    letI := SymmetricProductSpace.holomorphicStructure D'.Surface D'.d
    ∃ (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
      (P' : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
        TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop),
      data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e) :=
  sorry

end FloerAnalysis
