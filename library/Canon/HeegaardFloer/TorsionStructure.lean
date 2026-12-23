/-
Torsion Spin^c structures of three-manifolds and their images under maps.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.SeibergWitten.TuraevClass

/-!
# Torsion `Spin^c` structures

A `Spin^c` structure of a closed oriented three-manifold is a class of nowhere vanishing vector
fields.  Its first Chern class is read on surfaces through maps to the circle, and a
diffeomorphism acts on it through its differential.

## Main definitions

* `FloerAnalysis.HasTorsionChernClass o s`: `c₁(s)` is torsion.
* `FloerAnalysis.IsCarriedBy Φ s s'`: the diffeomorphism `Φ` carries `s` to `s'`.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FloerAnalysis

/-- The `Spin^c` structure `s` of the closed oriented three-manifold has *torsion first Chern
class*: for every positive frame, every smooth field `u` of class `s` and every smooth map `θ` to
the circle, the degree of `(θ, u / |u|)`, half the value of `c₁(s)` on the surface dual to `θ`, is
zero.

See more: ozsvath-szabo-absolutely-graded-floer p.7 ; ozsvath-szabo-holomorphic-disks p.15
Convention: a class of `H²` is torsion exactly when it vanishes on every surface, and every surface is dual to a map to the circle. -/
def HasTorsionChernClass {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (θ : M → ℂ),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    Manifold.VectorFieldClass.mk u hu = s →
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) →
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
    SeibergWitten.IsTuraevClass.degree o he θ u = 0

/-- The map `Φ` *carries* the `Spin^c` structure `s` to `s'`: some field of the class `s` goes to a
field of the class `s'` under the differential of `Φ`.

See more: standard ; ozsvath-szabo-holomorphic-disks p.15
Convention: a relation between classes of nowhere vanishing fields, for any map; it is meant for diffeomorphisms. -/
def IsCarriedBy {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] (Φ : Y → Y') (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (s' : Manifold.VectorFieldClass (𝓡 3) Y') : Prop :=
  ∃ (u : ∀ q : Y, TangentSpace (𝓡 3) q)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (u' : ∀ q : Y', TangentSpace (𝓡 3) q)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
    Manifold.VectorFieldClass.mk u hu = s ∧ Manifold.VectorFieldClass.mk u' hu' = s' ∧
      ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q)

end FloerAnalysis
