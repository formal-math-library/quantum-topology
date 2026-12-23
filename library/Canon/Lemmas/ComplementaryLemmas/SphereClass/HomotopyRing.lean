import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation.Auxiliary
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyModule
import Canon.Lemmas.ComplementaryLemmas.SphereClass.Products
import Canon.Lemmas.ComplementaryLemmas.SphereClass.Sphere

/-!
# Spheres and CW homotopy type
-/

universe u

open CategoryTheory Opposite TopPair EInfinityRingSpace

namespace ComplementaryLemmas.SphereClass

variable {P : Operad.EInfinityPair.{u}} {E : MultiplicativeCohomologyTheory.{u}}

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {s : S} {s' : S'} {n n' : ℤ}
  {ι : (incl.op ⋙ E.A n).obj (op (times pt S))} {ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))}

/-- The unit sphere of dimension `n`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Spheres have the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_sph (n : ℕ) : (times pt.{u} (Sph n)).HasCWHomotopyType :=
  ⟨ULift.{u} (Sph n), inferInstance, inferInstance,
    (EuclideanSpace.nonempty_cwComplex_sphere n).map Topology.cwComplexULift,
    ⟨((Homeomorph.punitProd (Sph n)).trans Homeomorph.ulift.symm).toHomotopyEquiv⟩⟩

/-- Products of two spheres have the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_sph_sph (n m : ℕ) :
    (times (times pt.{u} (Sph n)) (Sph m)).HasCWHomotopyType := by
  let (k : ℕ) := OnePoint.cwComplex k
  have (k : ℕ) : Topology.CWComplex.Finite (Set.univ : Set (OnePoint (Fin k → ℝ))) :=
    Topology.CWComplex.finite_mkFinite ..
  let g (k : ℕ) : OnePoint (Fin k → ℝ) ≃ₜ Sph k :=
    onePointEquivSphereOfFinrankEq (ι := Fin (k + 1)) (V := Fin k → ℝ) (by simp)
  exact ⟨ULift.{u} (OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ)), inferInstance, inferInstance,
    ⟨Topology.cwComplexULift (Topology.CWComplex.prod _ _)⟩,
    ⟨(((Homeomorph.punitProd (Sph n)).prodCongr (.refl (Sph m))).trans
      (((g n).prodCongr (g m)).symm.trans Homeomorph.ulift.symm)).toHomotopyEquiv⟩⟩

end ComplementaryLemmas.SphereClass
