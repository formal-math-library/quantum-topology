import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# Closed manifolds have unit faces

A closed manifold, regarded as a morphism of bordisms cut along one direction, meets neither of
its intervals, so its faces are those of the empty bordism: it is a closed cell, also after the
bordisms are lifted to a larger universe.

## Main results

* `HigherBord.PBordStrGamma.IsClosedMorphism.hasUnitFaces`: a closed manifold is a closed cell.
* `HigherBord.PBordStrGamma.IsClosedMorphism.hasUnitFaces_liftGamma`: the lifted version.
* `CobordismLurie.hasUnitFaces_liftGamma`: lifting keeps unit faces.
-/

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

/-- A closed cell of a small `Γ`-object is a closed cell of the lifted `Γ`-object. -/
theorem hasUnitFaces_liftGamma {m k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + k)}
    {K : Fin m → SimplexCategory} {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k A K p) :
    closedCells.HasUnitFaces k (liftGamma.{w} A) K (ULift.up p) :=
  fun L φ i hi hφ => congrArg ULift.up (hp L φ i hi hφ)

end CobordismLurie

namespace HigherBord.PBordStrGamma.IsClosedMorphism

variable {n : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {p : PBordStrGamma.Morphism n F E}

/-- A closed manifold avoids its two intervals. -/
theorem avoidsIntervals (hp : PBordStrGamma.IsClosedMorphism p) :
    FusionFieldTheory.AvoidsIntervals (k := 1) p := by
  intro y hy i _ j
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  obtain ⟨hb, ha⟩ := hp y hy
  rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0)]
  rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = (loopIndex 1 (zeroIndex 0) 0).len by
    have h : (j : ℕ) < (loopIndex 1 (zeroIndex 0) 0).len + 1 := j.2
    have : (loopIndex 1 (zeroIndex 0) 0).len = 1 := rfl
    omega) with hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    exact Or.inr hb.le
  · obtain rfl : j = Fin.last _ := Fin.ext hj
    exact Or.inl ha.le

/-- A closed manifold is a closed cell. -/
theorem hasUnitFaces (hp : PBordStrGamma.IsClosedMorphism p) :
    closedCells.HasUnitFaces 1 (PBordStrGamma F E n (0 + 1)) (zeroIndex 0) p :=
  FusionFieldTheory.hasUnitFaces_of_avoids hp.avoidsIntervals

/-- A closed manifold is a closed cell of the bordisms lifted to a larger universe. -/
theorem hasUnitFaces_liftGamma (hp : PBordStrGamma.IsClosedMorphism p) :
    closedCells.HasUnitFaces 1 (CobordismLurie.liftGamma.{w} (PBordStrGamma F E n (0 + 1)))
      (zeroIndex 0) (ULift.up p) :=
  CobordismLurie.hasUnitFaces_liftGamma hp.hasUnitFaces

end HigherBord.PBordStrGamma.IsClosedMorphism
