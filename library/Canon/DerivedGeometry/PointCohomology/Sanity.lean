import Canon.DerivedGeometry.DG.ModuleObjects.Sanity
import Canon.DerivedGeometry.PointCohomology
import Canon.Lemmas.DerivedGeometry.PointCohomology.Modules

/-!
# Tests for the cohomology of D-modules on the point

* The value of a D-module on the point is one complex over the ground ring, and every free
  complex on one generator is such a value.
* A D-module whose complex is the ground ring in homological degree `n` has cohomology `k` in
  degree `-n` and in no other.
* The cohomology is determined up to a linear isomorphism, and linearity matters: a module with
  the same underlying group and another action is not the cohomology.
-/

noncomputable section

namespace DerivedGeometry.Prestack.PointCohomologySanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

open GroundModules (shiftTuple)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The value of a D-module on the point is a single complex over the ground ring. -/
theorem pointTuple_spec (x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌) :
    (pointTuple x).alg = GroundModules.ground k ∧ (pointTuple x).index.card = 1 :=
  ModuleObjectsSanity.tupleOf_moduleCategory (R := GroundModules.ground k)
    ((underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _ x)

/-- Every free complex on one generator is the value of a D-module on the point. -/
theorem exists_pointTuple_eq (n : ℤ) :
    ∃ x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌, pointTuple x = shiftTuple k n := by
  obtain ⟨x, hx⟩ := exists_underlyingEvaluation_eq _
    (isStronglyInitial_deRham_point (groundDeRhamPoint k) rfl)
    ⟨⟨tupleVertex (shiftTuple k n), (tupleVertex_mem (shiftTuple k n) rfl).1⟩,
      (tupleVertex_mem (shiftTuple k n) rfl).2⟩
  refine ⟨x, ?_⟩
  rw [pointTuple, hx]
  rfl

/-- The ground ring in homological degree `n` is cohomology `k` in degree `-n`. -/
theorem hasPointCohomology_shift {x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hx : pointTuple x = shiftTuple k n) :
    HasPointCohomology x (-n) (ModuleCat.of k k) := by
  exact GroundModules.exists_homologyEquiv_of_eq k hx (neg_neg n)

/-- The ground ring in homological degree `n` has no other cohomology. -/
theorem not_hasPointCohomology_shift [Nontrivial k]
    {x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌} {n i : ℤ}
    (hx : pointTuple x = shiftTuple k n) (hi : -i ≠ n) :
    ¬ HasPointCohomology x i (ModuleCat.of k k) := by
  intro h
  obtain ⟨e, -⟩ := h (Fin.cast (pointTuple_spec x).2.symm 0)
  have := GroundModules.subsingleton_homology_of_eq k hx hi
    (Fin.cast (pointTuple_spec x).2.symm 0)
  exact one_ne_zero (α := k) (e.symm.injective (Subsingleton.elim _ _))

/-- Two modules that are the cohomology in the same degree are linearly isomorphic. -/
theorem nonempty_linearEquiv {x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌} {i : ℤ}
    {V W : ModuleCat.{u} k} (hV : HasPointCohomology x i V) (hW : HasPointCohomology x i W) :
    Nonempty (V ≃ₗ[k] W) := by
  let a : Fin (pointTuple x).index.card := Fin.cast (pointTuple_spec x).2.symm 0
  obtain ⟨e, he⟩ := hV a
  obtain ⟨e', he'⟩ := hW a
  refine ⟨(e.symm.trans e').toLinearEquiv fun c v => ?_⟩
  obtain ⟨h, rfl⟩ := e.surjective v
  simp [← he, he']

/-- The structure sheaf of the point has cohomology `ℚ` in degree zero and not in degree one. -/
theorem exists_cohomology_unit :
    ∃ x : (QCoh (deRham (point ℚ)) : SSet.{1}) _⦋0⦌,
      HasPointCohomology x 0 (ModuleCat.of ℚ ℚ) ∧
        ¬ HasPointCohomology x 1 (ModuleCat.of ℚ ℚ) := by
  obtain ⟨x, hx⟩ := exists_pointTuple_eq (k := ℚ) 0
  exact ⟨x, by simpa using hasPointCohomology_shift hx,
    not_hasPointCohomology_shift hx (by omega)⟩

/-- A generator of homological degree one is cohomology in degree minus one. -/
theorem exists_cohomology_below :
    ∃ x : (QCoh (deRham (point ℚ)) : SSet.{1}) _⦋0⦌,
      pointTuple x = shiftTuple ℚ 1 ∧ HasPointCohomology x (-1) (ModuleCat.of ℚ ℚ) := by
  obtain ⟨x, hx⟩ := exists_pointTuple_eq (k := ℚ) 1
  exact ⟨x, hx, hasPointCohomology_shift hx⟩

/-- The structure sheaf over `ℚ × ℚ` does not have as cohomology the group `ℚ × ℚ` on which both
factors act through the first. -/
theorem exists_not_cohomology_twisted :
    ∃ x : (QCoh (deRham (point (ℚ × ℚ))) : SSet.{1}) _⦋0⦌,
      pointTuple x = shiftTuple (ℚ × ℚ) 0 ∧
        ¬ HasPointCohomology x 0
          ((ModuleCat.restrictScalars ((RingHom.fst ℚ ℚ).prod (RingHom.fst ℚ ℚ))).obj
            (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))) := by
  obtain ⟨x, hx⟩ := exists_pointTuple_eq (k := ℚ × ℚ) 0
  refine ⟨x, hx, ?_⟩
  intro hV
  obtain ⟨e⟩ := nonempty_linearEquiv (hasPointCohomology_shift hx) (by simpa using hV)
  have h : e ((0, 1) : ℚ × ℚ) = e 0 := by
    rw [show ((0, 1) : ℚ × ℚ) = ((0, 1) : ℚ × ℚ) • (1 : ℚ × ℚ) from (mul_one _).symm,
      LinearEquiv.map_smul, map_zero]
    show ((RingHom.fst ℚ ℚ).prod (RingHom.fst ℚ ℚ)) (0, 1) * _ = (0 : ℚ × ℚ)
    exact zero_mul _
  exact one_ne_zero (α := ℚ) (congrArg Prod.snd (e.injective h))

end DerivedGeometry.Prestack.PointCohomologySanity

end
