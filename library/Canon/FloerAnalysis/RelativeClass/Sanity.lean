/-
Tests of `FloerAnalysis.IsRelativeRestrictionBijective`.
-/
import Canon.FloerAnalysis.RelativeClass
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.StiefelWhitney
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.SingularCohomology.SphereClass
import Mathlib.Analysis.Complex.Circle

/-!
# Tests of relative lifts

The four-ball and its boundary sphere have unique rational lifts in degree `2`, as does every
subspace without rational cohomology in degrees `1` and `2`; the disc times `S²` and its boundary
`S¹ × S²`, which is no rational homology sphere, do not.  Relative to nothing lifts are unique; a
point relative to itself has no lift of the unit, and the line relative to the punctured line has
two lifts of zero.  The sphere `S²` relative to a point has unique lifts of its classes of degree
`2`, which are not all zero.  The map agrees with the pull-back along the identity that the square
of a class uses, and where it is bijective all classes restrict to zero on the subspace.
-/

namespace FloerAnalysis.RelativeClassTest

open AlgebraicTopology

/-- Relative to the empty set the two groups are the same. -/
theorem empty (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M]
    [Module R M] (n : ℕ) : IsRelativeRestrictionBijective R X M ∅ n :=
  relativeCohomology.forget_empty_bijective R M rfl n

/-- The source's criterion: a subspace with the rational cohomology of a homology three-sphere in
degrees one and two gives unique rational lifts in degree two. -/
theorem homologySphereSubspace (X : Type) [TopologicalSpace X] (A : Set X)
    [Subsingleton (singularCohomologyB ℚ ↥A ℚ 1)] [Subsingleton (singularCohomologyB ℚ ↥A ℚ 2)] :
    IsRelativeRestrictionBijective ℚ X ℚ A 2 :=
  relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ (n := 1)

/-- The four-ball and its boundary: every rational class of degree two lifts uniquely. -/
theorem ballPair :
    IsRelativeRestrictionBijective ℚ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ℚ
      {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} 2 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  let e : {x : B | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := fun p => ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩
      invFun := fun q => ⟨⟨q.1, Metric.sphere_subset_closedBall q.2⟩,
        mem_sphere_zero_iff_norm.1 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨x, b, hx⟩ := exists_isSphereClass_sphere ℚ 3
  have := subsingleton_singularCohomology_one_sphere ℚ ℚ (n := 3) (by norm_num)
  have := hx.subsingleton (j := 2) (by norm_num) (by norm_num)
  have := (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1
    e.symm.toHomotopyEquiv).toEquiv.subsingleton
  have := (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2
    e.symm.toHomotopyEquiv).toEquiv.subsingleton
  exact relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ (n := 1)

/-- The disc times `S²` and its boundary `S¹ × S²`: zero has more than one lift in degree two. -/
theorem not_discTimesSphere :
    ¬ IsRelativeRestrictionBijective ℚ
      (Metric.closedBall (0 : ℂ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ
      {p | ‖(p.1 : ℂ)‖ = 1} 2 := by
  intro h
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let D := Metric.closedBall (0 : ℂ) 1
  have : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit D
  let eX : ContinuousMap.HomotopyEquiv (D × S) S :=
    (c.prodCongr (ContinuousMap.HomotopyEquiv.refl S)).trans
      ((Homeomorph.prodComm _ _).trans (Homeomorph.prodPUnit S)).toHomotopyEquiv
  have := subsingleton_singularCohomology_one_sphere ℚ ℚ (n := 2) le_rfl
  have : Subsingleton (singularCohomologyB ℚ (D × S) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 eX).toEquiv.symm.subsingleton
  let e : {p : D × S | ‖(p.1 : ℂ)‖ = 1} ≃ₜ S × Circle :=
    { toFun := fun p => (p.1.2, ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩)
      invFun := fun q => ⟨(⟨q.2, Metric.sphere_subset_closedBall q.2.2⟩, q.1), Circle.norm_coe _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : Nonempty S := ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  exact not_subsingleton_iff_nontrivial.2
    (nontrivial_singularCohomology_one_of_homeomorph_prod_circle e ℚ ℚ)
    (relativeCohomology.subsingleton_of_forget_injective ℚ ℚ (n := 1) h.1)

/-- The sphere relative to a point: unique lifts in degree two of a group that is not zero. -/
theorem spherePoint (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsRelativeRestrictionBijective ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ {x} 2 ∧
      Nontrivial (singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2) := by
  refine ⟨?_, Module.nontrivial_of_finrank_eq_succ finrank_singularCohomology_two_sphere_two⟩
  have h : ∀ m, m ≠ 0 →
      Subsingleton (singularCohomologyB ℤ ({x} : Set (Metric.sphere _ 1)) ℤ m) := fun m hm =>
    subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ hm
  have := h 1 one_ne_zero
  have := h (1 + 1) two_ne_zero
  exact relativeCohomology.forget_bijective_of_subsingleton ℤ ℤ (n := 1)

/-- A point relative to itself: the unit class has no lift. -/
theorem not_point : ¬ IsRelativeRestrictionBijective ℚ Unit ℚ Set.univ 0 := by
  intro h
  obtain ⟨c, hc⟩ := h.2 (relativeCohomology.forget ℚ Unit ℚ ∅ 0
    (relativeCohomology.unitClass ℚ rfl))
  have h0 : c = 0 := by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have : φ = 0 := funext fun σ => (mem_relativeCochains_iff_forall.1 hφ.1) σ fun _ => trivial
    subst this
    rfl
  rw [h0, map_zero, ← one_smul ℚ (relativeCohomology.unitClass ℚ rfl)] at hc
  exact one_ne_zero
    ((relativeCohomology.forget_smul_unitClass_eq_zero_iff (X := Unit) ℚ 1).1 hc.symm)

/-- The line relative to the punctured line: the generator and zero lift the same class. -/
theorem not_line : ¬ IsRelativeRestrictionBijective ℚ ℝ ℚ ({0}ᶜ : Set ℝ) 1 := by
  intro h
  have h1 : Subsingleton (singularCohomologyB ℚ ℝ ℚ 1) :=
    subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) (A := ℚ) ℝ one_ne_zero
  have h0 : relativeCohomology.lineGenerator ℚ = 0 := h.1 (h1.elim _ _)
  have hv := relativeCohomology.evalPath_lineGenerator ℚ (x := -1) (y := 1) (by norm_num)
    one_pos (PathConnectedSpace.somePath _ _)
  rw [h0, map_zero] at hv
  norm_num at hv

/-- The map is the pull-back along `(X, ∅) ⊆ (X, A)`, through which squares of classes are
defined. -/
theorem iff_bijective_map_id (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (M : Type)
    [AddCommGroup M] [Module R M] (A : Set X) (n : ℕ) :
    IsRelativeRestrictionBijective R X M A n ↔
      Function.Bijective (relativeCohomology.map R M n (ContinuousMap.id X)
        (Set.mapsTo_empty _ _ : Set.MapsTo (ContinuousMap.id X) ∅ A)) := by
  have h := relativeCohomology.forget_empty_bijective R M (rfl : (∅ : Set X) = ∅) n
  rw [← h.of_comp_iff']
  exact Iff.of_eq (congrArg Function.Bijective (funext fun c =>
    (relativeCohomology.forget_map_id R M n _ c).symm))

/-- Where the map is bijective, every class of `X` restricts to zero on the subspace. -/
theorem restriction_eq_zero (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (M : Type)
    [AddCommGroup M] [Module R M] (A : Set X) (n : ℕ)
    (h : IsRelativeRestrictionBijective R X M A n) (c : singularCohomologyB R X M n) :
    singularCohomologyB.map R M n ((ContinuousMap.id X).restrict A) c = 0 := by
  obtain ⟨c, rfl⟩ := h.2 c
  exact relativeCohomology.map_restrict_forget R M A n c

end FloerAnalysis.RelativeClassTest
