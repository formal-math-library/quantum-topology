/-
Tests for half-solvable knots.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Sanity
import Canon.Knot.AlgebraicallySlice.Sanity
import Canon.Knot.Solvable.Sanity
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Knot.Solvable.Statements.HalfSolution.Witnesses.HyperbolicBasis
import Canon.Knot.Solvable.Statements.HalfSolution.Witnesses.SolutionChoices
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.MixedLemmas.HalfSolvable.RankTwoSolution
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.SurfaceSolution
import Canon.Lemmas.MixedLemmas.HalfSolvable.ZeroSolution
import Canon.Lemmas.MixedLemmas.Levine.TwistKnot

/-!
# Tests for half-solvable knots

* The product `S¹ × D³` is a `(0.5)`-solution for its boundary, the zero surgery on the unknot, and
  all slice knots are half-solvable.  Some knot has a `(0.5)`-solution with second homology of rank
  two.
* A solution of level one half given by embedded surfaces is a `(0.5)`-solution.
* The intersection form of a `(0.5)`-solution is hyperbolic, with two dual Lagrangians, one of which
  comes from the infinite cyclic cover.
* The `(0.5)`-solutions for a zero surgery are the solutions of level one half in the sense of
  Lagrangians with duals in the coverings of the derived series.
* The choices are harmless: a half-solvable knot has a `(0.5)`-solution for every zero surgery, and
  a `(0.5)`-solution has classes in every infinite cyclic cover, for all orientations.
* Half-solvable knots are algebraically slice, so the left trefoil and the figure-eight knot are not
  half-solvable, and a `(0)`-solvable knot need not be half-solvable: the Lagrangian has to come
  from the infinite cyclic cover.
* The identity of `S¹ × D³` is no `(0.5)`-solution, as a solution is bounded by the zero surgery,
  nor is `S¹ × S³` one for the empty space, whose first homology vanishes.  A solution for `M` is
  none for `M × ℝ`, as its boundary is a copy of `M`.
-/

namespace MixedLemmas.HalfSolutionSanity

open AlgebraicTopology CategoryTheory Metric TopManifold Knot Knot.SolvableSanity SingularHomology
open scoped Manifold

/-- `S¹ × D³` is a `(0.5)`-solution for its boundary `S¹ × S²`. -/
theorem isHalfSolution_thickCircle : IsHalfSolution boundaryInclusion :=
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  HalfSolvable.isHalfSolution_of_isSolution one_pos (isSolution_thickCircle 1)
    (Hurewicz.homologyOneCircleProdEquiv ULift.moduleEquiv basePoint).toAddEquiv

/-- **Without second homology nothing is left to ask**: a spin manifold with boundary `M` and with
the first homology of `M` is a `(0.5)`-solution if its second homology vanishes. -/
theorem isHalfSolution_of_subsingleton {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace W] {i : C(M, W)} (a : integralH1 M ≃+ ℤ) (hW : IsSpinFourManifold W)
    (hi : Topology.IsEmbedding i) (hr : Set.range i = boundary 4 W)
    (h₁ : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    (h₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) : IsHalfSolution i := by
  obtain ⟨o⟩ := hW.2.2.1
  let e := (AddEquiv.ofBijective (integralH1.map i).toAddMonoidHom h₁).symm.trans a
  obtain ⟨E, _, p, t, hp, ⟨o'⟩⟩ := HalfSolvable.exists_oriented_covering hW.1 o e
  exact ⟨hW, inferInstance, hi, hr, h₁, ⟨e⟩, o, E, _, p, t, o', 0, Fin.elim0, Fin.elim0, hp,
    fun j => j.elim0, fun j => j.elim0, by simp⟩

/-- **Zero surgeries.**  The first homology of the boundary of a `(0.5)`-solution is infinite cyclic,
as it is for the zero surgery on a knot. -/
theorem nonempty_homologyOne_addEquiv_int {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (h : IsHalfSolution i) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) ≃+ ℤ) :=
  h.2.2.2.2.2.1.map (AddEquiv.ofBijective (integralH1.map i).toAddMonoidHom h.2.2.2.2.1).trans

/-- **Surfaces and classes.**  A knot that has a solution of level one half, whose Lagrangian and
duals are embedded surfaces, is half-solvable. -/
theorem isHalfSolvable_of_isSolvable
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSolvable 1 K) :
    IsHalfSolvable K :=
  HalfSolvable.isHalfSolvable_of_isSolvable one_pos h

/-- **Dual Lagrangians.**  The intersection form of a `(0.5)`-solution `W` with connected boundary
is hyperbolic: there are classes `ℓ_i` and `d_j` as in the definition such that `d_i · d_j = 0` and
the images of the `ℓ_i` form, together with the `d_j`, a basis of `H₂(W; ℤ)`.  So all squares are
even, which is where the spin structure enters. -/
theorem exists_hyperbolicBasis {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] {i : C(M, W)} (h : IsHalfSolution i) :
    ∃ (o : Orientation (2 + 2) W) (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E)
      (o' : Orientation (2 + 2) E) (m : ℕ) (l : Fin m → HalfSolvable.H₂ E)
      (d : Fin m → HalfSolvable.H₂ W)
      (b : Module.Basis (Fin m ⊕ Fin m) ℤ (HalfSolvable.H₂ W)),
      IsInfiniteCyclicCovering p t ∧
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o (HalfSolvable.push₂ p (l i)) (HalfSolvable.push₂ p (l j)) 0) ∧
      (∀ i j, IsIntersectionNumber o (HalfSolvable.push₂ p (l i)) (d j) (if i = j then 1 else 0)) ∧
      (∀ i j, IsIntersectionNumber o (d i) (d j) 0) ∧
      b = Sum.elim (fun i => HalfSolvable.push₂ p (l i)) d :=
  h.exists_hyperbolicBasis

/-- The unknot is half-solvable. -/
theorem isHalfSolvable_unknot : IsHalfSolvable unknot.toSphere :=
  isHalfSolvable_of_isSolvable (isSolvable_unknot 1)

/-- The slice knots are half-solvable. -/
theorem isHalfSolvable_of_concordant_unknot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant unknot.toSphere K) : IsHalfSolvable K :=
  isHalfSolvable_of_isSolvable (isSolvable_of_concordant_unknot h 0).2

/-- **A solution with second homology.**  The zero surgery on some knot has a `(0.5)`-solution with
second homology of rank two, so given by one class of the cover and its dual. -/
theorem exists_isHalfSolution_finrank_two :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
      (M : Type) (_ : TopologicalSpace M) (W : Type) (_ : TopologicalSpace W) (i : C(M, W)),
      T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
        IsHalfSolution i ∧ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 := by
  obtain ⟨K, T, W, _, i, hT, hi, h⟩ := HalfSolvable.exists_isSolution_one_finrank_two
  obtain ⟨l⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_homologyOne_addEquiv_int hT
  exact ⟨K, T, _, _, W, _, i, hT, T.isDehnSurgery_zeroSurgerySpace,
    HalfSolvable.isHalfSolution_of_isSolution one_pos hi l, h⟩

/-- **Any zero surgery will do.**  A half-solvable knot has a `(0.5)`-solution for every zero
surgery along every zero-framed tube. -/
theorem exists_isHalfSolution_of_isHalfSolvable
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsHalfSolvable K)
    {T : Tube K} (hT : T.IsZeroFramed) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), IsHalfSolution i :=
  h.exists_isHalfSolution hT hM

/-- **Any cover and any orientations will do.**  A `(0.5)`-solution has classes as in the definition
for every infinite cyclic cover, with every generating transformation, and for all orientations. -/
theorem exists_classes_of_isHalfSolution {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (h : IsHalfSolution i) {E : Type} [TopologicalSpace E] {p : C(E, W)} {t : E ≃ₜ E}
    (hp : IsInfiniteCyclicCovering p t) (o : Orientation (2 + 2) W) (o' : Orientation (2 + 2) E) :
    ∃ (m : ℕ) (l : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E))
      (d : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)),
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom p)).hom (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * m :=
  h.exists_classes hp o o'

/-- The left trefoil is not half-solvable. -/
theorem not_isHalfSolvable_leftTrefoil : ¬ IsHalfSolvable leftTrefoil.toSphere := fun h =>
  not_isAlgebraicallySlice_leftTrefoil (HalfSolvable.isAlgebraicallySlice h)

/-- The figure-eight knot is not half-solvable, although its signature vanishes. -/
theorem not_isHalfSolvable_figureEight : ¬ IsHalfSolvable figureEight.toSphere := fun h =>
  AlgebraicConcordanceGroup.two_nsmul_mk_figureEight.2
    ((Levine.isAlgebraicallySlice_iff Levine.isSphereSeifertMatrix_figureEight).1
      (HalfSolvable.isAlgebraicallySlice h))

/-- **The Lagrangian comes from the cover.**  Some knot has a solution of level zero, whose
intersection form has a Lagrangian with duals, and is not half-solvable. -/
theorem exists_isSolvable_zero_not_isHalfSolvable :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSolvable 0 K ∧ ¬ IsHalfSolvable K := by
  obtain ⟨K, T, W, _, i, hK, hT, hi, -⟩ :=
    HalfSolvable.exists_isSolution_zero_not_isAlgebraicallySlice
  exact ⟨K, ⟨T, _, inferInstance, W, _, i, hT, T.isDehnSurgery_zeroSurgerySpace, hi⟩,
    fun h => hK (HalfSolvable.isAlgebraicallySlice h)⟩

/-- A solution is bounded by `M`: the identity of `S¹ × D³` is none, although it is an isomorphism
on first homology. -/
theorem not_isHalfSolution_id_thickCircle : ¬ IsHalfSolution (ContinuousMap.id thickCircle) := by
  rintro ⟨-, -, -, hr, -⟩
  rw [boundary_circle_prod_closedBall] at hr
  have h : ((1, ⟨0, by simp⟩) : thickCircle) ∈ Set.range (ContinuousMap.id thickCircle) := ⟨_, rfl⟩
  rw [hr] at h
  simp at h

/-- The boundary of a solution is a copy of `M`: a map that factors through a projection exhibits
none, although the projection of `M × ℝ`, say, is an isomorphism on first homology. -/
theorem not_isHalfSolution_comp_fst {M N W : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace W] [Nonempty M] [Nontrivial N] (i : C(M, W)) :
    ¬ IsHalfSolution (i.comp (ContinuousMap.fst : C(M × N, M))) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne N
  obtain ⟨x⟩ := ‹Nonempty M›
  exact hab (congrArg Prod.snd (h.injective (a₁ := (x, a)) (a₂ := (x, b)) rfl))

/-- A solution has the first homology of `M`: the closed spin manifold `S¹ × S³` is none for the
empty space. -/
theorem not_isHalfSolution_circleThreeSphere :
    ¬ IsHalfSolution
      (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, CircleThreeSphere)) := by
  rintro ⟨-, -, -, -, h, -⟩
  have : Subsingleton (integralH1 Empty) :=
    subsingleton_singularHomology_of_totallyDisconnectedSpace _ one_ne_zero Empty
  exact not_nontrivial_iff_subsingleton.2 h.2.subsingleton CircleThreeSphere.nontrivial_integralH1

end MixedLemmas.HalfSolutionSanity

namespace Supplements.HalfSolutionSanity

open Metric SingularHomology
open scoped Manifold

/-- **The derived series.**  The `(0.5)`-solutions are the solutions of level one half, with a
`(1)`-Lagrangian and `(0)`-duals, whose first homology is infinite cyclic: the covering of the
commutator subgroup is then the infinite cyclic one. -/
theorem isHalfSolution_iff_isSolution {M W : Type} [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace W] {i : C(M, W)} :
    MixedLemmas.IsHalfSolution i ↔ TopManifold.IsSolution 1 i ∧ Nonempty (integralH1 W ≃+ ℤ) :=
  Knot.SolvableSanity.isHalfSolution_iff

/-- The half-solvable knots are those of level one half in the solvable filtration. -/
theorem isHalfSolvable_iff_isSolvable
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    MixedLemmas.IsHalfSolvable K ↔ Knot.IsSolvable 1 K :=
  Knot.SolvableSanity.isHalfSolvable_iff

end Supplements.HalfSolutionSanity
