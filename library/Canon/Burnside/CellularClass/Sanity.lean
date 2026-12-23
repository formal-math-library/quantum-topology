import Canon.Burnside.CellularClass
import Canon.Lemmas.Burnside.RealizationEdgeConnecting
import Canon.Lemmas.Burnside.RealizationSkeleton
import Canon.Lemmas.Burnside.RealizationSphere
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# Tests for the cellular cochains of a realisation

* Laws: the zero cochain represents the zero class, sums of cochains represent sums of classes,
  and one cochain represents at most one class.
* Property: every class is represented by a cochain; in the least degree `k` it is represented
  by one cochain only, and the zero class by the zero cochain only.
* Value: a class of a degree above the dimensions of the cells is zero.
* Example: for the cube `2^0` and one element, the cochain with the value `1` on the cell
  represents a class other than zero.
* Non-example: there it does not represent the zero class.
* Values: the stage `0` of the filtration by cells is the base point and the stage `n + 1` is
  the whole space; the stage `m + 1` is the union of the stage `m` and the cells of weight `m`.
-/

namespace Burnside

namespace CellularClassSanity

universe w

open CategoryTheory AlgebraicTopology
open HomotopyCoherentDiagram (Hocolim)

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}}
  (R : SpatialRefinement F k)

/-- Value. The stage `0` of the filtration by cells is the base point. -/
theorem skeleton_zero : R.skeleton 0 = {R.realization.space.pt} :=
  Set.ext fun _ => ⟨fun h => h.elim id fun ⟨_, _, _, _, _, hv, _⟩ => absurd hv (Nat.not_lt_zero _),
    Or.inl⟩

/-- Value. The stage `n + 1` of the filtration by cells is the whole space. -/
theorem skeleton_eq_univ : R.skeleton (n + 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  induction z using Hocolim.induction_on with
  | base => exact Or.inl rfl
  | @mk x y p t a =>
    cases x with
    | star => exact Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t)
    | vertex v => exact Or.inr ⟨v, y, p, t, a, Nat.lt_succ_of_le v.weight_le, rfl⟩

/-- Value. A stage of the filtration adds to the one below it the cells of one weight. -/
theorem skeleton_succ (m : ℕ) :
    R.skeleton (m + 1) = R.skeleton m ∪
      ⋃ (v : {v : Cube n // v.weight = m}) (x : (F.obj ⟨v.1⟩).carrier), R.cell v.1 x := by
  ext z
  constructor
  · rintro (rfl | ⟨v, y, p, t, a, hv, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · exact Or.inl (Or.inr ⟨v, y, p, t, a, h, rfl⟩)
      · induction a using BoxMap.Wedge.ind with
        | hbase => exact Or.inl (Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t))
        | hmk x b => exact Or.inr (Set.mem_iUnion₂.2 ⟨⟨v, h⟩, x, y, p, t, b, rfl⟩)
  · rintro (h | h)
    · exact h.elim Or.inl fun ⟨v, y, p, t, a, hv, e⟩ =>
        Or.inr ⟨v, y, p, t, a, Nat.lt_succ_of_lt hv, e⟩
    · obtain ⟨v, x, hz⟩ := Set.mem_iUnion₂.1 h
      exact R.skeleton_union_cell_subset v.2 x (Or.inr hz)

/-- The classes of the cells of one weight have coordinates in which a cochain represents a
class exactly when the class of its cells restricts to it. -/
theorem exists_coordinates (m : ℕ) :
    ∃ Ψ : CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram (Cube.level n m)
        (Cube.isCofibreTriple_below n m).isConvex_right (k + m) ≃ₗ[ZMod 2]
          CubeCochain.Cochain F (ZMod 2) m,
      ∀ c z, R.RepresentsCellular m c z ↔
        R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m) z =
          CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
            (Cube.isCofibreTriple_below n m).isConvex
            (Cube.isCofibreTriple_below n m).isConvex_right
            (Cube.isCofibreTriple_below n m).isRestrictable_right (k + m) (Ψ.symm c) := by
  obtain ⟨τ, hτ, -⟩ := R.exists_vertexEquiv_sphere (ZMod 2) (ZMod 2)
    KhovanovB.CubeCommutes.edgeSign
    (fun s c => by
      unfold KhovanovB.CubeCommutes.edgeSign
      rw [← mul_pow]; simp)
    fun s c c' hcc hc hc' => KhovanovB.CubeCommutes.edgeSign_antisymm s hcc hc hc'
  exact ⟨R.cellCoordinates τ m, fun c z => R.representsCellular_iff τ
    (fun m v hv x z => hτ m v hv x _
      (fun a => by simp [SpatialRefinement.cellInclusion, SpatialRefinement.cellFamily_self]) z)
    c z⟩

/-- Law. The cochain that is zero on every cell represents the zero class. -/
theorem representsCellular_zero (m : ℕ) : R.RepresentsCellular m (fun _ _ => 0) 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_coordinates R m
  refine (hΨ _ _).2 ?_
  rw [show ((fun _ _ => 0) : CubeCochain.Cochain F (ZMod 2) m) = 0 from rfl]
  simp only [map_zero]

/-- Law. The sum of two cochains represents the sum of their classes. -/
theorem representsCellular_add {m : ℕ}
    {c c' : ∀ v : {v : Cube n // v.weight = m}, (F.obj ⟨v.1⟩).carrier → ZMod 2}
    {z z' : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)}
    (h : R.RepresentsCellular m c z) (h' : R.RepresentsCellular m c' z') :
    R.RepresentsCellular m (fun v x => c v x + c' v x) (z + z') := by
  obtain ⟨Ψ, hΨ⟩ := exists_coordinates R m
  rw [hΨ] at h h' ⊢
  rw [show (fun v x => c v x + c' v x) = (c : CubeCochain.Cochain F (ZMod 2) m) + c' from rfl,
    map_add, map_add, map_add, h, h']

/-- Law. A cochain represents at most one class. -/
theorem representsCellular_unique {m : ℕ}
    {c : ∀ v : {v : Cube n // v.weight = m}, (F.obj ⟨v.1⟩).carrier → ZMod 2}
    {z z' : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)}
    (h : R.RepresentsCellular m c z) (h' : R.RepresentsCellular m c z') : z = z' := by
  obtain ⟨Ψ, hΨ⟩ := exists_coordinates R m
  rw [hΨ] at h h'
  exact R.injective_skeletonRestriction (ZMod 2) (ZMod 2) m (h.trans h'.symm)

/-- Property. Every class is represented by a cellular cochain. -/
theorem exists_representsCellular {m : ℕ}
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) : ∃ c, R.RepresentsCellular m c z := by
  obtain ⟨Ψ, hΨ⟩ := exists_coordinates R m
  obtain ⟨w, hw⟩ := R.surjective_levelMap (ZMod 2) (ZMod 2) m
    (R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m) z)
  exact ⟨Ψ w, (hΨ _ _).2 (by rw [Ψ.symm_apply_apply, hw])⟩

/-- Property. In the least degree there are no coboundaries: a class is represented by one
cochain only. -/
theorem representsCellular_zero_degree_unique
    {c c' : ∀ v : {v : Cube n // v.weight = 0}, (F.obj ⟨v.1⟩).carrier → ZMod 2}
    {z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + 0)}
    (h : R.RepresentsCellular 0 c z) (h' : R.RepresentsCellular 0 c' z) : c = c' := by
  obtain ⟨Ψ, hΨ⟩ := exists_coordinates R 0
  rw [hΨ] at h h'
  refine Ψ.symm.injective (sub_eq_zero.1 ?_)
  have hk : Ψ.symm c - Ψ.symm c' ∈ LinearMap.ker (CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2)
      R.diagram (Cube.isCofibreTriple_below n 0).isConvex
      (Cube.isCofibreTriple_below n 0).isConvex_right
      (Cube.isCofibreTriple_below n 0).isRestrictable_right (k + 0)) := by
    rw [LinearMap.mem_ker, map_sub, ← h, ← h', sub_self]
  rwa [R.ker_levelMap (ZMod 2) (ZMod 2) 0, FilteredCohomology.coboundaries_zero,
    Submodule.mem_bot] at hk

/-- Value. There are no cells of dimension above `k + n`, so a class of a higher degree that is
represented is zero, and every class is represented. -/
theorem eq_zero_of_lt {m : ℕ} (hm : n < m)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) : z = 0 := by
  obtain ⟨c, hc⟩ := exists_representsCellular R z
  have h : c = fun _ _ => 0 := funext fun v => absurd v.1.weight_le (by omega)
  subst h
  exact representsCellular_unique R hc (representsCellular_zero R m)

/-- Example. For the cube `2^0` and a set with one element the cochain with the value `1` on
the one cell represents a class other than zero, and, as a non-example, it does not represent
the zero class. -/
theorem exists_ne_zero_representsCellular_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{w}}
    (R : SpatialRefinement F k) (v : Cube 0) [Unique (F.obj ⟨v⟩).carrier] :
    (∃ z, z ≠ 0 ∧ R.RepresentsCellular 0 (fun _ _ => 1) z) ∧
      ¬ R.RepresentsCellular 0 (fun _ _ => 1) 0 := by
  have hne : ¬ R.RepresentsCellular 0 (fun _ _ => 1) 0 := fun h => by
    have h1 := congrFun (congrFun (representsCellular_zero_degree_unique R h
      (representsCellular_zero R 0)) ⟨v, Nat.le_zero.1 v.weight_le⟩) default
    exact one_ne_zero h1
  obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_zero_of_unique (ZMod 2) (ZMod 2) v
  let Θ := Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2) R.realization
    (show ((k + 0 : ℕ) : ℤ) + R.realization.degree = 0 by
      change ((k + 0 : ℕ) : ℤ) + -(k : ℤ) = 0
      push_cast; ring)
  let z := Θ (e.symm 1)
  have hz : z ≠ 0 := fun h => one_ne_zero (e.symm.injective
    ((Θ.injective (h.trans (map_zero Θ).symm)).trans (map_zero e.symm).symm))
  obtain ⟨c, hc⟩ := exists_representsCellular R z
  have hc1 : c = fun _ _ => 1 := by
    funext a x
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 from by decide) (c a x) with h0 | h1
    · refine absurd (representsCellular_unique R (m := 0) ?_ (representsCellular_zero R 0)) hz
      have hc0 : c = fun _ _ => 0 := by
        funext a' x'
        obtain ⟨a, ha⟩ := a
        obtain ⟨a', ha'⟩ := a'
        obtain rfl : a = v := CubePlus.eq_of_cube_zero v a
        obtain rfl : a' = a := CubePlus.eq_of_cube_zero a a'
        rw [Unique.eq_default x] at h0
        rw [Unique.eq_default x']
        exact h0
      rwa [hc0] at hc
    · exact h1
  exact ⟨⟨z, hz, hc1 ▸ hc⟩, hne⟩

/-- Example. Such refinements exist. -/
theorem exists_spatialRefinement_representsCellular_one :
    ∃ (R : SpatialRefinement (cubePointFunctor.{0} 0) 1) (z : _),
      z ≠ 0 ∧ R.RepresentsCellular 0 (fun _ _ => 1) z := by
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube 0) (cubePointFunctor.{0} 0) 1
    (Nat.zero_le 1)
  have : Unique ((cubePointFunctor.{0} 0).obj ⟨⟨fun _ => false⟩⟩).carrier :=
    inferInstanceAs (Unique PUnit.{1})
  exact ⟨R, (exists_ne_zero_representsCellular_one R ⟨fun _ => false⟩).1⟩

end CellularClassSanity

end Burnside
