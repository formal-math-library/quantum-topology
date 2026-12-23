/-
Existence, uniqueness and translation of fundamental families of cells.
-/
import Canon.EulerStructure.FundamentalFamily
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Topology.MaximalAbelianCovering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental families of cells

Let `p : E → X` be a map to a CW complex `X` (a Mathlib CW structure on `Set.univ`).

* A map that carries a fundamental family of cells is onto, its lifted open cells lie over the
  open cells of `X`, and a lifted cell is injective on the open ball.
* A fundamental family of cells is determined by the centres of its cells, and over a covering
  map every choice of points over the centres of the cells of `X` is realised by exactly one
  family; so a map carries a fundamental family exactly when it is a covering map onto `X`.
* In a quotient covering by a group, the translates of the cells of a fundamental family form
  a fundamental family, and any two families differ cell by cell by unique translations.

## Main results

* `Topology.CWComplex.FundamentalFamily.existsUnique_lift_zero_eq`: the family with given
  centres.
* `Topology.CWComplex.FundamentalFamily.nonempty_iff`: the maps that carry a family.
* `Topology.CWComplex.FundamentalFamily.existsUnique_vadd_lift_eq`: two families differ by
  translations.
-/

namespace Topology.CWComplex.FundamentalFamily

universe u

open Metric Set

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [cw : CWComplex (Set.univ : Set X)] {p : E → X}

/-- A map that carries a fundamental family of cells is onto: every point of `X` lies in a
closed cell. -/
theorem surjective (f : FundamentalFamily p) : Function.Surjective p := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set X) n), closedCell n j := by
    rw [CWComplex.union]
    exact mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hn
  exact ⟨f.lift n j ⟨v, hv⟩, f.apply_lift n j ⟨v, hv⟩⟩

/-- The open cell of a fundamental family over a cell of `X` lies over the open cell. -/
theorem apply_lift_mem_openCell (f : FundamentalFamily p) (n : ℕ)
    (i : cell (Set.univ : Set X) n) (v : closedBall (0 : Fin n → ℝ) 1)
    (hv : (v : Fin n → ℝ) ∈ ball 0 1) : p (f.lift n i v) ∈ openCell n i := by
  rw [f.apply_lift]
  exact ⟨v, hv, rfl⟩

/-- Each cell of a fundamental family is embedded on the open ball. -/
theorem lift_injOn (f : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    InjOn (f.lift n i) {v | (v : Fin n → ℝ) ∈ ball 0 1} := by
  intro v hv w hw h
  have h1 : map (C := (Set.univ : Set X)) n i v = map n i w := by
    rw [← f.apply_lift, ← f.apply_lift, h]
  have h2 := (map (C := (Set.univ : Set X)) n i).injOn
  rw [RelCWComplex.source_eq] at h2
  exact Subtype.ext (h2 hv hw h1)

/-- A fundamental family is determined by its lifts. -/
theorem eq_of_lift_eq {f g : FundamentalFamily p} (h : f.lift = g.lift) : f = g :=
  FundamentalFamily.ext h

/-- The cells of two fundamental families over the same cell have the same projection. -/
theorem apply_lift_eq (f g : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n)
    (v : closedBall (0 : Fin n → ℝ) 1) : p (f.lift n i v) = p (g.lift n i v) := by
  rw [f.apply_lift, g.apply_lift]

/-- Over an injective map there is at most one fundamental family. -/
theorem subsingleton_of_injective (hp : Function.Injective p) :
    Subsingleton (FundamentalFamily p) := by
  refine ⟨fun f g => eq_of_lift_eq ?_⟩
  funext n i
  ext v
  exact hp (apply_lift_eq f g n i v)

/-- A fundamental family is determined by the centres of its cells: a cell of the covering
space over a cell of `X` is determined by one of its points. -/
theorem eq_of_lift_zero_eq {f g : FundamentalFamily p}
    (h : ∀ n i, f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ =
      g.lift n i ⟨0, mem_closedBall_self zero_le_one⟩) : f = g := by
  refine eq_of_lift_eq ?_
  funext n i
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  refine DFunLike.coe_injective (f.isCoveringMap.eq_of_comp_eq (f.lift n i).continuous
    (g.lift n i).continuous ?_ ⟨0, mem_closedBall_self zero_le_one⟩ (h n i))
  funext v
  exact apply_lift_eq f g n i v

/-- For a covering map, points chosen over the centres of the cells of `X` are the centres of
the cells of exactly one fundamental family: the cells over the cells of `X` are chosen
independently, one for each point over the centre. -/
theorem existsUnique_lift_zero_eq (hp : IsCoveringMap p)
    (x : ∀ n, cell (Set.univ : Set X) n → E)
    (hx : ∀ n i, p (x n i) = map (C := (Set.univ : Set X)) n i 0) :
    ∃! f : FundamentalFamily p,
      ∀ n i, f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ = x n i := by
  have key : ∀ (n : ℕ) (i : cell (Set.univ : Set X) n),
      ∃ F : C(closedBall (0 : Fin n → ℝ) 1, E),
        F ⟨0, mem_closedBall_self zero_le_one⟩ = x n i ∧ ∀ v, p (F v) = map n i v := by
    intro n i
    have : ContractibleSpace (closedBall (0 : Fin n → ℝ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : LocallyPathConnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
      (convex_closedBall 0 1).locallyPathConnectedSpace
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (⟨fun v => map n i v,
        (RelCWComplex.continuousOn (C := (Set.univ : Set X)) n i).domRestrict⟩ :
        C(closedBall (0 : Fin n → ℝ) 1, X))
      ⟨0, mem_closedBall_self zero_le_one⟩ (x n i) (hx n i)
    exact ⟨F, h1, fun v => congrFun h2 v⟩
  choose F h1 h2 using key
  exact ⟨.mk hp F h2, h1, fun g hg => eq_of_lift_zero_eq fun n i => (hg n i).trans (h1 n i).symm⟩

/-- A map carries a fundamental family of cells exactly when it is a covering map onto the CW
complex. -/
theorem nonempty_iff :
    Nonempty (FundamentalFamily p) ↔ IsCoveringMap p ∧ Function.Surjective p := by
  refine ⟨fun ⟨f⟩ => ⟨f.isCoveringMap, f.surjective⟩, fun ⟨hp, hs⟩ => ?_⟩
  choose x hx using fun (n : ℕ) (i : cell (Set.univ : Set X) n) =>
    hs (map (C := (Set.univ : Set X)) n i 0)
  exact ⟨(existsUnique_lift_zero_eq hp x hx).exists.choose⟩

end General

section Quotient

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [cw : CWComplex (Set.univ : Set X)] {p : E → X} {G : Type*} [AddGroup G] [AddAction G E]

/-- In a quotient covering by a group `G`, the translates of the cells of a fundamental family
by elements of `G`, one for each cell, form a fundamental family: the group permutes the cells
lying over any given cell. -/
theorem exists_lift_eq_vadd (hp : IsAddQuotientCoveringMap p G) (f : FundamentalFamily p)
    (a : ∀ n, cell (Set.univ : Set X) n → G) :
    ∃ g : FundamentalFamily p, ∀ n i v, g.lift n i v = a n i +ᵥ f.lift n i v :=
  have := hp.toContinuousConstVAdd
  ⟨.mk f.isCoveringMap
      (fun n i => ⟨fun v => a n i +ᵥ f.lift n i v,
        (continuous_const_vadd (a n i)).comp (f.lift n i).continuous⟩)
      (fun n i v => (hp.map_vadd (a n i)).trans (f.apply_lift n i v)),
    fun _ _ _ => rfl⟩

/-- In a quotient covering by a group `G`, the cells of two fundamental families over the same
cell are translates of each other by exactly one element of `G`. -/
theorem existsUnique_vadd_lift_eq (hp : IsAddQuotientCoveringMap p G)
    (f g : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    ∃! a : G, ∀ v, a +ᵥ f.lift n i v = g.lift n i v := by
  have := hp.toContinuousConstVAdd
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 (apply_lift_eq g f n i
    ⟨0, mem_closedBall_self zero_le_one⟩)
  have ha' : a +ᵥ f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ =
      g.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ := ha
  refine ⟨a, fun v => ?_, fun b hb => ?_⟩
  · refine congrFun (f.isCoveringMap.eq_of_comp_eq
      (g₁ := fun v => a +ᵥ f.lift n i v) (g₂ := g.lift n i)
      ((continuous_const_vadd a).comp (f.lift n i).continuous) (g.lift n i).continuous ?_
      ⟨0, mem_closedBall_self zero_le_one⟩ ha') v
    funext w
    exact (hp.map_vadd a).trans (apply_lift_eq f g n i w)
  · have := hp.isCancelVAdd
    exact IsCancelVAdd.right_cancel _ _ (f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩)
      ((hb _).trans ha'.symm)

/-- In a maximal abelian covering of `X`, the source's setting, the cells of two fundamental
families over the same cell of `X` are translates of each other by exactly one class of
`H₁(X)`. -/
theorem existsUnique_vadd_lift_eq_of_isMaximalAbelianCovering
    [AddAction (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {q : C(E, X)}
    (hq : IsMaximalAbelianCovering q) (f g : FundamentalFamily q) (n : ℕ)
    (i : cell (Set.univ : Set X) n) :
    ∃! h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X),
      ∀ v, h +ᵥ f.lift n i v = g.lift n i v :=
  existsUnique_vadd_lift_eq hq.1 f g n i

end Quotient

end Topology.CWComplex.FundamentalFamily
