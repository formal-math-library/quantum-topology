/-
Tests for fundamental families of cells.
-/
import Canon.EulerStructure.FundamentalFamily
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Topology.MaximalAbelianCovering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for fundamental families of cells

* A map that carries a fundamental family is onto, each cell of the family is embedded on the
  open ball and lies over its open cell, and a fundamental family is determined by its lifts.
* A map carries a fundamental family exactly when it is a covering map onto the CW complex.
  The cells over the cells of the base are chosen independently: points chosen over the centres
  of the cells are the centres of the cells of exactly one fundamental family.
* In a quotient covering by a group `G`, such as a maximal abelian covering with `G = H₁(X)`,
  the translates of the cells of a fundamental family form fundamental families, and the cells
  of two fundamental families over one cell are translates of each other by exactly one element
  of `G`.
* Over the identity of a CW complex there is exactly one fundamental family, the characteristic
  maps themselves.
* For the covering of the circle by the line, the fundamental families are the pairs of a
  vertex `a` and an edge `[b, b + 1]`, with `a` and `b` integers; distinct pairs give distinct
  families.
* A constant map to the circle carries no fundamental family, and neither does the map from the
  line to a point, which is onto but is not a covering.

The general statements are proved in the lemma file
`Canon.Lemmas.EulerStructure.FundamentalFamilyLift` and are restated here.
-/

namespace Topology.CWComplex.FundamentalFamily

universe u

open Metric Set

namespace Sanity

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [cw : CWComplex (Set.univ : Set X)] {p : E → X}

/-- A map that carries a fundamental family of cells is onto: every point of `X` lies in a
closed cell. -/
theorem surjective (f : FundamentalFamily p) : Function.Surjective p :=
  Topology.CWComplex.FundamentalFamily.surjective f

/-- The open cell of a fundamental family over a cell of `X` lies over the open cell. -/
theorem apply_lift_mem_openCell (f : FundamentalFamily p) (n : ℕ)
    (i : cell (Set.univ : Set X) n) (v : closedBall (0 : Fin n → ℝ) 1)
    (hv : (v : Fin n → ℝ) ∈ ball 0 1) : p (f.lift n i v) ∈ openCell n i :=
  Topology.CWComplex.FundamentalFamily.apply_lift_mem_openCell f n i v hv

/-- Each cell of a fundamental family is embedded on the open ball. -/
theorem lift_injOn (f : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    InjOn (f.lift n i) {v | (v : Fin n → ℝ) ∈ ball 0 1} :=
  Topology.CWComplex.FundamentalFamily.lift_injOn f n i

/-- A fundamental family is determined by its lifts. -/
theorem eq_of_lift_eq {f g : FundamentalFamily p} (h : f.lift = g.lift) : f = g :=
  Topology.CWComplex.FundamentalFamily.eq_of_lift_eq h

/-- The cells of two fundamental families over the same cell have the same projection. -/
theorem apply_lift_eq (f g : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n)
    (v : closedBall (0 : Fin n → ℝ) 1) : p (f.lift n i v) = p (g.lift n i v) :=
  Topology.CWComplex.FundamentalFamily.apply_lift_eq f g n i v

/-- Over an injective map there is at most one fundamental family. -/
theorem subsingleton_of_injective (hp : Function.Injective p) :
    Subsingleton (FundamentalFamily p) :=
  Topology.CWComplex.FundamentalFamily.subsingleton_of_injective hp

/-- A fundamental family is determined by the centres of its cells: a cell of the covering
space over a cell of `X` is determined by one of its points. -/
theorem eq_of_lift_zero_eq {f g : FundamentalFamily p}
    (h : ∀ n i, f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ =
      g.lift n i ⟨0, mem_closedBall_self zero_le_one⟩) : f = g :=
  Topology.CWComplex.FundamentalFamily.eq_of_lift_zero_eq h

/-- For a covering map, points chosen over the centres of the cells of `X` are the centres of
the cells of exactly one fundamental family: the cells over the cells of `X` are chosen
independently, one for each point over the centre. -/
theorem existsUnique_lift_zero_eq (hp : IsCoveringMap p)
    (x : ∀ n, cell (Set.univ : Set X) n → E)
    (hx : ∀ n i, p (x n i) = map (C := (Set.univ : Set X)) n i 0) :
    ∃! f : FundamentalFamily p,
      ∀ n i, f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩ = x n i :=
  Topology.CWComplex.FundamentalFamily.existsUnique_lift_zero_eq hp x hx

/-- A map carries a fundamental family of cells exactly when it is a covering map onto the CW
complex. -/
theorem nonempty_iff :
    Nonempty (FundamentalFamily p) ↔ IsCoveringMap p ∧ Function.Surjective p :=
  Topology.CWComplex.FundamentalFamily.nonempty_iff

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
  Topology.CWComplex.FundamentalFamily.exists_lift_eq_vadd hp f a

/-- In a quotient covering by a group `G`, the cells of two fundamental families over the same
cell are translates of each other by exactly one element of `G`. -/
theorem existsUnique_vadd_lift_eq (hp : IsAddQuotientCoveringMap p G)
    (f g : FundamentalFamily p) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    ∃! a : G, ∀ v, a +ᵥ f.lift n i v = g.lift n i v :=
  Topology.CWComplex.FundamentalFamily.existsUnique_vadd_lift_eq hp f g n i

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
  Topology.CWComplex.FundamentalFamily.existsUnique_vadd_lift_eq_of_isMaximalAbelianCovering hq f g
    n i

end Quotient

end Sanity

section Identity

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]

/-- Over the identity of a CW complex, the characteristic maps of the cells form a fundamental
family. -/
theorem nonempty_id : Nonempty (FundamentalFamily (id : X → X)) :=
  ⟨.mk (Homeomorph.refl X).isCoveringMap
    (fun n i => ⟨fun v => map n i v,
      (RelCWComplex.continuousOn (C := (Set.univ : Set X)) n i).domRestrict⟩)
    (fun _ _ _ => rfl)⟩

/-- Over the identity of a CW complex there is exactly one fundamental family, and its cells
are the characteristic maps. -/
theorem lift_id_apply (f : FundamentalFamily (id : X → X)) (n : ℕ)
    (i : cell (Set.univ : Set X) n) (v : closedBall (0 : Fin n → ℝ) 1) :
    f.lift n i v = map n i v :=
  f.apply_lift n i v

end Identity

section Circle

attribute [local instance] UnitAddCircle.cwComplex

/-- The line over the circle carries a fundamental family of cells. -/
theorem nonempty_circle : Nonempty (FundamentalFamily ((↑) : ℝ → UnitAddCircle)) :=
  ⟨UnitAddCircle.fundamentalFamily 0 0⟩

/-- Every fundamental family of cells of the line over the circle consists of an integer `a`,
over the vertex, and of an interval `[b, b + 1]` with `b` an integer, parametrised by
`x ↦ (x + 1) / 2 + b`, over the edge. -/
theorem exists_lift_circle (f : FundamentalFamily ((↑) : ℝ → UnitAddCircle)) :
    ∃ a b : ℤ, (∀ i v, f.lift 0 i v = (a : ℝ)) ∧
      ∀ i (x : closedBall (0 : Fin 1 → ℝ) 1), f.lift 1 i x = (x.1 0 + 1) * 2⁻¹ + b := by
  obtain ⟨a, b, rfl⟩ := UnitAddCircle.exists_eq_fundamentalFamily f
  exact ⟨a, b, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For all integers `a` and `b` there is a fundamental family of the line over the circle with
vertex `a` and edge `[b, b + 1]`: the cells over the vertex and over the edge are chosen
independently. -/
theorem exists_circle_lift (a b : ℤ) :
    ∃ f : FundamentalFamily ((↑) : ℝ → UnitAddCircle), (∀ i v, f.lift 0 i v = (a : ℝ)) ∧
      ∀ i (x : closedBall (0 : Fin 1 → ℝ) 1), f.lift 1 i x = (x.1 0 + 1) * 2⁻¹ + b :=
  ⟨UnitAddCircle.fundamentalFamily a b, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A constant map to the circle carries no fundamental family of cells. -/
theorem isEmpty_const_circle :
    IsEmpty (FundamentalFamily (fun _ : PUnit.{1} => (0 : UnitAddCircle))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨y, hy⟩ := f.surjective ((2⁻¹ : ℝ) : UnitAddCircle)
  have h0 : ((2⁻¹ : ℝ) : UnitAddCircle) = 0 := hy.symm
  rw [UnitAddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have h2 : (2 * k : ℝ) = 1 := by rw [hk]; norm_num
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

end Circle

section Point

/-- The map from the line to a point is onto, and the cell of the point lifts to the line, but
the map is not a covering: it carries no fundamental family of cells. -/
theorem isEmpty_real_punit : IsEmpty (FundamentalFamily (fun _ : ℝ => PUnit.unit.{1})) := by
  refine ⟨fun f => ?_⟩
  have h1 : DiscreteTopology ((fun _ : ℝ => PUnit.unit.{1}) ⁻¹' {PUnit.unit}) :=
    (f.isCoveringMap PUnit.unit).1
  have h2 : IsOpen ({⟨0, rfl⟩} : Set ((fun _ : ℝ => PUnit.unit.{1}) ⁻¹' {PUnit.unit})) :=
    isOpen_discrete _
  have h3 : IsOpen ({0} : Set ℝ) := by
    have h4 := ((isOpen_discrete ({PUnit.unit.{1}} : Set PUnit)).preimage
      f.isCoveringMap.continuous).isOpenEmbedding_subtypeVal.isOpenMap _ h2
    simpa using h4
  exact not_isOpen_singleton (0 : ℝ) h3

end Point

end Topology.CWComplex.FundamentalFamily
