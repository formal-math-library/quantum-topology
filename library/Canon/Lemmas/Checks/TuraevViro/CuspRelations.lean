/-
The linear relations between the edge equations of a triangulation.
-/
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The cusp relations are the relations between the edge equations

The entry `c_he` of the incidence matrix counts the ends of the edge `e` on the cusp `h`.  Its rows
are linear relations between the rows `E_e` of the Neumann–Zagier matrix, they are linearly
independent, and every real relation is a combination of them.  So the span of the rows is the
kernel of `k ↦ ∑ k_e E_e`, and the integer weights modulo the cusp lattice are the lattice spanned
by the rows `E_e`.

## Main results

* `Checks.CuspRelations.cuspIncidence_joinEdge`: the ends of an edge.
* `Checks.CuspRelations.sum_cuspIncidence_smul`: the cusp relations.
* `Checks.CuspRelations.mem_cuspRelationSpan_iff`, `finrank_cuspRelationSpan`: the kernel and its
  dimension.
* `Checks.CuspRelations.exists_addEquiv_rowLattice`: the weights modulo the cusp lattice.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace Checks.CuspRelations

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

open Classical in
/-- The edge between the vertices `a` and `b` of a tetrahedron has one end at the cusp of `a` and
one at the cusp of `b`. -/
theorem cuspIncidence_joinEdge (h : T.Cusp) (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    T.cuspIncidence h (T.joinEdge t a b) =
      (if T.cuspAt t a = h then 1 else 0) + if T.cuspAt t b = h then 1 else 0 := by
  have hs : (TetEdge.join a b).1 = {a, b} := by simp [TetEdge.join, hab, TetEdge.mk']
  change ((TetEdge.join a b).1.filter fun a => T.cuspAt t a = h).card = _
  rw [hs, card_filter, sum_pair hab]

/-- A real vector on the edges is a combination of the rows of the incidence matrix exactly if it
is `u(a) + u(b)` on the edge from the cusp `a` to the cusp `b`. -/
theorem mem_span_iff_exists (x : T.Edge → ℝ) : x ∈ T.cuspRelationSpan ↔ ∃ u : T.Cusp → ℝ,
    ∀ t a b, a ≠ b → x (T.joinEdge t a b) = u (T.cuspAt t a) + u (T.cuspAt t b) := by
  rw [cuspRelationSpan, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun u => ?_
  have key (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
      (∑ h, u h • fun e => (T.cuspIncidence h e : ℝ)) (T.joinEdge t a b) =
        u (T.cuspAt t a) + u (T.cuspAt t b) := by
    rw [Finset.sum_apply]
    refine (T.sum_smul_cuspIncidence u t _).trans ?_
    rw [show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, hab, TetEdge.mk'], sum_pair hab]
  constructor
  · rintro rfl t a b hab
    exact key t hab
  · intro h
    refine funext fun e => ?_
    obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
    rw [key t hab, h t a b hab]

/-- The real combination of the rows of the Neumann–Zagier matrix with the given coefficients. -/
def rowCombination (Q : T.Tet → Fin 3) (x : T.Edge → ℝ) (t : T.Tet) : ℝ × ℝ :=
  (∑ e, x e * ((T.edgeEquationRow Q e t).1 : ℝ), ∑ e, x e * ((T.edgeEquationRow Q e t).2 : ℝ))

/-- The span of the rows of the incidence matrix is the space of all real linear relations between
the edge equations. -/
theorem mem_cuspRelationSpan_iff (Q : T.Tet → Fin 3) (x : T.Edge → ℝ) :
    x ∈ T.cuspRelationSpan ↔ rowCombination T Q x = 0 := by
  have hp (t : T.Tet) (j : Fin 3) : ∑ e, x e * (T.edgeCount e t j : ℝ) = T.pairWeight x t j :=
    GluedTetrahedra.sum_mul_edgeCount T x t j
  have hrow (t : T.Tet) : rowCombination T Q x t =
      (T.pairWeight x t (Q t + 2) - T.pairWeight x t (Q t),
        T.pairWeight x t (Q t + 1) - T.pairWeight x t (Q t)) := by
    simp only [rowCombination, edgeEquationRow, ← hp, Int.cast_sub, Int.cast_natCast, mul_sub,
      sum_sub_distrib]
  rw [mem_span_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    have h (t : T.Tet) (j : Fin 3) : T.pairWeight x t j = ∑ a, u (T.cuspAt t a) := by
      have := T.pairWeight_of_labelling x u 1 (fun t a b hab => by rw [one_mul]; exact hu t a b hab)
        t j
      rwa [one_mul] at this
    refine funext fun t => ?_
    rw [hrow, h, h, h, sub_self]
    rfl
  · intro h
    have h0 (t : T.Tet) (j : Fin 3) : T.pairWeight x t j = T.pairWeight x t (Q t) := by
      have h1 := (hrow t).symm.trans (congrFun h t)
      rw [Pi.zero_apply, Prod.ext_iff] at h1
      have hj : ∀ q j : Fin 3, j = q ∨ j = q + 1 ∨ j = q + 2 := by decide
      rcases hj (Q t) j with rfl | rfl | rfl
      · rfl
      · exact sub_eq_zero.1 h1.2
      · exact sub_eq_zero.1 h1.1
    obtain ⟨w, hw⟩ := T.exists_labelling x fun t j => (h0 t j).trans (h0 t 1).symm
    refine ⟨fun c => w c / 2, fun t a b hab => ?_⟩
    have := hw t a b hab
    simp only [cuspAt]
    linarith

/-- **The cusp relations**: every row of the incidence matrix is a linear relation between the edge
equations. -/
theorem sum_cuspIncidence_smul (Q : T.Tet → Fin 3) (h : T.Cusp) :
    ∑ e, (T.cuspIncidence h e : ℤ) • T.edgeEquationRow Q e = 0 := by
  have h0 := (mem_cuspRelationSpan_iff T Q _).1 (Submodule.subset_span (Set.mem_range_self h))
  refine funext fun t => ?_
  have h1 := Prod.ext_iff.1 (congrFun h0 t)
  simp only [rowCombination, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at h1
  rw [Finset.sum_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact_mod_cast h1.1
  · rw [Prod.snd_sum]
    exact_mod_cast h1.2

/-- The cusp relations are linearly independent: the space of relations has one dimension for each
cusp. -/
theorem finrank_cuspRelationSpan :
    Module.finrank ℝ T.cuspRelationSpan = Fintype.card T.Cusp := by
  classical
  refine finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun u hu => ?_)
  have key (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) : u (T.cuspAt t a) + u (T.cuspAt t b) = 0 := by
    have h := congrFun hu (T.joinEdge t a b)
    rw [Finset.sum_apply] at h
    refine Eq.trans ?_ ((T.sum_smul_cuspIncidence u t _).symm.trans h)
    rw [show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, hab, TetEdge.mk'], sum_pair hab]
  intro c
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective c
  have hne : ∀ a : Fin 4, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a ≠ a + 2 := by decide
  have h1 := key t (hne a).1
  have h2 := key t (hne a).2.1
  have h3 := key t (hne a).2.2
  change u (T.cuspAt t a) = 0
  linarith

/-- The cusp lattice consists of the integer relations between the edge equations. -/
theorem mem_cuspLattice_iff_sum_eq_zero (Q : T.Tet → Fin 3) (k : T.Edge → ℤ) :
    k ∈ T.cuspLattice ↔ ∑ e, k e • T.edgeEquationRow Q e = 0 := by
  rw [cuspLattice_eq_redundantWeights, T.sum_smul_edgeEquationRow_eq_zero_iff]

/-- **The integer weights modulo the cusp lattice are the lattice of the edge equations**: the class
of `k` goes to `∑ k_e E_e`. -/
theorem exists_addEquiv_rowLattice (Q : T.Tet → Fin 3) :
    ∃ φ : (T.Edge → ℤ) ⧸ T.cuspLattice ≃+
        Submodule.span ℤ (Set.range fun e => T.edgeEquationRow Q e),
      ∀ k : T.Edge → ℤ, (φ (QuotientAddGroup.mk k) : T.Tet → ℤ × ℤ) =
        ∑ e, k e • T.edgeEquationRow Q e := by
  let f : (T.Edge → ℤ) →ₗ[ℤ] T.Tet → ℤ × ℤ := Fintype.linearCombination ℤ (T.edgeEquationRow Q)
  have hf (k : T.Edge → ℤ) : f k = ∑ e, k e • T.edgeEquationRow Q e :=
    Fintype.linearCombination_apply ..
  have hker : T.cuspLattice = f.toAddMonoidHom.ker := by
    ext k
    rw [mem_cuspLattice_iff_sum_eq_zero T Q, ← hf]
    rfl
  have hrange : f.toAddMonoidHom.range =
      (Submodule.span ℤ (Set.range fun e => T.edgeEquationRow Q e)).toAddSubgroup := by
    rw [← Fintype.range_linearCombination ℤ]
    rfl
  refine ⟨((QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivRange f.toAddMonoidHom)).trans
      (AddEquiv.addSubgroupCongr hrange), fun k => ?_⟩
  rw [← hf]
  rfl

end Checks.CuspRelations

end
