/-
Members of one Y-equivalence class differ in the first step of the Y-filtration.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery

/-!
# Members of a class modulo the first step

One surgery along a Y-graph is an alternating sum of surgeries along a family with one member, so
two members of a Y-equivalence class differ by an element of the first step of the Y-filtration.

## Main results

* `FiniteTypeFoundations.single_sub_single_mem_yFiltration_one`.
-/

open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- One surgery along a Y-graph is a bracket with one Y-graph. -/
theorem single_sub_single_mem_surgeryBrackets {M₀ : LagrangianClass g f} {a b : yGraphClass M₀}
    {M N : Cobordism g f} (hM : Quot.mk _ M = a.1.1) (hN : Quot.mk _ N = b.1.1)
    (h : M.IsYGraphSurgery N) :
    Finsupp.single a 1 - Finsupp.single b 1 ∈ surgeryBrackets M₀ 1 := by
  obtain ⟨P, G, hG, U, κ, hU, hsurg⟩ := h
  refine ⟨a, M, hM, P, fun _ => G, fun _ => U, fun _ => κ,
    fun p => if p = ∅ then M else N, fun p => if p = ∅ then a else b, fun _ => ⟨hG, hU⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun p => ?_, ?_⟩
  · by_cases hp : p = ∅
    · subst hp
      have : IsEmpty (Σ _ : (∅ : Finset (Fin 1)), Fin G.numEdges × Bool) :=
        ⟨fun x => Finset.notMem_empty _ x.1.2⟩
      simp only [if_true]
      refine ⟨hM, ?_⟩
      refine ⟨⟨isEmptyElim, isEmptyElim⟩, by simp [Clasper.GraphClasper.tubeCores], id,
        isEmptyElim,
        ⟨?_, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, ?_, isEmptyElim⟩, fun x => rfl⟩
      · refine IsOpen.isOpenEmbedding_subtypeVal ?_
        simp [Clasper.GraphClasper.tubeCores]
      · simp [Clasper.GraphClasper.tubeCores]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hp
      simp only [if_neg hp]
      refine ⟨hN, ?_⟩
      let e : (Σ _ : p, Fin G.numEdges × Bool) ≃ Fin G.numEdges × Bool :=
        ⟨fun x => x.2, fun y => ⟨⟨i, hi⟩, y⟩,
          fun x => Sigma.ext (Subsingleton.elim _ _) HEq.rfl, fun y => rfl⟩
      exact IsSurgeryRelBoundary.reindex e hsurg
  · rw [sum_finset_fin_succ, Fintype.sum_unique,
      show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
    simp [sub_eq_add_neg]

/-- **Members of a class joined by surgeries along Y-graphs differ in the first step.** -/
theorem single_sub_single_mem_yFiltration_one {M₀ : LagrangianClass g f} (a b : yGraphClass M₀)
    (h : Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ M N : Cobordism g f,
      Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) a.1.1 b.1.1) :
    Finsupp.single a 1 - Finsupp.single b 1 ∈ yFiltration M₀ 1 := by
  suffices key : ∀ x : CobordismClass g f, Relation.ReflTransGen (fun a b : CobordismClass g f =>
      ∃ M N : Cobordism g f, Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) a.1.1 x →
      ∀ d : yGraphClass M₀, d.1.1 = x →
        Finsupp.single a 1 - Finsupp.single d 1 ∈ yFiltration M₀ 1 from key _ h b rfl
  intro x hx
  induction hx with
  | refl =>
    intro d hd
    obtain rfl : d = a := Subtype.ext (Subtype.ext hd)
    rw [sub_self]
    exact Submodule.zero_mem _
  | @tail y z hy hstep ih =>
    intro d hd
    obtain ⟨M, N, hM, hN, hMN⟩ := hstep
    let m : yGraphClass M₀ := ⟨⟨y, exists_isLagrangian_of_reflTransGen hy a.1.2⟩,
      Relation.EqvGen.trans _ _ _ a.2 (eqvGen_of_reflTransGen hy)⟩
    have h1 := ih m rfl
    have h2 : Finsupp.single m 1 - Finsupp.single d 1 ∈ yFiltration M₀ 1 :=
      Submodule.subset_span (single_sub_single_mem_surgeryBrackets (a := m) hM (hN.trans hd.symm)
        hMN)
    simpa using add_mem h1 h2

end FiniteTypeFoundations

end
