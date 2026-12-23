/-
Tuples of ordered intervals are chains of ordered pairs.
-/
import Canon.Bordism.Higher.Interval
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Ordered tuples of intervals as chains of pairs

Calaque and Scheimbauer order the intervals of a tuple by comparing neighbours, and obtain the
tuples as the chains of composable morphisms of an internal category, whose morphisms are the
ordered pairs.

## Main results

* `Checks.EmbeddedBordisms.existsUnique_of_le_succ`: formula (5) of the source, in which only
  neighbouring intervals are compared.
* `Checks.EmbeddedBordisms.isStrictSegal_int`: Lemma 4.2, the tuples are chains of pairs.
-/

open CategoryTheory HigherBord Opposite Simplicial

namespace Checks.EmbeddedBordisms

variable {k l : ℕ}

/-- **Formula (5)**: end points that are ordered for neighbouring intervals form one family. -/
theorem existsUnique_of_le_succ {a b : Fin (k + 1) → ExtSimplex l → ℝ}
    (ha : ∀ j, ExtSimplex.IsSmooth (a j)) (hb : ∀ j, ExtSimplex.IsSmooth (b j))
    (h : ∀ j s, a j s < b j s) (ha' : ∀ (j : Fin k) s, a j.castSucc s ≤ a j.succ s)
    (hb' : ∀ (j : Fin k) s, b j.castSucc s ≤ b j.succ s) :
    ∃! I : IntSimplex k l, I.a = a ∧ I.b = b :=
  ⟨⟨a, b, ha, hb, h,
    fun _ _ hij s => Fin.monotone_iff_le_succ (f := fun j => a j s).2 (fun j => ha' j s) hij,
    fun _ _ hij s => Fin.monotone_iff_le_succ (f := fun j => b j s).2 (fun j => hb' j s) hij⟩,
    ⟨rfl, rfl⟩, fun _ hI => IntSimplex.ext hI.1 hI.2⟩

/-- **Lemma 4.2**: for families over a fixed extended simplex, the tuples of intervals are the
chains of pairs, each pair beginning with the interval at which the one before ends. -/
theorem isStrictSegal_int (L : SimplexCategoryᵒᵖ) :
    SSet.IsStrictSegal (Int ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj L) where
  segal n := by
    constructor
    · intro I J h
      have hv (i : Fin (n + 1)) := SSet.Path.congr_vertex h i
      exact IntSimplex.ext (funext fun i => congrFun (congrArg IntSimplex.a (hv i)) 0)
        (funext fun i => congrFun (congrArg IntSimplex.b (hv i)) 0)
    · intro p
      have ha (i : Fin n) : (IntSimplex.a (p.arrow i) 0 = IntSimplex.a (p.vertex i.castSucc) 0 ∧
          IntSimplex.a (p.arrow i) 1 = IntSimplex.a (p.vertex i.succ) 0) :=
        ⟨congrFun (congrArg IntSimplex.a (p.arrow_src i)) 0,
          congrFun (congrArg IntSimplex.a (p.arrow_tgt i)) 0⟩
      have hb (i : Fin n) : (IntSimplex.b (p.arrow i) 0 = IntSimplex.b (p.vertex i.castSucc) 0 ∧
          IntSimplex.b (p.arrow i) 1 = IntSimplex.b (p.vertex i.succ) 0) :=
        ⟨congrFun (congrArg IntSimplex.b (p.arrow_src i)) 0,
          congrFun (congrArg IntSimplex.b (p.arrow_tgt i)) 0⟩
      obtain ⟨I, ⟨hIa, hIb⟩, -⟩ := existsUnique_of_le_succ
        (a := fun i => IntSimplex.a (p.vertex i) 0) (b := fun i => IntSimplex.b (p.vertex i) 0)
        (fun i => IntSimplex.smooth_a _ _) (fun i => IntSimplex.smooth_b _ _)
        (fun i s => IntSimplex.lt _ _ s)
        (fun i s => (ha i).1 ▸ (ha i).2 ▸ IntSimplex.a_mono (p.arrow i) 0 1 (by decide) s)
        (fun i s => (hb i).1 ▸ (hb i).2 ▸ IntSimplex.b_mono (p.arrow i) 0 1 (by decide) s)
      refine ⟨I, SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)⟩
      · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact congrFun hIa i
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact congrFun hIb i
      · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
        · revert j
          refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · exact (congrFun hIa i.castSucc).trans (ha i).1.symm
          · exact (congrFun hIa i.succ).trans (ha i).2.symm
        · revert j
          refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · exact (congrFun hIb i.castSucc).trans (hb i).1.symm
          · exact (congrFun hIb i.succ).trans (hb i).2.symm

end Checks.EmbeddedBordisms
