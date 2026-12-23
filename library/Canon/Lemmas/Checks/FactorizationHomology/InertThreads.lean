/-
Markings of simplices of families whose first edge is inert.
-/
import Canon.Lemmas.Topology.Conical.FamilyThreads

/-!
# Markings of simplices that begin with an inert edge

An edge of families of singular manifolds is inert when each member of its target is met by exactly
one member of its source.  A marking of a face that has all vertices of a simplex but possibly the
first then comes from one marking of the simplex only, if the first edge is inert.

## Main results

* `Topology.SnglrFam.existsUnique_thread_of_inert`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

variable {n : ℕ}

/-- When the first edge of a simplex meets every member of its target with exactly one member, a
marking of a face that has all vertices but the first is the restriction of one marking only. -/
theorem existsUnique_thread_of_inert {σ : snglrTensorNerve _⦋n + 1⦌}
    (hσ : ∀ l, ∃! j, indexMap σ (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j = some l)
    {k : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ k)
    (hθ : ∀ l : Fin (n + 2), l ≠ 0 → ∃ v, θ.unop.toOrderHom v = l)
    (S : snglrMarkedNerve.obj k)
    (hS : snglrMarkedNerve.forget.app k S = snglrTensorNerve.map θ σ) :
    ∃! T : snglrMarkedNerve _⦋n + 1⦌,
      snglrMarkedNerve.forget.app _ T = σ ∧ snglrMarkedNerve.map θ T = S := by
  rcases eq_or_ne (θ.unop.toOrderHom 0) 0 with h0 | h0
  · exact existsUnique_thread_of_first θ h0 (hθ (Fin.last _) (by simp)) (fun _ h => h) S hS
  have h1 : θ.unop.toOrderHom 0 = 1 := by
    obtain ⟨v, hv⟩ := hθ 1 (by simp)
    exact le_antisymm (hv ▸ θ.unop.toOrderHom.monotone (Fin.zero_le v)) (Fin.one_le_of_ne_zero h0)
  obtain ⟨p, hp, rfl⟩ := exists_eq_markThread S hS
  have hone : ∀ {c : ULift.{0} (Fin (n + 2))} (_ : c = ⟨1⟩)
      (hc : (⟨0⟩ : ULift.{0} (Fin (n + 2))) ≤ c) (l : Fin (σ.obj ⟨c⟩).card),
      ∃! j, indexMap σ hc j = some l := by
    rintro c rfl hc l
    exact hσ l
  obtain ⟨j, hj, hju⟩ := hone (congrArg ULift.up h1) (Fin.zero_le _) (p (ULift.up 0))
  have hlive : ∀ v, indexMap σ (a := ⟨0⟩) (b := ⟨θ.unop.toOrderHom v⟩) (Fin.zero_le _) j =
      some (p (ULift.up v)) := fun v => by
    refine (indexMap_trans (σ := σ) (a := ⟨0⟩) (b := ⟨θ.unop.toOrderHom 0⟩)
      (c := ⟨θ.unop.toOrderHom v⟩) (Fin.zero_le _)
      (ULift.up_le.2 (θ.unop.toOrderHom.monotone (Fin.zero_le v))) j).trans ?_
    exact (congrArg (fun o => Option.bind o _) hj).trans
      (indexMap_of_isThread_map θ hp (Fin.zero_le v))
  obtain ⟨w, hw⟩ := hθ (Fin.last _) (by simp)
  obtain ⟨o, ho, ho0⟩ := exists_thread_of_last (σ := σ) j (by
    have key : ∀ {b : ULift.{0} (Fin (n + 2))} (_ : (ULift.up (θ.unop.toOrderHom w) : ULift _) = b)
        (hb : (⟨0⟩ : ULift.{0} (Fin (n + 2))) ≤ b), indexMap σ hb j ≠ none := by
      rintro b rfl hb
      exact (hlive w).symm ▸ Option.some_ne_none _
    exact key (congrArg ULift.up hw) _)
  have hop : ∀ v, o ⟨θ.unop.toOrderHom v⟩ = p (ULift.up v) := fun v =>
    Option.some_injective _ ((ho (a := ⟨0⟩) (Fin.zero_le _)).symm.trans
      ((congrArg _ ho0).trans (hlive v)))
  refine ⟨markThread o ho, ⟨forget_markThread o ho, marked_ext (fun v => ?_) ?_⟩, ?_⟩
  · exact congrArg (Sigma.mk _) (hop v.as.down)
  · rw [NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markThread, forget_markThread]
  · rintro T ⟨hT, hTS⟩
    obtain ⟨o', ho', rfl⟩ := exists_eq_markThread T hT
    have e : o' ⟨θ.unop.toOrderHom 0⟩ = p (ULift.up 0) :=
      eq_of_heq (Sigma.mk.inj (congrArg (fun U : snglrMarkedNerve.obj k => U.obj ⟨⟨0⟩⟩) hTS)).2
    have e' : o' ⟨0⟩ = o ⟨0⟩ := (hju (o' ⟨0⟩)
      ((ho' (a := ⟨0⟩) (Fin.zero_le _)).trans (congrArg some e))).trans ho0.symm
    obtain rfl : o' = o := funext fun a => ho'.eq ho (Fin.zero_le a.down) e'
    rfl

end Topology.SnglrFam

end
