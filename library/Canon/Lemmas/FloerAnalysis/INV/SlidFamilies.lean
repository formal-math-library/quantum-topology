/-
Pointed families with renumbered basepoints, and neighbourhoods and discs round the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.INV.FreeTowers

/-!
# Basepoints renumbered and separated

Pointed families and their steps do not depend on the numbering of the basepoints.  The
basepoints of a diagram have disjoint open neighbourhoods off all circles, with discs in them.

## Main results

* `FloerAnalysis.INV.steps_of_equiv`: steps for renumbered basepoints are steps.
* `FloerAnalysis.INV.exists_separated_discs`: the neighbourhoods and discs.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k k' n : ℕ}

/-- Renumbered basepoints keep a pointed family one. -/
theorem IsPointedFamily.comp_equiv {w : Fin k → S} {γ : Fin n → Circle → S}
    (h : IsPointedFamily w γ) (σ : Fin k' ≃ Fin k) : IsPointedFamily (w ∘ σ) γ :=
  ⟨h.isSmoothEmbedding, h.disjoint, fun m => h.notMem (σ m), fun p hp =>
    σ.existsUnique_congr_right.2 (h.component p hp)⟩

/-- Steps for renumbered basepoints are steps. -/
theorem steps_of_equiv {w : Fin k → S} {γ γ' : Fin n → Circle → S} (σ : Fin k' ≃ Fin k)
    (h : Relation.ReflTransGen (IsFamilyStep (w ∘ σ)) γ γ') :
    Relation.ReflTransGen (IsFamilyStep w) γ γ' := by
  have hback : ∀ {c : Fin n → Circle → S}, IsPointedFamily (w ∘ σ) c → IsPointedFamily w c :=
    fun hc => by simpa [Function.comp_assoc] using hc.comp_equiv σ.symm
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.tail ⟨hback hab.1, hback hab.2.1, ?_⟩
    simpa only [σ.surjective.range_comp] using hab.2.2

/-- The end of a chain of steps from a pointed family is one. -/
theorem IsPointedFamily.of_steps {w : Fin k → S} {γ γ' : Fin n → Circle → S}
    (h : IsPointedFamily w γ) (hs : Relation.ReflTransGen (IsFamilyStep w) γ γ') :
    IsPointedFamily w γ' := by
  cases hs with
  | refl => exact h
  | tail _ hlast => exact hlast.2.1

/-- The basepoints of a diagram have disjoint open neighbourhoods off all circles, with a disc
round the basepoint in each. -/
theorem exists_separated_discs (D : PointedDiagram) :
    ∃ (U : Fin D.k → Set D.Surface) (ψ : Fin D.k → ℂ → D.Surface) (O : Fin D.k → Set ℂ),
      (∀ l, IsOpen (U l) ∧ D.w l ∈ U l) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ l l', D.w l' ∈ U l → l' = l) ∧
      (∀ l i, Disjoint (range (D.lower i)) (U l) ∧ Disjoint (range (D.upper i)) (U l)) ∧
      ∀ l, BP.IsDisc (ψ l) (O l) ∧ closedBall (0 : ℂ) 2 ⊆ O l ∧ ψ l 0 = D.w l ∧
        ψ l '' closedBall 0 2 ⊆ U l := by
  obtain ⟨V, hV, hVdis⟩ := (finite_range D.w).t2_separation
  set C : Set D.Surface := (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed)
  set U : Fin D.k → Set D.Surface := fun l => V (D.w l) \ C with hU
  have hUo : ∀ l, IsOpen (U l) ∧ D.w l ∈ U l := fun l =>
    ⟨(hV (D.w l)).2.sdiff hC, (hV (D.w l)).1, D.w_notMem l⟩
  have hUd : Pairwise fun i j => Disjoint (U i) (U j) := fun i j hij =>
    (hVdis (mem_range_self i) (mem_range_self j) (D.w_injective.ne hij)).mono sdiff_subset
      sdiff_subset
  choose ψ O hψ hO h0 hsub using fun l =>
    BP.exists_disc_within (D.w l) ((hUo l).1.mem_nhds (hUo l).2)
  refine ⟨U, ψ, O, hUo, hUd, fun l l' h => ?_, fun l i => ⟨?_, ?_⟩,
    fun l => ⟨hψ l, hO l, h0 l, hsub l⟩⟩
  · by_contra hne
    exact disjoint_left.1 (hUd hne) (hUo l').2 h
  · exact disjoint_left.2 fun x hx hxU => hxU.2 (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
  · exact disjoint_left.2 fun x hx hxU => hxU.2 (Or.inr (mem_iUnion.2 ⟨i, hx⟩))

end FloerAnalysis.INV

end
