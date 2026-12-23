/-
Disjoint null claspers form one null clasper.
-/
import Canon.Lemmas.FurtherTheory.NullMove.OneByOne
import Canon.Lemmas.FurtherNotions.NullClaspers.Cores

/-!
# The union of disjoint null claspers

Null claspers for a knot need not be connected.  Simultaneous surgery on some null claspers in
disjoint neighbourhoods is surgery on one null clasper, their union.

## Main results

* `StatementNotions.NullType.isNullClasper_sum`: the union of two null claspers.
* `StatementNotions.NullType.exists_union`: simultaneous surgery is surgery on one null clasper.
* `StatementNotions.NullType.isNullSurgeryResult_empty_congr`: surgery on no clasper does not depend
  on the family.
-/

open Set Clasper FurtherNotions.NullClaspers
open FurtherTheory.NullMove (exists_equiv_sigma_insert)
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) N 1}

/-- The union of two null claspers in disjoint neighbourhoods is a null clasper. -/
theorem isNullClasper_sum {G₁ G₂ : GraphClasper o K.carrier} (h₁ : G₁.IsNullClasper K)
    (h₂ : G₂.IsNullClasper K) {U₁ U₂ : Set M} {κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M}
    {κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M} (hκ₁ : G₁.IsSurgeryTube U₁ κ₁)
    (hκ₂ : G₂.IsSurgeryTube U₂ κ₂) (hd : Disjoint U₁ U₂) :
    (G₁.sum G₂ ⟨U₁, κ₁, U₂, κ₂, hκ₁, hκ₂, hd⟩).IsNullClasper K := by
  set h := (⟨U₁, κ₁, U₂, κ₂, hκ₁, hκ₂, hd⟩ : ∃ (N₁ : Set M)
    (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
    (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
    G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)
  have hc : (G₁.sum G₂ h).carrier = G₁.carrier ∪ G₂.carrier := GraphClasper.carrier_sum h
  have ha : (G₁.sum G₂ h).IsAllowable := by
    refine ⟨congrArg₂ (· + ·) h₁.1.1 h₂.1.1, fun x hx => ?_⟩
    rw [hc] at hx ⊢
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := h₁.1.2 x hx
      exact ⟨Fin.castAdd _ i, (Fin.append_left G₁.node G₂.node i).trans_subset
        (hi.trans (connectedComponentIn_mono x subset_union_left))⟩
    · obtain ⟨i, hi⟩ := h₂.1.2 x hx
      exact ⟨Fin.natAdd _ i, (Fin.append_right G₁.node G₂.node i).trans_subset
        (hi.trans (connectedComponentIn_mono x subset_union_right))⟩
  have hn : 0 < (G₁.sum G₂ h).numNodes := Nat.add_pos_left h₁.2.1 _
  refine (isNullClasper_iff_core ha hn (hκ₁.sum h hκ₂ hd)).2 fun x c hc => ?_
  obtain ⟨x, rfl⟩ := edgeSplit.symm.surjective x
  rcases x with x | x
  · exact (isNullClasper_iff_core h₁.1 h₁.2.1 hκ₁).1 h₁ x c fun z => (hc z).trans (by
      show Sum.elim κ₁ κ₂ (edgeSplit (edgeSplit.symm (Sum.inl x))) _ = _
      rw [Equiv.apply_symm_apply]
      rfl)
  · exact (isNullClasper_iff_core h₂.1 h₂.2.1 hκ₂).1 h₂ x c fun z => (hc z).trans (by
      show Sum.elim κ₁ κ₂ (edgeSplit (edgeSplit.symm (Sum.inr x))) _ = _
      rw [Equiv.apply_symm_apply]
      rfl)

/-- **Simultaneous surgery on null claspers is surgery on one null clasper**, their union. -/
theorem exists_union {m : ℕ} {G : Fin m → GraphClasper o K.carrier}
    (hG : ∀ i, (G i).IsNullClasper K) {I : Finset (Fin m)} (hI : I.Nonempty)
    (h : IsNullSurgeryResult K G I oN K') :
    ∃ C : GraphClasper o K.carrier, C.IsNullClasper K ∧
      IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K' := by
  obtain ⟨U, κ, f, ν, K₁, hU, hd, hF, hK₁, hiso⟩ := h
  have key : ∀ J : Finset (Fin m), J.Nonempty → J ⊆ I → ∃ (C : GraphClasper o K.carrier)
      (θ : Fin C.numEdges × Bool → ℝ × ℂ → M)
      (e : Fin C.numEdges × Bool ≃ Σ i : J, Fin (G i).numEdges × Bool), C.IsNullClasper K ∧
        C.IsSurgeryTube (⋃ i ∈ J, U i) θ ∧ ∀ x, θ x = κ (e x).1 (e x).2 := by
    intro J hJ
    induction hJ using Finset.Nonempty.cons_induction with
    | singleton i =>
      intro hi
      let _ : Unique ↥({i} : Finset (Fin m)) :=
        ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
      refine ⟨G i, κ i, (Equiv.uniqueSigma fun j : ↥({i} : Finset (Fin m)) =>
        Fin (G j).numEdges × Bool).symm, hG i, ?_, fun x => rfl⟩
      rw [Finset.set_biUnion_singleton]
      exact (hU i (hi (Finset.mem_singleton_self i))).1
    | cons j J hj hJ ih =>
      intro hi
      obtain ⟨C, θ, e, hC, hθ, he⟩ := ih ((Finset.subset_cons hj).trans hi)
      have hjI := hi (Finset.mem_cons_self j J)
      have hdj : Disjoint (⋃ i ∈ J, U i) (U j) := disjoint_iUnion₂_left.2 fun i hiJ =>
        hd (hi (Finset.mem_cons_of_mem hiJ)) hjI (ne_of_mem_of_not_mem hiJ hj)
      obtain ⟨b, hb₁, hb₂⟩ :=
        exists_equiv_sigma_insert (β := fun i => Fin (G i).numEdges × Bool) hj
      rw [Finset.cons_eq_insert]
      refine ⟨C.sum (G j) ⟨_, _, _, _, hθ, (hU j hjI).1, hdj⟩, sumTube θ (κ j),
        edgeSplit.trans ((e.sumCongr (Equiv.refl _)).trans b.symm),
        isNullClasper_sum hC (hG j) hθ (hU j hjI).1 hdj, ?_, fun x => ?_⟩
      · rw [Finset.set_biUnion_insert, union_comm]
        exact hθ.sum _ (hU j hjI).1 hdj
      · obtain ⟨x, rfl⟩ := edgeSplit.symm.surjective x
        show Sum.elim θ (κ j) (edgeSplit (edgeSplit.symm x)) =
          κ (b.symm (e.sumCongr (Equiv.refl _) (edgeSplit (edgeSplit.symm x)))).1
            (b.symm (e.sumCongr (Equiv.refl _) (edgeSplit (edgeSplit.symm x)))).2
        rw [Equiv.apply_symm_apply]
        rcases x with x | x
        · show θ x = κ (b.symm (Sum.inl (e x))).1 (b.symm (Sum.inl (e x))).2
          rw [hb₁, he]
        · show κ j x = κ (b.symm (Sum.inr x)).1 (b.symm (Sum.inr x)).2
          rw [hb₂]
  obtain ⟨C, θ, e, hC, hθ, he⟩ := key I hI subset_rfl
  let E : (Σ _ : ↥(Finset.univ : Finset (Fin 1)), Fin C.numEdges × Bool) ≃
      Σ i : I, Fin (G i).numEdges × Bool :=
    { toFun := fun x => e x.2
      invFun := fun y => ⟨⟨0, Finset.mem_univ 0⟩, e.symm y⟩
      left_inv := fun ⟨⟨i, hi⟩, x⟩ => by
        obtain rfl := Subsingleton.elim i 0
        simp
      right_inv := fun y => by simp }
  have hE : (fun x => κ (E x).1 (E x).2) = fun x => θ x.2 := funext fun x => (he x.2).symm
  refine ⟨C, hC, fun _ => ⋃ i ∈ I, U i, fun _ => θ, f, fun x => ν (E x), K₁, fun _ _ => ⟨hθ,
    fun t ht => ?_⟩, fun i _ j _ hij => absurd (Subsingleton.elim i j) hij, hE ▸ hF.reindex E, hK₁,
    hiso⟩
  obtain ⟨i, hi, ht⟩ := mem_iUnion₂.1 ht
  exact (hU i hi).2 t ht

omit [T2Space M] in
/-- Surgery on no clasper has the same results for all families of claspers. -/
theorem isNullSurgeryResult_empty_congr {m n : ℕ} {G : Fin m → GraphClasper o K.carrier}
    (h : IsNullSurgeryResult K G ∅ oN K') (G' : Fin n → GraphClasper o K.carrier) :
    IsNullSurgeryResult K G' ∅ oN K' := by
  obtain ⟨-, κ, f, ν, K₁, -, -, hF, hK₁, hiso⟩ := h
  have h1 : ∀ {k : ℕ} (H : Fin k → GraphClasper o K.carrier),
      IsEmpty (Σ i : ↥(∅ : Finset (Fin k)), Fin (H i).numEdges × Bool) := fun H =>
    ⟨fun x => Finset.notMem_empty _ x.1.2⟩
  have := h1 G
  have := h1 G'
  refine ⟨fun _ => ∅, fun _ _ _ => K 0 0, f, isEmptyElim, K₁, by simp, by simp, ?_, hK₁, hiso⟩
  convert hF.reindex (Equiv.equivOfIsEmpty (Σ i : ↥(∅ : Finset (Fin n)), Fin (G' i).numEdges × Bool)
    (Σ i : ↥(∅ : Finset (Fin m)), Fin (G i).numEdges × Bool)) using 1

end StatementNotions.NullType

end
