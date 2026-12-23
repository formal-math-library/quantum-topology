/-
The union of a finite family of disjoint graph claspers.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.GraphTransport

/-!
# The union of a finite family of graph claspers

Graph claspers with systems of solid tori in disjoint neighbourhoods are the parts of one graph
clasper, and the solid tori together are a system of solid tori of it.

## Main results

* `Clasper.GraphClasper.exists_familyUnion`: the union.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **The union of a finite family of graph claspers** whose systems of solid tori lie in disjoint
neighbourhoods, with the solid tori together. -/
theorem exists_familyUnion {m : ℕ} (G : Fin m → GraphClasper o γ) {U : Fin m → Set M}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M} (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ (F : GraphClasper o γ) (ν : Fin F.numEdges × Bool → ℝ × ℂ → M)
      (e : (Σ i, Fin (G i).numEdges) → Fin F.numEdges), F.IsSurgeryTube (⋃ i, U i) ν ∧
        F.carrier = ⋃ i, (G i).carrier ∧ Function.Bijective e ∧
        (∀ x b, ν (e x, b) = κ x.1 (x.2, b)) ∧ (∀ x, F.edge (e x) = (G x.1).edge x.2) ∧
        F.numDiskLeaves = ∑ i, (G i).numDiskLeaves ∧ F.numNodes = ∑ i, (G i).numNodes ∧
        ∀ i v, ∃ w, F.node w = (G i).node v := by
  induction m with
  | zero =>
    obtain ⟨ends, twist, χ, hχ⟩ := (empty o γ).exists_atlas'
    have : IsEmpty (Fin (empty o γ).numLeaves ⊕ Fin (empty o γ).numDiskLeaves ⊕
      Fin (empty o γ).numNodes) := inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))
    refine ⟨empty o γ, fun x => x.1.elim0, fun x => x.1.elim0, ⟨ends, twist, χ, hχ, ?_, fun x =>
      (ends x).1.elim0⟩, ?_, ⟨fun x => x.1.elim0, fun x => x.elim0⟩, fun x => x.1.elim0,
      fun x => x.1.elim0, rfl, rfl, fun i => i.elim0⟩
    · rw [iUnion_of_empty, iUnion_of_empty]
    · rw [carrier_empty, iUnion_of_empty]
  | succ m ih =>
    obtain ⟨F, ν, e, hν, hF, he, hνe, hFe, hd, hn, hnode⟩ := ih (fun i => G i.succ)
      (U := fun i => U i.succ) (κ := fun i => κ i.succ) (fun i => hκ i.succ)
      fun i j hij => hU (Fin.succ_injective m |>.ne hij)
    have hdis : Disjoint (U 0) (⋃ i : Fin m, U i.succ) :=
      disjoint_iUnion_right.2 fun i => hU (Fin.succ_ne_zero i).symm
    have h : ∃ (N₁ : Set M) (κ₁ : Fin (G 0).numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
        (κ₂ : Fin F.numEdges × Bool → ℝ × ℂ → M),
        (G 0).IsSurgeryTube N₁ κ₁ ∧ F.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂ :=
      ⟨U 0, κ 0, _, ν, hκ 0, hν, hdis⟩
    let f (i : Fin (m + 1)) : Fin (G i).numEdges → Fin ((G 0).sum F h).numEdges :=
      Fin.cases (motive := fun i => Fin (G i).numEdges → Fin ((G 0).sum F h).numEdges)
        (Fin.castAdd _) (fun i a => Fin.natAdd _ (e ⟨i, a⟩)) i
    have hun (V : Fin (m + 1) → Set M) : ⋃ i, V i = V 0 ∪ ⋃ i : Fin m, V i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    refine ⟨(G 0).sum F h, sumTube (κ 0) ν, fun x => f x.1 x.2, ?_, ?_, ⟨?_, fun b => ?_⟩, ?_, ?_,
      (congrArg (_ + ·) hd).trans (Fin.sum_univ_succ fun i => (G i).numDiskLeaves).symm,
      (congrArg (_ + ·) hn).trans (Fin.sum_univ_succ fun i => (G i).numNodes).symm, fun i => ?_⟩
    · rw [hun]
      exact (hκ 0).sum h hν hdis
    · rw [hun, carrier_sum, hF]
    · rintro ⟨i, a⟩ ⟨j, b⟩ hab
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          obtain rfl := Fin.castAdd_injective _ _ hab
          rfl
        | succ j => exact absurd hab (castAdd_ne_natAdd a _)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hab.symm (castAdd_ne_natAdd b _)
        | succ j =>
          have h : (⟨i, a⟩ : Σ i : Fin m, Fin (G i.succ).numEdges) = ⟨j, b⟩ :=
            he.1 (Fin.natAdd_injective _ _ hab)
          exact congrArg (fun x : Σ i : Fin m, Fin (G i.succ).numEdges =>
            (⟨x.1.succ, x.2⟩ : Σ i, Fin (G i).numEdges)) h
    · induction b using Fin.addCases with
      | left a => exact ⟨⟨0, a⟩, rfl⟩
      | right b =>
        obtain ⟨x, rfl⟩ := he.2 b
        exact ⟨⟨x.1.succ, x.2⟩, rfl⟩
    · rintro ⟨i, a⟩ b
      induction i using Fin.cases with
      | zero => exact sumTube_castAdd (κ 0) ν a b
      | succ i => exact (sumTube_natAdd (κ 0) ν _ b).trans (hνe ⟨i, a⟩ b)
    · rintro ⟨i, a⟩
      induction i using Fin.cases with
      | zero => exact Fin.append_left _ _ a
      | succ i => exact (Fin.append_right _ _ _).trans (hFe ⟨i, a⟩)
    · induction i using Fin.cases with
      | zero => exact fun v => ⟨Fin.castAdd _ v, Fin.append_left _ _ v⟩
      | succ i => exact fun v => (hnode i v).imp' (Fin.natAdd _) fun w hw =>
          (Fin.append_right _ _ w).trans hw

end Clasper.GraphClasper

end
