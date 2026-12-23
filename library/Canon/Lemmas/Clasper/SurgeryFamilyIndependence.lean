/-
Simultaneous surgery on disjoint graph claspers does not depend on the systems of solid tori.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryIndependence

/-!
# Simultaneous surgery on a family of disjoint graph claspers

Let every member of a finite family of graph claspers have two systems of solid tori, the
neighbourhoods of distinct members being disjoint in each of the two families.  Inside the
intersection of the two neighbourhoods of a member there is a third system.  The first systems are
moved to the third ones by pushes with disjoint supports, so all members are moved at once, and
likewise for the second systems; hence surgery on all members at once has the same results for
both families.

## Main results

* `Clasper.GraphClasper.IsSurgeryTube.exists_isSurgeryTube_subset`: a system of solid tori inside
  a given neighbourhood of the clasper.
* `Clasper.GraphClasper.exists_isTubeSurgery_family`: moving a family of systems at once.
* `Clasper.GraphClasper.diffeomorphic_of_isTubeSurgery_family`: independence of both families.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.GraphClasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {N' : Type*}
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oN' : Manifold.Orientation (𝓡 3) N'} {γ : Set M}

omit [T2Space M] in
/-- A graph clasper has a system of solid tori inside every open set that contains its surface,
and inside the neighbourhood of any given system. -/
theorem IsSurgeryTube.exists_isSurgeryTube_subset {G : GraphClasper oM γ} {U O : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube U κ) (hO : IsOpen O)
    (hsub : G.carrier ⊆ O) :
    ∃ (U' : Set M) (κ' : Fin G.numEdges × Bool → ℝ × ℂ → M),
      G.IsSurgeryTube U' κ' ∧ U' ⊆ O ∩ U := by
  obtain ⟨ends, twist, χ, hA, rfl, -⟩ := h
  obtain ⟨χ', hA', hχ'⟩ := hA.exists_isAtlas_subset hO hsub
  refine ⟨⋃ c, χ' c '' chartDomain c, fun z p =>
      χ' (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p)),
    ⟨ends, twist, χ', hA', rfl, fun x t w _ => by simp only [Equiv.symm_apply_apply]⟩,
    iUnion_subset fun c => ?_⟩
  exact (hχ' c).trans (inter_subset_inter_right O (subset_iUnion (fun c => χ c '' chartDomain c) c))

variable {ι : Type*} [Finite ι] {G : ι → GraphClasper oM γ} {U U' : ι → Set M}
  {κ κ' : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M}

/-- A result of surgery along disjoint systems of solid tori of a family of graph claspers is one
of surgery along a family which agrees on the solid tori `‖w‖ ≤ 1` with given systems inside the
neighbourhoods of the first ones. -/
theorem exists_isTubeSurgery_family (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hκ' : ∀ i, (G i).IsSurgeryTube (U' i) (κ' i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hsub : ∀ i, U' i ⊆ U i)
    (h : IsTubeSurgery oM (fun p : Σ i, Fin (G i).numEdges × Bool => κ p.1 p.2) oN) :
    ∃ μ : (Σ i, Fin (G i).numEdges × Bool) → ℝ × ℂ → M,
      (∀ p t (w : ℂ), ‖w‖ ≤ 1 → μ p (t, w) = κ' p.1 p.2 (t, w)) ∧ IsTubeSurgery oM μ oN := by
  choose Φ e S hΦ hval using fun i => (hκ i).exists_push (hκ' i)
  obtain ⟨Ψ, hΨ, hΨU, -⟩ := Manifold.exists_isPush_pieces (S := U)
    (fun i => (hΦ i).mono (union_subset subset_rfl (hsub i))) hd
  have h1 := (h.map_turn Ψ hΨ.preserves fun p => S p.1 p.2).reindex
    (Equiv.sigmaCongrRight fun i => (e i).symm)
  refine ⟨_, fun p t w hw => ?_, h1⟩
  obtain ⟨i, z⟩ := p
  set z' := (e i).symm z with hz'
  show Ψ (κ i z' (turn (S i z') (t, w))) = κ' i z (t, w)
  have hw' : ‖(turn (S i z') (t, w)).2‖ ≤ 1 := by rw [norm_turn_snd]; exact hw
  rw [hΨU i _ ((hκ i).apply_mem z' _ hw'), hval i z' _ _ hw', Prod.mk.eta, turn_turn, hz',
    Equiv.apply_symm_apply]

/-- **Independence of the systems of solid tori for simultaneous surgery.**  Surgeries on all
members of a finite family of graph claspers, along two families of systems of solid tori, each
in pairwise disjoint neighbourhoods, give diffeomorphic oriented manifolds. -/
theorem diffeomorphic_of_isTubeSurgery_family (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hκ' : ∀ i, (G i).IsSurgeryTube (U' i) (κ' i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hd' : Pairwise fun i j => Disjoint (U' i) (U' j))
    (h : IsTubeSurgery oM (fun p : Σ i, Fin (G i).numEdges × Bool => κ p.1 p.2) oN)
    (h' : IsTubeSurgery oM (fun p : Σ i, Fin (G i).numEdges × Bool => κ' p.1 p.2) oN') :
    oN.Diffeomorphic oN' := by
  choose V ν hν hV using fun i => (hκ i).exists_isSurgeryTube_subset (O := U' i) (hκ' i).isOpen
    (hκ' i).carrier_subset_tube
  obtain ⟨μ, hμ, hμS⟩ := exists_isTubeSurgery_family hκ hν hd
    (fun i => (hV i).trans inter_subset_right) h
  obtain ⟨μ', hμ', hμS'⟩ := exists_isTubeSurgery_family hκ' hν hd'
    (fun i => (hV i).trans inter_subset_left) h'
  exact hμS.diffeomorphic_of_eqOn hμS' fun p t w hw =>
    (hμ p t w hw.le).trans (hμ' p t w hw.le).symm

end Clasper.GraphClasper
