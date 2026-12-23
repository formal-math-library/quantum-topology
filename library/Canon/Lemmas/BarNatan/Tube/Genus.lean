/-
The abstract cobordism that describes a surface with a tube.
-/
import Canon.Lemmas.BarNatan.Reading.Genus
import Canon.Lemmas.BarNatan.Tube.Basic

/-!
# Surfaces in the cylinder with a tube

## Main results

* `BarNatan.IsTube.exists_eq_ofComponents`: a tube joins two components of the abstract cobordism
  that describes a surface.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology RealAlgebraic

namespace BarNatan

open Classical Cobordism Reading
open CylinderCobordism (solidCylinder)
open Underlying (component subset_component eq_component eq_of_mem_pieces)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C C' L₀ L₁ : Set (ℂ × ℝ)}
  {O O' : BarNatan.Smoothing k} {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ} {X : Cobordism O O'}

/-- **The effect of a tube** on the abstract cobordism that describes a surface in the cylinder: the
components `L₀` and `L₁` of its two ends are joined. -/
theorem IsTube.exists_eq_ofComponents {φ : ℂ × ℝ → ℂ × ℝ} (h : IsTube φ C C')
    (hφ : φ '' solidCylinder ⊆ ball 0 1 ×ˢ Ioo 0 1) (hS : IsReading b S O l)
    (hS' : IsReading b S' O' l') (hC : IsSurface b S S' C) (hC' : IsSurface b S S' C')
    (hr : ∀ P ⊆ C, IsClosed P → IsClosed (C \ P) → IsNbhdRetract P)
    (hr' : ∀ P ⊆ C', IsClosed P → IsClosed (C' \ P) → IsNbhdRetract P)
    {P : Finset (Set (ℂ × ℝ))} (hP : (P : Set (Set (ℂ × ℝ))) = pieces C) (hL₀ : L₀ ∈ P)
    (hL₁ : L₁ ∈ P) (h0 : φ '' (closedBall 0 1 ×ˢ {0}) ⊆ L₀)
    (h1 : φ '' (closedBall 0 1 ×ˢ {1}) ⊆ L₁) (hX : IsUnderlying b l l' C' X)
    (hf : ∀ i, component C (edge b l l' (Sum.inl i)) =
      component C (edge b l l' (Sum.inl (O.pair i))))
    (hf' : ∀ i, component C (edge b l l' (Sum.inl i)) =
      component C (edge b l l' (Sum.inl (O'.pair i)))) :
    ∃ Q K, IsJoined genusOf P L₀ L₁ Q K ∧ X = ofComponents genusOf Q
      (fun x => joinedLabel L₀ L₁ K (component C (edge b l l' x)))
      (fun i => congrArg _ (hf i)) fun i => congrArg _ (hf' i) := by
  have := hC.locallyConnectedSpace
  have := hC'.locallyConnectedSpace
  rw [← Finset.mem_coe, hP] at hL₀ hL₁
  obtain ⟨K, hK, L, hL, L', hL', h2, h3, hPK, hKL, hχ⟩ :=
    h.exists_pieces hC.isCompact hC'.isCompact hr hr'
  have hne : ∀ t : ℝ, (φ '' (closedBall 0 1 ×ˢ {t})).Nonempty := fun t =>
    ((nonempty_closedBall.2 zero_le_one).prod (singleton_nonempty t)).image φ
  obtain rfl : L = L₀ := eq_of_mem_pieces hL hL₀ (h2 (hne 0).some_mem) (h0 (hne 0).some_mem)
  obtain rfl : L' = L₁ := eq_of_mem_pieces hL' hL₁ (h3 (hne 1).some_mem) (h1 (hne 1).some_mem)
  set Q := (finite_pieces hC'.isCompact).toFinset
  have hQ : (Q : Set (Set (ℂ × ℝ))) = pieces C' := Finite.coe_toFinset _
  have hedge : ∀ x, ∀ p ∈ edge b l l' x, p ∉ φ '' solidCylinder := fun x p hp hp' => by
    have h2 := hφ hp'
    rcases x with i | a | a
    · have h3 := mem_ball_zero_iff.1 h2.1
      rw [show p.1 = b i from hp.1, (hS.mem i).2] at h3
      exact lt_irrefl _ h3
    · exact h2.2.2.ne hp.2
    · exact h2.2.1.ne' hp.2
  have hsub := edge_subset hS hS' hC
  have hsub' := edge_subset hS hS' hC'
  have hcomp : ∀ x, component C' (edge b l l' x) =
      joinedLabel L L' K (component C (edge b l l' x)) := fun x => by
    obtain ⟨p, hp⟩ := (isConnected_edge hS hS' x).nonempty
    have hpx := subset_component (hsub x) hp
    unfold joinedLabel
    split_ifs with hx
    · have hpL : p ∈ (L ∪ L') \ φ '' solidCylinder :=
        ⟨hx.imp (fun h => h.subset hpx) fun h => h.subset hpx, hedge x p hp⟩
      exact (eq_component (isConnected_edge hS hS' x) (hsub' x) hK hp (hKL.symm.subset hpL).1).symm
    · have h2 : component C (edge b l l' x) ∈ pieces C' \ {K} :=
        hPK ▸ ⟨component_edge_mem_pieces hS hS' hC x, hx⟩
      exact (eq_component (isConnected_edge hS hS' x) (hsub' x) h2.1 hp hpx).symm
  refine ⟨Q, K, ⟨Finset.mem_coe.1 (hQ ▸ hK), ?_, ?_⟩, ?_⟩
  · rw [← Finset.coe_inj, Finset.coe_erase, Finset.coe_sdiff, hQ, hP, hPK, Finset.coe_pair]
  · have hb : border K = border L ∪ border L' := by
      have h2 := congrArg (· \ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) hKL
      simp only [Set.sdiff_sdiff, union_eq_self_of_subset_left hφ] at h2
      rw [border, h2, union_sdiff_distrib, border, border]
    have e1 := eulerCharacteristic_eq_genusOf hC' hK
    have e2 := eulerCharacteristic_eq_genusOf hC hL
    have e3 := eulerCharacteristic_eq_genusOf hC hL'
    split_ifs with hne
    · subst hne
      rw [union_self] at hb hχ
      rw [hb] at e1
      omega
    have hd : Disjoint L L' := disjoint_left.2 fun p hp hp' => hne (eq_of_mem_pieces hL hL' hp hp')
    have hcl : ∀ {L}, L ∈ pieces C → IsClosed L := isClosed_of_mem_pieces hC.isCompact.isClosed
    have hbcl : ∀ {L}, L ∈ pieces C → IsClosed (border L) := fun hL =>
      (hcl hL).sdiff (isOpen_ball.prod isOpen_Ioo)
    have hcp : ∀ {L}, L ∈ pieces C → IsCompact L := fun hL =>
      hC.isCompact.of_isClosed_subset (hcl hL) (subset_of_mem_pieces hL)
    have hbd : Disjoint (border L) (border L') := hd.mono sdiff_subset sdiff_subset
    rw [hb, pieces_union (hbcl hL) (hbcl hL') hbd, ncard_union_eq (disjoint_pieces hbd)
      (finite_pieces_border hS hS' hC hL) (finite_pieces_border hS hS' hC hL')] at e1
    have e4 := (Underlying.eulerCharacteristic_biUnion (s := {L, L'}) (K := id)
      (by simpa using ⟨hcp hL, hcp hL'⟩) (by
        simpa [Set.PairwiseDisjoint, Set.pairwise_insert] using fun _ => ⟨hd, hd.symm⟩)
      (by simpa using ⟨hC.isHomologyFinite _ hL, hC.isHomologyFinite _ hL'⟩)).2
    rw [Finset.sum_pair hne, Finset.set_biUnion_insert, Finset.set_biUnion_singleton] at e4
    simp only [id] at e4
    push_cast at e1
    omega
  · rw [hX.eq_ofComponents hS hS' hC' hQ]
    congr 1
    exact funext hcomp

end BarNatan
