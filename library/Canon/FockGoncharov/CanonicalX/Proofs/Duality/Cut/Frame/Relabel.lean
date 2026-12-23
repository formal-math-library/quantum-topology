import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Nested

/-!
# Frames with renamed edges

A renaming of the edges and of their ends carries bands, fixed components, trees and classes of a
frame to those of a frame of the renamed graph.

## Main definitions

* `Tree.map`: the renamed tree.

## Main results

* `IsFrame.map`: the frame with renamed edges.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- The renamed tree. -/
def Tree.map (f : E × Bool → E × Bool) (c : Tree E) : Tree E :=
  ⟨f c.root, c.left.map f, c.right.map f⟩

variable [DecidableEq E] {N N' : (E → ℤ) → Prop} {C : Set E}

omit [DecidableEq E] in
/-- The bands of the graph with renamed edges. -/
theorem isBands_map (hb : IsBands Γ L) {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E}
    (hρ : ∀ x, (ρ x).1 = σ x.1) :
    IsBands (Γ.conj ρ) (L.map fun p => (σ p.1, σ p.2)) := by
  refine ⟨List.pairwise_map.2 (hb.1.imp fun h => ?_), fun q hq => ?_⟩
  · simpa using h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have fst : ∀ x : E × Bool, (ρ.symm x).1 = σ.symm x.1 := fun x => by
    have := hρ (ρ.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]
  refine ⟨fun hl => (hb.2 p hp).not_isLoop ?_, fun i => ?_⟩
  · have hx : ρ.symm (σ p.2, false) = (p.2, (ρ.symm (σ p.2, false)).2) :=
      Prod.ext (by simp [fst]) rfl
    generalize (ρ.symm (σ p.2, false)).2 = b at hx
    have hx' : ρ (p.2, b) = (σ p.2, false) := by rw [← hx, Equiv.apply_symm_apply]
    have hl' := (Reversal.isLoop_iff_rot (Γ.conj ρ) ((σ p.2, false) : E × Bool)).1 hl
    rw [← hx', ← Branch.relabel_otherEnd hρ, conj_rot, conj_rot] at hl'
    exact (Reversal.isLoop_iff_rot Γ ((p.2, b) : E × Bool)).2
      (hl'.imp (fun e => ρ.injective e) fun e => ρ.injective e)
  · rw [← Equiv.apply_symm_apply ρ (σ p.2, i), conj_rot, hρ]
    have h2 : (ρ.symm (σ p.2, i)) = (p.2, (ρ.symm (σ p.2, i)).2) := Prod.ext (by simp [fst]) rfl
    rw [h2, (hb.2 p hp).rot_fst]

/-- The fixed components of the graph with renamed edges. -/
theorem FixedComponent.map (hC : FixedComponent Γ L N C) {ρ : Equiv.Perm (E × Bool)}
    {σ : Equiv.Perm E} (hρ : ∀ x, (ρ x).1 = σ x.1)
    (hN : ∀ v, N v → N' fun e => v (σ.symm e)) :
    FixedComponent (Γ.conj ρ) (L.map fun p => (σ p.1, σ p.2)) N' (σ '' C) := by
  have off : ∀ {e : E}, IsOffBands L e → IsOffBands (L.map fun p => (σ p.1, σ p.2)) (σ e) := by
    intro e he q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    simpa using he p hp
  have one : ∀ {y : E × Bool}, N (Pi.single y.1 1) → N' (Pi.single (ρ y).1 1) := fun h => by
    rw [hρ, single_apply_symm]
    exact hN _ h
  have ho := fun x => Branch.relabel_otherEnd hρ x
  cases hC with
  | @hole d y a b g hd hy ht hLt ht' hℓ hD =>
    have hLt' : ((ρ b).1, (ρ a).1) ∈ L.map fun p => (σ p.1, σ p.2) :=
      List.mem_map.2 ⟨_, hLt, by simp [hρ]⟩
    have hD' : N' ((2 : ℤ) • Pi.single (ρ d).1 1 + bandClass (ρ b).1 (ρ a).1) := by
      simp only [bandClass, hρ, single_apply_symm]
      exact hN _ hD
    have := FixedComponent.hole (hρ d ▸ off hd) (hρ y ▸ off hy) (ht.map hρ) hLt'
      (ho d ▸ ht'.map hρ) (one hℓ) hD'
    simpa [Set.image_insert_eq, hρ] using this
  | @pants d y y' hd hy hy' ht ht' hℓ hℓ' hD =>
    have hD' : N' ((2 : ℤ) • Pi.single (ρ d).1 1 + Pi.single (ρ y).1 1 +
        Pi.single (ρ y').1 1) := by
      simp only [hρ, single_apply_symm]
      exact hN _ hD
    have := FixedComponent.pants (hρ d ▸ off hd) (hρ y ▸ off hy) (hρ y' ▸ off hy') (ht.map hρ)
      (ho d ▸ ht'.map hρ) (one hℓ) (one hℓ') hD'
    simpa [Set.image_insert_eq, hρ] using this

namespace IsFrame

variable {T : List (Tree E)}

/-- **The frame with renamed edges.** -/
theorem map (hF : IsFrame Γ L T N) {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E}
    (hρ : ∀ x, (ρ x).1 = σ x.1) (hN : ∀ v, N v → N' fun e => v (σ.symm e)) :
    IsFrame (Γ.conj ρ) (L.map fun p => (σ p.1, σ p.2)) (T.map (Tree.map ρ)) N' ∧
      parts (T.map (Tree.map ρ)) = (parts T).map (fun p => (ρ p.1, p.2.map ρ)) ∧
      ∀ z ∈ classes L T, (fun e => z (σ.symm e)) ∈
        classes (L.map fun p => (σ p.1, σ p.2)) (T.map (Tree.map ρ)) := by
  have ho := fun x => Branch.relabel_otherEnd hρ x
  have off : ∀ {e : E}, IsOffBands L e → IsOffBands (L.map fun p => (σ p.1, σ p.2)) (σ e) := by
    intro e he q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    simpa using he p hp
  have hparts : parts (T.map (Tree.map ρ)) = (parts T).map fun p => (ρ p.1, p.2.map ρ) := by
    simp [parts, List.flatMap_map, List.map_flatMap, Tree.parts, Tree.map, ← ho,
      Branch.parts_map]
  have hedges : ∀ c : Tree E, (c.map ρ).edges = c.edges.map σ := fun c => by
    simp [Tree.edges, Tree.map, hρ, Branch.stems_map hρ]
  have htree : ∀ c' ∈ T.map (Tree.map ρ), IsOffBands (L.map fun p => (σ p.1, σ p.2)) c'.root.1 ∧
      c'.left.Hangs (Γ.conj ρ) c'.root ∧ c'.right.Hangs (Γ.conj ρ) (otherEnd c'.root) ∧
      c'.left.OnBands (L.map fun p => (σ p.1, σ p.2)) ∧
      c'.right.OnBands (L.map fun p => (σ p.1, σ p.2)) ∧ N' c'.outer := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hF.tree c hc
    refine ⟨by simpa [Tree.map, hρ] using off a1, a2.map hρ, ?_, a4.map hρ, a5.map hρ, ?_⟩
    · simpa [Tree.map, ← ho] using a3.map hρ
    · have : (c.map ρ).outer = fun e => c.outer (σ.symm e) := by
        funext e
        simp [Tree.outer, Tree.map, hρ, Branch.vec_map hρ, single_apply_symm]
      rw [this]
      exact hN _ a6
  have hnodup : ((T.map (Tree.map ρ)).flatMap Tree.edges).Nodup := by
    simpa [List.flatMap_map, hedges, ← List.map_flatMap] using hF.nodup.map σ.injective
  refine ⟨⟨isBands_map hF.bands hρ, htree, hnodup, fun e he => ?_, fun C hC c hc e he => ?_⟩,
    hparts, fun z hz => ?_⟩
  · have hoff : IsOffBands L (σ.symm e) := fun p hp => by
      obtain ⟨h1, h2⟩ := he _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      exact ⟨fun h => h1 (by rw [← h, Equiv.apply_symm_apply]),
        fun h => h2 (by rw [← h, Equiv.apply_symm_apply])⟩
    rcases hF.cover _ hoff with ⟨c, hc, hec⟩ | ⟨C, hC, heC⟩
    · exact Or.inl ⟨c.map ρ, List.mem_map.2 ⟨c, hc, rfl⟩, by
        rw [hedges]; exact List.mem_map.2 ⟨_, hec, σ.apply_symm_apply e⟩⟩
    · exact Or.inr ⟨_, hC.map hρ hN, ⟨_, heC, σ.apply_symm_apply e⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := htree c hc
    exact fixedComponent_apart h1 h2 h3 h4 h5 (nodup_edges_of_mem hnodup hc) hC he
  · rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      refine List.mem_append_left _ (List.mem_map.2 ⟨(ρ p.1, p.2.map ρ), ?_, Branch.vec_map hρ⟩)
      rw [hparts]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩)
      simp only [bandClass, single_apply_symm]
      rfl

end IsFrame

end ConjectureProofs.FGDuality.Cut
