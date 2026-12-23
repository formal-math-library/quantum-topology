import Canon.CobordismLow.Structured.Proofs.Stage.Segal

/-!
# Inner horns in one direction

In a multi-index with a fixed direction `i` the faces which miss a vertex of another direction, a
label, or a vertex of the direction `i` outside a nonempty set of inner vertices are local.

## Main definitions

* `CobordismProgram.Chains.hornIn r k i S`: these faces.

## Main results

* `CobordismProgram.Chains.isLocal_hornIn`: they are local.
-/

open CategoryTheory Simplicial HigherCat
open CobordismLow.Local

namespace CobordismProgram.Chains

variable {N r : ℕ} {k : Fin N → SimplexCategory} {i : Fin N}

/-- The faces which miss a vertex of another direction, a label, or a vertex of the direction
outside `S`. -/
def hornIn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) (S : Finset (Fin ((k i).len + 1))) :
    LowerSet (Face r k) where
  carrier := {G | ¬((∀ x, x ∉ S → x ∈ G.1 i) ∧ (∀ j, j ≠ i → G.1 j = Finset.univ) ∧
    G.2 = Finset.univ)}
  lower' _ _ hle h e := h ⟨fun x hx ↦ hle.1 i (e.1 x hx),
    fun j hj ↦ Finset.univ_subset_iff.1 (e.2.1 j hj ▸ hle.1 j),
    Finset.univ_subset_iff.1 (e.2.2 ▸ hle.2)⟩

/-- Inner horns in one direction are local. -/
theorem isLocal_hornIn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N)
    {S : Finset (Fin ((k i).len + 1))} (hne : S.Nonempty)
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x ≠ Fin.last (k i).len) : IsLocal (part (hornIn r k i S)).ι := by
  classical
  generalize hn : (k i).len + 1 - S.card = n
  induction n using Nat.strong_induction_on generalizing r k with
  | _ n ih =>
    obtain ⟨s, hs⟩ := hne
    have h2 : 2 ≤ (k i).len := by
      have h1 : s.val ≠ 0 := fun h ↦ (hS s hs).1 (Fin.ext h)
      have h2 : s.val ≠ (k i).len := fun h ↦ (hS s hs).2 (Fin.ext h)
      have := s.is_le
      omega
    by_cases hfull : ∀ x, x ≠ 0 → x ≠ Fin.last (k i).len → x ∈ S
    · have e : hornIn r k i S = endBoundary r k i := SetLike.ext fun G ↦ by
        change ¬_ ↔ ¬_
        refine not_congr ⟨fun h ↦ ⟨h.1 _ fun h' ↦ (hS _ h').1 rfl, h.1 _ fun h' ↦ (hS _ h').2 rfl,
          h.2⟩, fun h ↦ ⟨fun x hx ↦ ?_, h.2.2⟩⟩
        by_cases h0 : x = 0
        · exact h0 ▸ h.1
        · by_cases hl : x = Fin.last (k i).len
          · exact hl ▸ h.2.1
          · exact absurd (hfull x h0 hl) hx
      exact e ▸ isLocal_endBoundary h2
    · push Not at hfull
      obtain ⟨j, hj0, hjl, hjS⟩ := hfull
      have hcard : S.card < (k i).len + 1 := by
        have := Finset.card_lt_univ_of_notMem hjS
        simpa using this
      have hle : hornIn r k i (insert j S) ≤ hornIn r k i S := fun G hG e ↦
        hG ⟨fun x hx ↦ e.1 x fun h ↦ hx (Finset.mem_insert_of_mem h), e.2⟩
      let G : Face r k :=
        (Function.update (fun _ ↦ Finset.univ) i (Finset.univ.erase j), Finset.univ)
      have hGi : G.1 i = Finset.univ.erase j := by simp [G]
      have hGo : ∀ l, l ≠ i → G.1 l = Finset.univ := fun l hl ↦ by simp [G, hl]
      have hGne : ∀ l, (G.1 l).Nonempty := fun l ↦ by
        by_cases hl : l = i
        · subst hl
          exact hGi ▸ ⟨0, Finset.mem_erase.2 ⟨hj0.symm, Finset.mem_univ _⟩⟩
        · exact hGo l hl ▸ Finset.univ_nonempty
      have htop := embFace_faceVertices G hGne
      let v := faceVertices G hGne
      have hv : ∀ l x, x ∈ G.1 l ↔ ∃ y, v l y = x := fun l x ↦ by
        conv_lhs => rw [← htop]
        exact ⟨fun h ↦ let ⟨y, _, hy⟩ := Finset.mem_map.1 h; ⟨y, hy⟩,
          fun ⟨y, hy⟩ ↦ Finset.mem_map.2 ⟨y, Finset.mem_univ _, hy⟩⟩
      have hvj : ∀ y, v i y ≠ j := fun y e ↦ by
        have := (hv i j).2 ⟨y, e⟩
        rw [hGi] at this
        exact Finset.notMem_erase j _ this
      refine (isLocal_part_attach v (faceLabels G) hle ?_ (fun H hH ↦ ?_) ?_).of_comp_left ?_
      · rw [htop]
        exact fun e ↦ (Finset.notMem_erase j Finset.univ) (hGi ▸ e.1 j hjS)
      · rw [htop]
        by_cases hj : j ∈ H.1 i
        · exact Or.inl fun e ↦ hH ⟨fun x hx ↦ (eq_or_ne x j).elim (fun h ↦ h ▸ hj)
            fun h ↦ e.1 x (by simp [h, hx]), e.2⟩
        · exact Or.inr (Prod.le_def.2 ⟨fun l x hx ↦ by
            by_cases hl : l = i
            · subst hl
              exact hGi ▸ Finset.mem_erase.2 ⟨fun h ↦ hj (h ▸ hx), Finset.mem_univ _⟩
            · exact hGo l hl ▸ Finset.mem_univ x, Finset.subset_univ _⟩)
      · let S' := Finset.univ.filter fun y ↦ v i y ∈ S
        have e : pullFaces v (faceLabels G) (hornIn r k i (insert j S)) =
            hornIn G.2.card (faceIndex G) i S' := SetLike.ext fun H ↦ by
          refine not_congr (and_congr ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
            (and_congr (forall_congr' fun l ↦ forall_congr' fun hl ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
              ⟨fun h ↦ ?_, fun h ↦ ?_⟩))
          · exact (Finset.mem_map' (v i).toEmbedding).1 (h (v i y) (by
              simpa [S', hvj] using hy))
          · simp only [Finset.mem_insert, not_or] at hx
            obtain ⟨y, rfl⟩ := (hv i x).1 (hGi ▸ Finset.mem_erase.2 ⟨hx.1, Finset.mem_univ _⟩)
            exact Finset.mem_map_of_mem _ (h y (by simpa [S'] using hx.2))
          · exact Finset.eq_univ_of_forall fun y ↦
              (Finset.mem_map' (v l).toEmbedding).1 (h.symm.subset (Finset.mem_univ _))
          · change (H.1 l).map (v l).toEmbedding = Finset.univ
            refine Finset.eq_univ_of_forall fun x ↦ ?_
            obtain ⟨y, rfl⟩ := (hv l x).1 (hGo l hl ▸ Finset.mem_univ x)
            exact Finset.mem_map_of_mem _ (h ▸ Finset.mem_univ y)
          · exact Finset.eq_univ_of_forall fun y ↦
              (Finset.mem_map' (faceLabels G)).1 (h.symm.subset (Finset.mem_univ _))
          · change H.2.map (faceLabels G) = Finset.univ
            rw [h]
            exact Finset.map_orderEmbOfFin_univ G.2 rfl
        rw [e]
        have hS' : S'.card = S.card := by
          refine Finset.card_bij (fun y _ ↦ v i y) (fun y hy ↦ by simpa [S'] using hy)
            (fun y _ y' _ h ↦ (v i).injective h) fun x hx ↦ ?_
          obtain ⟨y, rfl⟩ := (hv i x).1
            (hGi ▸ Finset.mem_erase.2 ⟨fun h ↦ hjS (h ▸ hx), Finset.mem_univ _⟩)
          exact ⟨y, by simpa [S'] using hx, rfl⟩
        have hlen : (faceIndex G i).len + 1 = (k i).len := by
          change (G.1 i).card - 1 + 1 = _
          rw [hGi, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin]
          omega
        obtain ⟨y, hy⟩ := (hv i s).1
          (hGi ▸ Finset.mem_erase.2 ⟨fun h ↦ hjS (h ▸ hs), Finset.mem_univ _⟩)
        refine ih _ (by omega) _ (faceIndex G) (S := S') ⟨y, by simpa [S', hy] using hs⟩
          (fun x hx ↦ ?_) rfl
        have hx' := hS (v i x) (by simpa [S'] using hx)
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨z, hz⟩ := (hv i 0).1 (hGi ▸ Finset.mem_erase.2 ⟨hj0.symm, Finset.mem_univ _⟩)
          refine hx'.1 (le_antisymm ?_ (Fin.zero_le _))
          rw [h, ← hz]
          exact (v i).monotone (Fin.zero_le z)
        · obtain ⟨z, hz⟩ := (hv i (Fin.last _)).1
            (hGi ▸ Finset.mem_erase.2 ⟨hjl.symm, Finset.mem_univ _⟩)
          refine hx'.2 (le_antisymm (Fin.le_last _) ?_)
          rw [h, ← hz]
          exact (v i).monotone (Fin.le_last z)
      · rw [Sub.homOfLE_ι]
        refine ih _ ?_ r k (S := insert j S) (Finset.insert_nonempty j S) (fun x hx ↦ ?_) rfl
        · rw [Finset.card_insert_of_notMem hjS]
          omega
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact ⟨hj0, hjl⟩
          · exact hS x hx

end CobordismProgram.Chains
