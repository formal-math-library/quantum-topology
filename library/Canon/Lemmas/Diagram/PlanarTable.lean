/-
Planarity of a long table of arcs, decided by computation on natural numbers.
-/
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# Planarity of a table of arcs

For a table of arcs with many crossings Euler's count is checked on the numbers of the darts: the
faces are counted as the least numbers of their cycles, and connectedness is certified by a map of
the crossings that steps along arcs and carries every crossing to one root.

* `Diagram.faceCount_eq_leastCount`: the faces, counted on natural numbers.
* `Diagram.reach_eq_univ_of_steps`: connectedness from a map towards a root.
* `Diagram.isPlanarPairing_of_natTable`: planarity of a connected table.
-/

namespace Diagram

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- The faces of a pairing of darts, counted on the numbers of the darts. -/
theorem faceCount_eq_leastCount (h : ∀ d, edge (edge d) = d) (τ : ℕ → ℕ)
    (hτ : ∀ d, PD.dartNumber (quarterTurn n (edge d)) = τ (PD.dartNumber d)) :
    faceCount edge h = leastCount τ (4 * n) (4 * n) := by
  rw [faceCount, numCycles_eq_card_orbitLeast _ PD.dartNumber PD.dartNumber_injective,
    leastCount_eq_card]
  have hc : Fintype.card (Fin n × ZMod 4) = 4 * n := by
    simp [Fintype.card_prod, ZMod.card, Nat.mul_comm]
  rw [hc]
  refine Finset.card_bij (fun d _ => PD.dartNumber d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨Finset.mem_range.2 ?_, ?_⟩
    · have h1 : ZMod.val d.2 < 4 := ZMod.val_lt d.2
      have h2 := d.1.isLt
      simp only [PD.dartNumber]
      omega
    · exact (orbitLeast_eq_of_intertwines _ PD.dartNumber τ (fun d => hτ d) _ _ _).symm.trans hd.2
  · exact fun d _ d' _ hdd => PD.dartNumber_injective hdd
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjn, hj⟩ := hj
    have hd : PD.dartNumber ((⟨j / 4, by omega⟩ : Fin n), ((j % 4 : ℕ) : ZMod 4)) = j := by
      simp only [PD.dartNumber, ZMod.val_natCast]
      omega
    refine ⟨((⟨j / 4, by omega⟩ : Fin n), ((j % 4 : ℕ) : ZMod 4)), ?_, hd⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine (orbitLeast_eq_of_intertwines _ PD.dartNumber τ (fun d => hτ d) _ _ _).trans ?_
    rw [hd]
    exact hj

/-- Every crossing reaches itself. -/
theorem mem_reach_self (c : Fin n) (k : ℕ) : c ∈ reach edge c k := by
  induction k with
  | zero => simp [reach]
  | succ k ih => exact Finset.mem_union_left _ ih

/-- More steps reach more crossings. -/
theorem reach_mono (c : Fin n) {k m : ℕ} (h : k ≤ m) : reach edge c k ⊆ reach edge c m := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (fun x hx => Finset.mem_union_left _ hx)

/-- A neighbour of a crossing reached in `k` steps is reached in `k + 1`. -/
theorem mem_reach_succ {c b a : Fin n} {k : ℕ} (h : b ∈ reach edge c k)
    (hs : a = b ∨ ∃ i, (edge (b, i)).1 = a) : a ∈ reach edge c (k + 1) := by
  rcases hs with rfl | ⟨i, rfl⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, h, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- The arcs join all crossings when a map `g` of the crossings that only steps along arcs takes
every crossing to `r` in `D` steps and `2 * D ≤ n`. -/
theorem reach_eq_univ_of_steps (h : ∀ d, edge (edge d) = d) (g : Fin n → Fin n) (r : Fin n)
    (D : ℕ) (hg : ∀ c, g c = c ∨ ∃ i, (edge (c, i)).1 = g c) (hr : ∀ c, g^[D] c = r)
    (hD : 2 * D ≤ n) (c : Fin n) : reach edge c n = Finset.univ := by
  have down : ∀ k, g^[k] c ∈ reach edge c k := fun k => by
    induction k with
    | zero => exact mem_reach_self c 0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_reach_succ ih (hg _)
  have up : ∀ (k : ℕ) (a : Fin n), g^[k] a = r → a ∈ reach edge c (D + k) := fun k => by
    induction k with
    | zero =>
      intro a ha
      have : g^[D] c = a := (hr c).trans ha.symm
      exact this ▸ down D
    | succ k ih =>
      intro a ha
      rw [Function.iterate_succ_apply] at ha
      refine mem_reach_succ (ih _ ha) ?_
      rcases hg a with h' | ⟨i, hi⟩
      · exact Or.inl h'.symm
      · refine Or.inr ⟨(edge (a, i)).2, ?_⟩
        rw [← hi, Prod.mk.eta, h]
  exact Finset.eq_univ_of_forall fun a => reach_mono c (by omega) (up D a (hr a))

/-- A connected table of arcs is planar when its faces, counted on natural numbers, are two more
than its crossings. -/
theorem isPlanarPairing_of_natTable (h : ∀ d, edge (edge d) = d) (τ : ℕ → ℕ)
    (hτ : ∀ d, PD.dartNumber (quarterTurn n (edge d)) = τ (PD.dartNumber d))
    (hf : leastCount τ (4 * n) (4 * n) = n + 2) (g : Fin n → Fin n) (r : Fin n) (D : ℕ)
    (hg : ∀ c, g c = c ∨ ∃ i, (edge (c, i)).1 = g c) (hr : ∀ c, g^[D] c = r)
    (hD : 2 * D ≤ n) : IsPlanarPairing edge := by
  refine ⟨h, ?_⟩
  rw [faceCount_eq_leastCount h τ hτ, hf]
  have : (Finset.univ.image fun c => reach edge c n) = {Finset.univ} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, reach_eq_univ_of_steps h g r D hg hr hD r⟩,
        fun x hx => by
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
          exact reach_eq_univ_of_steps h g r D hg hr hD c⟩
  simp [pieceCount, this]

end Diagram
