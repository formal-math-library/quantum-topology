/-
The correspondence of chains in spaces of different dimension.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Transfer

/-!
# Chains that agree below `k`

Agreement below `k` is symmetric and transitive. For `n ≤ k ≤ N, N'` every chain of length `n` in
`A^{2N}` agrees below `k` with exactly one chain of length `n` in `A^{2N'}`, and this correspondence
commutes with base change, so the chains do not depend on `N` once `N ≥ n`.

## Main results

* `CautisKamnitzer.Chain.AgreeBelow.symm`, `CautisKamnitzer.Chain.AgreeBelow.trans`.
* `CautisKamnitzer.Chain.existsUnique_agreeBelow`: the unique partner of a chain.
* `CautisKamnitzer.Chain.exists_equiv_agreeBelow`: the resulting bijection of chains.
* `CautisKamnitzer.Chain.AgreeBelow.map`: agreement is kept by base change.
-/

noncomputable section

namespace CautisKamnitzer.Chain

variable {A B : Type} [CommRing A] [CommRing B] {k N N' N'' n : ℕ}

/-- Agreement below `k` is symmetric. -/
theorem AgreeBelow.symm {L : Chain A N n} {L' : Chain A N' n} (h : L.AgreeBelow k L') :
    L'.AgreeBelow k L :=
  fun i v' v hv' hv e => (h i v v' hv hv' fun b j j' hj => (e b j' j hj.symm).symm).symm

/-- Agreement below `k` is transitive. -/
theorem AgreeBelow.trans {L : Chain A N n} {L' : Chain A N' n} {L'' : Chain A N'' n}
    (h : L.AgreeBelow k L') (h' : L'.AgreeBelow k L'') : L.AgreeBelow k L'' := by
  intro i v v'' hv hv'' e
  let v' : Fin 2 × Fin N' → A := fun p =>
    if (p.2 : ℕ) < k then
      if hp : (p.2 : ℕ) < N then v (p.1, ⟨p.2, hp⟩)
      else if hp' : (p.2 : ℕ) < N'' then v'' (p.1, ⟨p.2, hp'⟩) else 0
    else 0
  have hv' : ∀ (b : Fin 2) (j : Fin N'), k ≤ (j : ℕ) → v' (b, j) = 0 := fun b j hj =>
    if_neg (Nat.not_lt.2 hj)
  refine (h i v v' hv hv' fun b j j' hj => ?_).trans (h' i v' v'' hv' hv'' fun b j j' hj => ?_)
  · by_cases hjk : (j : ℕ) < k
    · simp only [v']
      rw [if_pos (hj ▸ hjk), dif_pos (hj ▸ j.2)]
      congr 2
      exact Fin.ext hj
    · rw [hv b j (Nat.le_of_not_lt hjk), hv' b j' (hj ▸ Nat.le_of_not_lt hjk)]
  · by_cases hjk : (j : ℕ) < k
    · simp only [v']
      rw [if_pos hjk]
      by_cases hp : (j : ℕ) < N
      · rw [dif_pos hp]
        exact e b ⟨j, hp⟩ j' hj
      · rw [dif_neg hp, dif_pos (hj ▸ j'.2)]
        congr 2
        exact Fin.ext hj
    · rw [hv' b j (Nat.le_of_not_lt hjk), hv'' b j' (hj ▸ Nat.le_of_not_lt hjk)]

/-- For `n ≤ k` a chain in `A^{2N}` agrees below `k` with at most one chain in `A^{2N'}`. -/
theorem AgreeBelow.unique {L : Chain A N n} {L' L'' : Chain A N' n} (hn : n ≤ k)
    (h : L.AgreeBelow k L') (h' : L.AgreeBelow k L'') : L' = L'' := by
  have hzero : ∀ (K : Chain A N' n) (i : Fin (n + 1)) (w : Fin 2 × Fin N' → A), w ∈ K.space i →
      ∀ (b : Fin 2) (j : Fin N'), k ≤ (j : ℕ) → w (b, j) = 0 := fun K i w hw b j hj =>
    mem_ker_shift_pow.1 (K.space_le_ker_shift_pow_length i hw) b j (hn.trans hj)
  refine Chain.ext (funext fun i => Submodule.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)
  · exact ((h.symm.trans h') i w w (hzero L' i w hw) (hzero L' i w hw)
      fun b j j' hj => by rw [Fin.ext hj]).1 hw
  · exact ((h.symm.trans h') i w w (hzero L'' i w hw) (hzero L'' i w hw)
      fun b j j' hj => by rw [Fin.ext hj]).2 hw

/-- For `n ≤ k ≤ N, N'` every chain in `A^{2N}` agrees below `k` with exactly one chain in
`A^{2N'}`. -/
theorem existsUnique_agreeBelow (hn : n ≤ k) (hN : k ≤ N) (hN' : k ≤ N') (L : Chain A N n) :
    ∃! L' : Chain A N' n, L.AgreeBelow k L' := by
  obtain ⟨L₀, rfl⟩ := exists_extend_eq_of_le hN hn L
  exact ⟨L₀.extend hN', agreeBelow_extend hN hN' L₀,
    fun L'' h => h.unique hn (agreeBelow_extend hN hN' L₀)⟩

/-- For `n ≤ k ≤ N, N'` agreement below `k` is the graph of a bijection of the chains in `A^{2N}`
with those in `A^{2N'}`. -/
theorem exists_equiv_agreeBelow (hn : n ≤ k) (hN : k ≤ N) (hN' : k ≤ N') :
    ∃ e : Chain A N n ≃ Chain A N' n, ∀ L L', L.AgreeBelow k L' ↔ e L = L' := by
  choose f hf hu using fun L : Chain A N n => existsUnique_agreeBelow hn hN hN' L
  choose g hg hu' using fun L : Chain A N' n => existsUnique_agreeBelow hn hN' hN L
  exact ⟨⟨f, g, fun L => (hu' _ _ (hf L).symm).symm, fun L => (hu _ _ (hg L).symm).symm⟩,
    fun L L' => ⟨fun h => (hu L L' h).symm, fun h => h ▸ hf L⟩⟩

/-- For `n ≤ k ≤ N, N'` agreement below `k` is kept by base change. -/
theorem AgreeBelow.map {L : Chain A N n} {L' : Chain A N' n} (hn : n ≤ k) (hN : k ≤ N)
    (hN' : k ≤ N') (f : A →+* B) (h : L.AgreeBelow k L') :
    (L.map f).AgreeBelow k (L'.map f) := by
  obtain ⟨L₀, rfl⟩ := exists_extend_eq_of_le hN hn L
  obtain rfl := h.unique hn (agreeBelow_extend hN hN' L₀)
  rw [map_extend, map_extend]
  exact agreeBelow_extend hN hN' (L₀.map f)

end CautisKamnitzer.Chain
