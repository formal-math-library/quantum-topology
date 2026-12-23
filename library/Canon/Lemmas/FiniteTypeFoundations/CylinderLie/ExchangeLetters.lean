/-
Exchanges across two letters, reduced to exchanges of one letter.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.MarkedRotation

/-!
# Exchanges of words reduced to exchanges of letters

An exchange across the letters `a`, `b` is `⁅Θ a X + Θ b X, Θ b Y⁆`.  By the Jacobi identity and
changes of root the exchange of a word `⁅X₁, X₂⁆` is a combination of exchanges of `X₁` and of
`X₂`, so a linear map vanishes on all exchanges if it vanishes on those of single letters.

## Main results

* `ChordRoot.exists_fromRoot_eq`: a word read from another root.
* `ChordRoot.apply_exchange_eq_zero`: exchanges of letters suffice.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

variable {R : Type*} [CommRing R] {X : Type*} [DecidableEq X]

/-- Every letter of a bracketing can be marked. -/
theorem Bracketing.exists_marked {S : Finset X} {J : FreeLieAlgebra R X} (hJ : Bracketing S J)
    {w : X} (hw : w ∈ S) : ∃ ρ, Marked w S J ρ := by
  induction hJ with
  | of p =>
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨LinearMap.id, Marked.of⟩
  | lie hST hJ hK ihJ ihK =>
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨ρ, hρ⟩ := ihJ h
      exact ⟨_, Marked.left hST hρ hK⟩
    · obtain ⟨ρ, hρ⟩ := ihK h
      exact ⟨_, Marked.right hST hJ hρ⟩

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤] {t : X → X → 𝔤}

/-- **A word read from another root.** -/
theorem exists_fromRoot_eq (ht : IsInfinitesimalBraid t) {v w : X} {S : Finset X}
    {J : FreeLieAlgebra R X} (hJ : Bracketing S J) (hv : v ∉ S) (hw : w ∈ S) :
    ∃ K, Bracketing (R := R) (insert v (S.erase w)) K ∧ fromRoot t v J = fromRoot t w K := by
  obtain ⟨ρ, hρ⟩ := hJ.exists_marked hw
  obtain ⟨σ, hσ⟩ := hρ.reroot (Marked.of (w := v))
    (Finset.disjoint_singleton_right.mpr fun h => hv (Finset.mem_of_mem_erase h))
  refine ⟨_, ?_, fromRoot_eq_fromRoot ht hρ hv⟩
  rw [Finset.insert_eq, Finset.union_comm]
  exact hσ.bracketing

variable [Fintype X] {W : Type*} [AddCommGroup W] [Module R W]

/-- **Exchanges of letters suffice**: a linear map that vanishes on the exchanges of single
letters across `a`, `b` vanishes on all exchanges across them. -/
theorem apply_exchange_eq_zero (ht : IsInfinitesimalBraid t) (ψ : 𝔤 →ₗ[R] W) {a b : X}
    (hab : a ≠ b)
    (hletter : ∀ (s : X) (Y : FreeLieAlgebra R X), a ≠ s → b ≠ s → Bracketing {s, b}ᶜ Y →
      ψ ⁅t a s + t b s, fromRoot t b Y⁆ = 0)
    {S : Finset X} {U Y : FreeLieAlgebra R X} (ha : a ∉ S) (hb : b ∉ S) (hU : Bracketing S U)
    (hY : Bracketing (insert b S)ᶜ Y) :
    ψ ⁅fromRoot t a U + fromRoot t b U, fromRoot t b Y⁆ = 0 := by
  -- the second word takes in a part of the first
  have step : ∀ {S T : Finset X} {V Y : FreeLieAlgebra R X}, Disjoint S T → a ∉ S ∪ T →
      b ∉ S ∪ T → Bracketing T V → Bracketing (insert b (S ∪ T))ᶜ Y →
      ∃ Y₁ Y₂, Bracketing (R := R) (insert b S)ᶜ Y₁ ∧ Bracketing (R := R) (insert b S)ᶜ Y₂ ∧
        ⁅fromRoot t a V + fromRoot t b V, fromRoot t b Y⁆ =
          fromRoot t b Y₁ + fromRoot t b Y₂ := by
    intro S T V Y hST ha hb hV hY
    simp only [Finset.mem_union, not_or] at ha hb
    obtain ⟨K, hK, eK⟩ := exists_fromRoot_eq ht hY (v := b) (w := a) (by simp)
      (by simp [hab, ha.1, ha.2])
    have hd : Disjoint T (insert b (S ∪ T))ᶜ :=
      Finset.disjoint_left.mpr fun x hx h => by simp [hx] at h
    have hd' : Disjoint T (insert b ((insert b (S ∪ T))ᶜ.erase a)) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hb.2, hd.mono_right (Finset.erase_subset _ _)⟩
    have hVK := Bracketing.lie hd' hV hK
    obtain ⟨L, hL, eL⟩ := exists_fromRoot_eq ht hVK (v := a) (w := b) (by simp [hab, ha.2])
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    refine ⟨L, ⁅V, Y⁆, ?_, ?_, ?_⟩
    · refine (?_ : _ = (insert b S)ᶜ) ▸ hL
      ext x
      have hx : x ∈ S → x ∉ T := fun h => Finset.disjoint_left.mp hST h
      by_cases hxa : x = a
      · subst hxa; simp [hab, ha.1]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa]
        · simp [hxa, hxb]; tauto
    · refine (?_ : _ = (insert b S)ᶜ) ▸ Bracketing.lie hd hV hY
      ext x
      have hx : x ∈ S → x ∉ T := fun h => Finset.disjoint_left.mp hST h
      by_cases hxb : x = b
      · subst hxb; simp [hb.2]
      · simp [hxb]; tauto
    · rw [add_lie, ← eL, LieHom.map_lie, LieHom.map_lie, ← eK]
  induction hU generalizing Y with
  | of s =>
    rw [Finset.mem_singleton] at ha hb
    rw [FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact hletter s Y ha hb (by rwa [Finset.pair_comm] )
  | @lie S T U V hST hU hV ihU ihV =>
    obtain ⟨Y₁, Y₂, h₁, h₂, e⟩ := step hST ha hb hV hY
    rw [Finset.union_comm] at hY
    obtain ⟨Y₃, Y₄, h₃, h₄, e'⟩ := step hST.symm (Finset.union_comm S T ▸ ha)
      (Finset.union_comm S T ▸ hb) hU hY
    simp only [Finset.mem_union, not_or] at ha hb
    have hsplit : fromRoot t a ⁅U, V⁆ + fromRoot t b ⁅U, V⁆ =
        ⁅fromRoot t a U + fromRoot t b U, fromRoot t a V + fromRoot t b V⁆ := by
      rw [LieHom.map_lie, LieHom.map_lie, add_lie, lie_add, lie_add,
        lie_fromRoot_eq_zero ht hab hU hV ha.1 hb.1 ha.2 hb.2 hST,
        lie_fromRoot_eq_zero ht hab.symm hU hV hb.1 ha.1 hb.2 ha.2 hST, add_zero, zero_add]
    rw [hsplit, lie_lie, e, e', lie_add, lie_add, map_sub, map_add, map_add,
      ihU ha.1 hb.1 h₁, ihU ha.1 hb.1 h₂, ihV ha.2 hb.2 h₃, ihV ha.2 hb.2 h₄]
    simp

end FiniteTypeFoundations.ChordRoot

end
