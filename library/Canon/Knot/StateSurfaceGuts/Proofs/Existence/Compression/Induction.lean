/-
Compressing a labelled disc system until no lower face meets a disc twice.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NewLabels
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NoMonogon

/-!
# Compressions until the lower sides are prime

While a lower face meets a disc in two edges the system is compressed along a bigon between
them.  There are no more discs than slots, so this ends.  A property of the labels kept by every
step holds for the result.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.exists_step`: one compression with labels.
* `SkeinStructure.Guts.DiscSystem.exists_isLabelled_injective`: the fully compressed system.
-/

open Set Metric Topology Equiv Equiv.Perm

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {S V : Type*}

/-- **One compression with labels.** -/
theorem IsLabelled.exists_step [Finite S] [DecidableEq S] (hX : IsPared P) {m : ℕ}
    {D : DiscSystem P m} {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool} {lo : S → V}
    {next : Perm S} {across : S → S} {up : S → S → Prop}
    (hL : IsLabelled D slot down lo next across up) (hN : D.HasNoMonogon)
    (hsep : ∀ l l', connectedComponentIn D.cut (D.side l (down l) 0) ≠
      connectedComponentIn D.cut (D.side l' (!down l') 0))
    (i : Fin m) {j j' : Fin (D.sides i)} (hne : j ≠ j')
    (hface : D.edgeFace i (down i) j = D.edgeFace i (down i) j') :
    ∃ (D' : DiscSystem P (m + 1)) (slot' : (Σ a, Fin (D'.sides a)) ≃ S)
      (down' : Fin (m + 1) → Bool),
      D'.HasNoMonogon ∧
      IsLabelled D' slot' down' lo (Equiv.swap (slot ⟨i, j⟩) (slot ⟨i, j'⟩) * next) across
        (fun x y => up x y ∨ x = slot ⟨i, j⟩ ∧ y = slot ⟨i, j'⟩) ∧
      (∀ a a', connectedComponentIn D'.cut (D'.side a (down' a) 0) ≠
        connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      (∀ a, ∃ l, connectedComponentIn D'.cut (D'.side a (down' a) 0) ⊆
        connectedComponentIn D.cut (D.side l (down l) 0)) ∧
      ((∀ l l', connectedComponentIn D.cut (D.side l (!down l) 0) =
          connectedComponentIn D.cut (D.side l' (!down l') 0)) →
        ∀ a a', connectedComponentIn D'.cut (D'.side a (!down' a) 0) =
          connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      ∀ {C : Type} (Z : Set X) (col : S → C) (hue : X → C),
        col (slot ⟨i, j⟩) = col (slot ⟨i, j'⟩) → D.KeepsAbove slot down Z col hue →
        D'.KeepsAbove slot' down' Z col hue := by
  have := hX.t2Space
  obtain ⟨c, ε, τ, h⟩ := exists_isBigonDisc hX i (down i) hne hface
  obtain ⟨s, s', M, O, O', hs⟩ := exists_isBigonSplit hX hne hface h
  obtain ⟨D', hD⟩ := hs.exists_isSplitSystem h hne hface hX (hsep i i)
  obtain ⟨slot', down', hL', hrest⟩ := hD.exists_labels hX hs h hne hface hL
    (fun l => lt_of_lt_of_le two_pos (hN.two_le_sides l)) hsep
  exact ⟨D', slot', down', hD.hasNoMonogon hs h hne hface hN, hL', hrest⟩

/-- **The fully compressed system.**  A labelled system without monogons, with the balls below
apart from those above, compresses until no lower face meets a disc in two edges.  A property of
the walk and of the relation above that every step keeps holds for the result, the lower balls
only shrink, and one ball above stays one.
What lies above stays above, coloured so that the two slots of each step agree. -/
theorem exists_isLabelled_injective [Finite S] [DecidableEq S] (hX : IsPared P) {m : ℕ}
    (D : DiscSystem P m) (hN : D.HasNoMonogon) {slot : (Σ i, Fin (D.sides i)) ≃ S}
    {down : Fin m → Bool} {lo : S → V} {next : Perm S} {across : S → S} {up : S → S → Prop}
    (hL : IsLabelled D slot down lo next across up)
    (hsep : ∀ l l', connectedComponentIn D.cut (D.side l (down l) 0) ≠
      connectedComponentIn D.cut (D.side l' (!down l') 0))
    (Φ : Perm S → (S → S → Prop) → Prop) (hΦ : Φ next up)
    (hstep : ∀ (next : Perm S) (up : S → S → Prop) (p q : S), Φ next up → p ≠ q →
      next.SameCycle p q → lo p = lo q →
      Φ (Equiv.swap p q * next) fun x y => up x y ∨ x = p ∧ y = q) :
    ∃ (m' : ℕ) (D' : DiscSystem P m') (slot' : (Σ a, Fin (D'.sides a)) ≃ S)
      (down' : Fin m' → Bool) (next' : Perm S) (up' : S → S → Prop),
      D'.HasNoMonogon ∧ IsLabelled D' slot' down' lo next' across up' ∧ Φ next' up' ∧
      (∀ a a', connectedComponentIn D'.cut (D'.side a (down' a) 0) ≠
        connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      (∀ a, Function.Injective (D'.edgeFace a (down' a))) ∧
      (∀ a, ∃ l, connectedComponentIn D'.cut (D'.side a (down' a) 0) ⊆
        connectedComponentIn D.cut (D.side l (down l) 0)) ∧
      ((∀ l l', connectedComponentIn D.cut (D.side l (!down l) 0) =
          connectedComponentIn D.cut (D.side l' (!down l') 0)) →
        ∀ a a', connectedComponentIn D'.cut (D'.side a (!down' a) 0) =
          connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      ∀ {C : Type} (Z : Set X) (col : S → C) (hue : X → C),
        (∀ (next : Perm S) (up : S → S → Prop) (p q : S), Φ next up → next.SameCycle p q →
          lo p = lo q → col p = col q) →
        D.KeepsAbove slot down Z col hue → D'.KeepsAbove slot' down' Z col hue := by
  -- there are no more discs than slots
  have hle : m ≤ Nat.card S := by
    rw [← Nat.card_fin m]
    refine Nat.card_le_card_of_injective
      (fun i => slot ⟨i, ⟨0, lt_of_lt_of_le two_pos (hN.two_le_sides i)⟩⟩) fun i i' e => ?_
    exact congrArg Sigma.fst (slot.injective e)
  induction hn : Nat.card S - m using Nat.strong_induction_on generalizing m next up with
  | _ n ih =>
    by_cases hinj : ∀ a, Function.Injective (D.edgeFace a (down a))
    · exact ⟨m, D, slot, down, next, up, hN, hL, hΦ, hsep, hinj,
        fun a => ⟨a, subset_rfl⟩, fun h => h, fun _ _ _ _ h => h⟩
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, j', hface, hne⟩ := hinj
    obtain ⟨D', slot', down', hN', hL', hsep', hsub, hone, hkeep⟩ :=
      hL.exists_step hX hN hsep i hne hface
    have hp : slot ⟨i, j⟩ ≠ slot ⟨i, j'⟩ := fun e =>
      hne (eq_of_heq (Sigma.mk.inj_iff.1 (slot.injective e)).2)
    have hlo : lo (slot ⟨i, j⟩) = lo (slot ⟨i, j'⟩) := ((hL.lowerFace_eq_iff _ _).1
      (by rw [slotFace, symm_apply_apply, slotFace, symm_apply_apply]; exact hface)).1
    have hle' : m + 1 ≤ Nat.card S := by
      rw [← Nat.card_fin (m + 1)]
      refine Nat.card_le_card_of_injective
        (fun a => slot' ⟨a, ⟨0, lt_of_lt_of_le two_pos (hN'.two_le_sides a)⟩⟩) fun a a' e => ?_
      exact congrArg Sigma.fst (slot'.injective e)
    obtain ⟨m'', D'', slot'', down'', next'', up'', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih (Nat.card S - (m + 1)) (by omega) D' hN' hL' hsep'
        (hstep next up _ _ hΦ hp (hL.sameCycle_slot i j j') hlo) hle' rfl
    refine ⟨m'', D'', slot'', down'', next'', up'', h1, h2, h3, h4, h5, fun a => ?_,
      fun h => h7 (hone h), fun Z col hue hcol hK => h8 Z col hue hcol (hkeep Z col hue
        (hcol next up _ _ hΦ (hL.sameCycle_slot i j j') hlo) hK)⟩
    obtain ⟨l', hl'⟩ := h6 a
    obtain ⟨l, hl⟩ := hsub l'
    exact ⟨l, hl'.trans hl⟩

end SkeinStructure.Guts.DiscSystem

end
