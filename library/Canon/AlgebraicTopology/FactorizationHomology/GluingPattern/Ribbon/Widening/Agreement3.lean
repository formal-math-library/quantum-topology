import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Ribbon
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Mathlib.Order.Circular.ZMod

namespace GluingPatternRibbonAgreement3

open Equiv

variable {α : Type*}

/-- Two circular orders with the same betweenness are equal.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem circularOrder_ext {c₁ c₂ : CircularOrder α}
    (h : ∀ a b x, c₁.btw a b x ↔ c₂.btw a b x) : c₁ = c₂ := by
  obtain @⟨@⟨@⟨⟨b₁⟩, ⟨s₁⟩, r₁, cy₁, hs₁, t₁⟩, a₁⟩, tot₁⟩ := c₁
  obtain @⟨@⟨@⟨⟨b₂⟩, ⟨s₂⟩, r₂, cy₂, hs₂, t₂⟩, a₂⟩, tot₂⟩ := c₂
  have hb : b₁ = b₂ := funext fun a => funext fun b => funext fun x => propext (h a b x)
  subst hb
  have hs : s₁ = s₂ := funext fun a => funext fun b => funext fun x =>
    propext (hs₁.trans hs₂.symm)
  subst hs
  rfl

section Next

variable [CircularOrder α]

/-- `b` is next after `a` in a circular order: every point `x` is reached from `a` no earlier
than `b` (`btw a b x`), and `b ≠ a` unless `a` is the only point.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
def IsNext (a b : α) : Prop := (b ≠ a ∨ ∀ x : α, x = a) ∧ ∀ x, btw a b x

/-- Betweenness of three distinct points is strict.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem sbtw_of_btw_of_ne {a b c : α} (h : btw a b c) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    sbtw a b c :=
  sbtw_iff_btw_not_btw.2 ⟨h, fun h' => by
    rcases btw_antisymm h h' with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h⟩

/-- If no point lies strictly between `a` and `b`, then `b` lies between `a` and every point.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem btw_of_forall_not_sbtw {a b : α} (h : ∀ x, ¬sbtw a x b) (x : α) :
    btw a b x := by
  have hx : btw b x a := by
    rcases btw_total a x b with h' | h'
    · by_contra hn
      exact h x (sbtw_iff_btw_not_btw.2 ⟨h', hn⟩)
    · exact h'
  exact hx.cyclic_left.cyclic_left

/-- A point has at most one next point.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem IsNext.unique {a b b' : α} (hb : IsNext a b) (hb' : IsNext a b') : b = b' := by
  rcases hb.1 with h | h
  · rcases btw_antisymm (hb.2 b') (hb'.2 b).cyclic_left with h' | h' | h'
    · exact absurd h'.symm h
    · exact h'
    · rcases hb'.1 with h'' | h''
      · exact absurd h' h''
      · exact absurd (h'' b) h
  · exact (h b).trans (h b').symm

variable [Fintype α]

/-- In a finite circular order every point has a next point.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem exists_isNext (a : α) : ∃ b, IsNext a b := by
  classical
  by_cases hne : ∃ y : α, y ≠ a
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨b, hbS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun z => z ≠ a)
      (fun b => (Finset.univ.filter fun x => sbtw a x b).card)
      ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    have hba : b ≠ a := (Finset.mem_filter.1 hbS).2
    have hno : ∀ x, ¬sbtw a x b := by
      intro x hx
      have hxa : x ≠ a := fun h => sbtw_irrefl_left (h ▸ hx)
      have hlt : (Finset.univ.filter fun z => sbtw a z x).card <
          (Finset.univ.filter fun z => sbtw a z b).card := by
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
          fun h => sbtw_irrefl_right (Finset.mem_filter.1 h).2⟩
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact sbtw_trans_right hz hx
      exact absurd (hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩)) (not_le.2 hlt)
    exact ⟨b, Or.inl hba, btw_of_forall_not_sbtw hno⟩
  · push Not at hne
    exact ⟨a, Or.inr hne, fun x => btw_refl_left a x⟩

/-- The successor of a point in a finite circular order: its next point.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable def next (a : α) : α := (exists_isNext a).choose

/-- The successor of `a` is next after `a`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem next_spec (a : α) : IsNext a (next a) := (exists_isNext a).choose_spec

/-- Distinct points have distinct successors.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem next_injective : Function.Injective (next (α := α)) := by
  intro a a' h
  have hb := next_spec a
  have hb' := next_spec a'
  rw [← h] at hb'
  rcases hb.1 with h1 | h1
  · rcases hb'.1 with h2 | h2
    · rcases btw_antisymm (hb.2 a') (hb'.2 a) with h3 | h3 | h3
      · exact absurd h3.symm h1
      · exact absurd h3 h2
      · exact h3.symm
    · exact (h2 a)
  · exact (h1 a').symm

/-- The successor permutation of a finite circular order.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable def nextPerm : Perm α :=
  Equiv.ofBijective next (Finite.injective_iff_bijective.1 next_injective)

/-- The successor permutation sends each point to its successor.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem nextPerm_apply (a : α) : nextPerm a = next a := rfl

/-- Any two points of a finite circular order lie in one cycle of the successor permutation.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem nextPerm_sameCycle (a b : α) : (nextPerm (α := α)).SameCycle a b := by
  classical
  induction hk : (Finset.univ.filter fun x => sbtw a x b).card using Nat.strong_induction_on
    generalizing b with
  | _ k ih =>
  by_cases hba : b = a
  · rw [hba]
  set p := (nextPerm (α := α)).symm b with hp
  have hpb : nextPerm p = b := by
    rw [hp]
    exact Equiv.apply_symm_apply _ _
  by_cases hpa : p = a
  · rw [← hpb, hpa]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hsp := next_spec p
  rw [← nextPerm_apply, hpb] at hsp
  have hbp : b ≠ p := by
    rcases hsp.1 with h | h
    · exact h
    · exact absurd (h a).symm hpa
  have h1 : btw a p b := btw_cyclic_right (hsp.2 a)
  have hs : sbtw a p b := sbtw_of_btw_of_ne h1 (Ne.symm hpa) (Ne.symm hbp) hba
  have hlt : (Finset.univ.filter fun x => sbtw a x p).card <
      (Finset.univ.filter fun x => sbtw a x b).card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩,
      fun h => sbtw_irrefl_right (Finset.mem_filter.1 h).2⟩
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact sbtw_trans_right hz hs
  rw [← hpb]
  exact Perm.sameCycle_apply_right.2 (ih _ (hk ▸ hlt) p rfl)

/-- The successor permutation of a finite circular order is a single cycle on all points.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem nextPerm_isCycleOn : (nextPerm (α := α)).IsCycleOn Set.univ :=
  ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun a _ b _ => nextPerm_sameCycle a b⟩

end Next

section Cycle

variable [Fintype α]

/-- A cycle on `Set.univ` is a cycle on `Finset.univ`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem isCycleOn_coe_univ {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) :
    σ.IsCycleOn ((Finset.univ : Finset α) : Set α) := by
  rwa [Finset.coe_univ]

/-- For a cycle `σ` on all of `α`, the points `σ^i a` with `i < card α` are distinct.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem pow_apply_injective {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) (a : α) {i j : ℕ}
    (hi : i < Fintype.card α) (hj : j < Fintype.card α) (h : (σ ^ i) a = (σ ^ j) a) : i = j := by
  have := ((isCycleOn_coe_univ hσ).pow_apply_eq_pow_apply (Finset.mem_univ a)).1 h
  rw [Finset.card_univ] at this
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- The points `a, σ a, σ² a, …` of a cycle `σ` on all of `α`, numbered from `a`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable def enum {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) (a : α) :
    Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective (fun k => (σ ^ (k : ℕ)) a)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => Fin.ext (pow_apply_injective hσ a i.2 j.2 h), Fintype.card_fin _⟩)

/-- The `k`-th point of the numbering from `a` is `σ^k a`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem enum_apply {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) (a : α) (k : Fin (Fintype.card α)) :
    enum hσ a k = (σ ^ (k : ℕ)) a := rfl

/-- The circular order pulled back along an injective map.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
abbrev pullback {β : Type*} [CircularOrder β] (e : α → β) (he : Function.Injective e) :
    CircularOrder α where
  btw a b c := btw (e a) (e b) (e c)
  sbtw a b c := sbtw (e a) (e b) (e c)
  btw_refl a := btw_refl (e a)
  btw_cyclic_left h := btw_cyclic_left h
  sbtw_iff_btw_not_btw := sbtw_iff_btw_not_btw
  sbtw_trans_left h h' := sbtw_trans_left h h'
  btw_antisymm h h' := by
    rcases btw_antisymm h h' with h | h | h
    · exact Or.inl (he h)
    · exact Or.inr (Or.inl (he h))
    · exact Or.inr (Or.inr (he h))
  btw_total a b c := btw_total (e a) (e b) (e c)

open scoped Classical in
/-- The circular order of a cycle `σ` on all of `α`: its points `a, σ a, σ² a, …` in their
order around the cycle (the order of `Fin (card α)` pulled back along the numbering).
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable abbrev ofCycle (σ : Perm α) (hσ : σ.IsCycleOn Set.univ) : CircularOrder α :=
  if h : Nonempty α then pullback (enum hσ h.some).symm (Equiv.injective _)
  else pullback (Fintype.equivFin α) (Equiv.injective _)

/-- Betweenness in the circular order of a cycle is betweenness of the numbers of the points.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem ofCycle_btw {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) (h : Nonempty α) (a b c : α) :
    (ofCycle σ hσ).btw a b c ↔
      btw ((enum hσ h.some).symm a) ((enum hσ h.some).symm b) ((enum hσ h.some).symm c) := by
  rw [ofCycle, dif_pos h]
  exact Iff.rfl

/-- In the circular order of a cycle `σ`, `σ a` is next after `a`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem isNext_ofCycle {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) (a : α) :
    @IsNext α (ofCycle σ hσ) a (σ a) := by
  have h : Nonempty α := ⟨a⟩
  have hn : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨i, rfl⟩ := (enum hσ h.some).surjective a
  have hsucc : σ (enum hσ h.some i) =
      enum hσ h.some ⟨((i : ℕ) + 1) % Fintype.card α, Nat.mod_lt _ hn⟩ := by
    rw [enum_apply, enum_apply, ← Perm.mul_apply, ← pow_succ']
    refine ((isCycleOn_coe_univ hσ).pow_apply_eq_pow_apply (Finset.mem_univ _)).2 ?_
    rw [Finset.card_univ]
    exact (Nat.mod_modEq _ _).symm
  have hi := i.2
  refine ⟨?_, fun x => ?_⟩
  · by_cases h1 : Fintype.card α = 1
    · right
      intro x
      exact Fintype.card_le_one_iff.1 (by omega) x _
    · left
      rw [hsucc]
      intro e
      have := congrArg Fin.val ((enum hσ h.some).injective e)
      simp only at this
      by_cases hlt : (i : ℕ) + 1 < Fintype.card α
      · rw [Nat.mod_eq_of_lt hlt] at this
        omega
      · have h2 : (i : ℕ) + 1 = Fintype.card α := by omega
        rw [h2, Nat.mod_self] at this
        omega
  · rw [ofCycle_btw hσ h, hsucc]
    obtain ⟨k, rfl⟩ := (enum hσ h.some).surjective x
    simp only [Equiv.symm_apply_apply, Fin.btw_iff, Fin.le_def]
    have hk := k.2
    by_cases hlt : (i : ℕ) + 1 < Fintype.card α
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have h2 : (i : ℕ) + 1 = Fintype.card α := by omega
      rw [h2, Nat.mod_self]
      omega

end Cycle

section NextPow

variable [CircularOrder α] [Fintype α]

/-- Going round from `a` by the successor, `σ^j a` lies between `a` and `σ^k a` for
`j ≤ k < card α`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem btw_nextPerm_pow (a : α) {j k : ℕ} (hjk : j ≤ k) (hk : k < Fintype.card α) :
    btw a (((nextPerm (α := α)) ^ j) a) ((nextPerm ^ k) a) := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact btw_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    swap
    · have : j = k + 1 := by omega
      subst this
      exact btw_refl_right _ _
    have hc := nextPerm_isCycleOn (α := α)
    have hsp := next_spec (((nextPerm (α := α)) ^ k) a)
    rw [← nextPerm_apply, ← Perm.mul_apply, ← pow_succ'] at hsp
    have hwv : btw ((nextPerm ^ k) a) ((nextPerm ^ (k + 1)) a) a := hsp.2 a
    by_cases hj0 : j = 0
    · subst hj0
      simpa only [pow_zero, Perm.coe_one, id_eq] using
        btw_refl_left a (((nextPerm (α := α)) ^ (k + 1)) a)
    by_cases hjk' : j = k
    · subst hjk'
      exact btw_cyclic_right hwv
    have huv := ih (by omega) (by omega)
    have hne : ∀ i i', i < Fintype.card α → i' < Fintype.card α → i ≠ i' →
        ((nextPerm (α := α)) ^ i) a ≠ (nextPerm ^ i') a :=
      fun i i' hi hi' h e => h (pow_apply_injective hc a hi hi' e)
    have h0 : ∀ i, 0 < i → i < Fintype.card α → ((nextPerm (α := α)) ^ i) a ≠ a :=
      fun i h hi e => hne i 0 hi (by omega) (by omega)
        (by simpa only [pow_zero, Perm.coe_one, id_eq] using e)
    have s1 := sbtw_of_btw_of_ne huv (h0 j (by omega) (by omega)).symm
      (hne j k (by omega) (by omega) hjk') (h0 k (by omega) (by omega))
    have s2 := sbtw_of_btw_of_ne (btw_cyclic_right hwv) (h0 k (by omega) (by omega)).symm
      (hne k (k + 1) (by omega) hk (by omega)) (h0 (k + 1) (by omega) hk)
    exact btw_of_sbtw (sbtw_trans_right s1 s2)

/-- For `i ≤ j ≤ k < card α`, the points `σ^i a, σ^j a, σ^k a` of the successor permutation lie
in this order.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem btw_nextPerm_pow₃ (a : α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k < Fintype.card α) :
    btw (((nextPerm (α := α)) ^ i) a) ((nextPerm ^ j) a) ((nextPerm ^ k) a) := by
  have h := btw_nextPerm_pow (((nextPerm (α := α)) ^ i) a) (j := j - i) (k := k - i)
    (by omega) (by omega)
  rwa [← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add, Nat.sub_add_cancel hij,
    Nat.sub_add_cancel (hij.trans hjk)] at h

end NextPow

section Equiv

variable [Fintype α]

/-- The successor permutation of the circular order of a cycle `σ` is `σ`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem nextPerm_ofCycle {σ : Perm α} (hσ : σ.IsCycleOn Set.univ) :
    @nextPerm α (ofCycle σ hσ) _ = σ := by
  let _ : CircularOrder α := ofCycle σ hσ
  ext a
  exact (next_spec a).unique (isNext_ofCycle hσ a)

/-- The circular order of the successor permutation of a circular order `c` is `c`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem ofCycle_nextPerm (c : CircularOrder α) :
    ofCycle (@nextPerm α c _) (@nextPerm_isCycleOn α c _) = c := by
  apply circularOrder_ext
  intro a b x
  have h : Nonempty α := ⟨a⟩
  rw [ofCycle_btw _ h]
  set e := enum (@nextPerm_isCycleOn α c _) h.some with he
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨k, rfl⟩ := e.surjective x
  simp only [Equiv.symm_apply_apply]
  let _ : CircularOrder α := c
  have E : ∀ {p q r : Fin (Fintype.card α)}, p ≤ q → q ≤ r → btw (e p) (e q) (e r) :=
    fun {p q r} hpq hqr => btw_nextPerm_pow₃ _ hpq hqr r.2
  constructor
  · intro hb
    rw [Fin.btw_iff] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact E h1 h2
    · exact btw_cyclic_right (E h1 h2)
    · exact btw_cyclic_left (E h1 h2)
  · intro hb
    by_contra hn
    have hs : sbtw k j i := sbtw_iff_not_btw.2 hn
    rw [Fin.sbtw_iff] at hs
    refine not_btw_of_sbtw ?_ hb
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact sbtw_of_btw_of_ne (E h1.le h2.le) (e.injective.ne h1.ne) (e.injective.ne h2.ne)
        (e.injective.ne (h1.trans h2).ne')
    · exact sbtw_of_btw_of_ne (btw_cyclic_right (E h1.le h2.le))
        (e.injective.ne (h1.trans h2).ne') (e.injective.ne h1.ne) (e.injective.ne h2.ne)
    · exact sbtw_of_btw_of_ne (btw_cyclic_left (E h1.le h2.le)) (e.injective.ne h2.ne)
        (e.injective.ne (h1.trans h2).ne') (e.injective.ne h1.ne)

/-- On a finite type `α`, the cyclic orders (Mathlib's `CircularOrder`) are in bijection with the
permutations that are a single cycle on all of `α`. A cyclic order goes to its successor
permutation `σ`. Then `b` is the successor of `a` in the cyclic order iff `σ a = b`
(`circularOrderEquivCycle_apply_eq_iff`).
See more: Fock–Goncharov, moduli of local systems, p. 45 (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable def circularOrderEquivCycle :
    CircularOrder α ≃ {σ : Perm α // σ.IsCycleOn Set.univ} where
  toFun c := ⟨@nextPerm α c _, @nextPerm_isCycleOn α c _⟩
  invFun σ := ofCycle σ.1 σ.2
  left_inv c := ofCycle_nextPerm c
  right_inv σ := Subtype.ext (nextPerm_ofCycle σ.2)

/-- Under `circularOrderEquivCycle`, the permutation of a cyclic order `c` sends `a` to `b` exactly
when `b` is next after `a` in `c`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem circularOrderEquivCycle_apply_eq_iff (c : CircularOrder α) (a b : α) :
    (circularOrderEquivCycle c).1 a = b ↔ @IsNext α c a b := by
  let _ : CircularOrder α := c
  exact ⟨fun h => h ▸ next_spec a, fun h => (next_spec a).unique h⟩

end Equiv

section SetVersion

variable {β : Type*}

/-- A permutation `τ` of a set `S`, extended by the identity off `S`, is a cycle on `S` exactly
when `τ` is a single cycle on all of `S`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem ofSubtype_isCycleOn_iff {S : Set β} [DecidablePred (· ∈ S)] (τ : Perm S) :
    (Perm.ofSubtype τ).IsCycleOn S ↔ τ.IsCycleOn Set.univ := by
  constructor
  · intro h
    have := h.subtypePerm
    rwa [Perm.subtypePerm_ofSubtype] at this
  · intro h
    refine ⟨⟨fun x hx => (Perm.ofSubtype_apply_mem_iff_mem τ x).2 hx,
      (Perm.ofSubtype τ).injective.injOn, fun y hy => ?_⟩, fun x hx y hy => ?_⟩
    · refine ⟨Perm.ofSubtype τ⁻¹ y, (Perm.ofSubtype_apply_mem_iff_mem _ y).2 hy, ?_⟩
      rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]
    · obtain ⟨n, hn⟩ := h.2 (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
      exact ⟨n, by rw [← map_zpow, Perm.ofSubtype_apply_of_mem _ hx, hn]⟩

/-- On a finite set `S ⊆ β`, the cyclic orders of `S` (Mathlib's `CircularOrder`) are in bijection
with the permutations `σ` of `β` such that `σ.IsCycleOn S` and `σ` fixes every point off `S`.
Without the fixing condition `σ` could do anything off `S`, and the correspondence would not be
a bijection.

A cyclic order goes to its successor permutation `σ`. Then `b` is the successor of `a` in the
cyclic order iff `σ a = b` (`circularOrderEquivCycleOn_apply_eq_iff`). Take `S` to be the set of
half-edges at a vertex `v` of a ribbon graph. Then this is the cyclic order at `v`, stored as the
successor permutation `next`.
See more: Fock–Goncharov, moduli of local systems, p. 45 (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
noncomputable def circularOrderEquivCycleOn (S : Set β) [Fintype S] [DecidablePred (· ∈ S)] :
    CircularOrder S ≃ {σ : Perm β // σ.IsCycleOn S ∧ ∀ x ∉ S, σ x = x} :=
  ((circularOrderEquivCycle (α := S)).trans
    ((Perm.subtypeEquivSubtypePerm (· ∈ S)).subtypeEquiv
      (fun τ => (ofSubtype_isCycleOn_iff τ).symm))).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))

/-- Under `circularOrderEquivCycleOn`, the permutation of a cyclic order `c` of `S` sends `a ∈ S`
to `b ∈ S` exactly when `b` is next after `a` in `c`.
See more: fock-goncharov-moduli-local-systems, p. 45, prose (§3.1).
Catalogue: qt-def-ribbon-graph-fat-graph-a-graph-with-a-cyclic-order-of-half-e. -/
theorem circularOrderEquivCycleOn_apply_eq_iff (S : Set β) [Fintype S] [DecidablePred (· ∈ S)]
    (c : CircularOrder S) (a b : S) :
    (circularOrderEquivCycleOn S c).1 a = b ↔ @IsNext S c a b := by
  rw [← circularOrderEquivCycle_apply_eq_iff]
  show Perm.ofSubtype (circularOrderEquivCycle c).1 a = b ↔ _
  rw [Perm.ofSubtype_apply_coe, Subtype.coe_inj]

end SetVersion

end GluingPatternRibbonAgreement3
