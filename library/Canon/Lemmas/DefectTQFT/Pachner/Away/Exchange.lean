/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Renaming

/-!
# Stellar equivalence away from a vertex gives moves

In a complex all whose vertices other than `o` have spherical links, an exchange whose face makes
no face with `o` is a chain of bistellar moves avoiding `o`, with the same names of the vertices.
So a chain of such exchanges and of renamings fixing `o` and its neighbours is one of such moves,
orientations included: this is the combinatorial half of Pachner's theorem for manifolds with a
fixed boundary.

* `DefectTQFT.Away.carries_exchange`: an exchange is carried by moves.
* `DefectTQFT.Away.InnerStep`, `DefectTQFT.Away.SignedInnerStep`: exchanges and renamings away
  from `o`, without and with cycles.
* `DefectTQFT.Away.moves_of_innerStep`, `DefectTQFT.Away.signedMoves_of_signedInnerStep`: chains
  of them are chains of moves.
-/

open Finset Function

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {o : V} {d : ℕ} {K L : Set (Finset V)}

/-- After starring `B` at `a`, the link of `a` joined to all but one vertex of `B` is the old link
of `B`. -/
theorem link_insert_erase_exchange (hK : Pachner.IsFiniteComplex K) {B : Finset V} (hB : B ∈ K)
    {a y : V} (ha : ∀ t ∈ K, a ∉ t) (hy : y ∈ B) :
    Pachner.link (Pachner.exchange K B {a}) (insert a (B.erase y)) = Pachner.link K B := by
  have haB : a ∉ B := ha B hB
  have hex := Pachner.isExchange_singleton ⟨y, hy⟩ hB ha
  ext t
  rw [Pachner.mem_link_exchange_of_subset hex hK (singleton_subset_iff.2 (mem_insert_self _ _)),
    sdiff_singleton_eq_erase, erase_insert fun h => haB (mem_of_mem_erase h),
    union_eq_left.2 (erase_subset y B), Pachner.mem_link]
  have key : B ⊆ insert a (B.erase y) ∪ t ↔ y ∈ t := by
    constructor
    · intro hs
      rcases mem_union.1 (hs hy) with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact absurd hy haB
        · exact absurd h (notMem_erase y B)
      · exact h
    · intro ht z hz
      rcases eq_or_ne z y with rfl | hne
      · exact mem_union_right _ ht
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.2 ⟨hne, hz⟩))
  rw [key, disjoint_insert_left]
  constructor
  · rintro ⟨⟨-, hd⟩, hyt, hm⟩
    refine ⟨disjoint_left.2 fun z hz hzt => ?_, hm⟩
    rcases eq_or_ne z y with rfl | hne
    · exact hyt hzt
    · exact disjoint_left.1 hd (mem_erase.2 ⟨hne, hz⟩) hzt
  · exact fun ⟨hd, hm⟩ => ⟨⟨fun h => ha _ hm (mem_union_right _ h),
      hd.mono_left (erase_subset y B)⟩, disjoint_left.1 hd hy, hm⟩

/-- A zero cycle. -/
theorem isTopCycle_zero (K : Set (Finset V)) : IsTopCycle d K 0 where
  mem_of_ne_zero _ h := absurd rfl h
  finite := by simp
  alternating _ _ := by simp
  boundary _ := by simp

/-- A change carried by moves is a chain of moves. -/
theorem Carries.moves {A Q : Finset V} (h : Carries o d K L A Q) : Moves o (d + 1) K L :=
  let ⟨_, _, _, h'⟩ := h.1 0 (isTopCycle_zero K)
  h'.moves

/-- An exchange of a vertex for an unused one that moves carry as a renaming is carried. -/
theorem CarriesRename.carries_exchange (hK : Pachner.IsFiniteComplex K) {x a : V}
    (ha : ∀ t ∈ K, a ∉ t) (hxa : x ≠ a) (h : CarriesRename o d (Equiv.swap x a) K) :
    Carries o d K (Pachner.exchange K {x} {a}) {x} {a} := by
  rw [Pachner.exchange_singleton_singleton hK ha hxa]
  set τ := Equiv.swap x a
  have hfix : ∀ g : Fin (d + 1) → V, ¬{x} ⊆ univ.image g → ¬{a} ⊆ univ.image g →
      τ.symm ∘ g = g := fun g hx ha => funext fun i =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (singleton_subset_iff.2 (e ▸ mem_image_of_mem g
      (mem_univ i)))) fun e => ha (singleton_subset_iff.2 (e ▸ mem_image_of_mem g (mem_univ i)))
  have hτ : (⇑τ ∘ ⇑τ) = id := funext fun z => Equiv.swap_apply_self x a z
  refine ⟨fun ω hω => ⟨_, hω.push τ, fun g h₁ h₂ => congrArg ω (hfix g h₁ h₂), h.2 ω hω⟩,
    fun ω' hω' => ?_⟩
  have hω := hω'.push τ
  rw [Pachner.rename_rename, hτ, Pachner.rename_id] at hω
  have e : pushCycle τ (pushCycle τ ω') = ω' := funext fun g => congrArg ω' <| by
    rw [← comp_assoc, Equiv.symm_swap, hτ, id_comp]
  refine ⟨_, hω, fun g h₁ h₂ => ((congrArg ω' (hfix g h₁ h₂)) : _).symm, ?_⟩
  have := h.2 _ hω
  rwa [e] at this

variable [Infinite V]

/-- An exchange whose face makes no face with `o` is carried by moves. -/
theorem carries_exchange (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (d + 1) K)
    (hd : 1 ≤ d) (ho : {o} ∈ K) {A Q : Finset V} (hAQ : Pachner.IsExchange K A Q)
    (hoA : insert o A ∉ K) (hoQ : o ∉ Q) : Carries o d K (Pachner.exchange K A Q) A Q := by
  have hoA' : o ∉ A := fun h => hoA ((insert_eq_of_mem h).symm ▸ hAQ.mem)
  obtain ⟨a, haS, ha⟩ := hK.exists_fresh (insert o (A ∪ Q))
  simp only [mem_insert, mem_union, not_or] at haS
  obtain ⟨hao, haA, haQ⟩ := haS
  set L := Pachner.exchange K A Q
  have hL : Pachner.IsFiniteComplex L := hK.exchange hAQ.nonempty_left Q
  have haL : ∀ t ∈ L, a ∉ t := forall_notMem_exchange ha haQ
  -- the two sides meet after starring `A` and `Q`
  have h₁ : Carries o d K (Pachner.exchange K A {a}) A {a} := by
    by_cases hA : 2 ≤ A.card
    · obtain ⟨hcard, hsph⟩ :=
        hlinks.isSphere_link hK (by omega) hAQ.nonempty_left hoA' hAQ.mem
      exact carries_exchange_singleton hK ho hA hAQ.mem hoA hcard hsph ha
    · obtain ⟨x, rfl⟩ : ∃ x, A = {x} := card_eq_one.1 (by
        have := hAQ.nonempty_left.card_pos
        omega)
      exact (carriesRename_swap hK hlinks hd ho hAQ.mem hoA ha).carries_exchange hK ha
        fun e => haA (mem_singleton.2 e.symm)
  have hM := h₁.moves.sphereLinks hlinks
  rw [← hAQ.exchange_singleton hK haA haQ] at h₁ hM
  have hoAL : ∀ t : Finset V, o ∈ t → (t ∈ L ↔ t ∈ K) := by
    intro t hot
    refine ⟨fun h => h.2.elim id fun hm => absurd ?_ hoA, fun h => ⟨fun hs => hoA ?_, Or.inl h⟩⟩
    · exact hK.mem_of_subset hm (insert_subset (mem_union_right _ (mem_sdiff.2 ⟨hot, hoQ⟩))
        subset_union_left)
    · exact hK.mem_of_subset h (insert_subset hot hs)
  have hoQL : insert o Q ∉ L := fun h =>
    hAQ.not_subset hK ((hoAL _ (mem_insert_self o Q)).1 h) (subset_insert o Q)
  have hoL : {o} ∈ L := (hoAL _ (mem_singleton_self o)).2 ho
  have hQL : Q ∈ L := (hAQ.symm hK).mem
  have h₂ : Carries o d L (Pachner.exchange L Q {a}) Q {a} := by
    by_cases hQ : 2 ≤ Q.card
    · obtain ⟨y, hy⟩ := hAQ.nonempty_right
      set X := insert a (Q.erase y)
      have hl := link_insert_erase_exchange hL hQL haL hy
      have hX : X ∈ Pachner.exchange L Q {a} := by
        have : ∅ ∈ Pachner.link (Pachner.exchange L Q {a}) X :=
          hl ▸ (hL.link hQL).empty_mem
        simpa [Pachner.mem_link] using this
      have hoX : o ∉ X := by
        simp only [X, mem_insert, mem_erase, not_or, not_and]
        exact ⟨Ne.symm hao, fun _ => hoQ⟩
      obtain ⟨hcard, hsph⟩ := hM.isSphere_link (hL.exchange hAQ.nonempty_right _) (by omega)
        (insert_nonempty _ _) hoX hX
      have hXcard : X.card = Q.card := by
        rw [card_insert_of_notMem fun h => haQ (mem_of_mem_erase h), card_erase_add_one hy]
      rw [hl, hXcard] at hsph
      rw [hXcard] at hcard
      exact carries_exchange_singleton hL hoL hQ hQL hoQL hcard hsph haL
    · obtain ⟨q, rfl⟩ : ∃ q, Q = {q} := card_eq_one.1 (by
        have := hAQ.nonempty_right.card_pos
        omega)
      have hqa : q ≠ a := fun e => haQ (mem_singleton.2 e.symm)
      have hqo : o ≠ q := fun e => hoQ (mem_singleton.2 e)
      rw [Pachner.exchange_singleton_singleton hL haL hqa] at hM
      refine (carriesRename_swap hL ?_ hd hoL hQL hoQL haL).carries_exchange hL haL hqa
      have := hM.rename (Equiv.swap q a)
      rwa [Equiv.swap_apply_of_ne_of_ne hqo (Ne.symm hao), Pachner.rename_rename,
        show (⇑(Equiv.swap q a) ∘ ⇑(Equiv.swap q a)) = id from
          funext fun z => Equiv.swap_apply_self q a z, Pachner.rename_id] at this
  have key : ∀ {ω ω' ωM : (Fin (d + 1) → V) → ℤ}, IsTopCycle d K ω → IsTopCycle d L ω' →
      Agree A {a} ω ωM → Agree Q {a} ω' ωM → Agree A Q ω ω' := by
    intro ω ω' ωM hω hω' hA hQ g hAg hQg
    by_cases hag : a ∈ univ.image g
    · rw [show ω g = 0 from by_contra fun e => ha _ (hω.mem_of_ne_zero g e).2 hag]
      by_contra e
      exact haL _ (hω'.mem_of_ne_zero g e).2 hag
    · rw [← singleton_subset_iff] at hag
      rw [← hA g hAg hag, hQ g hQg hag]
  refine ⟨fun ω hω => ?_, fun ω' hω' => ?_⟩
  · obtain ⟨ωM, hωM, hag, hs⟩ := h₁.1 ω hω
    obtain ⟨ω', hω', hag', hs'⟩ := h₂.2 ωM hωM
    exact ⟨ω', hω', key hω hω' hag hag', hs.trans hs'.symm⟩
  · obtain ⟨ωM, hωM, hag', hs'⟩ := h₂.1 ω' hω'
    obtain ⟨ω, hω, hag, hs⟩ := h₁.2 ωM hωM
    exact ⟨ω, hω, key hω hω' hag hag', hs.trans hs'.symm⟩

/-- An exchange at a face making no face with `o`, or a renaming fixing `o` and the vertices
joined to it. -/
def InnerStep (o : V) (K L : Set (Finset V)) : Prop :=
  (∃ A Q, Pachner.IsExchange K A Q ∧ insert o A ∉ K ∧ o ∉ Q ∧ L = Pachner.exchange K A Q) ∨
    ∃ π : Equiv.Perm V, π o = o ∧ (∀ x, {o, x} ∈ K → π x = x) ∧ L = Pachner.rename π K

/-- An exchange or renaming away from `o` with cycles: they agree off the faces exchanged, or
are renamed. -/
def SignedInnerStep (o : V) (d : ℕ) (s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)) : Prop :=
  (IsTopCycle d t.1 t.2 ∧ ∃ A Q, Pachner.IsExchange s.1 A Q ∧ insert o A ∉ s.1 ∧ o ∉ Q ∧
      t.1 = Pachner.exchange s.1 A Q ∧ Agree A Q s.2 t.2) ∨
    ∃ π : Equiv.Perm V, π o = o ∧ (∀ x, {o, x} ∈ s.1 → π x = x) ∧
      t.1 = Pachner.rename π s.1 ∧ t.2 = pushCycle π s.2

/-- An exchange away from `o` carries a cycle to any cycle that agrees with it off the exchange. -/
theorem signedMoves_exchange (hK : Pachner.IsFiniteComplex K)
    (hlinks : SphereLinks o (d + 1) K) (hd : 1 ≤ d) (ho : {o} ∈ K) {A Q : Finset V}
    (hAQ : Pachner.IsExchange K A Q) (hoA : insert o A ∉ K) (hoQ : o ∉ Q)
    {ω ω' : (Fin (d + 1) → V) → ℤ} (hω : IsTopCycle d K ω)
    (hω' : IsTopCycle d (Pachner.exchange K A Q) ω') (hag : Agree A Q ω ω') :
    SignedMoves o d (K, ω) (Pachner.exchange K A Q, ω') := by
  obtain ⟨ω₁, hω₁, hag₁, hs⟩ := (carries_exchange hK hlinks hd ho hAQ hoA hoQ).1 ω hω
  have : ω' = ω₁ := hω₁.eq_of_agree hω' (fun t ht => ht.1) hAQ.nonempty_right fun g hA hQ =>
    (hag g hA hQ).trans (hag₁ g hA hQ).symm
  exact this ▸ hs

/-- Chains of exchanges and renamings away from `o` are chains of bistellar moves away from
`o`. -/
theorem moves_of_innerStep (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (d + 1) K)
    (hd : 1 ≤ d) (ho : {o} ∈ K) (h : Relation.ReflTransGen (InnerStep o) K L) :
    Moves o (d + 1) K L := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨A, Q, hAQ, hoA, hoQ, rfl⟩ | ⟨π, hπo, hπ, rfl⟩
    · exact (carries_exchange (ih.isFiniteComplex hK) (ih.sphereLinks hlinks) hd
        (ih.apex_mem ho) hAQ hoA hoQ).moves
    · exact (carriesRename (ih.isFiniteComplex hK) (ih.sphereLinks hlinks) hd
        (ih.apex_mem ho) π hπo hπ).1

/-- Chains of exchanges and renamings with cycles are chains of moves with cycles. -/
theorem signedMoves_of_signedInnerStep {s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)}
    (hK : Pachner.IsFiniteComplex s.1) (hlinks : SphereLinks o (d + 1) s.1) (hd : 1 ≤ d)
    (ho : {o} ∈ s.1) (hω : IsTopCycle d s.1 s.2)
    (h : Relation.ReflTransGen (SignedInnerStep o d) s t) : SignedMoves o d s t := by
  induction h with
  | refl => exact .refl
  | @tail u w _ hstep ih =>
    refine ih.trans ?_
    have hu := ih.moves
    have hu' := ih.isTopCycle hω
    obtain ⟨L, ω'⟩ := w
    rcases hstep with ⟨hw, A, Q, hAQ, hoA, hoQ, rfl, hag⟩ | ⟨π, hπo, hπ, rfl, rfl⟩
    · exact signedMoves_exchange (hu.isFiniteComplex hK) (hu.sphereLinks hlinks) hd
        (hu.apex_mem ho) hAQ hoA hoQ hu' hw hag
    · exact (carriesRename (hu.isFiniteComplex hK) (hu.sphereLinks hlinks) hd
        (hu.apex_mem ho) π hπo hπ).2 _ hu'

end DefectTQFT.Away
