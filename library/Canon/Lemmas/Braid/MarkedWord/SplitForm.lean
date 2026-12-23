/-
Split lists of contacts with the same Gauss word are joined by moves.
-/
import Canon.Lemmas.Braid.MarkedWord.Data
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Split lists of contacts

When every slot has exactly one contact, the slots are the places of the Gauss word and the
contacts are its pairs of equal letters. Two such lists whose Gauss words differ by a rotation
and a renumbering of the marks therefore differ by a renaming of the slots, a renumbering of the
marks, the order of the contacts (which are between disjoint pairs of slots) and the order of
the two slots of each contact.

## Main results

* `Braid.MarkedWord.Data.exists_perm_pow_apply`, `Braid.MarkedWord.Data.conj_eq_of_pow_apply`:
  two permutations that are cycles on all points are conjugate, by a permutation that matches
  the orbits of two given points.
* `Braid.MarkedWord.Data.IsMoveClosed.rel_of_perm`,
  `Braid.MarkedWord.Data.IsMoveClosed.rel_of_forall₂_flip`: reordering contacts between disjoint
  pairs of slots, and exchanging the two slots of some contacts.
* `Braid.MarkedWord.Data.IsMoveClosed.rel_of_turnMarks_eq`: two lists of contacts with the same
  permutation and the same mark at every slot are related.
* `Braid.MarkedWord.Data.IsMoveClosed.rel_of_isSplit`: valid split lists whose Gauss words
  differ by a rotation and a renumbering of the marks are related.
-/

namespace Braid

namespace MarkedWord

namespace Data

variable {m m' n k : ℕ}

/-! ### Permutations with one cycle -/

section Cycle

variable {α : Type*} [Fintype α] {p p' g : Equiv.Perm α} {x x' : α}

/-- A permutation of a finite type all of whose points lie in the cycle of one point is a cycle
on the set of all points. -/
theorem isCycleOn_univ (h : ∀ s, p.SameCycle x s) :
    p.IsCycleOn ((Finset.univ : Finset α) : Set α) := by
  refine ⟨?_, fun a _ b _ => (h a).symm.trans (h b)⟩
  rw [Finset.coe_univ]
  exact p.bijective.bijOn_univ

/-- For a permutation with one cycle the power `τ` moves a point as the power `τ` modulo the
number of points does. -/
theorem pow_mod_card_apply (h : ∀ s, p.SameCycle x s) (τ : ℕ) :
    (p ^ (τ % Fintype.card α)) x = (p ^ τ) x := by
  rw [(isCycleOn_univ h).pow_apply_eq_pow_apply (Finset.mem_univ x), Finset.card_univ]
  exact Nat.mod_modEq τ _

/-- Two permutations of a finite type with one cycle each are matched, along the orbits of two
given points, by a permutation of the type. -/
theorem exists_perm_pow_apply (h : ∀ s, p.SameCycle x s) (h' : ∀ s, p'.SameCycle x' s) :
    ∃ g : Equiv.Perm α, ∀ τ : ℕ, g ((p ^ τ) x) = (p' ^ τ) x' := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
  have key : ∀ {q : Equiv.Perm α} {y : α}, (∀ s, q.SameCycle y s) →
      Function.Bijective fun t : Fin (Fintype.card α) => (q ^ t.val) y := by
    intro q y hq
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun t t' htt => ?_, by simp⟩
    have h1 := ((isCycleOn_univ hq).pow_apply_eq_pow_apply (Finset.mem_univ y)).1 htt
    rw [Finset.card_univ] at h1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h1 t.isLt t'.isLt)
  refine ⟨(Equiv.ofBijective _ (key h)).symm.trans (Equiv.ofBijective _ (key h')), fun τ => ?_⟩
  have e1 : (p ^ τ) x = Equiv.ofBijective _ (key h) ⟨τ % Fintype.card α, Nat.mod_lt τ hpos⟩ :=
    (pow_mod_card_apply h τ).symm
  rw [e1, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact pow_mod_card_apply h' τ

/-- A permutation that matches the orbits of two points under two permutations, the second with
one cycle, conjugates the first permutation to the second. -/
theorem conj_eq_of_pow_apply (h' : ∀ s, p'.SameCycle x' s)
    (hg : ∀ τ : ℕ, g ((p ^ τ) x) = (p' ^ τ) x') : g * p * g⁻¹ = p' := by
  ext y
  obtain ⟨τ, -, rfl⟩ := (isCycleOn_univ h').exists_pow_eq (Finset.mem_univ x') (Finset.mem_univ y)
  have h1 : g⁻¹ ((p' ^ τ) x') = (p ^ τ) x := by
    rw [Equiv.Perm.inv_eq_iff_eq, hg]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply p, ← pow_succ', hg,
    pow_succ', Equiv.Perm.mul_apply]

end Cycle

/-! ### Marks of the slots and the Gauss word -/

/-- Renaming the slots by a permutation moves the marks of the turns with the slots. -/
theorem turnMarks_map_relabelC (cs : List (Fin k × Fin n × Fin n)) (g : Equiv.Perm (Fin n))
    (x : Fin n) : turnMarks (cs.map (relabelC g)) (g x) = turnMarks cs x := by
  have h : ((fun c : Fin k × Fin n × Fin n => decide (c.2.1 = g x ∨ c.2.2 = g x)) ∘ relabelC g) =
      fun c => decide (c.2.1 = x ∨ c.2.2 = x) := by
    funext c
    simp [relabelC]
  unfold turnMarks
  rw [List.filter_map, List.map_map, h]
  rfl

/-- Renumbering the marks renumbers the marks of every turn. -/
theorem turnMarks_map_rename (cs : List (Fin k × Fin n × Fin n)) (σ : Fin k → Fin k)
    (x : Fin n) : turnMarks (cs.map fun c => (σ c.1, c.2)) x = (turnMarks cs x).map σ := by
  unfold turnMarks
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

/-- When every slot has one contact, with the mark `μ x` at the slot `x`, the Gauss word lists
the marks of the slots along the cycle. -/
theorem gauss_eq_map {d : Data n k} {μ : Fin n → Fin k}
    (hμ : ∀ x, turnMarks d.contacts x = [μ x]) (k₀ : Fin n) :
    d.gauss k₀ = (List.range n).map fun τ => μ ((d.perm ^ τ) k₀) := by
  simp only [gauss, hμ]
  exact List.map_eq_flatMap.symm

/-- Rotating the list of the first `n` values of a sequence of period `n` shifts the
sequence. -/
theorem rotate_map_range {β : Type*} (f : ℕ → β) (n r : ℕ) (hf : ∀ i, f (i + n) = f i) :
    ((List.range n).map f).rotate r = (List.range n).map fun i => f (i + r) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hp : Function.Periodic f n := hf
  simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  exact hp.map_mod_nat (i + r)

/-! ### Reordering and flipping contacts -/

section Moves

variable {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}

/-- Contacts between pairwise disjoint pairs of slots may be reordered, inside any list. -/
theorem IsMoveClosed.rel_of_perm (hR : IsMoveClosed R) {l l' : List (Fin k × Fin n × Fin n)}
    (h : l.Perm l')
    (hd : l.Pairwise fun c c' =>
      c.2.1 ≠ c'.2.1 ∧ c.2.1 ≠ c'.2.2 ∧ c.2.2 ≠ c'.2.1 ∧ c.2.2 ≠ c'.2.2)
    (l₁ l₂ : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    R ⟨n, ⟨l₁ ++ l ++ l₂, p⟩⟩ ⟨n, ⟨l₁ ++ l' ++ l₂, p⟩⟩ := by
  induction h generalizing l₁ with
  | nil => exact hR.equiv.refl _
  | cons c _ ih =>
    have h1 := ih (List.pairwise_cons.1 hd).2 (l₁ ++ [c])
    simpa using h1
  | swap c c' l =>
    obtain ⟨h1, h2, h3, h4⟩ := (List.pairwise_cons.1 hd).1 c List.mem_cons_self
    have h5 := hR.swap l₁ (l ++ l₂) c' c p h1 h2 h3 h4
    simpa using h5
  | trans h₁ _ ih₁ ih₂ =>
    refine hR.equiv.trans (ih₁ hd l₁) (ih₂ ((h₁.pairwise_iff ?_).1 hd) l₁)
    rintro c c' ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩

/-- The two slots of some contacts of a list may be exchanged, behind any list. -/
theorem IsMoveClosed.rel_of_forall₂_flip (hR : IsMoveClosed R)
    {l l' : List (Fin k × Fin n × Fin n)}
    (h : List.Forall₂ (fun c c' => c' = c ∨ c' = (c.1, c.2.2, c.2.1)) l l')
    (l₁ : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    R ⟨n, ⟨l₁ ++ l, p⟩⟩ ⟨n, ⟨l₁ ++ l', p⟩⟩ := by
  induction h generalizing l₁ with
  | nil => exact hR.equiv.refl _
  | @cons c c' l l' hc _ ih =>
    have h1 : R ⟨n, ⟨l₁ ++ c :: l, p⟩⟩ ⟨n, ⟨l₁ ++ c' :: l, p⟩⟩ := by
      rcases hc with rfl | rfl
      · exact hR.equiv.refl _
      · exact hR.flip l₁ l c.1 c.2.1 c.2.2 p
    have h2 := ih (l₁ ++ [c'])
    simp only [List.append_assoc, List.singleton_append] at h2
    exact hR.equiv.trans h1 h2

/-- Two lists of contacts with the same permutation, in each of which every mark has exactly
one contact, and with the same mark at every slot, each slot having exactly one contact, are
related: every contact of the second list joins the two slots of the contact of the first list
with the same mark, and these pairs of slots are pairwise disjoint. -/
theorem IsMoveClosed.rel_of_turnMarks_eq (hR : IsMoveClosed R)
    {cs cs' : List (Fin k × Fin n × Fin n)} (p : Equiv.Perm (Fin n))
    (hm : ∀ j : Fin k, (cs.map Prod.fst).count j = 1)
    (hm' : ∀ j : Fin k, (cs'.map Prod.fst).count j = 1) (hne' : ∀ c ∈ cs', c.2.1 ≠ c.2.2)
    (hone : ∀ x, (turnMarks cs x).length = 1) (ht : ∀ x, turnMarks cs x = turnMarks cs' x) :
    R ⟨n, ⟨cs, p⟩⟩ ⟨n, ⟨cs', p⟩⟩ := by
  classical
  have hnd : (cs.map Prod.fst).Nodup := List.nodup_iff_count_le_one.2 fun j => (hm j).le
  have hnd' : (cs'.map Prod.fst).Nodup := List.nodup_iff_count_le_one.2 fun j => (hm' j).le
  -- a contact of the second list is a contact of the first one, or a flipped one
  have key : ∀ c' ∈ cs', c' ∈ cs ∨ (c'.1, c'.2.2, c'.2.1) ∈ cs := by
    intro c' hc'
    have h1 : c'.1 ∈ cs.map Prod.fst := List.count_pos_iff.1 (by rw [hm]; exact one_pos)
    obtain ⟨c, hc, hcj⟩ := List.mem_map.1 h1
    have touch : ∀ y, (c'.2.1 = y ∨ c'.2.2 = y) → (c.2.1 = y ∨ c.2.2 = y) := by
      intro y hy
      have h2 : c'.1 ∈ turnMarks cs' y :=
        List.mem_map.2 ⟨c', List.mem_filter.2 ⟨hc', by simpa using hy⟩, rfl⟩
      rw [← ht y] at h2
      obtain ⟨c₁, hc₁, hc₁j⟩ := List.mem_map.1 h2
      obtain ⟨hc₁m, hc₁t⟩ := List.mem_filter.1 hc₁
      have e : c₁ = c := List.inj_on_of_nodup_map hnd hc₁m hc (hc₁j.trans hcj.symm)
      rw [e] at hc₁t
      simpa using hc₁t
    have hab := hne' c' hc'
    rcases touch c'.2.1 (Or.inl rfl) with ha | ha <;> rcases touch c'.2.2 (Or.inr rfl) with hb | hb
    · exact absurd (ha.symm.trans hb) hab
    · left
      have e : c' = c := Prod.ext hcj.symm (Prod.ext ha.symm hb.symm)
      rw [e]
      exact hc
    · right
      have e : (c'.1, c'.2.2, c'.2.1) = c := Prod.ext hcj.symm (Prod.ext hb.symm ha.symm)
      rw [e]
      exact hc
    · exact absurd (ha.symm.trans hb) hab
  -- the second list with its contacts flipped back
  obtain ⟨g, hg⟩ : ∃ g : Fin k × Fin n × Fin n → Fin k × Fin n × Fin n,
      g = fun c' => if c' ∈ cs then c' else (c'.1, c'.2.2, c'.2.1) := ⟨_, rfl⟩
  have hg1 : ∀ c', (g c').1 = c'.1 := by
    intro c'
    rw [hg]
    dsimp only
    split_ifs <;> rfl
  have hsub : cs'.map g ⊆ cs := by
    intro c'' hc''
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc''
    rw [hg]
    dsimp only
    split_ifs with hmem
    · exact hmem
    · exact (key c' hc').resolve_left hmem
  have hperm : cs.Perm (cs'.map g) := by
    have hnd2 : (cs'.map g).Nodup := by
      have e : (cs'.map g).map Prod.fst = cs'.map Prod.fst := by
        rw [List.map_map]
        exact List.map_congr_left fun c _ => hg1 c
      exact List.Nodup.of_map Prod.fst (e ▸ hnd')
    have hlen : cs.length = (cs'.map g).length := by
      have e : (cs.map Prod.fst).Perm (cs'.map Prod.fst) :=
        List.perm_iff_count.2 fun j => by rw [hm, hm']
      simpa using e.length_eq
    exact ((List.subperm_of_subset hnd2 hsub).perm_of_length_le hlen.le).symm
  -- different contacts of the first list have no slot in common
  have hdisj : cs.Pairwise fun c c' =>
      c.2.1 ≠ c'.2.1 ∧ c.2.1 ≠ c'.2.2 ∧ c.2.2 ≠ c'.2.1 ∧ c.2.2 ≠ c'.2.2 := by
    refine List.Nodup.pairwise_of_forall_ne (List.Nodup.of_map Prod.fst hnd) ?_
    intro c hc c₂ hc₂ hne
    have hx : ∀ x, (c.2.1 = x ∨ c.2.2 = x) → ¬ (c₂.2.1 = x ∨ c₂.2.2 = x) := by
      intro x h1 h2
      have hlen := hone x
      rw [turnMarks, List.length_map] at hlen
      obtain ⟨c₀, h0⟩ := List.length_eq_one_iff.1 hlen
      have m1 : c ∈ cs.filter fun c => c.2.1 = x ∨ c.2.2 = x :=
        List.mem_filter.2 ⟨hc, by simpa using h1⟩
      have m2 : c₂ ∈ cs.filter fun c => c.2.1 = x ∨ c.2.2 = x :=
        List.mem_filter.2 ⟨hc₂, by simpa using h2⟩
      rw [h0] at m1 m2
      exact hne ((List.mem_singleton.1 m1).trans (List.mem_singleton.1 m2).symm)
    exact ⟨fun e => hx _ (Or.inl rfl) (Or.inl e.symm), fun e => hx _ (Or.inl rfl) (Or.inr e.symm),
      fun e => hx _ (Or.inr rfl) (Or.inl e.symm), fun e => hx _ (Or.inr rfl) (Or.inr e.symm)⟩
  have h1 := hR.rel_of_perm hperm hdisj [] [] p
  have h2 := hR.rel_of_forall₂_flip (l := cs'.map g) (l' := cs')
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun c' _ => by
      rw [hg]
      dsimp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl)) [] p
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact hR.equiv.trans h1 h2

end Moves

/-! ### Split lists with the same Gauss word -/

/-- **Split lists with the same Gauss word.** Two valid split lists of contacts whose Gauss
words differ by a rotation and a renumbering of the marks are related by every equivalence
relation closed under the six moves: a renaming of the slots matches the two cycles from the
rotated base point, a renumbering of the marks then gives the same mark at every slot, and the
contacts are reordered and their slots exchanged. -/
theorem IsMoveClosed.rel_of_isSplit {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (e : Data m k) (e' : Data m' k) (x₀ : Fin m) (x₀' : Fin m')
    (he : e.Valid x₀) (he' : e'.Valid x₀') (hs : e.IsSplit) (hs' : e'.IsSplit)
    (hg : ∃ σ : Equiv.Perm (Fin k), e'.gauss x₀' ~r (e.gauss x₀).map σ) :
    R ⟨m, e⟩ ⟨m', e'⟩ := by
  obtain ⟨σ, hσ⟩ := hg
  have hlen := hσ.perm.length_eq
  rw [List.length_map] at hlen
  -- the length of the Gauss word of a split list
  have hsplit : ∀ {N : ℕ} {d : Data N k} (y : Fin N),
      (∀ x : Fin N, (turnMarks d.contacts x).length = 1) → (d.gauss y).length = N := by
    intro N d y hd
    choose μ hμ using fun x => List.length_eq_one_iff.1 (hd x)
    rw [gauss_eq_map hμ]
    simp
  have htriv : ∀ {d : Data 1 k} (y : Fin 1), d.contacts = [] → d.gauss y = [] := by
    intro d y hd
    simp [gauss, hd, turnMarks]
  rcases hs with hs | ⟨rfl, hc⟩
  · rcases hs' with hs' | ⟨rfl, hc'⟩
    · -- both lists have one contact at every slot: the main case
      rw [hsplit x₀' hs', hsplit x₀ hs] at hlen
      subst hlen
      choose μ hμ using fun x => List.length_eq_one_iff.1 (hs x)
      choose μ' hμ' using fun x => List.length_eq_one_iff.1 (hs' x)
      obtain ⟨r, hr⟩ := hσ
      have hc'' : ∀ s, e'.perm.SameCycle ((e'.perm ^ r) x₀') s := fun s =>
        Equiv.Perm.sameCycle_pow_left.2 (he'.cycle s)
      have hcard : (e'.perm ^ m') x₀' = x₀' := by
        have h1 := (isCycleOn_univ he'.cycle).pow_card_apply (Finset.mem_univ x₀')
        rwa [Finset.card_univ, Fintype.card_fin] at h1
      -- the marks along the two cycles, the second one from the rotated base point
      have hmarks : ∀ τ < m',
          μ' ((e'.perm ^ τ) ((e'.perm ^ r) x₀')) = σ (μ ((e.perm ^ τ) x₀)) := by
        rw [gauss_eq_map hμ', gauss_eq_map hμ, rotate_map_range _ _ _ (fun i => by
          simp only [pow_add, Equiv.Perm.mul_apply, hcard]), List.map_map] at hr
        intro τ hτ
        have h1 := List.map_inj_left.1 hr τ (List.mem_range.2 hτ)
        simp only [Function.comp_apply, pow_add, Equiv.Perm.mul_apply] at h1
        exact h1
      -- the renaming of the slots that matches the two cycles
      obtain ⟨g, hg⟩ := exists_perm_pow_apply he.cycle hc''
      have hconj : g * e.perm * g⁻¹ = e'.perm := conj_eq_of_pow_apply hc'' hg
      have ht : ∀ y, turnMarks ((e.contacts.map (relabelC g)).map fun c => (σ c.1, c.2)) y =
          turnMarks e'.contacts y := by
        intro y
        obtain ⟨τ, hτ, rfl⟩ := (isCycleOn_univ hc'').exists_pow_eq
          (Finset.mem_univ ((e'.perm ^ r) x₀')) (Finset.mem_univ y)
        rw [Finset.card_univ, Fintype.card_fin] at hτ
        rw [hμ', hmarks τ hτ, ← hg τ, turnMarks_map_rename, turnMarks_map_relabelC, hμ]
        rfl
      have hm : ∀ j : Fin k,
          (((e.contacts.map (relabelC g)).map fun c => (σ c.1, c.2)).map Prod.fst).count j =
            1 := by
        intro j
        have e1 : ((e.contacts.map (relabelC g)).map fun c => (σ c.1, c.2)).map Prod.fst =
            (e.contacts.map Prod.fst).map σ := by
          simp only [List.map_map]
          rfl
        rw [e1, ← σ.apply_symm_apply j, List.count_map_of_injective _ _ σ.injective]
        exact he.marks _
      have h1 : R ⟨_, e⟩ ⟨_, (e.relabel g).rename σ⟩ :=
        hR.equiv.trans (hR.relabel e g) (hR.rename _ σ)
      have h2 : R ⟨_, (e.relabel g).rename σ⟩ ⟨_, e'⟩ := by
        have e2 : (e.relabel g).rename σ =
            ⟨(e.contacts.map (relabelC g)).map fun c => (σ c.1, c.2), e'.perm⟩ := by
          rw [← hconj]
          rfl
        rw [e2]
        exact hR.rel_of_turnMarks_eq e'.perm hm he'.marks he'.ne
          (fun y => by rw [ht y]; exact hs' y) ht
      exact hR.equiv.trans h1 h2
    · rw [htriv x₀' hc', List.length_nil, hsplit x₀ hs] at hlen
      exact absurd x₀.isLt (by omega)
  · rcases hs' with hs' | ⟨rfl, hc'⟩
    · rw [htriv x₀ hc, List.length_nil, hsplit x₀' hs'] at hlen
      exact absurd x₀'.isLt (by omega)
    · have e1 : e = e' := by
        cases e
        cases e'
        simp only at hc hc'
        subst hc hc'
        congr 1
        exact Subsingleton.elim _ _
      rw [e1]
      exact hR.equiv.refl _

end Data

end MarkedWord

end Braid
