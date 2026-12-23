/-
Vertices and faces after contracting an arc of a map.
-/
import Canon.Lemmas.ColoredJones.Tail.ContractionState

/-!
# Vertices and faces of a contracted map

The arc at `d` may be contracted when its two ends are at different vertices, or when the second
follows the first around their vertex.  The new vertex is the union of the old one or two without
the two ends, the faces lose the two steps along the arc and keep their turns, and Euler's
formula is kept.

## Main results

* `ColoredJones.Tail.ContractionState.sameCycle_rot_contract`: the vertices.
* `ColoredJones.Tail.ContractionState.facePerm_contract`,
  `ColoredJones.Tail.ContractionState.faceSum_contract`: the faces and their turns.
* `ColoredJones.Tail.ContractionState.euler_contract`: Euler's formula.
-/

open Equiv Finset

namespace ColoredJones.Tail

namespace ContractionState

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R] {P : ContractionState G R}
variable {η A : Rˣ} {N : ℕ} {a b d : G} {S : ℤ}

/-- The arc at `d` joins inner darts that lie at different vertices or follow each other. -/
structure Contracts (P : ContractionState G R) (a b d : G) : Prop where
  left : d ∈ P.inner a b
  right : P.flip d ∈ P.inner a b
  cases : ¬ P.rot.SameCycle d (P.flip d) ∨ P.rot d = P.flip d

namespace Contracts

omit [CommRing R] in
/-- The two ends of a contracted arc differ. -/
theorem ne (hc : P.Contracts a b d) : d ≠ P.flip d :=
  fun e => (mem_inner.1 hc.left).1 e.symm

/-- The end `d` of a contractible arc is not alone at its vertex. -/
theorem rot_ne_self (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) : P.rot d ≠ d :=
  h.rot_ne (mem_inner.1 hc.left).1

/-- The other end of a contractible arc is not alone at its vertex. -/
theorem rot_flip_ne_self (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    P.rot (P.flip d) ≠ P.flip d :=
  h.rot_ne (mem_inner.1 hc.right).1

/-- The successor of the other end around its vertex is not `d`. -/
theorem rot_flip_ne (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    P.rot (P.flip d) ≠ d :=
  h.rot_flip_ne hc.left hc.right hc.cases

/-- In the second case the dart `flip d` is a face by itself. -/
theorem faceWeight_flip (h : P.Contractible η A N a b S) (hc : P.Contracts a b d)
    (hs : P.rot d = P.flip d) : P.corner d + P.turn d = 4 := by
  have hfix : P.facePerm (P.flip d) = P.flip d := by
    rw [facePerm, Perm.mul_apply, h.flip_flip, hs]
  have hr := mem_inner.1 hc.right
  have := h.face_pos (P.flip d) hr.1
    (fun e => hr.2.1 (e.eq_of_left hfix))
    (fun e => hr.2.2 (e.eq_of_left hfix))
  rw [faceSum, Perm.cycleFinset_of_apply_eq hfix, sum_singleton, faceWeight, h.flip_flip,
    h.turn_flip d (mem_inner.1 hc.left).1, sub_neg_eq_add] at this
  exact this

end Contracts

/-- After contraction the end `d` is alone at its vertex. -/
theorem rot_contract_self (hc : P.Contracts a b d) : (P.contract η N d).rot d = d := by
  show ((swap d (P.flip d) * P.rot).deletePoint d).deletePoint (P.flip d) d = d
  rw [Perm.deletePoint_apply_of_ne _ hc.ne, Perm.deletePoint_apply_self, if_neg hc.ne]

omit [Fintype G] in
/-- After contraction the other end is alone at its vertex. -/
theorem rot_contract_flip : (P.contract η N d).rot (P.flip d) = P.flip d :=
  Perm.deletePoint_apply_self _ _

/-- The new rotation. -/
theorem rot_contract_apply (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) {y : G}
    (h₁ : y ≠ d) (h₂ : y ≠ P.flip d) :
    (P.contract η N d).rot y = if P.rot y = d then P.rot (P.flip d) else
      if P.rot y = P.flip d then P.rot d else P.rot y := by
  show ((swap d (P.flip d) * P.rot).deletePoint d).deletePoint (P.flip d) y = _
  have hs : (swap d (P.flip d) * P.rot) (P.flip d) = P.rot (P.flip d) := by
    rw [Perm.mul_apply]
    exact swap_apply_of_ne_of_ne (hc.rot_flip_ne h) (hc.rot_flip_ne_self h)
  have hd' : (swap d (P.flip d) * P.rot).deletePoint d (P.flip d) = P.rot (P.flip d) := by
    rw [Perm.deletePoint_apply_of_ne _ hc.ne.symm, hs, if_neg (hc.rot_flip_ne h)]
  rw [Perm.deletePoint_apply_of_ne _ h₂, hd', Perm.deletePoint_apply_of_ne _ h₁]
  simp only [Perm.mul_apply]
  by_cases e₁ : P.rot y = d
  · simp only [e₁, swap_apply_left, hc.ne.symm, ↓reduceIte]
  · by_cases e₂ : P.rot y = P.flip d
    · have e₃ : P.rot d ≠ P.flip d := fun e => h₁ (P.rot.injective (e₂.trans e.symm))
      simp only [e₂, swap_apply_right, swap_apply_of_ne_of_ne (hc.rot_ne_self h) e₃, e₃,
        hc.ne.symm, ↓reduceIte]
    · simp only [swap_apply_of_ne_of_ne e₁ e₂, e₁, e₂, ↓reduceIte]

/-- The new boundary walk drops the two steps along the arc. -/
theorem facePerm_contract (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    (P.contract η N d).facePerm =
      (P.facePerm.deletePoint d).deletePoint (P.flip d) := by
  have e₁ : P.facePerm d = P.rot (P.flip d) := rfl
  have e₂ : P.facePerm (P.flip d) = P.rot d := by rw [facePerm, Perm.mul_apply, h.flip_flip]
  have e₃ : P.facePerm.deletePoint d (P.flip d) =
      if P.rot d = d then P.rot (P.flip d) else P.rot d := by
    rw [Perm.deletePoint_apply_of_ne _ hc.ne.symm, e₂, e₁]
  rw [if_neg (hc.rot_ne_self h)] at e₃
  ext y
  rw [facePerm, Perm.mul_apply]
  by_cases h₁ : y = d
  · subst h₁
    rw [flip_contract_self, rot_contract_self hc, Perm.deletePoint_apply_of_ne _ hc.ne,
      Perm.deletePoint_apply_self, if_neg hc.ne]
  by_cases h₂ : y = P.flip d
  · subst h₂
    rw [flip_contract_flip h, rot_contract_flip, Perm.deletePoint_apply_self]
  rw [flip_contract_of_ne h h₁ h₂,
    rot_contract_apply h hc (fun e => h₂ (by rw [← e, h.flip_flip]))
      (fun e => h₁ (P.flip.injective e)),
    Perm.deletePoint_apply_of_ne _ h₂, e₃, Perm.deletePoint_apply_of_ne _ h₁, e₁]
  simp only [facePerm, Perm.mul_apply]
  by_cases c₁ : P.rot (P.flip y) = d
  · simp only [c₁, hc.rot_flip_ne_self h, ↓reduceIte]
  · by_cases c₂ : P.rot (P.flip y) = P.flip d
    · simp only [c₂, hc.ne.symm, ↓reduceIte]
    · simp only [c₁, c₂, ↓reduceIte]

/-- The vertices of the contracted map. -/
theorem sameCycle_rot_contract (hc : P.Contracts a b d) {y z : G}
    (hy : y ≠ d ∧ y ≠ P.flip d) (hz : z ≠ d ∧ z ≠ P.flip d) :
    (P.contract η N d).rot.SameCycle y z ↔ P.rot.SameCycle y z ∨
      (P.rot.SameCycle y d ∧ P.rot.SameCycle (P.flip d) z) ∨
      (P.rot.SameCycle y (P.flip d) ∧ P.rot.SameCycle d z) := by
  show (((swap d (P.flip d) * P.rot).deletePoint d).deletePoint (P.flip d)).SameCycle y z ↔ _
  rw [Perm.sameCycle_deletePoint_iff _ hy.2 hz.2, Perm.sameCycle_deletePoint_iff _ hy.1 hz.1]
  rcases hc.cases with hs | hs
  · have hg := Perm.sameCycle_swap_mul_of_not_sameCycle P.rot hs
    have hle : ∀ u v, P.rot.SameCycle u v → (swap d (P.flip d) * P.rot).SameCycle u v :=
      fun u v huv => Perm.sameCycle_setoid_le_swap_mul P.rot hg huv
    constructor
    · intro e
      rcases Perm.merge_of_sameCycle_swap_mul P.rot d (P.flip d) _ le_rfl e with
        e' | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inl e'
      · exact Or.inr (Or.inl ⟨e₁, e₂.symm⟩)
      · exact Or.inr (Or.inr ⟨e₁, e₂.symm⟩)
    · rintro (e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
      · exact hle _ _ e
      · exact (hle _ _ e₁).trans (hg.trans (hle _ _ e₂))
      · exact (hle _ _ e₁).trans (hg.symm.trans (hle _ _ e₂))
  · have hd : P.rot.SameCycle d (P.flip d) := by
      rw [← hs]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have e : swap d (P.flip d) * P.rot = P.rot.deletePoint d := by rw [Perm.deletePoint, hs]
    rw [e, Perm.sameCycle_deletePoint_iff _ hy.1 hz.1]
    exact ⟨Or.inl, fun h => h.elim id fun h => h.elim (fun h => (h.1.trans hd).trans h.2)
      fun h => (h.1.trans hd.symm).trans h.2⟩

/-- The darts of the one or two vertices of the arc. -/
def joined (P : ContractionState G R) (d : G) : Finset G :=
  P.rot.cycleFinset d ∪ P.rot.cycleFinset (P.flip d)

omit [CommRing R] in
/-- The joined vertex consists of what shares a vertex with either end of the arc. -/
theorem mem_joined {y : G} :
    y ∈ P.joined d ↔ P.rot.SameCycle d y ∨ P.rot.SameCycle (P.flip d) y := by
  simp [joined]

/-- Contraction keeps the inner arcs other than the two ends. -/
theorem mem_inner_contract (h : P.Contractible η A N a b S) {y : G} :
    y ∈ (P.contract η N d).inner a b ↔ y ∈ P.inner a b ∧ y ≠ d ∧ y ≠ P.flip d := by
  rw [mem_inner, flip_contract_ne_iff h, mem_inner]
  tauto

/-- The cycle of a dart of the new vertex. -/
theorem cycleFinset_contract_of_mem (hc : P.Contracts a b d) {y : G}
    (hy : y ≠ d ∧ y ≠ P.flip d) (hmem : y ∈ P.joined d) :
    (P.contract η N d).rot.cycleFinset y = ((P.joined d).erase d).erase (P.flip d) := by
  ext z
  simp only [Perm.mem_cycleFinset, mem_erase]
  constructor
  · intro e
    have hz₁ : z ≠ d := fun ez =>
      hy.1 ((ez ▸ e : (P.contract η N d).rot.SameCycle y d).eq_of_right (rot_contract_self hc))
    have hz₂ : z ≠ P.flip d := fun ez =>
      hy.2 ((ez ▸ e : (P.contract η N d).rot.SameCycle y (P.flip d)).eq_of_right rot_contract_flip)
    refine ⟨hz₂, hz₁, mem_joined.2 ?_⟩
    rcases (sameCycle_rot_contract hc hy ⟨hz₁, hz₂⟩).1 e with e | ⟨-, e⟩ | ⟨-, e⟩
    · exact (mem_joined.1 hmem).imp (·.trans e) (·.trans e)
    · exact Or.inr e
    · exact Or.inl e
  · rintro ⟨hz₂, hz₁, hz⟩
    refine (sameCycle_rot_contract hc hy ⟨hz₁, hz₂⟩).2 ?_
    rcases mem_joined.1 hmem with e | e <;> rcases mem_joined.1 hz with e' | e'
    · exact Or.inl (e.symm.trans e')
    · exact Or.inr (Or.inl ⟨e.symm, e'⟩)
    · exact Or.inr (Or.inr ⟨e.symm, e'⟩)
    · exact Or.inl (e.symm.trans e')

/-- The cycle of a dart of another vertex. -/
theorem cycleFinset_contract_of_notMem (hc : P.Contracts a b d) {y : G}
    (hmem : y ∉ P.joined d) :
    (P.contract η N d).rot.cycleFinset y = P.rot.cycleFinset y := by
  rw [mem_joined, not_or] at hmem
  have hy : y ≠ d ∧ y ≠ P.flip d :=
    ⟨fun e => hmem.1 (e ▸ Perm.SameCycle.refl _ _), fun e => hmem.2 (e ▸ Perm.SameCycle.refl _ _)⟩
  ext z
  simp only [Perm.mem_cycleFinset]
  constructor
  · intro e
    have hz₁ : z ≠ d := fun ez =>
      hy.1 ((ez ▸ e : (P.contract η N d).rot.SameCycle y d).eq_of_right (rot_contract_self hc))
    have hz₂ : z ≠ P.flip d := fun ez =>
      hy.2 ((ez ▸ e : (P.contract η N d).rot.SameCycle y (P.flip d)).eq_of_right rot_contract_flip)
    rcases (sameCycle_rot_contract hc hy ⟨hz₁, hz₂⟩).1 e with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e.symm hmem.1
    · exact absurd e.symm hmem.2
  · intro e
    exact (sameCycle_rot_contract hc hy ⟨fun ez => hmem.1 (ez ▸ e).symm,
      fun ez => hmem.2 (ez ▸ e).symm⟩).2 (Or.inl e)

/-- The turns along the faces are kept. -/
theorem faceSum_contract (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) {g : G}
    (hg : g ≠ d ∧ g ≠ P.flip d) : (P.contract η N d).faceSum g = P.faceSum g := by
  set f₁ := P.facePerm.deletePoint d with hf₁
  set w : G → ℤ := fun z => P.faceWeight z + if P.facePerm z = d then P.faceWeight d else 0
  have hfd : P.facePerm (P.flip d) ≠ d := by
    rw [facePerm, Perm.mul_apply, h.flip_flip]
    exact hc.rot_ne_self h
  rw [faceSum, facePerm_contract h hc, faceSum,
    ← Perm.sum_cycleFinset_deletePoint P.facePerm P.faceWeight hg.1,
    ← Perm.sum_cycleFinset_deletePoint f₁ w hg.2]
  refine sum_congr rfl fun z hz => ?_
  rw [Perm.cycleFinset_deletePoint _ hg.2, Perm.cycleFinset_deletePoint _ hg.1] at hz
  simp only [mem_erase] at hz
  obtain ⟨hz₂, hz₁, -⟩ := hz
  have e₁ : P.rot (P.flip z) = P.facePerm z := rfl
  have e₂ : f₁ z = P.flip d ↔ P.facePerm z = P.flip d := by
    rw [hf₁, Perm.deletePoint_apply_of_ne _ hz₁]
    split_ifs with e
    · rw [e]
      exact iff_of_false (hc.rot_flip_ne_self h) hc.ne
    · exact Iff.rfl
  simp only [w, faceWeight, contract_turn, flip_contract_of_ne h hz₁ hz₂, contract_corner, e₁,
    if_neg hfd, h.flip_flip, h.turn_flip d (mem_inner.1 hc.left).1, e₂]
  split_ifs <;> ring

/-- Euler's formula is kept. -/
theorem euler_contract (h : P.Contractible η A N a b S) (hc : P.Contracts a b d) :
    2 * (Nat.card (Quotient (Perm.SameCycle.setoid (P.contract η N d).rot)) +
      Nat.card (Quotient (Perm.SameCycle.setoid (P.contract η N d).facePerm))) +
        3 * (P.contract η N d).live.card = 4 * Fintype.card G + 4 := by
  have hlive : (P.contract η N d).live.card + 2 = P.live.card := by
    have m₁ : d ∈ P.live := mem_live.2 (mem_inner.1 hc.left).1
    have m₂ : P.flip d ∈ P.live.erase d :=
      mem_erase.2 ⟨hc.ne.symm, mem_live.2 (mem_inner.1 hc.right).1⟩
    rw [live_contract h, ← card_erase_add_one m₁, ← card_erase_add_one m₂]
  rw [facePerm_contract h hc,
    show (P.contract η N d).rot =
      ((swap d (P.flip d) * P.rot).deletePoint d).deletePoint (P.flip d) from rfl]
  have hφd : P.facePerm d = P.rot (P.flip d) := rfl
  have hφd' : P.facePerm (P.flip d) = P.rot d := by
    rw [facePerm, Perm.mul_apply, h.flip_flip]
  have hsd' : (swap d (P.flip d) * P.rot) (P.flip d) = P.rot (P.flip d) :=
    swap_apply_of_ne_of_ne (hc.rot_flip_ne h) (hc.rot_flip_ne_self h)
  have c₂ := Perm.card_cycles_deletePoint ((swap d (P.flip d) * P.rot).deletePoint d)
    (x := P.flip d) (by
      rw [Perm.deletePoint_apply_of_ne _ hc.ne.symm, hsd', if_neg (hc.rot_flip_ne h)]
      exact hc.rot_flip_ne_self h)
  have c₃ := Perm.card_cycles_deletePoint P.facePerm (x := d) (hφd ▸ hc.rot_flip_ne h)
  have he := h.euler
  rcases hc.cases with hs | hs
  · have hne : P.rot d ≠ P.flip d := fun e => hs (e ▸ Perm.sameCycle_apply_right.2
      (Perm.SameCycle.refl _ _))
    have c₀ := Perm.card_cycles_swap_mul_of_not_sameCycle P.rot hs
    have c₁ := Perm.card_cycles_deletePoint (swap d (P.flip d) * P.rot) (x := d) (by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hc.rot_ne_self h) hne]
      exact hc.rot_ne_self h)
    have c₄ := Perm.card_cycles_deletePoint (P.facePerm.deletePoint d) (x := P.flip d) (by
      rw [Perm.deletePoint_apply_of_ne _ hc.ne.symm, hφd', if_neg (hc.rot_ne_self h)]
      exact hne)
    omega
  · have e : swap d (P.flip d) * P.rot = P.rot.deletePoint d := by rw [Perm.deletePoint, hs]
    have c₀ := Perm.card_cycles_deletePoint P.rot (x := d) (hc.rot_ne_self h)
    have c₁ : (swap d (P.flip d) * P.rot).deletePoint d = P.rot.deletePoint d := by
      rw [e]
      exact Perm.deletePoint_of_apply_eq _ (Perm.deletePoint_apply_self _ _)
    have c₄ : (P.facePerm.deletePoint d).deletePoint (P.flip d) = P.facePerm.deletePoint d := by
      refine Perm.deletePoint_of_apply_eq _ ?_
      rw [Perm.deletePoint_apply_of_ne _ hc.ne.symm, hφd', if_neg (hc.rot_ne_self h), hs]
    rw [c₁] at c₂ ⊢
    rw [c₄]
    omega

end ContractionState

end ColoredJones.Tail
