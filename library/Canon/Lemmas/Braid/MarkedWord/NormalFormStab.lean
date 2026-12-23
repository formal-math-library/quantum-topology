/-
Stabilisation and renumbering of the marks for normal forms of marked braid words.
-/
import Canon.Lemmas.Braid.MarkedWord.NormalForm

/-!
# Stabilisation and renumbering for normal forms

Adding a strand to a marked word and renumbering its marks act on the normal form "contacts,
permutation" of `Braid.MarkedWord.toQ` in the evident way; this gives the last two moves of the
pairs "contacts, permutation": adding a slot without contacts, and renumbering the marks.

## Main results

* `Braid.MarkedWord.contact_apply_left_right`: a contact is a conjugate, by the class of a
  permutation, of a marked letter followed by the class of its transposition; so the contacts
  are determined by the marked letters and the classes of the permutations.
* `Braid.MarkedWord.liftHom_contact`, `Braid.MarkedWord.renameHom_contact`: adding a strand
  keeps the two slots of a contact, and renumbering the marks renumbers its mark.
* `Braid.MarkedWord.toQ_stab`, `Braid.MarkedWord.renameHom_toQ`: the two operations on normal
  forms.
* `Braid.MarkedWord.ce_stab`, `Braid.MarkedWord.ce_rename`: the two moves.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-! ### The extension of a permutation by a fixed last slot -/

/-- The extension acts on the old slots as the permutation. -/
private theorem upPerm_castSucc (p : Equiv.Perm (Fin n)) (x : Fin n) :
    upPerm p x.castSucc = (p x).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image p Fin.castSuccEmb x

/-- The extension fixes the new slot. -/
private theorem upPerm_last (p : Equiv.Perm (Fin n)) : upPerm p (Fin.last n) = Fin.last n := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨x, hx⟩
  exact Fin.castSucc_ne_last x hx

/-- The extension of an inverse is the inverse of the extension. -/
private theorem upPerm_inv (p : Equiv.Perm (Fin n)) : upPerm p⁻¹ = (upPerm p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← upPerm_mul, inv_mul_cancel, upPerm_one]

/-- The extension of a transposition is the transposition of the same two slots. -/
private theorem upPerm_swap (x y : Fin n) :
    upPerm (Equiv.swap x y) = Equiv.swap x.castSucc y.castSucc := by
  ext z
  induction z using Fin.lastCases with
  | last =>
    rw [upPerm_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last x).symm
      (Fin.castSucc_ne_last y).symm]
  | cast z =>
    rw [upPerm_castSucc, Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.castSucc_inj]
    split_ifs <;> rfl

/-! ### Contacts -/

/-- The contact of the images, under a permutation `g`, of the two slots of the generator `i`
is the conjugate by the class of `g` of the marked letter `(i, j)` followed by the class of the
transposition of its two slots. So the contacts are determined by the marked letters and the
classes of the permutations. -/
theorem contact_apply_left_right (g : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (j : Fin k) :
    contact j (g (left i)) (g (right i)) =
      permHom n k g * mkQ [(i, Sum.inr j)] * ↑(permHom n k (BraidGroup.adjSwap n i))⁻¹ *
        ↑(permHom n k g)⁻¹ := by
  rw [mkQ_inr, ← mul_assoc, mul_assoc _ _ (↑(permHom n k (BraidGroup.adjSwap n i))⁻¹ : Q n k),
    Units.mul_inv, mul_one, permHom_mul_contact, mul_assoc, Units.mul_inv, mul_one]

/-- Two different slots are the images, under some permutation, of the two slots of a
generator. -/
private theorem exists_perm_left_right {a b : Fin n} (h : a ≠ b) :
    ∃ (i : Fin (n - 1)) (g : Equiv.Perm (Fin n)), g (left i) = a ∧ g (right i) = b := by
  have hn : 2 ≤ n := by
    by_contra hn
    exact h (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  let i : Fin (n - 1) := ⟨0, by omega⟩
  have hlr : left i ≠ right i := by
    intro h'
    have := congrArg Fin.val h'
    simp [left, right] at this
  refine ⟨i, Equiv.swap (Equiv.swap (left i) a (right i)) b * Equiv.swap (left i) a, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ h
    intro h'
    apply hlr
    have := congrArg (Equiv.swap (left i) a) h'
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
    exact this
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Adding a strand sends the contact of two slots to the contact of the same two slots. -/
theorem liftHom_contact (j : Fin k) (a b : Fin n) :
    liftHom n k (contact j a b) = contact j a.castSucc b.castSucc := by
  rcases eq_or_ne a b with rfl | h
  · rw [contact_self, contact_self, map_one]
  · obtain ⟨i, g, rfl, rfl⟩ := exists_perm_left_right h
    have hi : i.val < n + 1 - 1 := by have := i.isLt; omega
    have hs : upPerm (BraidGroup.adjSwap n i) = BraidGroup.adjSwap (n + 1) ⟨i.val, hi⟩ :=
      upPerm_swap _ _
    have hl : lift ([(i, Sum.inr j)] : MarkedWord n k) = [(⟨i.val, hi⟩, Sum.inr j)] := rfl
    rw [contact_apply_left_right, map_mul, map_mul, map_mul, ← map_inv, ← map_inv,
      liftHom_permHom, liftHom_permHom, liftHom_permHom, liftHom_mkQ, hl, upPerm_inv, upPerm_inv,
      hs, map_inv, map_inv, ← contact_apply_left_right, ← upPerm_castSucc, ← upPerm_castSucc]
    rfl

/-- Renumbering the marks renumbers the mark of a contact. -/
theorem renameHom_contact (σ : Fin k → Fin k) (j : Fin k) (a b : Fin n) :
    renameHom n σ (contact j a b) = contact (σ j) a b := by
  rcases eq_or_ne a b with rfl | h
  · rw [contact_self, contact_self, map_one]
  · obtain ⟨i, g, rfl, rfl⟩ := exists_perm_left_right h
    have hl : rename σ ([(i, Sum.inr j)] : MarkedWord n k) = [(i, Sum.inr (σ j))] := rfl
    rw [contact_apply_left_right, map_mul, map_mul, map_mul, ← map_inv, ← map_inv,
      renameHom_permHom, renameHom_permHom, renameHom_permHom, renameHom_mkQ, hl, map_inv,
      map_inv, ← contact_apply_left_right]

/-! ### Normal forms -/

/-- Renumbering the marks of a class in normal form renumbers the marks of its contacts. -/
theorem renameHom_toQ (σ : Fin k → Fin k) (d : Data n k) :
    renameHom n σ (toQ d) = toQ (d.rename σ) := by
  unfold toQ
  rw [map_mul, renameHom_permHom, map_list_prod, List.map_map]
  simp only [Data.rename, List.map_map]
  congr 2
  exact List.map_congr_left fun c _ => renameHom_contact σ c.1 c.2.1 c.2.2

/-- The class of the normal form with one more slot, which comes in the cycle just before the
slot `a`: the class with one more strand, followed by the transposition of `a` and the new
slot. -/
theorem toQ_stab (d : Data n k) (a : Fin n) :
    toQ (d.stab a) =
      liftHom n k (toQ d) * permHom (n + 1) k (Equiv.swap a.castSucc (Fin.last n)) := by
  unfold toQ
  rw [map_mul, liftHom_permHom, map_list_prod, List.map_map, mul_assoc, ← Units.val_mul,
    ← map_mul, upPerm_inv]
  simp only [Data.stab, List.map_map, mul_inv_rev, Equiv.swap_inv]
  congr 2
  exact List.map_congr_left fun c _ => (liftHom_contact c.1 c.2.1 c.2.2).symm

/-- Adding a slot without contacts, just before the slot `a` in the cycle, is a stabilisation
between two conjugations. -/
theorem ce_stab (d : Data n k) (a : Fin n) :
    Relation.EqvGen (CE k) ⟨n, toQ d⟩ ⟨n + 1, toQ (d.stab a)⟩ := by
  have hn : 0 < n := a.pos
  have hlt : n - 1 < n := by omega
  have hlt' : n - 1 < n + 1 - 1 := by omega
  obtain ⟨h, hha⟩ : ∃ h : Equiv.Perm (Fin n), h (⟨n - 1, hlt⟩ : Fin n) = a :=
    ⟨Equiv.swap ⟨n - 1, hlt⟩ a, Equiv.swap_apply_left _ _⟩
  have hs : BraidGroup.adjSwap (n + 1) ⟨n - 1, hlt'⟩ =
      Equiv.swap (Fin.castSucc ⟨n - 1, hlt⟩) (Fin.last n) := by
    unfold BraidGroup.adjSwap
    congr 1
    exact Fin.ext (by simp only [Fin.val_last]; omega)
  have hperm : upPerm h * Equiv.swap (Fin.castSucc ⟨n - 1, hlt⟩) (Fin.last n) =
      Equiv.swap a.castSucc (Fin.last n) * upPerm h := by
    rw [Equiv.mul_swap_eq_swap_mul, upPerm_castSucc, upPerm_last, hha]
  have h1 : CE k ⟨n, toQ d⟩ ⟨n, ↑(permHom n k h)⁻¹ * toQ d * permHom n k h⟩ := by
    have := CE.conj (toQ d * (permHom n k h : Q n k)) (↑(permHom n k h)⁻¹ : Q n k)
    rwa [mul_assoc, Units.mul_inv, mul_one, ← mul_assoc] at this
  have h2 := CE.stab hn (↑(permHom n k h)⁻¹ * toQ d * permHom n k h : Q n k)
  have h3 : liftHom n k (↑(permHom n k h)⁻¹ * toQ d * permHom n k h) *
      mkQ [(⟨n - 1, hlt'⟩, Sum.inl true)] =
      (↑(permHom (n + 1) k (upPerm h))⁻¹ * toQ (d.stab a) * permHom (n + 1) k (upPerm h) :
        Q (n + 1) k) := by
    rw [toQ_stab, ← permHom_adjSwap, hs, map_mul, map_mul, ← map_inv, liftHom_permHom,
      liftHom_permHom, upPerm_inv, map_inv, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hperm]
  have h4 : CE k
      ⟨n + 1, ↑(permHom (n + 1) k (upPerm h))⁻¹ * toQ (d.stab a) * permHom (n + 1) k (upPerm h)⟩
      ⟨n + 1, toQ (d.stab a)⟩ := by
    have := CE.conj (↑(permHom (n + 1) k (upPerm h))⁻¹ : Q (n + 1) k)
      (toQ (d.stab a) * (permHom (n + 1) k (upPerm h) : Q (n + 1) k))
    rwa [mul_assoc (toQ (d.stab a)), Units.mul_inv, mul_one, ← mul_assoc] at this
  rw [h3] at h2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2) (Relation.EqvGen.rel _ _ h4))

/-- Renumbering the marks of a normal form is a renumbering of the marks of its class. -/
theorem ce_rename (d : Data n k) (σ : Equiv.Perm (Fin k)) :
    Relation.EqvGen (CE k) ⟨n, toQ d⟩ ⟨n, toQ (d.rename σ)⟩ := by
  rw [← renameHom_toQ]
  exact Relation.EqvGen.rel _ _ (CE.rename σ (toQ d))

end MarkedWord

end Braid
