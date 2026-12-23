/-
The normal form of a marked braid word modulo the local relations, and the moves of normal forms.
-/
import Canon.Lemmas.Braid.MarkedWord.Contact

/-!
# Normal forms of marked braid words

Modulo the local relations a marked word is the product of its contacts, in the order of the
word, followed by the class of its permutation (`Braid.MarkedWord.mkQ_eq_toQ`). Conjugation,
stabilisation and renumbering of the marks then give the moves of the pairs of a list of contacts
and a permutation that are used to bring a word into a form determined by its Gauss word.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The class of the marked words with given contacts and permutation: the product of the
contacts followed by the class of the permutation. -/
noncomputable def toQ (d : Data n k) : Q n k :=
  (d.contacts.map fun c => contact c.1 c.2.1 c.2.2).prod * permHom n k d.perm⁻¹

/-- The product of the contacts of a list. -/
private noncomputable def contactProd (cs : List (Fin k × Fin n × Fin n)) : Q n k :=
  (cs.map fun c => contact c.1 c.2.1 c.2.2).prod

/-- The class of given contacts and a given permutation, unfolded. -/
private theorem toQ_eq (cs : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    toQ ⟨cs, p⟩ = contactProd cs * permHom n k p⁻¹ :=
  rfl

/-- The empty product of contacts is the unit. -/
private theorem contactProd_nil : contactProd ([] : List (Fin k × Fin n × Fin n)) = 1 :=
  rfl

/-- The product of the contacts of a list with one more contact in front. -/
private theorem contactProd_cons (c : Fin k × Fin n × Fin n)
    (cs : List (Fin k × Fin n × Fin n)) :
    contactProd (c :: cs) = contact c.1 c.2.1 c.2.2 * contactProd cs := by
  simp [contactProd]

/-- The product of the contacts of two lists put end to end. -/
private theorem contactProd_append (l₁ l₂ : List (Fin k × Fin n × Fin n)) :
    contactProd (l₁ ++ l₂) = contactProd l₁ * contactProd l₂ := by
  simp [contactProd]

/-- A permutation moves through a product of contacts by renaming their slots. -/
private theorem permHom_mul_contactProd (g : Equiv.Perm (Fin n))
    (cs : List (Fin k × Fin n × Fin n)) :
    (permHom n k g : Q n k) * contactProd cs =
      contactProd (cs.map (relabelC g)) * permHom n k g := by
  induction cs with
  | nil => simp [contactProd_nil]
  | cons c cs ih =>
    rw [List.map_cons, contactProd_cons, contactProd_cons, ← mul_assoc, permHom_mul_contact,
      mul_assoc, ih, ← mul_assoc]
    rfl

/-- The permutation of a marked word with one more letter in front. -/
private theorem perm_cons (a : Fin (n - 1) × (Bool ⊕ Fin k)) (w : MarkedWord n k) :
    perm (a :: w) = perm w * BraidGroup.adjSwap n a.1 :=
  strandPerm_cons _ _

/-- The transposition of two neighbouring slots is its own inverse. -/
private theorem adjSwap_inv (i : Fin (n - 1)) :
    (BraidGroup.adjSwap n i)⁻¹ = BraidGroup.adjSwap n i := by
  simp [BraidGroup.adjSwap]

/-- The normal form: the class of a marked word is that of its contacts and its permutation. -/
theorem mkQ_eq_toQ (w : MarkedWord n k) : mkQ w = toQ (ev w) := by
  induction w with
  | nil =>
    have h : perm ([] : MarkedWord n k) = 1 := rfl
    simp [ev, toQ, contacts, h]
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    have hp : (perm ((i, x) :: w))⁻¹ = BraidGroup.adjSwap n i * (perm w)⁻¹ := by
      rw [perm_cons, mul_inv_rev, adjSwap_inv]
    rw [mkQ_cons, ih]
    cases x with
    | inl b =>
      rw [mkQ_inl]
      change _ * toQ ⟨contacts w, perm w⟩ =
        toQ ⟨(contacts w).map (relabelC (BraidGroup.adjSwap n i)), perm ((i, Sum.inl b) :: w)⟩
      rw [toQ_eq, toQ_eq, hp, ← mul_assoc, permHom_mul_contactProd, mul_assoc, map_mul,
        Units.val_mul]
    | inr j =>
      rw [mkQ_inr]
      change _ * toQ ⟨contacts w, perm w⟩ =
        toQ ⟨(j, left i, right i) :: (contacts w).map (relabelC (BraidGroup.adjSwap n i)),
          perm ((i, Sum.inr j) :: w)⟩
      rw [toQ_eq, toQ_eq, hp, contactProd_cons, mul_assoc, ← mul_assoc (permHom n k _ : Q n k),
        permHom_mul_contactProd, mul_assoc, mul_assoc, map_mul, Units.val_mul]

/-- Renaming the slots conjugates the class by the class of the renaming. -/
private theorem toQ_relabel (d : Data n k) (h : Equiv.Perm (Fin n)) :
    toQ (d.relabel h) = permHom n k h * toQ d * ((permHom n k h)⁻¹ : (Q n k)ˣ) := by
  change toQ ⟨d.contacts.map (relabelC h), h * d.perm * h⁻¹⟩ = _ * toQ ⟨d.contacts, d.perm⟩ * _
  have hp : (h * d.perm * h⁻¹)⁻¹ = h * d.perm⁻¹ * h⁻¹ := by
    simp [mul_assoc]
  rw [toQ_eq, toQ_eq, hp, map_mul, map_mul, Units.val_mul, Units.val_mul, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, permHom_mul_contactProd, map_inv, map_inv]

/-- Renaming the slots is a conjugation. -/
theorem ce_relabel (d : Data n k) (h : Equiv.Perm (Fin n)) :
    Relation.EqvGen (CE k) ⟨n, toQ d⟩ ⟨n, toQ (d.relabel h)⟩ := by
  have key := CE.conj (k := k) (((permHom n k h)⁻¹ : (Q n k)ˣ) : Q n k)
    ((permHom n k h : Q n k) * toQ d)
  rw [← mul_assoc, Units.inv_mul, one_mul, ← toQ_relabel] at key
  exact Relation.EqvGen.rel _ _ key

/-- Moving the first contact to the end is a conjugation. -/
theorem ce_rot (c : Fin k × Fin n × Fin n) (cs : List (Fin k × Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) :
    Relation.EqvGen (CE k) ⟨n, toQ ⟨c :: cs, p⟩⟩ ⟨n, toQ ⟨cs ++ [relabelC p.symm c], p⟩⟩ := by
  have key := CE.conj (k := k) (contact c.1 c.2.1 c.2.2)
    (contactProd cs * (permHom n k p⁻¹ : Q n k))
  have h₁ : toQ ⟨c :: cs, p⟩ =
      contact c.1 c.2.1 c.2.2 * (contactProd cs * (permHom n k p⁻¹ : Q n k)) := by
    rw [toQ_eq, contactProd_cons, mul_assoc]
  have h₂ : toQ ⟨cs ++ [relabelC p.symm c], p⟩ =
      contactProd cs * (permHom n k p⁻¹ : Q n k) * contact c.1 c.2.1 c.2.2 := by
    rw [toQ_eq, contactProd_append, contactProd_cons, contactProd_nil, mul_one, mul_assoc,
      mul_assoc, permHom_mul_contact]
    rfl
  rw [h₁, h₂]
  exact Relation.EqvGen.rel _ _ key

/-- Neighbouring contacts between disjoint pairs of slots may be exchanged. -/
theorem toQ_swap (l₁ l₂ : List (Fin k × Fin n × Fin n)) (c c' : Fin k × Fin n × Fin n)
    (p : Equiv.Perm (Fin n)) (h₁ : c.2.1 ≠ c'.2.1) (h₂ : c.2.1 ≠ c'.2.2) (h₃ : c.2.2 ≠ c'.2.1)
    (h₄ : c.2.2 ≠ c'.2.2) :
    toQ ⟨l₁ ++ c :: c' :: l₂, p⟩ = toQ ⟨l₁ ++ c' :: c :: l₂, p⟩ := by
  have h : contact c.1 c.2.1 c.2.2 * contact c'.1 c'.2.1 c'.2.2 =
      contact c'.1 c'.2.1 c'.2.2 * contact c.1 c.2.1 c.2.2 :=
    (contact_commute c.1 c'.1 h₁ h₂ h₃ h₄).eq
  rw [toQ_eq, toQ_eq, contactProd_append, contactProd_append, contactProd_cons,
    contactProd_cons, contactProd_cons, contactProd_cons, ← mul_assoc (contact c.1 _ _), h,
    mul_assoc (contact c'.1 _ _)]

/-- The two slots of a contact may be exchanged. -/
theorem toQ_flip (l₁ l₂ : List (Fin k × Fin n × Fin n)) (j : Fin k) (a b : Fin n)
    (p : Equiv.Perm (Fin n)) :
    toQ ⟨l₁ ++ (j, a, b) :: l₂, p⟩ = toQ ⟨l₁ ++ (j, b, a) :: l₂, p⟩ := by
  rw [toQ_eq, toQ_eq, contactProd_append, contactProd_append, contactProd_cons,
    contactProd_cons, contact_comm]

end MarkedWord

end Braid
