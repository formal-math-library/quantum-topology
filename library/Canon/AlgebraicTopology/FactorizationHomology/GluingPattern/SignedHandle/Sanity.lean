import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.SignedHandle

/-!
# Tests for the signed positions of handles

For `i < j` write `a < a'` for the feet of the handle `H_i` and `b < b'` for those of `H_j`. The
six signed positions are the six ways to interleave the two pairs:

* `a < b < a' < b'` positively linked, `b < a < b' < a'` negatively linked;
* `a < b < b' < a'` positively nested, `b < a < a' < b'` negatively nested;
* `a < a' < b < b'` positively unlinked, `b < b' < a < a'` negatively unlinked.

The tests compute the six positions on the six gluing patterns with two handles, prove the six
characterisations for every pattern, and compare with the crossing morphisms of the algebra of a
gluing pattern.
-/

namespace GluingPattern.SignedHandleSanity

open CategoryTheory MonoidalCategory

/-- The pattern with two handles whose feet are `a = 0 < b = 1 < b' = 2 < a' = 3`. -/
def nestedPattern : GluingPattern 2 where
  toEquiv := puncturedTorus.foot.trans (Equiv.swap 2 3)
  lt' := by decide

/-- The pattern with two handles whose feet are `a = 0 < a' = 1 < b = 2 < b' = 3`. -/
def unlinkedPattern : GluingPattern 2 where
  toEquiv := puncturedTorus.foot.trans (Equiv.swap 1 2)
  lt' := by decide

/-- The pattern `P` with its two handles exchanged. -/
def exchange (P : GluingPattern 2) : GluingPattern 2 where
  toEquiv := (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)).trans P.foot
  lt' i := by
    have h := P.lt (Equiv.swap 0 1 i)
    simpa using h

/-- The feet `(a, a', b, b')` of the six patterns with two handles. -/
theorem feet_eq :
    (![puncturedTorus.foot (.inl 0), puncturedTorus.foot (.inr 0), puncturedTorus.foot (.inl 1),
        puncturedTorus.foot (.inr 1)] = ![0, 2, 1, 3]) ∧
    (![(exchange puncturedTorus).foot (.inl 0), (exchange puncturedTorus).foot (.inr 0),
        (exchange puncturedTorus).foot (.inl 1), (exchange puncturedTorus).foot (.inr 1)] =
      ![1, 3, 0, 2]) ∧
    (![nestedPattern.foot (.inl 0), nestedPattern.foot (.inr 0), nestedPattern.foot (.inl 1),
        nestedPattern.foot (.inr 1)] = ![0, 3, 1, 2]) ∧
    (![(exchange nestedPattern).foot (.inl 0), (exchange nestedPattern).foot (.inr 0),
        (exchange nestedPattern).foot (.inl 1), (exchange nestedPattern).foot (.inr 1)] =
      ![1, 2, 0, 3]) ∧
    (![unlinkedPattern.foot (.inl 0), unlinkedPattern.foot (.inr 0),
        unlinkedPattern.foot (.inl 1), unlinkedPattern.foot (.inr 1)] = ![0, 1, 2, 3]) ∧
    (![(exchange unlinkedPattern).foot (.inl 0), (exchange unlinkedPattern).foot (.inr 0),
        (exchange unlinkedPattern).foot (.inl 1), (exchange unlinkedPattern).foot (.inr 1)] =
      ![2, 3, 0, 1]) := by
  decide

/-- In the punctured torus, `a < b < a' < b'`: the two handles are positively linked. -/
theorem signedHandlePosition_puncturedTorus :
    puncturedTorus.signedHandlePosition 0 1 (by decide) = (.linked, 1) := by
  decide

/-- With `b < a < b' < a'` the two handles are negatively linked. -/
theorem signedHandlePosition_exchange_puncturedTorus :
    (exchange puncturedTorus).signedHandlePosition 0 1 (by decide) = (.linked, -1) := by
  decide

/-- With `a < b < b' < a'` the two handles are positively nested. -/
theorem signedHandlePosition_nestedPattern :
    nestedPattern.signedHandlePosition 0 1 (by decide) = (.nested, 1) := by
  decide

/-- With `b < a < a' < b'` the two handles are negatively nested. -/
theorem signedHandlePosition_exchange_nestedPattern :
    (exchange nestedPattern).signedHandlePosition 0 1 (by decide) = (.nested, -1) := by
  decide

/-- With `a < a' < b < b'` the two handles are positively unlinked. -/
theorem signedHandlePosition_unlinkedPattern :
    unlinkedPattern.signedHandlePosition 0 1 (by decide) = (.unlinked, 1) := by
  decide

/-- With `b < b' < a < a'` the two handles are negatively unlinked. -/
theorem signedHandlePosition_exchange_unlinkedPattern :
    (exchange unlinkedPattern).signedHandlePosition 0 1 (by decide) = (.unlinked, -1) := by
  decide

/-- The disjoint union of two annuli is the positively unlinked pattern. -/
theorem signedHandlePosition_annulus_sum :
    (annulus.sum annulus).signedHandlePosition 0 1 (by decide) = (.unlinked, 1) := by
  decide

/-- In the surface of genus `g` with one boundary circle, the two handles of the first torus
summand are positively linked, for `g = 1` and `g = 2`. -/
theorem signedHandlePosition_ofGenus :
    (ofGenus 1 0).signedHandlePosition 0 1 (by decide) = (.linked, 1) ∧
    (ofGenus 2 0).signedHandlePosition 0 1 (by decide) = (.linked, 1) ∧
    (ofGenus 2 0).signedHandlePosition 2 3 (by decide) = (.linked, 1) ∧
    (ofGenus 2 0).signedHandlePosition 0 2 (by decide) = (.unlinked, 1) ∧
    (ofGenus 2 0).signedHandlePosition 1 3 (by decide) = (.unlinked, 1) := by
  decide

variable {n : ℕ}

/-- The six signed positions are given by the six chains of the feet `a < a'` of `H_i` and
`b < b'` of `H_j`. -/
theorem signedHandlePosition_eq_iff (P : GluingPattern n) {i j : Fin n} (hij : i < j) :
    (P.signedHandlePosition i j hij = (.linked, 1) ↔
      P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr i) ∧
        P.foot (.inr i) < P.foot (.inr j)) ∧
    (P.signedHandlePosition i j hij = (.linked, -1) ↔
      P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr j) ∧
        P.foot (.inr j) < P.foot (.inr i)) ∧
    (P.signedHandlePosition i j hij = (.nested, 1) ↔
      P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr j) ∧
        P.foot (.inr j) < P.foot (.inr i)) ∧
    (P.signedHandlePosition i j hij = (.nested, -1) ↔
      P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr i) ∧
        P.foot (.inr i) < P.foot (.inr j)) ∧
    (P.signedHandlePosition i j hij = (.unlinked, 1) ↔
      P.foot (.inl i) < P.foot (.inr i) ∧ P.foot (.inr i) < P.foot (.inl j) ∧
        P.foot (.inl j) < P.foot (.inr j)) ∧
    (P.signedHandlePosition i j hij = (.unlinked, -1) ↔
      P.foot (.inl j) < P.foot (.inr j) ∧ P.foot (.inr j) < P.foot (.inl i) ∧
        P.foot (.inl i) < P.foot (.inr i)) := by
  have inj : ∀ x y : Fin n ⊕ Fin n, x ≠ y → (P.foot x : ℕ) ≠ P.foot y := fun x y h e =>
    h (P.foot.injective (Fin.ext e))
  have ha : (P.foot (.inl i) : ℕ) < P.foot (.inr i) := P.lt i
  have hb : (P.foot (.inl j) : ℕ) < P.foot (.inr j) := P.lt j
  have h1 := inj (.inl i) (.inl j) (by simpa using hij.ne)
  have h2 := inj (.inl i) (.inr j) (by simp)
  have h3 := inj (.inr i) (.inl j) (by simp)
  have h4 := inj (.inr i) (.inr j) (by simpa using hij.ne)
  simp only [signedHandlePosition, handlePosition, Prod.mk.injEq, Fin.lt_def]
  clear inj
  split_ifs <;> simp at * <;> omega

/-- The sign is `+` exactly when the handle of smaller index is the one whose first foot comes
first, and `-` exactly when it is the one whose first foot comes second. -/
theorem signedHandlePosition_snd (P : GluingPattern n) {i j : Fin n} (hij : i < j) :
    ((P.signedHandlePosition i j hij).2 = 1 ↔ P.foot (.inl i) < P.foot (.inl j)) ∧
    ((P.signedHandlePosition i j hij).2 = -1 ↔ P.foot (.inl j) < P.foot (.inl i)) := by
  have h : P.foot (.inl i) ≠ P.foot (.inl j) := fun e => hij.ne (by simpa using e)
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [signedHandlePosition, h', h'.not_gt]
  · simp [signedHandlePosition, h', h'.not_gt]

/-- The position of a pair does not depend on the sign: exchanging the two handles of a pattern
with two handles keeps the position and reverses the sign. -/
theorem signedHandlePosition_exchange (P : GluingPattern 2) :
    ((exchange P).signedHandlePosition 0 1 (by decide)).1 =
        (P.signedHandlePosition 0 1 (by decide)).1 ∧
      ((exchange P).signedHandlePosition 0 1 (by decide)).2 =
        -(P.signedHandlePosition 0 1 (by decide)).2 := by
  have h : P.foot (.inl 0) ≠ P.foot (.inl 1) := fun e => by simp at e
  have e0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
  have e1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
  rcases lt_or_gt_of_ne h with h' | h' <;>
    simp [signedHandlePosition, handlePosition, exchange, e0, e1, h', h'.not_gt]

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing morphism of the algebra of a gluing pattern is read off the signed position:
for `i < j` it is `L`, `N` or the braiding for a linked, nested or unlinked pair of sign `+`,
and the inverse for the sign `-`. -/
theorem crossing_eq (P : GluingPattern n) {F : C} (L N : F ⊗ F ≅ F ⊗ F) {i j : Fin n}
    (hij : i < j) :
    P.crossing L N i j =
      (match P.signedHandlePosition i j hij with
        | (.linked, 1) => L.hom
        | (.linked, _) => L.inv
        | (.nested, 1) => N.hom
        | (.nested, _) => N.inv
        | (.unlinked, 1) => (β_ F F).hom
        | (.unlinked, _) => (β_ F F).inv) := by
  have inj : ∀ x y : Fin n ⊕ Fin n, x ≠ y → (P.foot x : ℕ) ≠ P.foot y := fun x y h e =>
    h (P.foot.injective (Fin.ext e))
  have ha : (P.foot (.inl i) : ℕ) < P.foot (.inr i) := P.lt i
  have hb : (P.foot (.inl j) : ℕ) < P.foot (.inr j) := P.lt j
  have h1 := inj (.inl i) (.inl j) (by simpa using hij.ne)
  have h2 := inj (.inl i) (.inr j) (by simp)
  have h3 := inj (.inr i) (.inl j) (by simp)
  have h4 := inj (.inr i) (.inr j) (by simpa using hij.ne)
  clear inj
  simp only [crossing, signedHandlePosition, handlePosition, Fin.is_lt, and_self, dite_true,
    Fin.eta, Fin.lt_def]
  split_ifs <;> first | rfl | (exfalso; dsimp only at *; omega)

end GluingPattern.SignedHandleSanity
