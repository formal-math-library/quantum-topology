import Canon.Lemmas.Braid.Homological.Leray.LaurentParity

/-!
# Families indexed by the ordered pairs of strips

Let `Λ = ℤ[q^{±1}, t^{±1}]` be the group ring of `ℤ × ℤ` and let the plane carry `n` real
punctures, so that there are `n + 1` vertical strips.  A family `x` of elements of `Λ` indexed by
the pairs `k < l` of strips is the same as a family `α` indexed by the ordered pairs of distinct
strips: `x k l = E (α k l) - q ^ (k - l) t⁻¹ E (α l k)`, where `E` is the endomorphism `t ↦ t ^ 2`
of `Λ`.  In these terms the multiplication by `t` exchanges the two indices, and the lattice
`Braid.Leray.stripLattice n` is cut out by three relations for every strip.  This is the form in
which the lattice is compared with the combinations of sheets of the Lawrence–Krammer cover.

## Main definitions

* `Braid.Leray.pairFamily α`, `Braid.Leray.orderedFamily x`: the two translations.
* `Braid.Leray.familyRel₁ α k`, `Braid.Leray.familyRel₂ α k`, `Braid.Leray.familyRel₃ α k`: the
  three relations of the strip `k`.
* `Braid.Leray.twistFamily α`: the exchange of the two indices.

## Main results

* `Braid.Leray.pairFamily_mem_stripLattice_iff`: `pairFamily α` lies in the lattice if and only
  if `α` satisfies the three relations of every strip.
* `Braid.Leray.pairFamily_twistFamily`: the exchange of the indices is the opposite of the
  multiplication by `t`.
-/

namespace Braid

namespace Leray

variable {n : ℕ}

/-- A sum of which one term is given apart from the others. -/
theorem sum_ite_eq_add_sum {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (k : ι)
    (D : M) (g : ι → M) (hg : g k = 0) : ∑ l, (if k = l then D else g l) = D + ∑ l, g l := by
  have h : ∀ l, (if k = l then D else g l) = (if k = l then D else 0) + g l := by
    intro l
    split_ifs with hkl
    · rw [← hkl, hg, add_zero]
    · rw [zero_add]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable (α : Fin (n + 1) → Fin (n + 1) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The first relation of the strip `k` for a family `α` indexed by the ordered pairs of
strips: the sum of the `α k l` minus the sum of the `α l k`. -/
noncomputable def familyRel₁ (k : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  ∑ l, (α k l - α l k)

/-- The second relation of the strip `k` for a family `α` indexed by the ordered pairs of
strips: the sum of the `q ^ (l - k) α k l` minus the sum of the `q ^ (k - l) α l k`, where the
terms with `l < k` of the first sum and the terms with `k < l` of the second sum are divided
by `t`. -/
noncomputable def familyRel₂ (k : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  ∑ l : Fin (n + 1), (monomial ((l : ℤ) - k) (if l < k then -1 else 0) * α k l -
    monomial ((k : ℤ) - l) (if k < l then -1 else 0) * α l k)

/-- The third relation of the strip `k` for a family `α` indexed by the ordered pairs of
strips: the image under `t ↦ 1` of the sum of the `(1 - q ^ (l - k)) α k l`. -/
noncomputable def familyRel₃ (k : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  evalT (∑ l : Fin (n + 1), (1 - monomial ((l : ℤ) - k) 0) * α k l)

/-- The family indexed by the pairs `k < l` of strips attached to a family `α` indexed by the
ordered pairs of strips: its value at `k < l` is `E (α k l) - q ^ (k - l) t⁻¹ E (α l k)`, where
`E` is the endomorphism `t ↦ t ^ 2` of `Λ`. -/
noncomputable def pairFamily : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) := fun p =>
  squareT (α p.1.1 p.1.2) - monomial ((p.1.1 : ℤ) - p.1.2) (-1) * squareT (α p.1.2 p.1.1)

/-- The extension by zero of `pairFamily α` vanishes outside the pairs `k < l`; at a pair `k < l` it
takes the value `squareT (α k l) - q ^ (k - l) * t⁻¹ * squareT (α l k)`. -/
theorem extend_pairFamily (k l : Fin (n + 1)) :
    StripPair.extend (pairFamily α) k l =
      if k < l then squareT (α k l) - monomial ((k : ℤ) - l) (-1) * squareT (α l k) else 0 := by
  unfold StripPair.extend
  split_ifs <;> rfl

/-- The form `stripRelF k` takes the value `squareT (familyRel₁ α k) + t * squareT (familyRel₂ α k)`
at `pairFamily α`. -/
theorem stripRelF_pairFamily (k : Fin (n + 1)) :
    stripRelF k (pairFamily α) =
      squareT (familyRel₁ α k) + monomial 0 1 * squareT (familyRel₂ α k) := by
  unfold stripRelF familyRel₁ familyRel₂
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [extend_pairFamily, extend_pairFamily]
  simp only [map_sub, map_mul, squareT_monomial]
  rcases lt_trichotomy k l with h | h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_neg (not_lt.2 h.le), if_pos h]
    simp only [add_mul, mul_sub, mul_zero, one_mul, monomial_mul_monomial_mul]
    ring_nf
    simp only [monomial_zero_zero, mul_one]
  · subst h
    rw [if_neg (lt_irrefl k)]
    ring
  · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h, if_neg (not_lt.2 h.le)]
    simp only [add_mul, mul_sub, mul_zero, one_mul, monomial_mul_monomial_mul]
    ring_nf
    simp only [monomial_zero_zero, mul_one]

/-- The image under `t ↦ 1` of the value of the form `stripRelG k` at `pairFamily α`, multiplied by
`q ^ k`, is `familyRel₃ α k + evalT (familyRel₂ α k)`. -/
theorem stripRelG_pairFamily (k : Fin (n + 1)) :
    monomial k 0 * evalT (stripRelG k (pairFamily α)) =
      familyRel₃ α k + evalT (familyRel₂ α k) := by
  unfold stripRelG familyRel₃ familyRel₂
  rw [map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [extend_pairFamily, extend_pairFamily]
  simp only [map_sub, map_mul, evalT_monomial, map_one]
  rcases lt_trichotomy k l with h | h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]
    simp only [map_sub, map_mul, evalT_monomial, evalT_squareT, map_zero, sub_mul, mul_sub,
      mul_zero, one_mul, monomial_mul_monomial_mul, sub_zero]
    ring_nf
    simp only [monomial_zero_zero, one_mul]
  · subst h
    rw [if_neg (lt_irrefl k)]
    simp only [map_zero, mul_zero, sub_self, monomial_zero_zero, one_mul, zero_mul, add_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h]
    simp only [map_sub, map_mul, evalT_monomial, evalT_squareT, map_zero, sub_mul, mul_sub,
      mul_zero, one_mul, monomial_mul_monomial_mul, zero_sub, mul_neg]
    ring_nf
    simp only [monomial_zero_zero, one_mul]

/-- A family indexed by the ordered pairs of distinct strips gives a point of the lattice of the
pairs of strips if and only if it satisfies the three relations. -/
theorem pairFamily_mem_stripLattice_iff :
    pairFamily α ∈ stripLattice n ↔
      ∀ k, familyRel₁ α k = 0 ∧ familyRel₂ α k = 0 ∧ familyRel₃ α k = 0 := by
  rw [mem_stripLattice]
  refine forall_congr' fun k => ?_
  rw [stripRelF_pairFamily, mem_span_one_sub_iff]
  have hG := stripRelG_pairFamily α k
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := squareT_add_eq_zero h1
    rw [h2, mul_zero, h4, map_zero, add_zero] at hG
    exact ⟨h3, h4, hG.symm⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h2, h3, map_zero, add_zero] at hG
    refine ⟨?_, (monomial_mul_eq_zero_iff _ _ _).1 hG⟩
    rw [h1, h2, map_zero, mul_zero, add_zero]

/-- The map `pairFamily` is additive. -/
theorem pairFamily_add (β : Fin (n + 1) → Fin (n + 1) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    pairFamily (α + β) = pairFamily α + pairFamily β := by
  funext p
  simp only [pairFamily, Pi.add_apply, map_add]
  ring

/-- The map `pairFamily` commutes with the multiplication by `q ^ a`. -/
theorem pairFamily_monomial_mul (a : ℤ) :
    pairFamily (fun k l => monomial a 0 * α k l) = monomial a 0 • pairFamily α := by
  funext p
  simp only [pairFamily, Pi.smul_apply, smul_eq_mul, map_mul, squareT_monomial, mul_zero]
  ring

/-- The family indexed by the ordered pairs of strips attached to a family `x` indexed by the
pairs `k < l` of strips.  For `k < l` its value at `(k, l)` is the part of even degree in `t` of
`x k l`, with the degrees halved, and its value at `(l, k)` is `-q ^ (l - k) t` times the part of
odd degree of `x k l`, divided by `t` and with the degrees halved; it vanishes on the diagonal. -/
noncomputable def orderedFamily (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (k l : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  evenPart (StripPair.extend x k l) - monomial ((k : ℤ) - l) 1 * oddPart (StripPair.extend x l k)

/-- The family `orderedFamily x` vanishes on the diagonal. -/
theorem orderedFamily_self (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (k : Fin (n + 1)) : orderedFamily x k k = 0 := by
  have h : StripPair.extend x k k = 0 := dif_neg (lt_irrefl k)
  rw [orderedFamily, h, map_zero, map_zero, mul_zero, sub_zero]

/-- A family `x` indexed by the pairs `k < l` of strips is `pairFamily` of `orderedFamily x`. -/
theorem pairFamily_orderedFamily (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    pairFamily (orderedFamily x) = x := by
  funext p
  obtain ⟨⟨k, l⟩, hkl⟩ := p
  have hkl' : k < l := hkl
  have h1 : StripPair.extend x k l = x ⟨(k, l), hkl⟩ := dif_pos hkl'
  have h2 : StripPair.extend x l k = 0 := dif_neg (not_lt.2 hkl'.le)
  show squareT (orderedFamily x k l) -
    monomial ((k : ℤ) - l) (-1) * squareT (orderedFamily x l k) = _
  rw [orderedFamily, orderedFamily, h1, h2, map_zero, map_zero, mul_zero, sub_zero, zero_sub,
    map_neg, map_mul, squareT_monomial, mul_neg, sub_neg_eq_add, monomial_mul_monomial_mul]
  have e1 : (k : ℤ) - l + (l - k) = 0 := by ring
  have e2 : (-1 + 2 * 1 : ℤ) = 1 := by norm_num
  rw [e1, e2]
  exact squareT_evenPart_add _

/-- The element `squareT y - q ^ a * t⁻¹ * squareT z` is `squareT y + t * squareT w`, where `w` is
the opposite of `q ^ a * t⁻¹ * z`. -/
theorem squareT_sub_monomial_mul (y z : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (a : ℤ) :
    squareT y - monomial a (-1) * squareT z =
      squareT y + monomial 0 1 * squareT (-(monomial a (-1) * z)) := by
  have e : (1 + 2 * -1 : ℤ) = -1 := by norm_num
  rw [map_neg, map_mul, squareT_monomial, mul_neg, monomial_mul_monomial_mul, sub_eq_add_neg,
    zero_add, e]

/-- For distinct strips `k` and `l`, the family `orderedFamily (pairFamily α)` has the value `α k l`
at `(k, l)`. -/
theorem orderedFamily_pairFamily {k l : Fin (n + 1)} (hkl : k ≠ l) :
    orderedFamily (pairFamily α) k l = α k l := by
  rw [orderedFamily, extend_pairFamily, extend_pairFamily]
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), squareT_sub_monomial_mul, evenPart_squareT_add,
      map_zero, mul_zero, sub_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h, squareT_sub_monomial_mul, oddPart_squareT_add,
      map_zero, zero_sub, mul_neg, neg_neg, monomial_mul_monomial_mul]
    have e1 : (k : ℤ) - l + (l - k) = 0 := by ring
    have e2 : (1 + -1 : ℤ) = 0 := by norm_num
    rw [e1, e2, monomial_zero_zero, one_mul]

/-- The family `(k, l) ↦ q ^ (k - l) α l k`, multiplied by `t` for `l < k`, obtained from a
family `α` indexed by the ordered pairs of strips by exchanging the two indices. -/
noncomputable def twistFamily (k l : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  monomial ((k : ℤ) - l) (if l < k then 1 else 0) * α l k

/-- Exchanging the two indices of `α` by `twistFamily` multiplies `pairFamily α` by `-t`. -/
theorem pairFamily_twistFamily :
    pairFamily (twistFamily α) = -(monomial 0 1 • pairFamily α) := by
  funext p
  obtain ⟨⟨k, l⟩, hkl⟩ := p
  have hkl' : k < l := hkl
  show squareT (twistFamily α k l) - monomial ((k : ℤ) - l) (-1) * squareT (twistFamily α l k) =
    -(monomial 0 1 * (squareT (α k l) - monomial ((k : ℤ) - l) (-1) * squareT (α l k)))
  rw [twistFamily, twistFamily, if_neg (not_lt.2 hkl'.le), if_pos hkl']
  simp only [map_mul, squareT_monomial, monomial_mul_monomial_mul, mul_sub, mul_zero, mul_one]
  ring_nf

end Leray

end Braid
