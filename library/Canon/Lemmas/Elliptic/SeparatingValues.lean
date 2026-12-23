import Canon.Lemmas.Elliptic.Fibres

/-!
# The values of the Weierstrass functions determine the lattice

## Main result

* `PeriodPair.eq_lattice_of_forall_iff`: if `℘` and `℘'` are functions on the quotient of `ℂ` by a
  subgroup and separate its points, the subgroup is the lattice.
-/

namespace PeriodPair

/-- If two classes of `ℂ ⧸ H` are equal exactly when `℘` and `℘'` agree there, then `H` is the
lattice. -/
theorem eq_lattice_of_forall_iff (L : PeriodPair) {H : AddSubgroup ℂ}
    (h : ∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice → ((z : ℂ ⧸ H) = w ↔
      L.weierstrassP z = L.weierstrassP w ∧ L.derivWeierstrassP z = L.derivWeierstrassP w)) :
    H = L.lattice.toAddSubgroup := by
  have hmk : ∀ z l : ℂ, ((z + l : ℂ) : ℂ ⧸ H) = z ↔ l ∈ H := fun z l ↦ by
    rw [QuotientAddGroup.mk_add, add_eq_left, QuotientAddGroup.eq_zero_iff]
  have hΛ : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (L.latticeEquivProd.toEquiv.injective.countable)
  ext l
  constructor
  · intro hl
    obtain ⟨z, hz⟩ := (((hΛ.union (hΛ.preimage (add_left_injective l))).union
      (hΛ.preimage (f := fun z : ℂ ↦ z + l + z) fun a b hab ↦
        mul_left_cancel₀ two_ne_zero (by linear_combination hab))).dense_compl ℝ).nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, SetLike.mem_coe, not_or] at hz
    have h1 := ((h _ _ hz.1.2 hz.1.1).1 ((hmk z l).2 hl)).1
    rcases (L.weierstrassP_eq_iff hz.1.1 hz.1.2).1 h1.symm with h2 | h2
    · simpa using h2
    · exact absurd h2 hz.2
  · intro hl
    have hz := L.ω₁_div_two_notMem_lattice
    have hz' : L.ω₁ / 2 + l ∉ L.lattice := fun h0 ↦ hz (by simpa using sub_mem h0 hl)
    exact (hmk _ l).1 ((h _ _ hz' hz).2 ⟨L.weierstrassP_add_coe _ ⟨l, hl⟩,
      L.derivWeierstrassP_add_coe _ ⟨l, hl⟩⟩)

end PeriodPair
