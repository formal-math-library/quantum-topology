import Canon.Algebra.Module.Elementary.Submodule

namespace SubmoduleWidening

/-- The even natural numbers, as a submodule of `ℕ` over the semiring `ℕ`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2,
Definition 13.3, pdf p. 378.
Catalogue: nt-def-submodule. -/
def evenNat : Submodule ℕ ℕ where
  carrier := {n | Even n}
  add_mem' := fun ha hb => Even.add ha hb
  zero_mem' := Even.zero
  smul_mem' := fun c _ hn => by
    simpa only [smul_eq_mul, Set.mem_ofPred_eq] using hn.mul_left c

/-- The submodule `evenNat` is not degenerate: it holds `2` and misses `1`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2,
Definition 13.3, pdf p. 378.
Catalogue: nt-def-submodule. -/
theorem two_mem_and_one_not_mem_evenNat : (2 : ℕ) ∈ evenNat ∧ (1 : ℕ) ∉ evenNat :=
  ⟨even_two, Nat.not_even_one⟩

/-- The source's assumption fails of this instance: `ℕ`, taken both as the scalars and as the
module, has no additive inverses, so it is not a ring and not an additive group.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 378,
where the scalars are assumed to form a ring.
Catalogue: nt-def-submodule. -/
theorem not_exists_neg_nat : ¬ ∃ neg : ℕ → ℕ, ∀ n, neg n + n = 0 := by
  rintro ⟨neg, h⟩
  have h1 := h 1
  omega

/-- The printed case back: over a ring, every submodule is closed under negation, so its carrier
is an additive subgroup (condition (i) of the definition).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2,
Definition 13.3, pdf p. 378.
Catalogue: nt-def-submodule. -/
theorem neg_mem_of_ring {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) {x : M} (hx : x ∈ N) : -x ∈ N :=
  N.neg_mem hx

end SubmoduleWidening
