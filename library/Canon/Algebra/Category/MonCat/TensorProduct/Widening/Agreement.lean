import Canon.Algebra.Category.MonCat.TensorProduct

namespace IsBiadditive

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- A map `b : M × N → P` of commutative monoids is `IsBiadditive` (the uncurrying of a bundled
map `M →+ N →+ P`) if and only if it satisfies the printed identities, listed here with
`b (0, y) = 0` first: `b (0, y) = 0`, `b (x, 0) = 0`, and additivity in each variable,
`b (x + x', y) = b (x, y) + b (x', y)` and `b (x, y + y') = b (x, y) + b (x, y')`.
See more: Lurie, Elliptic Cohomology I, §3.6, unnumbered paragraph, p. 45. -/
theorem iff_identities (b : M × N → P) :
    IsBiadditive b ↔ (∀ y, b (0, y) = 0) ∧ (∀ x, b (x, 0) = 0) ∧
      (∀ x x' y, b (x + x', y) = b (x, y) + b (x', y)) ∧
      (∀ x y y', b (x, y + y') = b (x, y) + b (x, y')) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun y => ?_, fun x => ?_, fun x x' y => ?_, fun x y y' => ?_⟩
    · rw [← hf, map_zero, AddMonoidHom.zero_apply]
    · rw [← hf, map_zero]
    · rw [← hf, ← hf, ← hf, map_add, AddMonoidHom.add_apply]
    · rw [← hf, ← hf, ← hf, map_add]
  · rintro ⟨h0l, h0r, hl, hr⟩
    exact ⟨{ toFun := fun x => { toFun := fun y => b (x, y), map_zero' := h0r x,
                                  map_add' := hr x }
             map_zero' := AddMonoidHom.ext h0l
             map_add' := fun x x' => AddMonoidHom.ext (hl x x') },
      fun _ _ => rfl⟩

/-- The same equivalence as `IsBiadditive.iff_identities`, with the identities in the order in
which they are printed, `b (x, 0) = 0` first: `b (x, 0) = 0`, `b (0, y) = 0`,
`b (x + x', y) = b (x, y) + b (x', y)` and `b (x, y + y') = b (x, y) + b (x, y')`.
See more: Lurie, Elliptic Cohomology I, §3.6, unnumbered paragraph, p. 45. -/
theorem iff_identities_print_order (b : M × N → P) :
    IsBiadditive b ↔ (∀ x, b (x, 0) = 0) ∧ (∀ y, b (0, y) = 0) ∧
      (∀ x x' y, b (x + x', y) = b (x, y) + b (x', y)) ∧
      (∀ x y y', b (x, y + y') = b (x, y) + b (x, y')) := by
  rw [iff_identities]
  exact ⟨fun ⟨h0l, h0r, hl, hr⟩ => ⟨h0r, h0l, hl, hr⟩,
    fun ⟨h0r, h0l, hl, hr⟩ => ⟨h0l, h0r, hl, hr⟩⟩

end IsBiadditive
