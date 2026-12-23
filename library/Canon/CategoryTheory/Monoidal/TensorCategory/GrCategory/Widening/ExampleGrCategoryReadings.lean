import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory

namespace ExampleGrCategoryReadings

open TensorProduct

/-- The cochain of `ℤ/2` that is `-1` exactly when its middle argument is the generator is not
`1` at every triple with an argument `1`: reading `IsNormalized₃` as the stronger condition that
the cochain is `1` whenever any argument is `1` would make `isNormalized₃_middle_sign` false. -/
theorem middle_sign_not_strongly_normalized :
    ¬ ∀ g h : Multiplicative (ZMod 2), (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.2.1 = 1 then (1 : ℤˣ) else -1) (1, g, h) = 1 ∧
      (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.2.1 = 1 then (1 : ℤˣ) else -1) (g, 1, h) = 1 := by
  decide

/-- The cochain that is `-1` exactly when its last argument is the generator has `ω(g, 1, 1) = 1`
for all `g`, and the one that is `-1` exactly when its first argument is the generator has
`ω(1, 1, g) = 1` for all `g`: a reading of `IsNormalized₃` that keeps only one of its two clauses
would make the row `not_isNormalized₃_last_first_sign` false. -/
theorem last_first_sign_one_clause :
    (∀ g : Multiplicative (ZMod 2), (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.2.2 = 1 then (1 : ℤˣ) else -1) (g, 1, 1) = 1) ∧
      ∀ g : Multiplicative (ZMod 2), (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.1 = 1 then (1 : ℤˣ) else -1) (1, 1, g) = 1 := by
  decide

/-- Over `k = 𝔽₂`, `A ⊗_k A` has `16` elements for `A = 𝔽₂ × 𝔽₂`, and `k ⊗_k k` has `2`: a reading
of `A-bimod` with tensor product `⊗_k` (unit `A` or unit `k`) would make the row
`algebraBimod_card_unit_tensor_unit` (value `4`) false. -/
theorem card_tensor_over_field :
    Nat.card ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) = 16 ∧
      Nat.card (ZMod 2 ⊗[ZMod 2] ZMod 2) = 2 := by
  refine ⟨?_, ?_⟩
  · have : Finite ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) :=
      Module.finite_of_finite (ZMod 2)
    let _ := Fintype.ofFinite ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2))
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
      Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self, ZMod.card]
    decide
  · rw [Nat.card_congr (TensorProduct.lid (ZMod 2) (ZMod 2)).toEquiv, Nat.card_zmod]

/-- The right action `T_g(x) = g⁻¹ x` of `S₃` on `Fin 3` satisfies `T_h (T_g x) = T_{gh} x` for
all `g, h, x` but not `T_g (T_h x) = T_{gh} x`: with `γ_{g,h}` read on the other side
(`T_h ∘ T_g ≅ T_{gh}`) it would be an action on `Discrete (Fin 3)` for which the row
`CategoryAction.obj_obj_discrete` is false. -/
theorem right_action_perm :
    (∀ g h : Equiv.Perm (Fin 3), ∀ x : Fin 3, h⁻¹ (g⁻¹ x) = (g * h)⁻¹ x) ∧
      ∃ g h : Equiv.Perm (Fin 3), ∃ x : Fin 3, g⁻¹ (h⁻¹ x) ≠ (g * h)⁻¹ x :=
  ⟨fun g h x => by rw [mul_inv_rev, Equiv.Perm.mul_apply],
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, 0, by decide⟩⟩

end ExampleGrCategoryReadings
