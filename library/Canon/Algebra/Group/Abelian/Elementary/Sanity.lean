import Canon.Algebra.Group.Abelian.Elementary
import Canon.Aliases.AlgebraA

namespace AbelianElementarySanity

/-- Test of `nt-def-abelian-group-2`, positive half: the integers under addition satisfy
Shoup's axioms (i)–(iv) (associativity, two-sided identity, two-sided inverses, commutativity). -/
theorem int_add_satisfies_axioms :
    (∀ a b c : ℤ, a + (b + c) = (a + b) + c) ∧ (∀ a : ℤ, a + 0 = a ∧ 0 + a = a) ∧
      (∀ a : ℤ, ∃ a' : ℤ, a + a' = 0 ∧ a' + a = 0) ∧ (∀ a b : ℤ, a + b = b + a) :=
  ⟨fun a b c => (add_assoc a b c).symm, fun a => ⟨add_zero a, zero_add a⟩,
    fun a => ⟨-a, add_neg_cancel a, neg_add_cancel a⟩, add_comm⟩

/-- Test of `nt-def-abelian-group-2`, negative half: the non-negative integers under addition
satisfy (i), (ii), (iv) but not (iii): `1` has no additive inverse in `ℕ`. -/
theorem nat_add_fails_inverses :
    (∀ a b c : ℕ, a + (b + c) = (a + b) + c) ∧ (∀ a : ℕ, a + 0 = a ∧ 0 + a = a) ∧
      (∀ a b : ℕ, a + b = b + a) ∧ ¬ (∀ a : ℕ, ∃ a' : ℕ, a + a' = 0 ∧ a' + a = 0) := by
  refine ⟨fun a b c => (add_assoc a b c).symm, fun a => ⟨add_zero a, zero_add a⟩, add_comm, ?_⟩
  intro h
  obtain ⟨a', h1, -⟩ := h 1
  omega

/-- Agreement for `nt-def-abelian-group-2`: in every Mathlib `AddCommGroup` Shoup's two-sided
inverse axiom (iii) holds, although Mathlib's class asks only for a left inverse. -/
theorem addCommGroup_two_sided_inverse {G : Type*} [AddCommGroup G] (a : G) :
    ∃ a' : G, a + a' = 0 ∧ a' + a = 0 :=
  ⟨-a, add_neg_cancel a, neg_add_cancel a⟩

/-- Degenerate case of `nt-def-abelian-group-2`: the empty set is not an abelian group, since an
abelian group has an identity element. -/
theorem addCommGroup_empty_false (G : Type*) [IsEmpty G] : AddCommGroup G → False :=
  fun _ => IsEmpty.false (0 : G)

/-- Exclusion for `nt-def-abelian-group-2`: no `AddCommGroup` structure on `ℕ` has `ℕ`'s addition as its addition. -/
theorem nat_add_not_addCommGroup :
    ¬ ∃ inst : AddCommGroup ℕ, ∀ a b : ℕ, inst.add a b = a + b := by
  rintro ⟨inst, h⟩
  have hz : (inst.zero : ℕ) = 0 := by
    have h0 := @zero_add ℕ inst.toAddZeroClass 0
    change inst.add inst.zero 0 = 0 at h0
    rw [h] at h0
    omega
  have h1 := @neg_add_cancel ℕ inst.toAddGroup 1
  change inst.add (inst.neg 1) 1 = inst.zero at h1
  rw [h, hz] at h1
  omega

/-- `0 · a = 0_G` and `1 · a = a` for every
element `a` of an abelian group `G`. -/
theorem zsmul_zero_one {G : Type*} [AddCommGroup G] (a : G) :
    (0 : ℤ) • a = 0 ∧ (1 : ℤ) • a = a := ⟨zero_zsmul a, one_zsmul a⟩

/-- Characterisation for `nt-not-integer-multiple-of-a-group-element`: `(-k) · a` is the inverse
of `k · a` and equals `k · (-a)`, and `3 · a` is the three-fold sum `a + a + a`. -/
theorem zsmul_neg_and_three {G : Type*} [AddCommGroup G] (a : G) (k : ℤ) :
    (-k) • a = -(k • a) ∧ (-k) • a = k • (-a) ∧ (3 : ℤ) • a = a + a + a := by
  refine ⟨neg_zsmul a k, by rw [neg_zsmul, zsmul_neg], ?_⟩
  rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul]

/-- `ℤ_3 × ℤ_4` is an abelian group of order 12. -/
theorem zmod3_prod_zmod4_order : ENat.card (ZMod 3 × ZMod 4) = 12 := by
  rw [ENat.card_prod, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
    ZMod.card, ZMod.card]
  rfl

/-- Agreement for `nt-con-direct-product-of-groups`: the operation, identity and inverse of the
direct product are component-wise, and the `k`-fold product `G^{×k}` of `ℤ_2` with `k = 3` has
`2^3` elements. -/
theorem prod_componentwise {G H : Type*} [AddCommGroup G] [AddCommGroup H] (a b : G) (c d : H) :
    (a, c) + (b, d) = (a + b, c + d) ∧ (0 : G × H) = (0, 0) ∧ -(a, c) = (-a, -c) ∧
      Nat.card (Fin 3 → ZMod 2) = 8 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- Degenerate case of `nt-con-direct-product-of-groups`: for `k = 0` the `k`-fold direct product
`(i : Fin 0) → G i` is the one-point group. -/
theorem fin_zero_pi_card (G : Fin 0 → Type*) [∀ i, AddCommGroup (G i)] :
    ENat.card ((i : Fin 0) → G i) = 1 := by
  rw [ENat.card_eq_one_iff_unique]
  exact ⟨Pi.uniqueOfIsEmpty G⟩

/-- Test of `nt-def-order-of-a-group`, finite half: the order of `ℤ_n` is `n` for `n ≥ 1`. -/
theorem zmod_order (n : ℕ) [NeZero n] : ENat.card (ZMod n) = n := by
  rw [ENat.card_eq_coe_fintype_card, ZMod.card]

/-- Test of `nt-def-order-of-a-group`, infinite half: `ℤ` has infinite order, whereas `Nat.card`
gives `0` on `ℤ` (so `Nat.card` without a finiteness hypothesis is not the source's order). -/
theorem int_infinite_order : ENat.card ℤ = ⊤ ∧ Nat.card ℤ = 0 :=
  ⟨ENat.card_eq_top_of_infinite, Nat.card_eq_zero_of_infinite⟩

/-- `ℤ_n` is trivial exactly when `n = 1`; in particular `ℤ_1`
is trivial and `ℤ_2` is not. -/
theorem zmod_trivial_iff (n : ℕ) :
    (Subsingleton (ZMod n) ↔ n = 1) ∧ Subsingleton (ZMod 1) ∧ ¬ Subsingleton (ZMod 2) :=
  ⟨ZMod.subsingleton_iff, ZMod.subsingleton_iff.2 rfl, fun h => by
    have := ZMod.subsingleton_iff.1 h
    omega⟩

/-- Degenerate case of `nt-def-trivial-group`: a group is trivial exactly when every element is
the zero element, exactly when its order is `1`, and the one-point group `PUnit` is trivial. -/
theorem trivial_iff_all_zero {G : Type*} [AddCommGroup G] :
    (Subsingleton G ↔ ∀ a : G, a = 0) ∧ (Subsingleton G ↔ ENat.card G = 1) ∧
      Subsingleton PUnit := by
  refine ⟨⟨fun _ a => Subsingleton.elim a 0, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩,
    ?_, inferInstance⟩
  rw [ENat.card_eq_one_iff_unique]
  exact ⟨fun _ => ⟨uniqueOfSubsingleton 0⟩, fun ⟨u⟩ => u.instSubsingleton⟩

/-- For
`I = {1, 2}` (realised as `Fin 2`), `Map(I, G)` is naturally isomorphic, as a group, to the binary
direct product `G × G`, by `f ↦ (f 1, f 2)`. -/
theorem fin_two_arrow_addEquiv_prod (G : Type*) [AddCommGroup G] :
    ∃ e : (Fin 2 → G) ≃+ G × G, ∀ f, e f = (f 0, f 1) :=
  ⟨{ finTwoArrowEquiv G with map_add' := fun _ _ => rfl }, fun _ => rfl⟩

/-- Characterisation for `nt-con-group-of-functions-into-an-abelian-group-pointwise-operation`:
the operation, identity and inverse of `Map(I, G)` are pointwise. -/
theorem fun_pointwise {I G : Type*} [AddCommGroup G] (f g : I → G) (i : I) :
    (f + g) i = f i + g i ∧ (0 : I → G) i = 0 ∧ (-f) i = -(f i) :=
  ⟨Pi.add_apply f g i, Pi.zero_apply i, Pi.neg_apply f i⟩

/-- Degenerate case of `nt-con-group-of-functions-into-an-abelian-group-pointwise-operation`:
for the empty index set, `Map(∅, G)` is the trivial group. -/
theorem empty_arrow_trivial (G : Type*) [AddCommGroup G] : Subsingleton (Empty → G) :=
  inferInstance

end AbelianElementarySanity

namespace AliasAgreement.AlgebraA
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-abelian-group-2. -/
theorem commGroup_agreement {G : Type*} (op : G → G → G) :
    (∃ inst : CommGroup G, ∀ a b, inst.mul a b = op a b) ↔
      (∀ a b c, op a (op b c) = op (op a b) c) ∧
      (∃ e, (∀ a, op a e = a ∧ op e a = a) ∧ ∀ a, ∃ a', op a a' = e ∧ op a' a = e) ∧
      ∀ a b, op a b = op b a := by
  first
  | exact Aliases.AlgebraA.commGroup_agreement
      (op := op)
  | exact Aliases.AlgebraA.commGroup_agreement
      (op := op) ..
  | (apply Aliases.AlgebraA.commGroup_agreement <;> assumption)

end AliasAgreement.AlgebraA
