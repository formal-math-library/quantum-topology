import Canon.GroupTheory.QuotientGroup.Elementary
import Mathlib.Data.ZMod.QuotientGroup

namespace GroupTheoryQuotientGroupElementarySanity

open Pointwise

/-- `[G : G] = 1` for every additive group `G`.
Catalogue: nt-def-index-of-a-subgroup. -/
theorem enatIndex_top (G : Type*) [AddGroup G] : (⊤ : AddSubgroup G).enatIndex = 1 := by
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  rw [AddSubgroup.enatIndex, ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one]

/-- The trivial subgroup of `ℤ` has infinite index: `[ℤ : {0}] = ⊤` (not `0`, Mathlib's value
for `AddSubgroup.index`).
Catalogue: nt-def-index-of-a-subgroup. -/
theorem enatIndex_bot_int : (⊥ : AddSubgroup ℤ).enatIndex = ⊤ := by
  rw [AddSubgroup.enatIndex,
    ENat.card_congr (QuotientAddGroup.quotientBot : ℤ ⧸ (⊥ : AddSubgroup ℤ) ≃+ ℤ).toEquiv,
    ENat.card_eq_top_of_infinite]

/-- `[ℤ : 3ℤ] = 3`.
Catalogue: nt-def-index-of-a-subgroup. -/
theorem enatIndex_zmultiples_three : (AddSubgroup.zmultiples ((3 : ℕ) : ℤ)).enatIndex = 3 := by
  rw [AddSubgroup.enatIndex, ENat.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv,
    ENat.card_eq_coe_fintype_card, ZMod.card]
  rfl

/-- Agreement: when `G ⧸ H` is finite, the index is Mathlib's `AddSubgroup.index`.
Catalogue: nt-def-index-of-a-subgroup. -/
theorem enatIndex_eq_index {G : Type*} [AddGroup G] (H : AddSubgroup G) [Finite (G ⧸ H)] :
    H.enatIndex = H.index := by
  rw [AddSubgroup.enatIndex, ENat.card_eq_coe_natCard, AddSubgroup.index]

/-- `a ≡ a (mod H)`; and in an abelian group
Mathlib's relation `leftRel H` is Shoup's `a − b ∈ H`.
Catalogue: nt-def-congruence-modulo-a-subgroup. -/
theorem leftRel_refl_and_iff_sub_mem {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (a b : G) :
    QuotientAddGroup.leftRel H a a ∧ (QuotientAddGroup.leftRel H a b ↔ a - b ∈ H) := by
  refine ⟨(QuotientAddGroup.leftRel H).iseqv.refl a, ?_⟩
  have h : a - b = -(-a + b) := by abel
  rw [QuotientAddGroup.leftRel_apply, h, H.neg_mem_iff]

/-- Degenerate case of `nt-def-congruence-modulo-a-subgroup`: congruence modulo the trivial
subgroup is equality.
Catalogue: nt-def-congruence-modulo-a-subgroup. -/
theorem leftRel_bot_iff {G : Type*} [AddCommGroup G] (a b : G) :
    QuotientAddGroup.leftRel (⊥ : AddSubgroup G) a b ↔ a = b := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_bot, neg_add_eq_zero]

/-- `[0]_H = H`; and `x ∈ a + H` exactly when `x ≡ a (mod H)`.
Catalogue: nt-def-coset. -/
theorem zero_vadd_coset_and_mem_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (a x : G) :
    (0 : G) +ᵥ (H : Set G) = H ∧
      (x ∈ a +ᵥ (H : Set G) ↔ QuotientAddGroup.leftRel H x a) := by
  refine ⟨zero_leftAddCoset _, ?_⟩
  have h : -a + x = -(-x + a) := by abel
  rw [mem_leftAddCoset_iff, QuotientAddGroup.leftRel_apply, SetLike.mem_coe, h, H.neg_mem_iff]

/-- Degenerate case of `nt-def-coset`: every coset of the trivial subgroup is a singleton,
`a + {0} = {a}`.
Catalogue: nt-def-coset. -/
theorem vadd_bot {G : Type*} [AddCommGroup G] (a : G) :
    a +ᵥ ((⊥ : AddSubgroup G) : Set G) = {a} := by
  rw [AddSubgroup.coe_bot, Set.vadd_set_singleton, vadd_eq_add, add_zero]

/-- `G ⧸ G` is the trivial group, for every abelian `G`.
Catalogue: nt-def-quotient-group. -/
theorem quotient_top_subsingleton (G : Type*) [AddCommGroup G] :
    Subsingleton (G ⧸ (⊤ : AddSubgroup G)) :=
  QuotientAddGroup.subsingleton_quotient_top

/-- Non-instance for `nt-def-quotient-group`: a quotient need not be trivial; `ℤ ⧸ 2ℤ` has two
distinct elements `[1] ≠ [0]`.
Catalogue: nt-def-quotient-group. -/
theorem quotient_two_nontrivial :
    Nontrivial (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) :=
  ⟨⟨((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)), 0, fun h => by
    rw [QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff] at h
    omega⟩⟩

/-- The image of the natural map `G → G ⧸ H`
is all of `G ⧸ H`, and as a set it is `ρ(G)`.
Catalogue: nt-def-image-of-a-group-homomorphism. -/
theorem range_mk'_eq_top {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (QuotientAddGroup.mk' H).range = ⊤ ∧
      ((QuotientAddGroup.mk' H).range : Set (G ⧸ H)) = Set.range (QuotientAddGroup.mk' H) :=
  ⟨QuotientAddGroup.range_mk' H, AddMonoidHom.coe_range _⟩

/-- Degenerate case of `nt-def-image-of-a-group-homomorphism`: the zero homomorphism has the
trivial image `{0}`.
Catalogue: nt-def-image-of-a-group-homomorphism. -/
theorem range_zero {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] :
    (0 : G →+ G').range = ⊥ :=
  AddMonoidHom.range_eq_bot_iff.mpr rfl

/-- The natural map `ℤ → ℤ ⧸ nℤ` is surjective, and
its kernel consists of the multiples of `n`.
Catalogue: nt-def-quotient-homomorphism. -/
theorem int_mk'_surjective_and_mem_ker (n : ℤ) :
    Function.Surjective (QuotientAddGroup.mk' (AddSubgroup.zmultiples n)) ∧
      ∀ a : ℤ, a ∈ (QuotientAddGroup.mk' (AddSubgroup.zmultiples n)).ker ↔ n ∣ a := by
  refine ⟨QuotientAddGroup.mk'_surjective _, fun a => ?_⟩
  rw [QuotientAddGroup.ker_mk', Int.mem_zmultiples_iff]

/-- Non-instance for `nt-def-quotient-homomorphism`: the natural map `ℤ → ℤ ⧸ 2ℤ` is not the
zero map, since `1` is not in its kernel.
Catalogue: nt-def-quotient-homomorphism. -/
theorem one_not_mem_ker_mk'_two :
    (1 : ℤ) ∉ (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℤ))).ker := by
  rw [QuotientAddGroup.ker_mk', Int.mem_zmultiples_iff]
  omega

/-- The zero map lies in `Hom(G, G')`, and the
sum in `Hom(G, G')` is the pointwise sum of `Map(G, G')`.
Catalogue: nt-def-group-of-homomorphisms-hom-g-g. -/
theorem zero_mem_hom_and_coe_add {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (σ τ : G →+ G') :
    (fun _ : G => (0 : G')) ∈ Set.range (DFunLike.coe : (G →+ G') → G → G') ∧
      ⇑(σ + τ) = ⇑σ + ⇑τ :=
  ⟨⟨0, rfl⟩, funext fun x => AddMonoidHom.add_apply σ τ x⟩

/-- Non-instance for `nt-def-group-of-homomorphisms-hom-g-g`: the map `x ↦ x + 1` of
`Map(ℤ, ℤ)` is not in `Hom(ℤ, ℤ)`.
Catalogue: nt-def-group-of-homomorphisms-hom-g-g. -/
theorem succ_not_mem_hom :
    (fun x : ℤ => x + 1) ∉ Set.range (DFunLike.coe : (ℤ →+ ℤ) → ℤ → ℤ) := by
  rintro ⟨σ, hσ⟩
  have h0 := congrFun hσ 0
  rw [map_zero] at h0
  omega

end GroupTheoryQuotientGroupElementarySanity
