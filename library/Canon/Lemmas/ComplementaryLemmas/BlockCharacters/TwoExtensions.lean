import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.RealCharacters
import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.Span
import Mathlib.Data.ZMod.Basic

/-!
# Over the rationals an isometry can have two linear extensions

* `ComplementaryLemmas.exists_two_linearExtensions`: the identity of the rational characters of the cyclic
  group of order three comes from two perfect bimodule characters, which differ on class functions.
-/

namespace ComplementaryLemmas

open MonoidAlgebra

universe u

variable {K : Type u} [Field K] {G : Type u} [CommGroup G] [Fintype G]

/-- The functions on `G`, on which `(g, h)` acts as the translation by `θ(g, h)`. -/
noncomputable def translationRep (θ : G × Gᵐᵒᵖ →* G) : FDRep K (G × Gᵐᵒᵖ) :=
  FDRep.of (V := G → K)
    { toFun x := LinearMap.funLeft K K (θ x * ·)
      map_one' := by
        ext f m
        simp [LinearMap.funLeft_apply]
      map_mul' x y := by
        ext f m
        simp [LinearMap.funLeft_apply, mul_comm, mul_left_comm] }

open scoped Classical in
theorem character_translationRep (θ : G × Gᵐᵒᵖ →* G) (x : G × Gᵐᵒᵖ) :
    (translationRep (K := K) θ).character x = if θ x = 1 then (Fintype.card G : K) else 0 := by
  change LinearMap.trace K (G → K) (LinearMap.funLeft K K (θ x * ·)) = _
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K G), Matrix.trace]
  simp [LinearMap.funLeft_apply, Pi.single_apply]

open scoped Classical in
/-- The character of the translation bimodule of `θ` is a bimodule character of the whole group
algebras. -/
theorem translation_mem_bimoduleCharacters (θ : G × Gᵐᵒᵖ →* G) :
    (fun x : G × G => if θ (x.1, .op x.2) = 1 then (Fintype.card G : K) else 0) ∈
      bimoduleCharacters (1 : K[G]) (1 : K[G]) :=
  AddSubgroup.subset_closure ⟨translationRep θ, map_one _, by
    rw [one_def, mapDomain_single, MulOpposite.op_one, ← one_def, map_one],
    funext fun x => (character_translationRep θ (x.1, .op x.2)).symm⟩

open scoped Classical in
/-- The character of the translation bimodule of `θ` is perfect if `θ(g, h) = 1` only for elements
of one order. -/
theorem isPerfectCharacter_translation (O : Subring K) (ℓ : ℕ) (hG : (Fintype.card G : K) ≠ 0)
    (θ : G × Gᵐᵒᵖ →* G) (hθ : ∀ g h, θ (g, .op h) = 1 → orderOf g = orderOf h) :
    IsPerfectCharacter O ℓ
      fun x : G × G => if θ (x.1, .op x.2) = 1 then (Fintype.card G : K) else 0 := by
  have hc : ∀ g : G, Nat.card (Subgroup.centralizer ({g} : Set G)) = Fintype.card G := fun g => by
    rw [Subgroup.centralizer_eq_top_iff_subset.2 fun x _ => by
      simp [Subgroup.mem_center_iff, mul_comm], Subgroup.card_top, Nat.card_eq_fintype_card]
  have hO : ∀ g h : G, (if θ (g, .op h) = 1 then (Fintype.card G : K) else 0) /
      (Fintype.card G : K) ∈ O := fun g h => by
    split_ifs
    · rw [div_self hG]
      exact O.one_mem
    · rw [zero_div]
      exact O.zero_mem
  refine ⟨fun g h => ?_, fun g h => ?_, fun g h h0 => ?_⟩
  · rw [hc]
    exact hO g h
  · rw [hc]
    exact hO g h
  · rw [IsPRegular, IsPRegular, hθ g h (by_contra fun h1 => h0 (if_neg h1))]

open scoped Classical in
/-- The map induced by the translation bimodule of `θ`, if `θ(g, h⁻¹) = 1` only for `h = s(g)`. -/
theorem bimoduleInduction_translation (hG : (Fintype.card G : K) ≠ 0) (θ : G × Gᵐᵒᵖ →* G) (s : G → G)
    (hθ : ∀ g h, θ (g, .op h⁻¹) = 1 ↔ h = s g) (β : G → K) (g : G) :
    bimoduleInduction (fun x : G × G => if θ (x.1, .op x.2) = 1 then (Fintype.card G : K) else 0)
      β g = β (s g) := by
  simp only [bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk, hθ, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [inv_mul_cancel_left₀ hG]

/-- Over the rationals an isometry between character groups need not determine its linear extension:
the identity of the rational characters of the cyclic group of order three comes from two perfect
bimodule characters (for every subring and every prime), which differ on the class functions. -/
theorem exists_two_linearExtensions (O : Subring ℚ) (ℓ : ℕ) :
    ∃ μ ∈ bimoduleCharacters (1 : ℚ[Multiplicative (ZMod 3)]) (1 : ℚ[Multiplicative (ZMod 3)]),
    ∃ μ' ∈ bimoduleCharacters (1 : ℚ[Multiplicative (ZMod 3)]) (1 : ℚ[Multiplicative (ZMod 3)]),
      IsPerfectCharacter O ℓ μ ∧ IsPerfectCharacter O ℓ μ' ∧
      (∀ β ∈ blockCharacters (1 : ℚ[Multiplicative (ZMod 3)]),
        bimoduleInduction μ β = β ∧ bimoduleInduction μ' β = β) ∧
      ∃ β ∈ blockClassFunctions (1 : ℚ[Multiplicative (ZMod 3)]),
        bimoduleInduction μ β ≠ bimoduleInduction μ' β := by
  classical
  let θ : Multiplicative (ZMod 3) × (Multiplicative (ZMod 3))ᵐᵒᵖ →* Multiplicative (ZMod 3) :=
    { toFun x := x.1 * x.2.unop
      map_one' := by simp
      map_mul' x y := by simp [mul_comm, mul_left_comm, mul_assoc] }
  let θ' : Multiplicative (ZMod 3) × (Multiplicative (ZMod 3))ᵐᵒᵖ →* Multiplicative (ZMod 3) :=
    { toFun x := x.1 * x.2.unop⁻¹
      map_one' := by simp
      map_mul' x y := by simp [mul_comm, mul_left_comm, mul_assoc] }
  have hG : (Fintype.card (Multiplicative (ZMod 3)) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hθ := bimoduleInduction_translation hG θ id fun g h => by
    simp [θ, mul_inv_eq_one, eq_comm]
  have hθ' := bimoduleInduction_translation hG θ' (·⁻¹) fun g h => by
    simp [θ', mul_eq_one_iff_eq_inv']
  refine ⟨_, translation_mem_bimoduleCharacters θ, _, translation_mem_bimoduleCharacters θ',
    isPerfectCharacter_translation O ℓ hG θ fun g h h1 => ?_,
    isPerfectCharacter_translation O ℓ hG θ' fun g h h1 => ?_,
    fun β hβ => ⟨funext fun g => hθ β g, funext fun g => (hθ' β g).trans ?_⟩, ?_⟩
  · have h2 : g * h = 1 := h1
    rw [eq_inv_of_mul_eq_one_left h2, orderOf_inv]
  · have h2 : g * h⁻¹ = 1 := h1
    rw [mul_inv_eq_one.1 h2]
  · refine AddSubgroup.closure_induction (p := fun β _ => β g⁻¹ = β g) ?_ rfl
      (fun x y _ _ hx hy => congrArg₂ (· + ·) hx hy) (fun x _ hx => congrArg Neg.neg hx) hβ
    rintro _ ⟨V, -, rfl⟩
    exact character_inv V g
  · refine ⟨Pi.single (.ofAdd 1) 1, mem_blockClassFunctions_one.2 fun g h => ?_, fun h => ?_⟩
    · rw [mul_comm h, mul_inv_cancel_right]
    · have h1 := congrFun h (.ofAdd 1)
      rw [hθ, hθ'] at h1
      revert h1
      decide

end ComplementaryLemmas
