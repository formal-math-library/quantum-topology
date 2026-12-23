import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.GradedObject.Single

section

universe w v₁ u₁ v₂ u₂ v₃

open CategoryTheory MonoidalCategory Filter Topology Pointwise

open scoped InnerProductSpace ComplexOrder

/-- Every finite group is isocategorical to itself. -/
theorem Group.isocategorical_refl (k G : Type) [Field k] [Group G] [Finite G] :
    Group.Isocategorical k G G :=
  ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Isocategoricity is symmetric: the inverse of a linear monoidal equivalence is one. -/
theorem Group.isocategorical_symm {k G₁ G₂ : Type} [Field k] [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (h : Group.Isocategorical k G₁ G₂) : Group.Isocategorical k G₂ G₁ := by
  obtain ⟨F, hM, hA, hL, hE⟩ := h
  let e := F.asEquivalence
  let : e.functor.Monoidal := hM
  let := e.inverseMonoidal
  have : e.functor.Additive := hA
  have : e.functor.Linear k := hL
  exact ⟨e.inverse, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `ℤ/p` is prime (directly indecomposable) for `p` prime. -/
theorem Group.isDirectlyIndecomposable_zmod (p : ℕ) [hp : Fact p.Prime] :
    Group.IsDirectlyIndecomposable (Multiplicative (ZMod p)) := by
  intro H K _ _ hHK
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := by
    rw [(Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)]; exact hp
  rcases H.eq_bot_or_eq_top_of_prime_card with h | h
  · exact Or.inl h
  · subst h; exact Or.inr (Subgroup.isComplement'_top_left.mp hHK)

/-- The Klein four-group `ℤ/2 × ℤ/2` is not prime. -/
theorem Group.not_isDirectlyIndecomposable_klein :
    ¬ Group.IsDirectlyIndecomposable (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  intro h
  have hc : ((⊤ : Subgroup (Multiplicative (ZMod 2))).prod
      (⊥ : Subgroup (Multiplicative (ZMod 2)))).IsComplement'
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      rintro ⟨a, b⟩ h1 h2
      simp only [Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top, true_and,
        and_true] at h1 h2
      simp [h1, h2]
    · refine Set.eq_univ_of_forall fun x => ?_
      exact Set.mem_mul.mpr ⟨(x.1, 1),
        Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩, (1, x.2),
        Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩, by simp⟩
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rcases h _ _ inferInstance inferInstance hc with h' | h'
  · have hm : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ∈
        (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
      Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    rw [h', Subgroup.mem_bot, Prod.ext_iff] at hm
    exact hne hm.1
  · have hm : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) ∈
        (⊥ : Subgroup (Multiplicative (ZMod 2))).prod (⊤ : Subgroup (Multiplicative (ZMod 2))) :=
      Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩
    rw [h', Subgroup.mem_bot, Prod.ext_iff] at hm
    exact hne hm.2

/-- The trivial group is prime (the literal reading: it has no two nontrivial complements). -/
theorem Group.isDirectlyIndecomposable_unit : Group.IsDirectlyIndecomposable Unit :=
  fun H _ _ _ _ => Or.inl (Subgroup.eq_bot_of_subsingleton H)

section SqrtNegOne

variable {k : Type} [Field k] (i : k) (hi : i ^ 2 = -1)

/-- The Gauss sum of `A_i`: `τ⁺(A_i) = q(0) + q(1) = 1 + i`. -/
theorem PreMetricGroup.sqrtNegOne_gaussSum :
    ((Additive.toMul ((PreMetricGroup.sqrtNegOne i hi).form (0 : ZMod 2)) : kˣ) : k) +
      ((Additive.toMul ((PreMetricGroup.sqrtNegOne i hi).form (1 : ZMod 2)) : kˣ) : k) =
        1 + i := by
  change ((Units.mk0 i _ ^ ((0 : ZMod 2).val ^ 2) : kˣ) : k) +
    ((Units.mk0 i _ ^ ((1 : ZMod 2).val ^ 2) : kˣ) : k) = 1 + i
  simp [show (1 : ZMod 2).val = 1 from rfl]

/-- `A_i` is anisotropic when `2 ≠ 0` in `k`: `q(n) = 1` only for `n = 0`. -/
theorem PreMetricGroup.sqrtNegOne_anisotropic (h2 : (2 : k) ≠ 0) (n : ZMod 2)
    (hn : Additive.toMul ((PreMetricGroup.sqrtNegOne i hi).form n) = 1) : n = 0 := by
  rcases (show ∀ n : ZMod 2, n = 0 ∨ n = 1 by decide) n with rfl | rfl
  · rfl
  · exfalso
    have h' := congrArg Units.val hn
    change ((Units.mk0 i _ ^ ((1 : ZMod 2).val ^ 2) : kˣ) : k) = ((1 : kˣ) : k) at h'
    simp only [show (1 : ZMod 2).val = 1 from rfl, one_pow, pow_one, Units.val_mk0,
      Units.val_one] at h'
    rw [h'] at hi
    exact h2 (by linear_combination hi)

end SqrtNegOne

/-- In characteristic `2` (`i = 1` in `ZMod 2`) the form of `A_1` is trivial: `A_1` is not
anisotropic. -/
theorem PreMetricGroup.sqrtNegOne_not_anisotropic_zmod_two :
    ¬ ∀ n : ZMod 2, Additive.toMul ((PreMetricGroup.sqrtNegOne (1 : ZMod 2) (by decide)).form n) =
      1 → n = 0 := by
  intro h
  have h1 := h 1 (Units.ext (by
    change ((Units.mk0 (1 : ZMod 2) _ ^ ((1 : ZMod 2).val ^ 2) : (ZMod 2)ˣ) : ZMod 2) = 1
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, one_pow]))
  exact absurd h1 (by decide)

/-- `h ∈ L^g` iff `h ∈ L` and `g⁻¹hg ∈ L`. -/
theorem Subgroup.mem_conjInter_iff {G : Type} [Group G] (L : Subgroup G) (g x : G) :
    x ∈ L.conjInter g ↔ x ∈ L ∧ g⁻¹ * x * g ∈ L := by
  simp [Subgroup.conjInter, Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, mul_assoc]

/-- At `g = 1`, `ψ¹(h,h') = ψ(h,h') ψ(h'⁻¹,h⁻¹) ω(hh',h'⁻¹,h⁻¹)⁻¹ ω(h,h',1) ω(h,h',h'⁻¹)`:
in the second factor `h'⁻¹` comes first. -/
theorem Subgroup.twistedCocycle_one {k G : Type} [Field k] [Group G] (ω : G × G × G → kˣ)
    (L : Subgroup G) (ψ : L × L → kˣ) (p : L.conjInter 1 × L.conjInter 1) :
    L.twistedCocycle ω ψ 1 p = ψ (⟨p.1, p.1.2.1⟩, ⟨p.2, p.2.2.1⟩) *
      ψ (⟨(p.2 : G)⁻¹, L.inv_mem p.2.2.1⟩, ⟨(p.1 : G)⁻¹, L.inv_mem p.1.2.1⟩) *
        (ω (p.1 * p.2, (p.2 : G)⁻¹, (p.1 : G)⁻¹))⁻¹ * ω (p.1, p.2, 1) *
          ω (p.1, p.2, (p.2 : G)⁻¹) := by
  simp [Subgroup.twistedCocycle]

/-- The function `ψ((a,b),(a',b')) = (-1)^{ab'}` on the Klein four-group, written multiplicatively
as `ℤˣ × ℤˣ` with `L = G`: its value is `-1` exactly when `a = -1` and `b' = -1`. It is not
symmetric. -/
def Subgroup.kleinPsi : (⊤ : Subgroup (ℤˣ × ℤˣ)) × (⊤ : Subgroup (ℤˣ × ℤˣ)) → ℚˣ :=
  fun p => if (p.1 : ℤˣ × ℤˣ).1 = -1 ∧ (p.2 : ℤˣ × ℤˣ).2 = -1 then -1 else 1

/-- An element `x` of the Klein four-group as an element of `L¹ = L`, for `L = G`. -/
def Subgroup.kleinElt (x : ℤˣ × ℤˣ) : (⊤ : Subgroup (ℤˣ × ℤˣ)).conjInter 1 :=
  ⟨x, (Subgroup.mem_conjInter_iff _ _ _).2 ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩⟩

/-- The order of the two arguments of the second factor matters. For `G = L = ℤ/2 × ℤ/2`, `g = 1`,
`ω = 1`, `ψ((a,b),(a',b')) = (-1)^{ab'}`, `h = (1,0)`, `h' = (0,1)` the printed formula gives
`ψ^g(h,h') = ψ(h,h') ψ(h'⁻¹,h⁻¹) = -1`. With the two arguments in the other order the value would
be `ψ(h,h') ψ(h⁻¹,h'⁻¹) = +1` (`Subgroup.kleinPsi_other_order`). -/
theorem Subgroup.twistedCocycle_klein :
    (⊤ : Subgroup (ℤˣ × ℤˣ)).twistedCocycle (1 : (ℤˣ × ℤˣ) × (ℤˣ × ℤˣ) × (ℤˣ × ℤˣ) → ℚˣ)
      Subgroup.kleinPsi 1 (Subgroup.kleinElt (-1, 1), Subgroup.kleinElt (1, -1)) = -1 := by
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  simp [Subgroup.twistedCocycle, Subgroup.kleinPsi, Subgroup.kleinElt, h1]

/-- The product with the two arguments of the second factor in the other order, on the same
`ψ`, `h`, `h'`: `ψ(h,h') ψ(h⁻¹,h'⁻¹) = +1`. -/
theorem Subgroup.kleinPsi_other_order :
    Subgroup.kleinPsi (⟨(-1, 1), Subgroup.mem_top _⟩, ⟨(1, -1), Subgroup.mem_top _⟩) *
      Subgroup.kleinPsi (⟨(-1, 1)⁻¹, Subgroup.mem_top _⟩, ⟨(1, -1)⁻¹, Subgroup.mem_top _⟩) = 1 := by
  simp [Subgroup.kleinPsi]

/-- On `L = G = (ℤ/3)²` over `ℚ`, with `ω = 1`, `g = 1` and `ψ(a, b) = 2^{a₁b₂}`, at
`h = (1,0)`, `h' = (0,1)`: `ψ¹(h,h') = ψ(h,h') ψ(h'⁻¹,h⁻¹) = 2 · 2⁰ = 2`; the transposed second
factor `ψ(h⁻¹,h'⁻¹) = 2⁴` would give `32`. -/
theorem Subgroup.twistedCocycle_zmodThree_sq :
    (⊤ : Subgroup (Multiplicative (ZMod 3 × ZMod 3))).twistedCocycle (fun _ => (1 : ℚˣ))
      (fun p => Units.mk0 (2 : ℚ) two_ne_zero ^
        ((Multiplicative.toAdd (p.1 : Multiplicative (ZMod 3 × ZMod 3))).1.val *
          (Multiplicative.toAdd (p.2 : Multiplicative (ZMod 3 × ZMod 3))).2.val)) 1
      (⟨Multiplicative.ofAdd (1, 0), Subgroup.mem_top _,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (Subgroup.mem_top _)⟩,
        ⟨Multiplicative.ofAdd (0, 1), Subgroup.mem_top _,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (Subgroup.mem_top _)⟩) =
      Units.mk0 (2 : ℚ) two_ne_zero := by
  decide +kernel

/-- With `ω = 1`: if `ψ` satisfies `ψ(a,b) ψ(ab,c) = ψ(b,c) ψ(a,bc)` on `L`, so does `ψ^g` on
`L^g`. -/
theorem Subgroup.twistedCocycle_one_mul_assoc {k G : Type} [Field k] [Group G] (L : Subgroup G)
    (ψ : L × L → kˣ) (hψ : ∀ a b c : L, ψ (a, b) * ψ (a * b, c) = ψ (b, c) * ψ (a, b * c))
    (g : G) (a b c : L.conjInter g) :
    L.twistedCocycle 1 ψ g (a, b) * L.twistedCocycle 1 ψ g (a * b, c) =
      L.twistedCocycle 1 ψ g (b, c) * L.twistedCocycle 1 ψ g (a, b * c) := by
  have hσ : ∀ x : L.conjInter g, g⁻¹ * (x : G)⁻¹ * g ∈ L := fun x => by
    have hx := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.2.2)
    simpa only [mul_assoc, MulAut.smul_def, MulAut.inv_apply, MulAut.conj_symm_apply,
      mul_inv_rev, inv_inv] using L.inv_mem hx
  let σ : L.conjInter g → L := fun x => ⟨g⁻¹ * (x : G)⁻¹ * g, hσ x⟩
  let ι : L.conjInter g → L := fun x => ⟨x, x.2.1⟩
  have key : ∀ x y : L.conjInter g,
      L.twistedCocycle 1 ψ g (x, y) = ψ (ι x, ι y) * ψ (σ y, σ x) := by
    intro x y
    simp only [Subgroup.twistedCocycle, Pi.one_apply, inv_one, mul_one]
    rfl
  have hι : ∀ x y, ι (x * y) = ι x * ι y := fun _ _ => rfl
  have hσm : ∀ x y, σ (x * y) = σ y * σ x := fun x y => Subtype.ext (by
    simp only [σ, Subgroup.coe_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left])
  rw [key, key, key, key, hι, hι, hσm, hσm]
  calc _ = (ψ (ι a, ι b) * ψ (ι a * ι b, ι c)) * (ψ (σ b, σ a) * ψ (σ c, σ b * σ a)) := by ac_rfl
    _ = (ψ (ι b, ι c) * ψ (ι a, ι b * ι c)) * (ψ (σ c, σ b) * ψ (σ c * σ b, σ a)) := by
      rw [hψ, hψ (σ c)]
    _ = _ := by ac_rfl

section TwistedCocycle

/-- `ψ^g` is a 2-cocycle on `L^g` for every 3-cocycle `ω` and every `ψ` on `L` with `d²ψ = ω`, in
the usual sign `d²ψ(a,b,c) = ψ(b,c) ψ(a,bc) / (ψ(ab,c) ψ(a,b))`. -/
theorem Subgroup.twistedCocycle_mul_assoc {k G : Type} [Field k] [Group G] (L : Subgroup G)
    (ω : G × G × G → kˣ)
    (hω : ∀ a b c d,
      ω (b, c, d) * ω (a, b * c, d) * ω (a, b, c) = ω (a * b, c, d) * ω (a, b, c * d))
    (ψ : L × L → kˣ)
    (hψ : ∀ a b c : L, ψ (b, c) * ψ (a, b * c) = ω (a, b, c) * (ψ (a * b, c) * ψ (a, b)))
    (g : G) (a b c : L.conjInter g) :
    L.twistedCocycle ω ψ g (a, b) * L.twistedCocycle ω ψ g (a * b, c) =
      L.twistedCocycle ω ψ g (b, c) * L.twistedCocycle ω ψ g (a, b * c) := by
  have hσ : ∀ x : L.conjInter g, g⁻¹ * (x : G)⁻¹ * g ∈ L := fun x => by
    have hx := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.2.2)
    simpa only [mul_assoc, MulAut.smul_def, MulAut.inv_apply, MulAut.conj_symm_apply,
      mul_inv_rev, inv_inv] using L.inv_mem hx
  let σ : L.conjInter g → L := fun x => ⟨g⁻¹ * (x : G)⁻¹ * g, hσ x⟩
  let ι : L.conjInter g → L := fun x => ⟨x, x.2.1⟩
  have key : ∀ x y : L.conjInter g,
      L.twistedCocycle ω ψ g (x, y) = ψ (ι x, ι y) * ψ (σ y, σ x) *
        (ω (x * (y * g), σ y, σ x))⁻¹ * ω (x, y, g) * ω (x, y * g, σ y) := by
    intro x y
    rw [← mul_assoc (x : G)]
    rfl
  have hι : ∀ x y, ι (x * y) = ι x * ι y := fun _ _ => rfl
  have hσm : ∀ x y, σ (x * y) = σ y * σ x := fun x y => Subtype.ext (by
    simp only [σ, Subgroup.coe_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left])
  have hc : ∀ x : L.conjInter g, (x : G) * (g * σ x) = g := fun x => by
    simp [σ, mul_assoc]
  rw [key, key, key, key, hι, hι, hσm, hσm]
  have e1 := hψ (ι a) (ι b) (ι c)
  have e2 := hψ (σ c) (σ b) (σ a)
  have w1 := hω a b c g
  have w2 := hω a b (c * g) (σ c)
  have w3 := hω a (b * (c * g)) (σ c) (σ b)
  have w4 := hω (a * (b * (c * g))) (σ c) (σ b) (σ a)
  simp only [Subgroup.coe_mul, mul_assoc, hc] at e1 e2 w1 w2 w3 w4 ⊢
  apply Additive.ofMul.injective
  replace e1 := congrArg Additive.ofMul e1
  replace e2 := congrArg Additive.ofMul e2
  replace w1 := congrArg Additive.ofMul w1
  replace w2 := congrArg Additive.ofMul w2
  replace w3 := congrArg Additive.ofMul w3
  replace w4 := congrArg Additive.ofMul w4
  simp only [ofMul_mul, ofMul_inv] at *
  linear_combination (norm := module) e2 - e1 - w1 - w2 + w3 + w4

/-- For a twisted group algebra `A(L, ψ)` of `Vec_G^ω`, where `ψ` has the inverse sign, the
2-cocycle on `L^g` is `ψ^g` for `ω⁻¹`. -/
theorem TwistedGroupAlgebraObject.twistedCocycle_inv_mul_assoc {k G : Type} [Field k] [Group G]
    {ω : G × G × G → kˣ}
    (hω : ∀ a b c d,
      ω (b, c, d) * ω (a, b * c, d) * ω (a, b, c) = ω (a * b, c, d) * ω (a, b, c * d))
    (T : TwistedGroupAlgebraObject k ω) (g : G) (a b c : T.H.conjInter g) :
    T.H.twistedCocycle ω⁻¹ T.ψ g (a, b) * T.H.twistedCocycle ω⁻¹ T.ψ g (a * b, c) =
      T.H.twistedCocycle ω⁻¹ T.ψ g (b, c) * T.H.twistedCocycle ω⁻¹ T.ψ g (a, b * c) := by
  refine Subgroup.twistedCocycle_mul_assoc T.H ω⁻¹ (fun a b c d => ?_) T.ψ (fun a b c => ?_) g a b c
  · simp only [Pi.inv_apply, ← mul_inv, hω]
  · rw [Pi.inv_apply, eq_inv_mul_iff_mul_eq, ← T.mul_assoc', mul_comm]

end TwistedCocycle

/-- The trivial group is of central type. -/
theorem Group.isOfCentralType_unit (k : Type) [Field k] [IsAlgClosed k] :
    Group.IsOfCentralType k Unit := by
  refine ⟨⟨⊤, 1, fun a b c => by simp⟩, rfl, fun I _ => ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hs : ∀ a : (⊤ : Subgroup Unit), a = 1 := fun a => Subtype.ext (Subsingleton.elim _ _)
    have hx1 : x 1 ≠ 0 := fun h => hx0 (Finsupp.ext fun a => by rw [hs a]; exact h)
    rw [eq_top_iff]
    intro y _
    have hy : y = (y 1 / x 1) • x := Finsupp.ext fun a => by
      rw [hs a, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hx1]
    rw [hy]
    exact I.smul_mem _ hx

/-- The trivial cocycle on a nontrivial group is degenerate: the augmentation ideal is a proper
nonzero two-sided ideal of `kH`. -/
theorem TwistedGroupAlgebraObject.not_isNondegenerate_of_trivial {k G : Type} [Field k]
    [IsAlgClosed k] [Group G] (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ)) (hψ : T.ψ = 1)
    (g : T.H)
    (hg : g ≠ 1) : ¬ T.IsNondegenerate := by
  let aug : (T.H →₀ k) →ₗ[k] k := Finsupp.linearCombination k fun _ => (1 : k)
  have hmul : ∀ a x, aug (T.mul a x) = aug a * aug x := by
    intro a x
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [h₁, h₂, add_mul]
    | single g' c =>
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂, mul_add]
      | single h d => simp [TwistedGroupAlgebraObject.mul, aug, hψ]
  intro hnd
  rcases hnd (LinearMap.ker aug) (fun a x hx => by
    rw [LinearMap.mem_ker] at hx
    exact ⟨by simp [LinearMap.mem_ker, hmul, hx], by simp [LinearMap.mem_ker, hmul, hx]⟩)
    with h | h
  · have hmem : Finsupp.single 1 (1 : k) - Finsupp.single g 1 ∈ LinearMap.ker aug := by
      simp [aug]
    rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hg (Finsupp.single_left_injective one_ne_zero hmem).symm
  · have hmem : Finsupp.single (1 : T.H) (1 : k) ∈ LinearMap.ker aug := h ▸ Submodule.mem_top
    simp [aug] at hmem

namespace TwistedGroupAlgebraObject

variable {k G : Type} [Field k] [Group G]

theorem mul_single_single (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ)) (a b : T.H)
    (c d : k) : T.mul (Finsupp.single a c) (Finsupp.single b d) =
      Finsupp.single (a * b) (c * d * (T.ψ (a, b) : k)) := by
  simp only [TwistedGroupAlgebraObject.mul, Finsupp.lsum_single, LinearMap.smul_apply,
    LinearMap.toSpanSingleton_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1
  ring

theorem mul_single_left_apply (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ)) (a : T.H)
    (c : k) (y : T.H →₀ k) (w : T.H) :
    T.mul (Finsupp.single a c) y w = c * y (a⁻¹ * w) * (T.ψ (a, a⁻¹ * w) : k) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]; ring
  | single b d =>
    rw [mul_single_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a * b = w
    · subst h; simp
    · have h' : b ≠ a⁻¹ * w := fun h' => h (by rw [h', mul_inv_cancel_left])
      simp [h, h']

theorem mul_single_right_apply (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ)) (b : T.H)
    (d : k) (y : T.H →₀ k) (w : T.H) :
    T.mul y (Finsupp.single b d) w = y (w * b⁻¹) * d * (T.ψ (w * b⁻¹, b) : k) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, h₁, h₂]; ring
  | single a c =>
    rw [mul_single_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a * b = w
    · subst h; simp
    · have h' : a ≠ w * b⁻¹ := fun h' => h (by rw [h', inv_mul_cancel_right])
      simp [h, h']

end TwistedGroupAlgebraObject

/-- Over an algebraically closed field, `ℤ/2` is not of central type: every `k[ℤ/2]_ψ` is
commutative of dimension `2`, and `δ_g + t δ_e` with `t² = ψ(g,g)/ψ(e,e)` spans a proper
nonzero ideal. -/
theorem Group.not_isOfCentralType_zmod_two (k : Type) [Field k] [IsAlgClosed k] :
    ¬ Group.IsOfCentralType k (Multiplicative (ZMod 2)) := by
  rintro ⟨T, hH, hnd⟩
  let e : T.H := 1
  let g : T.H := ⟨Multiplicative.ofAdd 1, hH ▸ Subgroup.mem_top _⟩
  have hcases : ∀ z : T.H, z = e ∨ z = g := fun z => by
    rcases (show ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 by decide)
      z.1 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hge : g ≠ e := fun h => hne (congrArg Subtype.val h)
  have hgg : g * g = e :=
    Subtype.ext (show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide)
  have hge' : g * e = g := mul_one g
  have heg : e * g = g := one_mul g
  have hee : e * e = e := mul_one e
  have c1 := T.mul_assoc' e e g
  have c2 := T.mul_assoc' g e e
  simp only [Pi.one_apply, one_mul, hee, heg, hge'] at c1 c2
  have hψeg : T.ψ (e, g) = T.ψ (e, e) := (mul_right_cancel c1).symm
  have hψge : T.ψ (g, e) = T.ψ (e, e) := mul_left_cancel (c2.trans (mul_comm _ _))
  set p : k := (T.ψ (e, e) : k) with hp
  set q : k := (T.ψ (g, g) : k) with hq
  have hp0 : p ≠ 0 := Units.ne_zero _
  have hq0 : q ≠ 0 := Units.ne_zero _
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (q / p) (by norm_num : 0 < 2)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact div_ne_zero hq0 hp0 (by simpa using ht.symm)
  have hqt : q = t * t * p := by rw [← pow_two, ht, div_mul_cancel₀ _ hp0]
  let z : T.H →₀ k := Finsupp.single g 1 + Finsupp.single e t
  have hdec : ∀ x : T.H →₀ k, x = Finsupp.single e (x e) + Finsupp.single g (x g) :=
    fun x => Finsupp.ext fun w => by
      rcases hcases w with rfl | rfl <;> simp [Finsupp.single_apply, hge, hge.symm]
  have hmul := T.mul_single_single
  have hL : ∀ a, T.mul a z = (a e * p + a g * t * p) • z := by
    intro a
    conv_lhs => rw [hdec a]
    simp only [z, map_add, LinearMap.add_apply, hmul, hee, heg, hge', hgg, ← hp, ← hq,
      hψeg, hψge]
    rw [hqt]
    ext w
    rcases hcases w with rfl | rfl <;>
      simp [Finsupp.single_apply, hge, hge.symm] <;> ring
  have hR : ∀ a, T.mul z a = (a e * p + a g * t * p) • z := by
    intro a
    conv_lhs => rw [hdec a]
    simp only [z, map_add, LinearMap.add_apply, hmul, hee, heg, hge', hgg, ← hp, ← hq,
      hψeg, hψge]
    rw [hqt]
    ext w
    rcases hcases w with rfl | rfl <;>
      simp [Finsupp.single_apply, hge, hge.symm] <;> ring_nf <;> simp
  have hz : z g = 1 := by simp [z, Finsupp.single_apply, hge.symm]
  rcases hnd (Submodule.span k {z}) (fun a x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨?_, ?_⟩
    · rw [map_smul, hL, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
    · rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, hR, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)) with h | h
  · have : z ∈ Submodule.span k {z} := Submodule.mem_span_singleton_self z
    rw [h, Submodule.mem_bot] at this
    simp [this] at hz
  · have : Finsupp.single e (1 : k) ∈ Submodule.span k {z} := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have h1 := congrArg (fun x => x g) hc
    have h2 := congrArg (fun x => x e) hc
    simp [Finsupp.single_apply, hge, hz] at h1
    simp [h1] at h2

section KleinFour

variable (k : Type) [Field k]

/-- The sign `(-1)^x` as a unit. -/
def signUnit (x : ZMod 2) : kˣ := if x = 0 then 1 else -1

theorem signUnit_add (x y : ZMod 2) : signUnit k (x + y) = signUnit k x * signUnit k y := by
  rcases (show ∀ n : ZMod 2, n = 0 ∨ n = 1 by decide) x with rfl | rfl <;>
    rcases (show ∀ n : ZMod 2, n = 0 ∨ n = 1 by decide) y with rfl | rfl <;>
      simp [signUnit, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- The cocycle `ψ((a₁,b₁),(a₂,b₂)) = (-1)^{b₁a₂}` on `ℤ/2 × ℤ/2`, EGNO's `f₁(a₂)`. -/
def brauerPicardKleinCocycle : TwistedGroupAlgebraObject k
    (1 : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) → kˣ) where
  H := ⊤
  ψ p := signUnit k (Multiplicative.toAdd p.1.1.2 * Multiplicative.toAdd p.2.1.1)
  mul_assoc' a b c := by
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.one_apply, one_mul,
      ← signUnit_add]
    congr 1
    ring

end KleinFour

/-- EGNO Example 7.12.22(i) for `A = ℤ/2`: `ℤ/2 × ℤ/2` is of central type (over an algebraically
closed field of characteristic `≠ 2`), through `ψ((a₁,b₁),(a₂,b₂)) = (-1)^{b₁a₂}`. -/
theorem Group.isOfCentralType_klein (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    Group.IsOfCentralType k (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  let T := brauerPicardKleinCocycle k
  refine ⟨T, rfl, fun I hI => ?_⟩
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  right
  have hψ : ∀ a b : T.H, (T.ψ (a, b) : k) =
      ((signUnit k (Multiplicative.toAdd a.1.2 * Multiplicative.toAdd b.1.1) : kˣ) : k) :=
    fun _ _ => rfl
  let c1 : T.H → ZMod 2 := fun g => Multiplicative.toAdd g.1.1
  let c2 : T.H → ZMod 2 := fun g => Multiplicative.toAdd g.1.2
  let u : T.H := ⟨(Multiplicative.ofAdd 1, 1), Subgroup.mem_top _⟩
  let v : T.H := ⟨(1, Multiplicative.ofAdd 1), Subgroup.mem_top _⟩
  have hL : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x⁻¹ = x := by decide
  have hsq : ∀ a : T.H, a⁻¹ = a := fun a => Subtype.ext (by rw [Subgroup.coe_inv]; exact hL _)
  have hsq' : ∀ a : T.H, a * a = 1 := fun a => by
    have := mul_inv_cancel a
    rwa [hsq] at this
  have hs0 : signUnit k 0 = 1 := if_pos rfl
  have hcomm : ∀ a b : T.H, a * b = b * a := fun a b => Subtype.ext (mul_comm _ _)
  have hs : ∀ x : ZMod 2, ((signUnit k x : kˣ) : k) = if x = 0 then 1 else -1 := fun x => by
    unfold signUnit; split_ifs <;> simp
  have hu : ∀ y : T.H →₀ k, ∀ g, T.mul (Finsupp.single u 1) (T.mul y (Finsupp.single u 1)) g =
      y g * ((signUnit k (c2 g) : kˣ) : k) := by
    intro y g
    rw [T.mul_single_left_apply, T.mul_single_right_apply, hsq, hψ, hψ]
    have : u * g * u = g := by rw [hcomm u g, mul_assoc, hsq', mul_one]
    rw [this]
    simp [u, c2, Prod.fst_mul, Prod.snd_mul, hcomm u g, hs0]
  have hv : ∀ y : T.H →₀ k, ∀ g, T.mul (Finsupp.single v 1) (T.mul y (Finsupp.single v 1)) g =
      y g * ((signUnit k (c1 g) : kˣ) : k) := by
    intro y g
    rw [T.mul_single_left_apply, T.mul_single_right_apply, hsq, hψ, hψ]
    have : v * g * v = g := by rw [hcomm v g, mul_assoc, hsq', mul_one]
    rw [this]
    simp [v, c1, Prod.fst_mul, Prod.snd_mul, hcomm v g, hs0]
  let cu : (T.H →₀ k) → (T.H →₀ k) := fun y =>
    T.mul (Finsupp.single u 1) (T.mul y (Finsupp.single u 1))
  let cv : (T.H →₀ k) → (T.H →₀ k) := fun y =>
    T.mul (Finsupp.single v 1) (T.mul y (Finsupp.single v 1))
  have hI2 : ∀ a b y, y ∈ I → T.mul (Finsupp.single a 1) (T.mul y (Finsupp.single b 1)) ∈ I :=
    fun a b y hy => (hI _ _ (hI _ _ hy).2).1
  have hΦ : ∀ y : T.H →₀ k, y + cu y + cv y + cv (cu y) = Finsupp.single 1 (4 * y 1) := by
    intro y
    ext g
    simp only [Finsupp.add_apply, cu, cv, hu, hv, hs]
    by_cases hg : g = 1
    · subst hg
      simp [c1, c2, Finsupp.single_apply]; ring
    · have : c1 g ≠ 0 ∨ c2 g ≠ 0 := by
        by_contra! h
        apply hg
        obtain ⟨⟨x, y⟩, _⟩ := g
        simp only [c1, c2] at h
        exact Subtype.ext (Prod.ext (by simpa using h.1) (by simpa using h.2))
      have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      rw [Finsupp.single_apply, if_neg (Ne.symm hg)]
      rcases this with h | h <;> rw [h1 _ h] <;> split_ifs <;>
        first | exact absurd ‹(1 : ZMod 2) = 0› (by decide) | ring
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨g₀, hg₀⟩ : ∃ g, x g ≠ 0 := by
    by_contra! h
    exact hx0 (Finsupp.ext h)
  let y := T.mul (Finsupp.single g₀⁻¹ 1) x
  have hy : y ∈ I := (hI _ x hx).1
  have hy1 : y 1 ≠ 0 := by
    simp only [y, T.mul_single_left_apply, inv_inv, mul_one, one_mul]
    exact mul_ne_zero hg₀ (Units.ne_zero _)
  have hΦI : Finsupp.single 1 (4 * y 1) ∈ I := by
    rw [← hΦ]
    exact I.add_mem (I.add_mem (I.add_mem hy (hI2 _ _ _ hy)) (hI2 _ _ _ hy))
      (hI2 _ _ _ (hI2 _ _ _ hy))
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have he : Finsupp.single (1 : T.H) (1 : k) ∈ I := by
    have := I.smul_mem (4 * y 1)⁻¹ hΦI
    rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero h4 hy1)] at this
  have hall : ∀ (g : T.H) (c : k), Finsupp.single g c ∈ I := by
    intro g c
    have := (hI (Finsupp.single g c) _ he).1
    rw [T.mul_single_single, mul_one, mul_one, hψ] at this
    simpa [hs0] using this
  rw [eq_top_iff]
  intro z _
  induction z using Finsupp.induction_linear with
  | zero => exact I.zero_mem
  | add z₁ z₂ h₁ h₂ => exact I.add_mem (h₁ trivial) (h₂ trivial)
  | single g c => exact hall g c

/-- On `k[G]` with Haar measure `μ = δ_e`: `⟨F(δ_g), δ_h⟩ = [g = h]`. -/
theorem HopfAlgebra.fourier_single {k G : Type} [Field k] [Group G] [DecidableEq G] (g h : G) :
    HopfAlgebra.fourier (Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      (MonoidAlgebra.single g (1 : k)) (MonoidAlgebra.single h 1) = if g = h then 1 else 0 := by
  have ha : HopfAlgebra.antipode k (1 : k) = 1 := rfl
  simp only [HopfAlgebra.fourier, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearMap.mul_apply', MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single, ha]
  change (MonoidAlgebra.single (g * h⁻¹) (1 * 1 : k)).coeff 1 = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [mul_inv_eq_one]

/-- `⟨α, F̂(β)⟩ = (α ∘ S ⊗ β)(ΔΛ)`: the antipode falls on the argument `α`. -/
theorem HopfAlgebra.dualFourier_apply {R A : Type} [Field R] [Ring A] [HopfAlgebra R A]
    [FiniteDimensional R A] (Λ : A) (α β : Module.Dual R A) :
    α (HopfAlgebra.dualFourier Λ β) =
      TensorProduct.dualDistrib R A A ((α ∘ₗ HopfAlgebra.antipode R) ⊗ₜ β)
        (Coalgebra.comul Λ) := by
  simp [HopfAlgebra.dualFourier]
  rfl

/-- On `k[G]`, the coefficient at `1` (`δ_e`) is a left integral: `(id ⊗ δ_e)Δ(x) = δ_e(x) 1`. -/
theorem HopfAlgebra.coeffOne_mem_leftIntegrals {k G : Type} [Field k] [Group G] :
    Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∈
      HopfAlgebra.leftIntegrals k (MonoidAlgebra k G) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
  | single g c =>
    change HopfAlgebra.firstLegs (Coalgebra.comul (MonoidAlgebra.single g c)) _ = _
    rw [MonoidAlgebra.comul_single]
    simp only [HopfAlgebra.firstLegs, CommSemiring.comul_apply, TensorProduct.map_tmul,
      MonoidAlgebra.lsingle_apply, TensorProduct.lift.tmul, LinearMap.flip_apply,
      LinearMap.coe_comp, Function.comp_apply, Module.Dual.eval_apply, LinearMap.smulRightₗ_apply,
      LinearMap.smulRight_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    by_cases hg : g = 1
    · subst hg
      rw [MonoidAlgebra.one_def]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hg), zero_smul, zero_smul]

/-- On `k[G]` at the nonzero two-sided integral `μ = δ_e`: `⟨F(δ_g), δ_h⟩ = [g = h]`. -/
theorem HopfAlgebra.integralFourier_single {k G : Type} [Field k] [Group G] [DecidableEq G]
    (μ : HopfAlgebra.leftIntegrals k (MonoidAlgebra k G))
    (hμr : ∀ x : MonoidAlgebra k G, HopfAlgebra.secondLegs (Coalgebra.comul x)
      (μ : Module.Dual k (MonoidAlgebra k G)) =
        (μ : Module.Dual k (MonoidAlgebra k G)) x • (1 : MonoidAlgebra k G))
    (hμ0 : (μ : Module.Dual k (MonoidAlgebra k G)) ≠ 0) (g h : G) :
    (μ : Module.Dual k (MonoidAlgebra k G)) =
        Finsupp.lapply (1 : G) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap →
      HopfAlgebra.integralFourier μ hμr hμ0 (MonoidAlgebra.single g (1 : k))
        (MonoidAlgebra.single h 1) = if g = h then 1 else 0 := by
  intro hμ
  rw [HopfAlgebra.integralFourier, hμ]
  exact HopfAlgebra.fourier_single g h

/-- `δ_e` is a left integral on `k[G]` (two-sided and nonzero: `exists_integral_eq_coeffOne`). -/
theorem HopfAlgebra.exists_leftIntegral_eq_coeffOne {k G : Type} [Field k] [Group G] :
    ∃ μ : HopfAlgebra.leftIntegrals k (MonoidAlgebra k G),
    (μ : Module.Dual k (MonoidAlgebra k G)) =
      Finsupp.lapply (1 : G) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap :=
  ⟨⟨_, HopfAlgebra.coeffOne_mem_leftIntegrals (k := k) (G := G)⟩, rfl⟩

/-- The counit of `ℚ[ℤ/2]` is not a left integral: `(id ⊗ ε)Δ(g) = g ≠ ε(g) 1`. -/
theorem HopfAlgebra.counit_not_mem_leftIntegrals :
    (Coalgebra.counit : Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) ∉
      HopfAlgebra.leftIntegrals ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  intro h
  have h1 := h (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  change HopfAlgebra.firstLegs (Coalgebra.comul (MonoidAlgebra.single _ _)) _ = _ at h1
  rw [MonoidAlgebra.comul_single] at h1
  simp only [HopfAlgebra.firstLegs, CommSemiring.comul_apply, TensorProduct.map_tmul,
      MonoidAlgebra.lsingle_apply, TensorProduct.lift.tmul, LinearMap.flip_apply,
      LinearMap.coe_comp, Function.comp_apply, Module.Dual.eval_apply, LinearMap.smulRightₗ_apply,
      LinearMap.smulRight_apply, MonoidAlgebra.counit_single, MonoidAlgebra.one_def] at h1
  have h2 := congrArg (fun f : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) =>
    f.coeff (Multiplicative.ofAdd 1)) h1
  simp only [CommSemiring.counit_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, one_mul] at h2
  rw [Finsupp.single_eq_of_ne (by decide)] at h2
  exact one_ne_zero h2

/-- On `k[G]`, `G` finite, `Λ = Σ_g g` is a two-sided integral. -/
theorem HopfAlgebra.sum_single_mem_integrals {k G : Type} [Field k] [Group G] [Fintype G] :
    ∑ g : G, MonoidAlgebra.single g (1 : k) ∈
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals ⊓
        (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero, zero_smul]
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | single a c =>
      rw [Finset.mul_sum, Bialgebra.counitAlgHom_apply, MonoidAlgebra.counit_single,
        Finset.smul_sum]
      simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single, smul_eq_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  · induction x using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, zero_smul]
    | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
    | single a c =>
      rw [Finset.sum_mul, Bialgebra.counitAlgHom_apply, MonoidAlgebra.counit_single,
        Finset.smul_sum]
      simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
      exact Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun _ => rfl)

/-- On `k[G]`, `G` finite, at the two-sided integral `Λ = Σ_g g`:
`⟨δ_a, F̂(δ_b)⟩ = Σ_g δ_a(g⁻¹) δ_b(g) = [a b = 1]`. -/
theorem HopfAlgebra.integralDualFourier_single {k G : Type} [Field k] [Group G] [Fintype G]
    [DecidableEq G]
    (Λ : ↥((Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals ⊓
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals))
    (hΛ0 : (Λ : MonoidAlgebra k G) ≠ 0) (a b : G) :
    (Λ : MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.single g (1 : k) →
      (Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
        (HopfAlgebra.integralDualFourier Λ hΛ0
          (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) =
        if a * b = 1 then 1 else 0 := by
  intro hΛ
  rw [HopfAlgebra.integralDualFourier, HopfAlgebra.dualFourier_apply, hΛ, map_sum, map_sum]
  simp only [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, TensorProduct.dualDistrib_apply, LinearMap.coe_comp,
    Function.comp_apply, MonoidAlgebra.antipode_single, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
  have ha : HopfAlgebra.antipode k (1 : k) = 1 := rfl
  rw [ha, Finset.sum_eq_single b
    (fun x _ hx => by rw [Finsupp.single_eq_of_ne (Ne.symm hx), mul_zero])
    (fun h => absurd (Finset.mem_univ b) h), Finsupp.single_eq_same, mul_one, Finsupp.single_apply]
  exact if_congr (eq_comm.trans mul_eq_one_iff_eq_inv.symm) rfl rfl

/-- `Σ_g g` is a two-sided integral in `k[G]` (nonzero: `HopfAlgebra.sum_single_ne_zero`). -/
theorem HopfAlgebra.exists_integral_eq_sum_single {k G : Type} [Field k] [Group G] [Fintype G] :
    ∃ Λ : ↥((Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals ⊓
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals),
      (Λ : MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.single g (1 : k) :=
  ⟨⟨_, HopfAlgebra.sum_single_mem_integrals⟩, rfl⟩

/-- On `k[G]`, `δ_e` is also a right integral: `(δ_e ⊗ id)Δ(x) = δ_e(x) 1`. -/
theorem HopfAlgebra.coeffOne_rightInvariant {k G : Type} [Field k] [Group G]
    (x : MonoidAlgebra k G) :
    HopfAlgebra.secondLegs (Coalgebra.comul x)
        (Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) =
      (Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) x •
        (1 : MonoidAlgebra k G) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
  | single g c =>
    rw [MonoidAlgebra.comul_single]
    simp only [HopfAlgebra.secondLegs, HopfAlgebra.firstLegs, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.comm_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
      Module.Dual.eval_apply, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply,
      Finsupp.lapply_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    rw [MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeff_single]
    by_cases hg : g = 1
    · subst hg
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, one_smul, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hg), zero_smul, Finsupp.single_eq_of_ne (Ne.symm hg),
        zero_smul]

/-- `δ_e ≠ 0` on `k[G]`. -/
theorem HopfAlgebra.coeffOne_ne_zero {k G : Type} [Field k] [Group G] :
    (Finsupp.lapply (1 : G) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap :
      Module.Dual k (MonoidAlgebra k G)) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (MonoidAlgebra.single 1 1)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lapply_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- `δ_e` is a nonzero two-sided integral on `k[G]`, so `HopfAlgebra.integralFourier_single` is
about a nonempty family. -/
theorem HopfAlgebra.exists_integral_eq_coeffOne {k G : Type} [Field k] [Group G] :
    ∃ μ : HopfAlgebra.leftIntegrals k (MonoidAlgebra k G),
      (∀ x : MonoidAlgebra k G, HopfAlgebra.secondLegs (Coalgebra.comul x)
        (μ : Module.Dual k (MonoidAlgebra k G)) =
          (μ : Module.Dual k (MonoidAlgebra k G)) x • (1 : MonoidAlgebra k G)) ∧
      (μ : Module.Dual k (MonoidAlgebra k G)) ≠ 0 ∧
      (μ : Module.Dual k (MonoidAlgebra k G)) =
        Finsupp.lapply (1 : G) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap :=
  ⟨⟨_, HopfAlgebra.coeffOne_mem_leftIntegrals (k := k) (G := G)⟩,
    HopfAlgebra.coeffOne_rightInvariant, HopfAlgebra.coeffOne_ne_zero, rfl⟩

/-- Near miss for `μ ≠ 0`: the zero functional is a two-sided integral. -/
theorem HopfAlgebra.zero_mem_leftIntegrals_rightInvariant {k G : Type} [Field k] [Group G] :
    (0 : Module.Dual k (MonoidAlgebra k G)) ∈ HopfAlgebra.leftIntegrals k (MonoidAlgebra k G) ∧
      ∀ x : MonoidAlgebra k G, HopfAlgebra.secondLegs (Coalgebra.comul x)
        (0 : Module.Dual k (MonoidAlgebra k G)) =
          (0 : Module.Dual k (MonoidAlgebra k G)) x • (1 : MonoidAlgebra k G) :=
  ⟨Submodule.zero_mem _, fun x => by rw [map_zero, LinearMap.zero_apply, zero_smul]⟩

/-- `Σ_g g ≠ 0` in `k[G]`, `G` finite. -/
theorem HopfAlgebra.sum_single_ne_zero {k G : Type} [Field k] [Group G] [Fintype G] :
    ∑ g : G, MonoidAlgebra.single g (1 : k) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : MonoidAlgebra k G => f.coeff 1) h
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero,
    Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single (1 : G) (fun b _ hb => Finsupp.single_eq_of_ne (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- Near miss for `Λ ≠ 0`: `0` is a two-sided integral in `k[G]`. -/
theorem HopfAlgebra.zero_mem_integrals {k G : Type} [Field k] [Group G] :
    (0 : MonoidAlgebra k G) ∈ (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals ⊓
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals :=
  Submodule.zero_mem _

/-- The convolution product of `H*` (Mathlib's `LinearMap.convMul`) paired with `x`:
`(α β)(x) = (α ⊗ β)(Δx)`. -/
theorem HopfAlgebra.convMul_dual_apply {R A : Type} [Field R] [Ring A] [HopfAlgebra R A]
    (α β : Module.Dual R A) (x : A) :
    (WithConv.toConv α * WithConv.toConv β) x =
      TensorProduct.dualDistrib R A A (α ⊗ₜ β) (Coalgebra.comul x) := by
  rw [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := R) x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
      TensorProduct.dualDistrib_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The product convention of `F̂`: `⟨α, F̂(β)⟩ = (Ŝ(α) β)(Λ)`, with `Ŝ(α) = α ∘ S` and the
convolution product of `H*`. -/
theorem HopfAlgebra.dualFourier_apply_convMul {R A : Type} [Field R] [Ring A] [HopfAlgebra R A]
    [FiniteDimensional R A] (Λ : A) (α β : Module.Dual R A) :
    α (HopfAlgebra.dualFourier Λ β) =
      (WithConv.toConv (α ∘ₗ HopfAlgebra.antipode R) * WithConv.toConv β) Λ := by
  rw [HopfAlgebra.convMul_dual_apply]
  exact HopfAlgebra.dualFourier_apply Λ α β

/-- On `k[G]`, `G` finite, at `Λ = Σ_g g`: `(Ŝ(δ_a) δ_b)(Λ) = [a b = 1]`, the value of
`HopfAlgebra.integralDualFourier_single`. -/
theorem HopfAlgebra.convMul_sum_single {k G : Type} [Field k] [Group G] [Fintype G]
    [DecidableEq G] (a b : G) :
    (WithConv.toConv ((Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap :
        Module.Dual k (MonoidAlgebra k G)) ∘ₗ HopfAlgebra.antipode k) *
      WithConv.toConv (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap :
        Module.Dual k (MonoidAlgebra k G))) (∑ g : G, MonoidAlgebra.single g (1 : k)) =
      if a * b = 1 then 1 else 0 := by
  rw [← HopfAlgebra.dualFourier_apply_convMul]
  exact HopfAlgebra.integralDualFourier_single ⟨_, HopfAlgebra.sum_single_mem_integrals⟩
    HopfAlgebra.sum_single_ne_zero a b rfl

/-- If the pairing with `ΔΛ` is symmetric, `(α ⊗ β)(ΔΛ) = (β ⊗ α)(ΔΛ)` (as for `Λ` a trace on
`Ĥ`), then `⟨α, F̂(β)⟩ = (β ⊗ α ∘ S)(ΔΛ)`: the order of the factors does not matter. -/
theorem HopfAlgebra.dualFourier_apply_swap_of_trace {R A : Type} [Field R] [Ring A]
    [HopfAlgebra R A] [FiniteDimensional R A] (Λ : A)
    (hΛ : ∀ α β : Module.Dual R A, TensorProduct.dualDistrib R A A (α ⊗ₜ β) (Coalgebra.comul Λ) =
      TensorProduct.dualDistrib R A A (β ⊗ₜ α) (Coalgebra.comul Λ))
    (α β : Module.Dual R A) :
    α (HopfAlgebra.dualFourier Λ β) =
      TensorProduct.dualDistrib R A A (β ⊗ₜ (α ∘ₗ HopfAlgebra.antipode R)) (Coalgebra.comul Λ) := by
  rw [HopfAlgebra.dualFourier_apply, hΛ]

/-- On `k[G]`, `G` finite, `Λ = Σ_g g` has a symmetric pairing with `ΔΛ = Σ_g g ⊗ g`, so
`HopfAlgebra.dualFourier_apply_swap_of_trace` applies to it. -/
theorem HopfAlgebra.sum_single_comul_symm {k G : Type} [Field k] [Group G] [Fintype G]
    (α β : Module.Dual k (MonoidAlgebra k G)) :
    TensorProduct.dualDistrib k _ _ (α ⊗ₜ β)
        (Coalgebra.comul (∑ g : G, MonoidAlgebra.single g (1 : k))) =
      TensorProduct.dualDistrib k _ _ (β ⊗ₜ α)
        (Coalgebra.comul (∑ g : G, MonoidAlgebra.single g (1 : k))) := by
  simp only [map_sum, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul, TensorProduct.dualDistrib_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable section

namespace BrauerPicardModels

open _root_.CategoryTheory MonoidalCategory Limits

namespace VecFusion

attribute [local instance] Abelian.hasFiniteBiproducts

universe uf

variable {k : Type uf} [Field k]

/-- `Vec_k` is rigid: right duals, and left duals through the braiding. -/
instance rigid (k : Type uf) [Field k] : RigidCategory (FGModuleCat.{uf} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{uf} k) : (𝟙_ (FGModuleCat.{uf} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `k`-modules. -/
def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[k] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{uf} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `k` of `Vec` is simple. -/
instance simple_unit : Simple (𝟙_ (FGModuleCat.{uf} k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{uf} k))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        refine ⟨(f.hom.hom y)⁻¹ • c • y, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, ← mul_assoc,
          inv_mul_cancel₀ hy, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec` is isomorphic to the unit `k`. -/
theorem nonempty_iso_unit_of_simple (X : FGModuleCat.{uf} k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{uf} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{uf} k) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective k hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul k x).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `End(𝟙) ≃ k` in `Vec`. -/
def endUnitEquiv : (𝟙_ (FGModuleCat.{uf} k) ⟶ 𝟙_ (FGModuleCat.{uf} k)) ≃ₗ[k] k :=
  homUnitEquiv (𝟙_ (FGModuleCat.{uf} k))

/-- `dim ⨁_{i < n} k = n` in `Vec`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank k (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{uf} k) : FGModuleCat.{uf} k) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv (k := k) _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => endUnitEquiv).finrank_eq, Module.finrank_fin_fun]

/-- `Vec_k` is a fusion category. -/
instance isFusionCategory : IsFusionCategory k (FGModuleCat.{uf} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq X _
      (finrank_biproduct_unit (Module.finrank k X)).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit_of_simple X⟩⟩
  finrank_end_tensorUnit := endUnitEquiv.finrank_eq.trans (Module.finrank_self k)

end VecFusion

namespace VecSemisimple

open VecFusion

universe uf

variable (k : Type uf) [Field k]

/-- Every finite-dimensional space is a finite biproduct of copies of `k`. -/
lemma isSemisimpleObject_fg (X : FGModuleCat.{uf} k) : IsSemisimpleObject X := by
  let b := Module.finBasis k X.obj
  let B : Bicone fun _ : Fin (Module.finrank k X.obj) => 𝟙_ (FGModuleCat.{uf} k) :=
    { pt := X
      π := fun i => ⟨ModuleCat.ofHom (b.coord i)⟩
      ι := fun i => ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k X.obj (b i))⟩
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          ext
          simp
        · ext
          simp [Ne.symm h] }
  refine ⟨_, _, B, fun _ => inferInstance, ⟨isBilimitOfTotal B ?_⟩, ⟨Iso.refl _⟩⟩
  apply (forget₂ (FGModuleCat.{uf} k) (ModuleCat.{uf} k)).map_injective
  rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_id]
  ext x
  simp
  exact b.sum_repr x

/-- `Vec_k` is a semisimple category. -/
instance isSemisimpleCategory : IsSemisimpleCategory (FGModuleCat.{uf} k) where
  isSemisimpleObject X := isSemisimpleObject_fg k X
  comp_ne_zero {X Y Z} _ _ _ f g hf hg := by
    have := isIso_of_hom_simple hf
    have := isIso_of_hom_simple hg
    exact (isIso_iff_nonzero (f ≫ g)).1 inferInstance
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance

end VecSemisimple

namespace Regular

open MonoidalLeftAction MonoidalRightAction

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The regular left module category. -/
theorem isSemisimpleLeftModuleCategory_self [IsSemisimpleCategory C] :
    IsSemisimpleLeftModuleCategory k C C :=
  { toIsSemisimpleCategory := inferInstance
    toIsLinearLeftAction :=
      { add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
        smul_actionHomLeft := by intros; exact MonoidalLinear.smul_whiskerRight _ _ _
        actionHomRight_add := by intros; exact MonoidalPreadditive.whiskerLeft_add _ _
        actionHomRight_smul := by intros; exact MonoidalLinear.whiskerLeft_smul _ _ _ } }

/-- The regular right module category. -/
theorem isSemisimpleRightModuleCategory_self [IsSemisimpleCategory C] :
    IsSemisimpleRightModuleCategory k C C :=
  { toIsSemisimpleCategory := inferInstance
    toIsLinearRightAction := by constructor <;> intros <;> simp }

/-- The regular bimodule category. -/
theorem isSemisimpleBimoduleCategory_self [IsSemisimpleCategory C] :
    IsSemisimpleBimoduleCategory k C C C :=
  ⟨isSemisimpleLeftModuleCategory_self k C, isSemisimpleRightModuleCategory_self k C⟩

/-- The tensor product `⊗ : C × C → C` as a `C`-balanced functor, balanced by the associator. -/
noncomputable abbrev tensorBalanced : BalancedFunctor k C C C C where
  functor := curriedTensor C
  linear := ⟨fun f c => by ext; simp [MonoidalLinear.smul_whiskerRight]⟩
  additive_obj m := inferInstanceAs (tensorLeft m).Additive
  linear_obj m := inferInstanceAs ((tensorLeft m).Linear k)
  balancing m a n := α_ m a n
  naturality_left f a n := by simp
  naturality_mid m a a' g n := by simp
  naturality_right m a n n' h := by simp
  balancing_assoc m a a' n := by simp
  balancing_unit m n := by simp

/-- The left lineator of `m ↦ m ⊗ n`: the inverse associator. -/
noncomputable abbrev tensorLeftLinear (n : C) :
    ((tensorBalanced k C).functor.flip.obj n).LeftLinear C where
  μₗ c m := (α_ c m n).inv
  δₗ c m := (α_ c m n).hom
  μₗ_naturality_left f m := by simp [tensorBalanced]
  μₗ_naturality_right c m m' f := by simp [tensorBalanced]
  μₗ_associativity c c' m := by simp [tensorBalanced]
  μₗ_unitality m := by simp [tensorBalanced]
  δₗ_naturality_left f m := by simp [tensorBalanced]
  δₗ_naturality_right c m m' f := by simp [tensorBalanced]
  δₗ_associativity c c' m := by simp [tensorBalanced]
  δₗ_unitality_inv m := by simp [tensorBalanced]
  μₗ_comp_δₗ c m := (α_ c m n).inv_hom_id
  δₗ_comp_μₗ c m := (α_ c m n).hom_inv_id

/-- The right lineator of `n ↦ m ⊗ n`: the associator. -/
noncomputable abbrev tensorRightLinear (m : C) :
    ((tensorBalanced k C).functor.obj m).RightLinear C where
  μᵣ n a := (α_ m n a).hom
  δᵣ n a := (α_ m n a).inv
  μᵣ_naturality_right n a a' f := by simp [tensorBalanced]
  μᵣ_naturality_left f a := by simp [tensorBalanced]
  μᵣ_associativity n a a' := by simp [tensorBalanced]
  μᵣ_unitality n := by simp [tensorBalanced]
  δᵣ_naturality_right n a a' f := by simp [tensorBalanced]
  δᵣ_naturality_left f a := by simp [tensorBalanced]
  δᵣ_associativity n a a' := by simp [tensorBalanced]
  δᵣ_unitality_inv n := by simp [tensorBalanced]
  μᵣ_comp_δᵣ n a := (α_ m n a).hom_inv_id
  δᵣ_comp_μᵣ n a := (α_ m n a).inv_hom_id

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The middle associator of the regular bimodule is the associator. -/
@[simp]
lemma middleAssoc_self (a m b : C) : BimoduleAction.middleAssoc (B := C) a m b = α_ a m b := rfl

/-- The left lineator of `m ↦ m ⊗ n` is `α⁻¹`. -/
@[simp]
lemma tensorLeftLinear_μₗ (n c m : C) :
    letI := tensorLeftLinear k C n
    Functor.LaxLeftLinear.μₗ ((tensorBalanced k C).functor.flip.obj n) c m = (α_ c m n).inv :=
  rfl

/-- The right lineator of `n ↦ m ⊗ n` is `α`. -/
@[simp]
lemma tensorRightLinear_μᵣ (m n a : C) :
    letI := tensorRightLinear k C m
    Functor.LaxRightLinear.μᵣ ((tensorBalanced k C).functor.obj m) n a = (α_ m n a).hom :=
  rfl

/-- `⊗ : C × C → C` exhibits `C` as `C ⊠_C C` (regular bimodules): a `C`-balanced functor `G`
factors through `x ↦ G(x, 𝟙)`, and a balanced transformation is determined by its values on
`x ⊗ 𝟙 ≅ x`. -/
noncomputable def tensorRelativeTensor :
    (tensorBalanced k C).BimoduleRelativeTensor C C C where
  leftLinear n := tensorLeftLinear k C n
  rightLinear m := tensorRightLinear k C m
  leftLinear_naturality c m n n' h := by
    rw [tensorLeftLinear_μₗ, tensorLeftLinear_μₗ]; simp [tensorBalanced]
  rightLinear_naturality a m m' f n := by
    rw [tensorRightLinear_μᵣ, tensorRightLinear_μᵣ]; simp [tensorBalanced]
  leftLinear_balancing c m d n := by
    rw [tensorLeftLinear_μₗ, tensorLeftLinear_μₗ]; simp [tensorBalanced]
  rightLinear_balancing m d n a := by
    rw [tensorRightLinear_μᵣ, tensorRightLinear_μᵣ]; simp [tensorBalanced]
  middle c m n a := by
    rw [tensorLeftLinear_μₗ, tensorLeftLinear_μₗ, tensorRightLinear_μᵣ, tensorRightLinear_μᵣ]
    simp [tensorBalanced]
  exists_factor E _ _ _ _ _ G := by
    have := G.additive
    have := G.linear
    refine ⟨G.functor.flip.obj (𝟙_ C), ⟨fun {X Y f g} => by simp⟩, ⟨fun f c => by simp⟩,
      NatIso.ofComponents (fun m => NatIso.ofComponents
        (fun n => (G.balancing m n (𝟙_ C) ≪≫ (G.functor.obj m).mapIso (ρ_ n) :
          (G.functor.obj (m ⊗ n)).obj (𝟙_ C) ≅ (G.functor.obj m).obj n)) ?_) ?_, ?_⟩
    · intro n n' h
      have h₁ := G.naturality_mid m h (𝟙_ C)
      simp only [selRightfAction_actionHomRight, selfLeftAction_actionHomLeft] at h₁
      dsimp
      rw [reassoc_of% h₁, ← CategoryTheory.Functor.map_comp, Category.assoc,
        ← CategoryTheory.Functor.map_comp,
        rightUnitor_naturality]
    · intro m m' f
      ext n
      have h₁ := G.naturality_left f n (𝟙_ C)
      simp only [selRightfAction_actionHomLeft] at h₁
      dsimp
      rw [reassoc_of% h₁]
      simp
    · intro m d n
      have h₁ := G.balancing_assoc m d n (𝟙_ C)
      have h₂ := G.naturality_right m d (ρ_ n).hom
      simp only [selfLeftAction_actionAssocIso, selRightfAction_actionAssocIso_hom,
        selfLeftAction_actionHomRight] at h₁ h₂
      dsimp
      rw [rightUnitor_tensor_hom, CategoryTheory.Functor.map_comp, reassoc_of% h₁,
        ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rw [Category.assoc]
      erw [h₂]
      rfl
  existsUnique_hom E _ _ _ _ _ F F' _ _ _ _ η hη := by
    have hη' (m n : C) : (η.app (m ⊗ n)).app (𝟙_ C) =
        F.map (α_ m n (𝟙_ C)).hom ≫ (η.app m).app (n ⊗ 𝟙_ C) ≫ F'.map (α_ m n (𝟙_ C)).inv := by
      have h := hη m n (𝟙_ C)
      rw [← Category.assoc]
      erw [h]
      simp only [Category.assoc, ← F'.map_comp]
      erw [Iso.hom_inv_id, F'.map_id, Category.comp_id]
      rfl
    refine ⟨{ app x := F.map (ρ_ x).inv ≫ (η.app x).app (𝟙_ C) ≫ F'.map (ρ_ x).hom
              naturality x y f := by
                have hn := congr_app (η.naturality f) (𝟙_ C)
                dsimp at hn
                simp only [Category.assoc, ← F.map_comp_assoc, rightUnitor_inv_naturality]
                simp only [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hn]
                simp only [← F'.map_comp, rightUnitor_naturality] }, fun m n => ?_,
      fun θ' hθ' => ?_⟩
    · have hm := (η.app m).naturality (ρ_ n).inv
      dsimp at hm ⊢
      rw [hη' m n, rightUnitor_tensor_inv, rightUnitor_tensor_hom, F.map_comp]
      simp only [Category.assoc]
      rw [← F.map_comp_assoc (α_ m n (𝟙_ C)).inv (α_ m n (𝟙_ C)).hom, Iso.inv_hom_id, F.map_id,
        Category.id_comp, reassoc_of% hm, ← F'.map_comp_assoc, ← F'.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, F'.map_id, Category.comp_id]
    · ext x
      have h := θ'.naturality (ρ_ x).hom
      have h' := hθ' x (𝟙_ C)
      dsimp at h h' ⊢
      rw [h'] at h
      rw [← h]
      simp

/-- The regular bimodule `C` is invertible, with inverse `C`. -/
theorem isInvertibleBimodule_self [IsSemisimpleCategory C] : IsInvertibleBimodule k C C C :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    tensorBalanced k C, tensorBalanced k C, isSemisimpleBimoduleCategory_self k C,
    ⟨tensorRelativeTensor k C⟩, ⟨tensorRelativeTensor k C⟩⟩

end Regular

/-- `Vec_ℚ = FGModuleCat ℚ`, the category of finite-dimensional `ℚ`-vector spaces, as a bundled
fusion category (an object of `BrPic`). -/
abbrev vecFusionCat : FusionCat.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ
  isFusion := VecFusion.isFusionCategory

end BrauerPicardModels

end

noncomputable section

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace BrauerPicardModels.VecZ2Prep

universe uz

open _root_.CategoryTheory

section Fusion

open MonoidalCategory Limits Module

variable (k : Type uz) [Field k]

/-- The unit `k` of `Vec_k` is simple. -/
theorem simple_unit : Simple (𝟙_ (FGModuleCat.{uz} k)) := by
  have : Simple
      ((forget₂ (FGModuleCat.{uz} k) (ModuleCat.{uz} k)).obj (𝟙_ (FGModuleCat.{uz} k))) :=
    simple_of_finrank_eq_one (k := k) (Module.finrank_self k)
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{uz} k) (ModuleCat.{uz} k)) _

end Fusion

section VecG

open MonoidalCategory Limits Module GradedObject Classical

variable (k : Type uz) [Field k] {G : Type}

/-- The line `k_a` of `Vec_G`: `k` in degree `a`, zero elsewhere. -/
abbrev line (a : Additive G) : GrFGModuleCat k G :=
  (GradedObject.single a).obj (𝟙_ (FGModuleCat.{uz} k))

/-- A monomorphism of `Vec_G` is a monomorphism in every degree. -/
theorem mono_apply {X Y : GrFGModuleCat k G} (f : X ⟶ Y) [Mono f] (a : Additive G) :
    Mono (f a) := by
  have : Mono ((piEquivalenceFunctorDiscrete (Additive G) (FGModuleCat.{uz} k)).functor.map f) :=
    inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 this ⟨a⟩

/-- `k_a` vanishes outside degree `a`. -/
theorem isZero_line_apply {a c : Additive G} (h : c ≠ a) : IsZero (line k a c) :=
  (isInitialSingleObjApply a _ c h).isZero

/-- The degree-`a` component of `k_a`, the line `k`, is simple. -/
theorem simple_line_apply (a : Additive G) : Simple (line k a a) :=
  @Simple.of_iso _ _ _ _ _ (simple_unit k) (singleObjApplyIso a _)

/-- `k_a` is simple. -/
theorem simple_line (a : Additive G) : Simple (line k a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    have := simple_line_apply k a
    constructor
    · intro hf h0
      subst h0
      have h1 : 𝟙 (line k a) = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ line k a), comp_zero]
      exact id_nonzero (line k a a) (congrFun h1 a)
    · intro hne
      have : ∀ c, IsIso (f c) := by
        intro c
        by_cases hc : c = a
        · subst hc
          have := mono_apply k f c
          refine (Simple.mono_isIso_iff_nonzero (f c)).2 fun h0 => hne ?_
          refine GradedObject.hom_ext _ _ fun d => ?_
          by_cases hd : d = c
          · subst hd; exact h0
          · exact (isZero_line_apply k hd).eq_of_tgt _ _
        · have hT := isZero_line_apply k hc
          have := mono_apply k f c
          have hY := IsZero.of_mono (f c) hT
          exact ⟨⟨hT.to_ _, hY.eq_of_src _ _, hT.eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

/-- The map `k_a ⟶ X` picking `v ∈ X_a`. -/
def lineMap (X : GrFGModuleCat k G) (a : Additive G) (v : X a) : line k a ⟶ X :=
  fun c => if h : c = a then (singleObjApplyIsoOfEq a _ c h).hom ≫
    FGModuleCat.ofHom (V := k) (W := X a) (LinearMap.toSpanSingleton k (X a) v) ≫
      eqToHom (congrArg X h.symm)
    else (isInitialSingleObjApply a _ c h).to _

/-- The map `X ⟶ k_a` given by a functional `φ` on `X_a`. -/
def lineProj (X : GrFGModuleCat k G) (a : Additive G) (φ : Module.Dual k (X a)) :
    X ⟶ line k a :=
  fun c => if h : c = a then eqToHom (congrArg X h) ≫
    FGModuleCat.ofHom (V := X a) (W := k) φ ≫ (singleObjApplyIsoOfEq a _ c h).inv
    else 0

/-- `lineMap` in degree `a`. -/
theorem lineMap_self (X : GrFGModuleCat k G) (a : Additive G) (v : X a) :
    lineMap k X a v a = (singleObjApplyIso a _).hom ≫
      FGModuleCat.ofHom (V := k) (W := X a) (LinearMap.toSpanSingleton k (X a) v) := by
  simp only [lineMap, ↓reduceDIte, eqToHom_refl, Category.comp_id]
  rfl

/-- `lineProj` in degree `a`. -/
theorem lineProj_self (X : GrFGModuleCat k G) (a : Additive G) (φ : Module.Dual k (X a)) :
    lineProj k X a φ a = FGModuleCat.ofHom (V := X a) (W := k) φ ≫
      (singleObjApplyIso a _).inv := by
  simp only [lineProj, ↓reduceDIte, eqToHom_refl, Category.id_comp]

/-- `lineProj` vanishes outside degree `a`. -/
theorem lineProj_ne (X : GrFGModuleCat k G) {a c : Additive G} (h : c ≠ a)
    (φ : Module.Dual k (X a)) : lineProj k X a φ c = 0 := by
  rw [lineProj, dif_neg h]

/-- `k_a ⟶ X ⟶ k_a` through `v` and `φ` is the scalar `φ v`. -/
theorem lineMap_lineProj (X : GrFGModuleCat k G) (a : Additive G) (v : X a)
    (φ : Module.Dual k (X a)) :
    lineMap k X a v ≫ lineProj k X a φ = φ v • 𝟙 (line k a) := by
  refine GradedObject.hom_ext _ _ fun c => ?_
  by_cases hc : c = a
  · subst hc
    change (lineMap k X c v c ≫ lineProj k X c φ c) = φ v • 𝟙 (line k c c)
    rw [lineMap_self, lineProj_self, Category.assoc, ← Category.assoc (FGModuleCat.ofHom _),
      ← Iso.eq_inv_comp]
    have h : FGModuleCat.ofHom (V := k) (W := X c) (LinearMap.toSpanSingleton k (X c) v) ≫
        FGModuleCat.ofHom (V := X c) (W := k) φ = φ v • 𝟙 _ := by
      ext
      change φ (LinearMap.toSpanSingleton k (X c) v 1) = φ v • (1 : k)
      simp
    rw [h, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  · exact (isZero_line_apply k hc).eq_of_src _ _

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Sums of maps of `Vec_G` are computed degreewise. -/
theorem sum_apply {X Y : GrFGModuleCat k G} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y))
    (c : Additive G) : (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c :=
  Finset.sum_apply c s f

/-- Every object of `Vec_G` is the direct sum of lines `k_a`, `dim X_a` of them in degree `a`. -/
def isoLines [Finite G] (X : GrFGModuleCat k G) :
    X ≅ ⨁ fun p : Σ a : Additive G, Fin (finrank k (X a)) => line k p.1 :=
  letI := Fintype.ofFinite (Additive G)
  { hom := biproduct.lift fun p => lineProj k X p.1 ((Module.finBasis k (X p.1)).coord p.2)
    inv := biproduct.desc fun p => lineMap k X p.1 (Module.finBasis k (X p.1) p.2)
    hom_inv_id := by
      rw [biproduct.lift_desc]
      refine GradedObject.hom_ext _ _ fun c => ?_
      rw [sum_apply, Fintype.sum_sigma, Finset.sum_eq_single c]
      · change ∑ q, lineProj k X c _ c ≫ lineMap k X c _ c = 𝟙 (X c)
        simp only [lineProj_self, lineMap_self, Category.assoc, Iso.inv_hom_id_assoc]
        ext x
        change ((forget₂ (FGModuleCat.{uz} k) (ModuleCat.{uz} k)).map (∑ q, _)).hom x = x
        rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
        change ∑ q, LinearMap.toSpanSingleton k (X c) (Module.finBasis k (X c) q)
          ((Module.finBasis k (X c)).coord q x) = x
        simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => ?_
        change lineProj k X b _ c ≫ lineMap k X b _ c = 0
        rw [lineProj_ne k X (Ne.symm hb), zero_comp]
      · simp
    inv_hom_id := by
      refine biproduct.hom_ext' _ _ fun p => biproduct.hom_ext _ _ fun p' => ?_
      simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp,
        biproduct.ι_π]
      obtain ⟨a, q⟩ := p
      obtain ⟨a', q'⟩ := p'
      split_ifs with h
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := eq_of_heq h
        rw [lineMap_lineProj, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, one_smul, eqToHom_refl]
      · refine GradedObject.hom_ext _ _ fun c => ?_
        change lineMap k X a _ c ≫ lineProj k X a' _ c = 0
        by_cases hc' : c = a'
        · by_cases hc : c = a
          · subst hc hc'
            have hq : q ≠ q' := fun hq => h (by rw [hq])
            have := lineMap_lineProj k X c (Module.finBasis k (X c) q)
              ((Module.finBasis k (X c)).coord q')
            rw [Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hq.symm, zero_smul] at this
            exact congrArg (fun φ : line k c ⟶ line k c => φ c) this
          · exact (isZero_line_apply k hc).eq_of_src _ _
        · rw [lineProj_ne k X hc', comp_zero] }

/-- A nonzero vector gives a nonzero map `k_a ⟶ X`. -/
theorem lineMap_ne_zero (X : GrFGModuleCat k G) (a : Additive G) {v : X a} (hv : v ≠ 0) :
    lineMap k X a v ≠ 0 := fun h0 =>
    hv <| (Module.forall_dual_apply_eq_zero_iff k v).1 fun φ => by
  have h := lineMap_lineProj k X a v φ
  rw [h0, zero_comp] at h
  have := simple_line k a
  by_contra hφ
  exact id_nonzero (line k a) (by rw [← one_smul k (𝟙 _), ← inv_mul_cancel₀ hφ, mul_smul,
    ← h, smul_zero])

/-- Every simple object of `Vec_G` is a line `k_a`. -/
theorem exists_iso_line (X : GrFGModuleCat k G) [Simple X] : ∃ a, Nonempty (line k a ≅ X) := by
  obtain ⟨a, ha⟩ : ∃ a, ¬ IsZero (X a) := by
    by_contra! h
    exact Simple.not_isZero X
      ((IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun a => (h a).eq_of_src _ _))
  obtain ⟨v, hv⟩ : ∃ v : X a, v ≠ 0 := by
    by_contra! h
    exact ha ((IsZero.iff_id_eq_zero _).2
      (FGModuleCat.hom_ext (LinearMap.ext fun x => by simp [h x])))
  have := simple_line k a
  have := isIso_of_hom_simple (lineMap_ne_zero k X a hv)
  exact ⟨a, ⟨asIso (lineMap k X a v)⟩⟩

/-- `End(k_a) = k`. -/
theorem finrank_end_line (a : Additive G) : finrank k (line k a ⟶ line k a) = 1 := by
  have := simple_line k a
  let e := singleObjApplyIso a (𝟙_ (FGModuleCat.{uz} k))
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 _) (id_nonzero _)).2 fun w =>
    ⟨(e.inv ≫ w a ≫ e.hom).hom.hom 1, ?_⟩
  refine GradedObject.hom_ext _ _ fun c => ?_
  by_cases hc : c = a
  · subst hc
    have hw : e.inv ≫ w c ≫ e.hom = (e.inv ≫ w c ≫ e.hom).hom.hom 1 • 𝟙 _ := by
      ext
      change _ = (e.inv ≫ w c ≫ e.hom).hom.hom 1 • (1 : k)
      rw [smul_eq_mul, mul_one]
    change (e.inv ≫ w c ≫ e.hom).hom.hom 1 • 𝟙 (line k c c) = w c
    have h2 : w c = e.hom ≫ (e.inv ≫ w c ≫ e.hom) ≫ e.inv := by simp
    conv_rhs => rw [h2, hw]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  · exact (isZero_line_apply k hc).eq_of_src _ _

variable [Group G] [Finite G]

/-- `Vec_G` is a fusion category. -/
theorem isFusionCategory_groupGradedVec : IsFusionCategory k (GrFGModuleCat k G) where
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional k (∀ b, X b ⟶ Y b))
  exists_iso_biproduct_simple X := by
    let := Fintype.ofFinite (Additive G)
    let e := Fintype.equivFin (Σ a : Additive G, Fin (finrank k (X a)))
    exact ⟨_, fun i => line k (e.symm i).1, fun i => simple_line k _,
      ⟨isoLines k X ≪≫ biproduct.whiskerEquiv e fun p =>
        eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩
  exists_simple_representatives := by
    let := Fintype.ofFinite (Additive G)
    let e := Fintype.equivFin (Additive G)
    refine ⟨_, fun i => line k (e.symm i), fun X _ => ?_⟩
    obtain ⟨a, ⟨f⟩⟩ := exists_iso_line k X
    exact ⟨e a, ⟨f.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩⟩
  finrank_end_tensorUnit := finrank_end_line k 0

/-- In `Vec_{ℤ/2}` the lines `ℚ_0` and `ℚ_1` are not isomorphic: the two simple objects are
distinct, so `Vec_{ℤ/2}` has rank two. -/
theorem not_nonempty_iso_line_zero_one :
    ¬ Nonempty (line ℚ (0 : Additive (Multiplicative (ZMod 2))) ≅
      line ℚ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) := by
  rintro ⟨e⟩
  have h01 : (0 : Additive (Multiplicative (ZMod 2))) ≠
      Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) := by
    intro h
    exact zero_ne_one (congrArg (fun x => Multiplicative.toAdd (Additive.toMul x)) h)
  have hz := isZero_line_apply ℚ (G := Multiplicative (ZMod 2)) h01
  have := simple_line_apply ℚ (G := Multiplicative (ZMod 2)) 0
  exact Simple.not_isZero (line ℚ (0 : Additive (Multiplicative (ZMod 2))) 0)
    (hz.of_iso ((GradedObject.eval 0).mapIso e))

end VecG

/-- `Vec_{ℤ/2}`, the fusion category of `ℤ/2`-graded finite-dimensional `ℚ`-vector spaces, as an
object of the Brauer–Picard groupoid: a rank-two fusion category, its simple objects the lines
`ℚ_0 ≇ ℚ_1` (`not_nonempty_iso_line_zero_one`).
Catalogue: qt-def-brauer-picard-groupoid. -/
def vecZ2FusionCat_prepWitness : FusionCat.{0, 0, 1} ℚ where
  carrier := GrFGModuleCat ℚ (Multiplicative (ZMod 2))
  isFusion := isFusionCategory_groupGradedVec ℚ

end BrauerPicardModels.VecZ2Prep

end

namespace CategoryTheory

namespace BraidedCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type} [Group G] [Finite G]

/-- `IsFunctionAlgebra ι A` is exactly the source's condition that `A` is the algebra `Fun(G)`
in the image of `ι : Rep(G) → C`, unfolded: `ι` a full, faithful, `ℂ`-linear braided embedding
with trivial twists, and `A ∈ ι(Rep G)` commutative and separable, containing each simple `V`
with multiplicity `dim V`; the de-equivariantization `D_G` is then the category of
`A`-modules (`deequivariantization_agreement`).
Catalogue: qt-def-de-equivariantization. -/
theorem isFunctionAlgebra_agreement (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] :
    IsFunctionAlgebra ι A ↔ ι.Full ∧ ι.Faithful ∧ (∃ _ : ι.Additive, ι.Linear ℂ) ∧
      (∀ V : FDRep ℂ G, (BalancedCategory.twist (ι.obj V)).hom = 𝟙 _) ∧ ι.essImage A ∧
      (β_ A A).hom ≫ MonObj.mul = MonObj.mul ∧
      (∀ V : FDRep ℂ G, Simple V → Module.finrank ℂ (ι.obj V ⟶ A) = Module.finrank ℂ V) ∧
      ∃ Δ : A ⟶ A ⊗ A, Δ ≫ MonObj.mul = 𝟙 A ∧
        MonObj.mul ≫ Δ = A ◁ Δ ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A ∧
        MonObj.mul ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul :=
  ⟨fun h => ⟨h.full, h.faithful, h.linear, h.twist_eq, h.mem, h.mul_comm, h.finrank_simple,
    h.separable⟩, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

/-- The de-equivariantization `D_G` (EGNO Theorem 8.23.3 / Definition 8.23.4) is the category
of modules in `C` over the function algebra `A = Fun(G)`.
Catalogue: qt-def-de-equivariantization. -/
theorem deequivariantization_agreement (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A]
    (h : IsFunctionAlgebra ι A) : Deequivariantization ι A h = Mod C A :=
  rfl

end BraidedCategory

end CategoryTheory

/-- The trivial cocycle `ψ = 1` on the Klein four-group over `K = AlgebraicClosure ℚ`: the
untwisted group algebra `K[ℤ/2 × ℤ/2]`, commutative of dimension `4`, hence not simple.
Catalogue: qt-def-group-of-central-type. -/
noncomputable def brauerPicardKleinTrivialCocycle : TwistedGroupAlgebraObject (AlgebraicClosure ℚ)
    (1 : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) → (AlgebraicClosure ℚ)ˣ) where
  H := ⊤
  ψ := 1
  mul_assoc' _ _ _ := by simp

namespace TwistedGroupAlgebraObject

/-- The Klein-four cocycle `ψ((a₁,b₁),(a₂,b₂)) = (-1)^{b₁a₂}` is nondegenerate over an
algebraically closed field of characteristic `≠ 2` (EGNO Exercise 7.12.22(i), `A = ℤ/2`).
Catalogue: qt-def-group-of-central-type. -/
theorem isNondegenerate_brauerPicardKleinCocycle (k : Type) [Field k]
    [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    TwistedGroupAlgebraObject.IsNondegenerate (brauerPicardKleinCocycle k) := by
  let T := brauerPicardKleinCocycle k
  show T.IsNondegenerate
  intro I hI
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  right
  have hψ : ∀ a b : T.H, (T.ψ (a, b) : k) =
      ((signUnit k (Multiplicative.toAdd a.1.2 * Multiplicative.toAdd b.1.1) : kˣ) : k) :=
    fun _ _ => rfl
  let c1 : T.H → ZMod 2 := fun g => Multiplicative.toAdd g.1.1
  let c2 : T.H → ZMod 2 := fun g => Multiplicative.toAdd g.1.2
  let u : T.H := ⟨(Multiplicative.ofAdd 1, 1), Subgroup.mem_top _⟩
  let v : T.H := ⟨(1, Multiplicative.ofAdd 1), Subgroup.mem_top _⟩
  have hL : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x⁻¹ = x := by decide
  have hsq : ∀ a : T.H, a⁻¹ = a := fun a => Subtype.ext (by rw [Subgroup.coe_inv]; exact hL _)
  have hsq' : ∀ a : T.H, a * a = 1 := fun a => by
    have := mul_inv_cancel a
    rwa [hsq] at this
  have hs0 : signUnit k 0 = 1 := if_pos rfl
  have hcomm : ∀ a b : T.H, a * b = b * a := fun a b => Subtype.ext (mul_comm _ _)
  have hs : ∀ x : ZMod 2, ((signUnit k x : kˣ) : k) = if x = 0 then 1 else -1 := fun x => by
    unfold signUnit; split_ifs <;> simp
  have hu : ∀ y : T.H →₀ k, ∀ g, T.mul (Finsupp.single u 1) (T.mul y (Finsupp.single u 1)) g =
      y g * ((signUnit k (c2 g) : kˣ) : k) := by
    intro y g
    rw [T.mul_single_left_apply, T.mul_single_right_apply, hsq, hψ, hψ]
    have : u * g * u = g := by rw [hcomm u g, mul_assoc, hsq', mul_one]
    rw [this]
    simp [u, c2, Prod.fst_mul, Prod.snd_mul, hcomm u g, hs0]
  have hv : ∀ y : T.H →₀ k, ∀ g, T.mul (Finsupp.single v 1) (T.mul y (Finsupp.single v 1)) g =
      y g * ((signUnit k (c1 g) : kˣ) : k) := by
    intro y g
    rw [T.mul_single_left_apply, T.mul_single_right_apply, hsq, hψ, hψ]
    have : v * g * v = g := by rw [hcomm v g, mul_assoc, hsq', mul_one]
    rw [this]
    simp [v, c1, Prod.fst_mul, Prod.snd_mul, hcomm v g, hs0]
  let cu : (T.H →₀ k) → (T.H →₀ k) := fun y =>
    T.mul (Finsupp.single u 1) (T.mul y (Finsupp.single u 1))
  let cv : (T.H →₀ k) → (T.H →₀ k) := fun y =>
    T.mul (Finsupp.single v 1) (T.mul y (Finsupp.single v 1))
  have hI2 : ∀ a b y, y ∈ I → T.mul (Finsupp.single a 1) (T.mul y (Finsupp.single b 1)) ∈ I :=
    fun a b y hy => (hI _ _ (hI _ _ hy).2).1
  have hΦ : ∀ y : T.H →₀ k, y + cu y + cv y + cv (cu y) = Finsupp.single 1 (4 * y 1) := by
    intro y
    ext g
    simp only [Finsupp.add_apply, cu, cv, hu, hv, hs]
    by_cases hg : g = 1
    · subst hg
      simp [c1, c2, Finsupp.single_apply]; ring
    · have : c1 g ≠ 0 ∨ c2 g ≠ 0 := by
        by_contra! h
        apply hg
        obtain ⟨⟨x, y⟩, _⟩ := g
        simp only [c1, c2] at h
        exact Subtype.ext (Prod.ext (by simpa using h.1) (by simpa using h.2))
      have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      rw [Finsupp.single_apply, if_neg (Ne.symm hg)]
      rcases this with h | h <;> rw [h1 _ h] <;> split_ifs <;>
        first | exact absurd ‹(1 : ZMod 2) = 0› (by decide) | ring
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨g₀, hg₀⟩ : ∃ g, x g ≠ 0 := by
    by_contra! h
    exact hx0 (Finsupp.ext h)
  let y := T.mul (Finsupp.single g₀⁻¹ 1) x
  have hy : y ∈ I := (hI _ x hx).1
  have hy1 : y 1 ≠ 0 := by
    simp only [y, T.mul_single_left_apply, inv_inv, mul_one, one_mul]
    exact mul_ne_zero hg₀ (Units.ne_zero _)
  have hΦI : Finsupp.single 1 (4 * y 1) ∈ I := by
    rw [← hΦ]
    exact I.add_mem (I.add_mem (I.add_mem hy (hI2 _ _ _ hy)) (hI2 _ _ _ hy))
      (hI2 _ _ _ (hI2 _ _ _ hy))
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have he : Finsupp.single (1 : T.H) (1 : k) ∈ I := by
    have := I.smul_mem (4 * y 1)⁻¹ hΦI
    rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero h4 hy1)] at this
  have hall : ∀ (g : T.H) (c : k), Finsupp.single g c ∈ I := by
    intro g c
    have := (hI (Finsupp.single g c) _ he).1
    rw [T.mul_single_single, mul_one, mul_one, hψ] at this
    simpa [hs0] using this
  rw [eq_top_iff]
  intro z _
  induction z using Finsupp.induction_linear with
  | zero => exact I.zero_mem
  | add z₁ z₂ h₁ h₂ => exact I.add_mem (h₁ trivial) (h₂ trivial)
  | single g c => exact hall g c

/-- Over `AlgebraicClosure ℚ`, on the Klein four-group, `IsNondegenerate` holds of the cocycle
`(-1)^{b₁a₂}` (so the predicate is not ⸤always False⸥) and fails for the trivial cocycle, whose
augmentation ideal is a proper nonzero two-sided ideal (so it is not ⸤always True⸥).
Catalogue: qt-def-group-of-central-type. -/
theorem isNondegenerate_klein :
    TwistedGroupAlgebraObject.IsNondegenerate (brauerPicardKleinCocycle (AlgebraicClosure ℚ)) ∧
      ¬ TwistedGroupAlgebraObject.IsNondegenerate brauerPicardKleinTrivialCocycle :=
  ⟨isNondegenerate_brauerPicardKleinCocycle (AlgebraicClosure ℚ) two_ne_zero,
    not_isNondegenerate_of_trivial brauerPicardKleinTrivialCocycle rfl
      ⟨(Multiplicative.ofAdd 1, 1), Subgroup.mem_top _⟩ fun h =>
        (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide) (congrArg (fun x => x.1.1) h)⟩

end TwistedGroupAlgebraObject

namespace BrauerPicardModels.EquivalentPrep

variable {C D M : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [Category M]

/-- The identity functor is left linear, with identity structure maps. -/
abbrev idLeftLinear [MonoidalLeftAction C M] : (𝟭 M).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The identity functor is right linear, with identity structure maps. -/
abbrev idRightLinear [MonoidalRightAction D M] : (𝟭 M).RightLinear D where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

end BrauerPicardModels.EquivalentPrep

end
