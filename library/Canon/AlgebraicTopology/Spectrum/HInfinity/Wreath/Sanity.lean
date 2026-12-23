import Canon.AlgebraicTopology.Spectrum.HInfinity.Wreath
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.SetTheory.Cardinal.Finite

universe u v w

open CategoryTheory

noncomputable section

namespace WreathProduct.Sanity

/-- `Σ₂ ≀ ℤ/2` (the wreath product of the full symmetric group on a 2-element set) has order
`2² · 2! = 8`.
Catalogue: ht-def-wreath-product. -/
theorem card_perm_two_wreath_zmod_two :
    Nat.card (WreathProduct (Equiv.Perm (Fin 2)) (Fin 2) (Multiplicative (ZMod 2))) = 8 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, Nat.card_perm,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2),
    Fintype.card_fin]
  rfl

/-- Non-instance of commutativity: `Σ₂ ≀ ℤ/2` is not abelian (`Σ₂` permutes the factors).
Catalogue: ht-def-wreath-product. -/
theorem perm_two_wreath_not_commutative :
    ∃ a b : WreathProduct (Equiv.Perm (Fin 2)) (Fin 2) (Multiplicative (ZMod 2)),
      a * b ≠ b * a := by
  refine ⟨⟨Pi.mulSingle (0 : Fin 2) (Multiplicative.ofAdd (1 : ZMod 2)), 1⟩,
    ⟨1, Equiv.swap 0 1⟩, fun h => ?_⟩
  exact absurd (congrFun (congrArg SemidirectProduct.left h) 0) (by decide)

/-- Agreement: for a group `Q` acting on itself, `Q ≀ D` multiplies as Mathlib's regular wreath
product `D ≀ᵣ Q`.
Catalogue: ht-def-wreath-product. -/
theorem regularWreathProduct_mul {D Q : Type*} [Group D] [Group Q] (a b : WreathProduct Q Q D) :
    (⟨(a * b).left, (a * b).right⟩ : D ≀ᵣ Q) = ⟨a.left, a.right⟩ * ⟨b.left, b.right⟩ :=
  rfl

/-- Degenerate case: over the empty set `Z = ∅`, `X^∅` is trivial and `T ≀ X` has the order of
`T`.
Catalogue: ht-def-wreath-product. -/
theorem card_wreathProduct_empty (T X : Type*) [Group T] [MulAction T Empty] [Group X] :
    Nat.card (WreathProduct T Empty X) = Nat.card T := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_unique, one_mul]

/-- Dictionary (order swap and `t⁻¹`): the source's pair `(t, f) = t · f` is Mathlib's
`inr t * inl f = ⟨t • f, t⟩`, `(t • f)(z) = f(t⁻¹ • z)`.
Catalogue: ht-def-wreath-product. -/
theorem inr_mul_inl_eq_mk {T Z X : Type*} [Group T] [MulAction T Z] [Group X] (t : T)
    (f : Z → X) :
    (SemidirectProduct.inr t * SemidirectProduct.inl f : WreathProduct T Z X) =
      ⟨fun z => f (t⁻¹ • z), t⟩ :=
  SemidirectProduct.ext (one_mul _) (mul_one t)

/-- The source's pairs `(t, f) ∈ T ⋉ X^Z`, `t` first. -/
structure SourceWreath (T Z X : Type*) where
  /-- The coordinate in `T`. -/
  t : T
  /-- The coordinate in `X^Z`, indexed by the source coordinate. -/
  f : Z → X

section SourcePairs

variable {T Z X : Type*} [Group T] [MulAction T Z] [Group X]

/-- The law (not printed by the source; forced by its `g`, `h` and the square of p. 53;
printed in Schwede, p. 112) `(t₁, f₁)(t₂, f₂) = (t₁t₂, (f₁ ∘ t₂) · f₂)`. -/
instance SourceWreath.instMul : Mul (SourceWreath T Z X) :=
  ⟨fun a b => ⟨a.t * b.t, fun z => a.f (b.t • z) * b.f z⟩⟩

/-- The unit `(1, 1)`. -/
instance SourceWreath.instOne : One (SourceWreath T Z X) := ⟨⟨1, fun _ => 1⟩⟩

/-- The inverse `(t, f)⁻¹ = (t⁻¹, (f ∘ t⁻¹)⁻¹)`. -/
instance SourceWreath.instInv : Inv (SourceWreath T Z X) :=
  ⟨fun a => ⟨a.t⁻¹, fun z => (a.f (a.t⁻¹ • z))⁻¹⟩⟩

/-- The source's `T ⋉ X^Z` is a group under its law. -/
instance SourceWreath.instGroup : Group (SourceWreath T Z X) where
  mul_assoc a b c := by
    show SourceWreath.mk _ _ = SourceWreath.mk _ _
    congr 1
    · exact mul_assoc _ _ _
    · funext z
      show a.f (b.t • c.t • z) * b.f (c.t • z) * c.f z =
        a.f ((b.t * c.t) • z) * (b.f (c.t • z) * c.f z)
      rw [mul_smul, mul_assoc]
  one_mul a := by
    show SourceWreath.mk (1 * a.t) (fun z => 1 * a.f z) = a
    simp only [one_mul]
  mul_one a := by
    show SourceWreath.mk (a.t * 1) (fun z => a.f ((1 : T) • z) * 1) = a
    simp only [mul_one, one_smul]
  inv_mul_cancel a := by
    show SourceWreath.mk (a.t⁻¹ * a.t) (fun z => (a.f (a.t⁻¹ • a.t • z))⁻¹ * a.f z) =
      ⟨1, fun _ => 1⟩
    simp only [inv_smul_smul, inv_mul_cancel]

/-- Dictionary: the source's `T ⋉ X^Z` with the law `(t₁, f₁)(t₂, f₂) = (t₁t₂, (t₂⁻¹ · f₁) f₂)` is
isomorphic to `T ≀ X` by `(t, f) ↦ inr t * inl f = ⟨t • f, t⟩`.
Catalogue: ht-def-wreath-product. -/
def sourceWreathMulEquiv : SourceWreath T Z X ≃* WreathProduct T Z X where
  toFun a := SemidirectProduct.inr a.t * SemidirectProduct.inl a.f
  invFun w := ⟨w.right, fun z => w.left (w.right • z)⟩
  left_inv a := by
    dsimp only
    rw [inr_mul_inl_eq_mk]
    show SourceWreath.mk a.t (fun z => a.f (a.t⁻¹ • a.t • z)) = a
    simp only [inv_smul_smul]
  right_inv w := by
    dsimp only
    rw [inr_mul_inl_eq_mk]
    refine SemidirectProduct.ext (funext fun z => ?_) rfl
    show w.left (w.right • w.right⁻¹ • z) = w.left z
    rw [smul_inv_smul]
  map_mul' a b := by
    rw [inr_mul_inl_eq_mk, inr_mul_inl_eq_mk, inr_mul_inl_eq_mk]
    refine SemidirectProduct.ext (funext fun z => ?_) rfl
    show a.f (b.t • (a.t * b.t)⁻¹ • z) * b.f ((a.t * b.t)⁻¹ • z) =
      a.f (a.t⁻¹ • z) * b.f (b.t⁻¹ • a.t⁻¹ • z)
    rw [mul_inv_rev, mul_smul, smul_inv_smul]

/-- Dictionary: `(t, f) ↦ inr t * inl f` carries the source's law
`(t₁, f₁)(t₂, f₂) = (t₁t₂, (f₁ ∘ t₂) · f₂)` to the multiplication of `T ≀ X`.
Catalogue: ht-def-wreath-product. -/
theorem sourceWreathMulEquiv_mul (t₁ t₂ : T) (f₁ f₂ : Z → X) :
    sourceWreathMulEquiv (⟨t₁ * t₂, fun z => f₁ (t₂ • z) * f₂ z⟩ : SourceWreath T Z X) =
      sourceWreathMulEquiv ⟨t₁, f₁⟩ * sourceWreathMulEquiv ⟨t₂, f₂⟩ :=
  map_mul sourceWreathMulEquiv (⟨t₁, f₁⟩ : SourceWreath T Z X) ⟨t₂, f₂⟩

/-- Dictionary (the print's `(σ, τ)` with `τ ∈ Σ_X^Z` read at the source coordinate):
`toPerm (inr σ * inl τ)(z, x) = (σ • z, τ z x)`.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPerm_inr_mul_inl {X : Type*} (σ : T) (τ : Z → Equiv.Perm X) (z : Z) (x : X) :
    WreathProduct.toPerm (SemidirectProduct.inr σ * SemidirectProduct.inl τ) (z, x) =
      (σ • z, τ z x) := by
  rw [inr_mul_inl_eq_mk]
  show (σ • z, τ (σ⁻¹ • σ • z) x) = (σ • z, τ z x)
  rw [inv_smul_smul]

end SourcePairs

/-- `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def z4Incl : ZMod 2 →+ ZMod 4 := AddMonoidHom.mk' (fun x => 2 * (x.val : ZMod 4)) (by decide)

/-- The reduction `ℤ/4 → ℤ/2`. -/
def z4Proj : ZMod 4 →+ ZMod 2 := AddMonoidHom.mk' (fun y => (y.val : ZMod 2)) (by decide)

/-- The set-theoretic section `0 ↦ 0, 1 ↦ 1` of `ℤ/4 → ℤ/2`. -/
def z4Section (z : ZMod 2) : ZMod 4 := (z.val : ZMod 4)

/-- `z4Incl` is injective. -/
theorem z4_injective : Function.Injective z4Incl := by decide

/-- `ℤ/2 → ℤ/4 → ℤ/2` is exact at `ℤ/4`. -/
theorem z4_exact : Function.Exact z4Incl z4Proj := by
  intro y
  simp only [Set.mem_range]
  revert y
  decide

/-- `z4Section` is a section of `z4Proj`. -/
theorem z4_section (z : ZMod 2) : z4Proj (z4Section z) = z := by revert z; decide

/-- For `ℤ/2 → ℤ/4 → ℤ/2` with section `{0 ↦ 0, 1 ↦ 1}`, the cocycle of `g(1)` at `0` is
`1 ≠ 0` (`1 + s(1) - s(0) = 2 = i(1)`): the non-split extension gives a non-trivial cocycle.
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem toWreathProduct_z4_left_zero :
    (z4_exact.toWreathProduct z4_injective z4Section z4_section (Multiplicative.ofAdd 1)).left 0 =
      Multiplicative.ofAdd 1 := by
  have key : ∀ y hy, z4Incl (z4_exact.preimage y hy) = y :=
    fun y hy => ((z4_exact y).1 hy).choose_spec
  apply z4_injective
  change z4Incl (z4_exact.splittingCocycle z4Section z4_section 1 0) = z4Incl 1
  rw [Function.Exact.splittingCocycle, key]
  decide

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {i : X →+ Y}
  {π : Y →+ Z}

/-- Characterisation (source formula): the left part of `g(y)` at `πy + z` is
`f_y(z) = y + s(z) - s(πy + z)` (through `i`).
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem toWreathProduct_left_apply (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) (y : Y) (z : Z) :
    i (Multiplicative.toAdd ((hex.toWreathProduct hi s hs (.ofAdd y)).left (π y + z))) =
      y + s z - s (π y + z) := by
  have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
  change i (hex.splittingCocycle s hs y (π y + z)) = _
  rw [Function.Exact.splittingCocycle, key, add_sub_cancel_left]

/-- Characterisation: `g : Y → Z ≀ X` is injective.
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem toWreathProduct_injective (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) : Function.Injective (hex.toWreathProduct hi s hs) := by
  have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
  refine (injective_iff_map_eq_one _).2 fun y hy => ?_
  have h₁ : π y.toAdd = 0 := congrArg SemidirectProduct.right hy
  have h₂ := congrArg i (congrFun (congrArg SemidirectProduct.left hy) 0)
  change i (hex.splittingCocycle s hs y.toAdd 0) = i 0 at h₂
  rw [Function.Exact.splittingCocycle, key, h₁, map_zero, sub_zero, add_sub_cancel_right] at h₂
  exact h₂

/-- Degenerate case (split extension): for an additive splitting `s`, the cocycle of
`g(s w + i x)` is the constant function `x`, so `g(s w + i x) = ⟨const x, w⟩`; in particular
`g(s w) = ⟨1, w⟩`.
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem toWreathProduct_left_of_additive (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) (hadd : ∀ z z', s (z + z') = s z + s z') (w : Z) (x : X)
    (z : Z) :
    (hex.toWreathProduct hi s hs (.ofAdd (s w + i x))).left z = .ofAdd x := by
  have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
  have hπ : π (s w + i x) = w := by rw [map_add, hs, (hex _).2 ⟨x, rfl⟩, add_zero]
  have hsub : s (z - w) = s z - s w := by rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  apply Multiplicative.toAdd.injective
  apply hi
  change i (hex.splittingCocycle s hs (s w + i x) z) = i x
  rw [Function.Exact.splittingCocycle, key, hπ, hsub]
  abel

/-- Dictionary (source formula for `f_y`): the cocycle read at `πy + z` is
`f_y(z) = y + s(z) - s(πy + z)` (through `i`).
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem splittingCocycle_add_apply (hex : Function.Exact i π) (s : Z → Y)
    (hs : ∀ z, π (s z) = z) (y : Y) (z : Z) :
    i (hex.splittingCocycle s hs y (π y + z)) = y + s z - s (π y + z) := by
  have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
  rw [Function.Exact.splittingCocycle, key, add_sub_cancel_left]

/-- Dictionary: `g(y)` is the image of the printed pair `(πy, f_y)`,
`i(f_y z) = y + s(z) - s(πy + z)`, i.e. `g(y) = inr (πy) * inl f_y`.
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
theorem toWreathProduct_eq_sourceWreathMulEquiv (hex : Function.Exact i π)
    (hi : Function.Injective i) (s : Z → Y) (hs : ∀ z, π (s z) = z) (y : Y) (f : Z → X)
    (hf : ∀ z, i (f z) = y + s z - s (π y + z)) :
    hex.toWreathProduct hi s hs (.ofAdd y) =
      sourceWreathMulEquiv ⟨.ofAdd (π y), fun z => .ofAdd (f z)⟩ := by
  have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
  show _ = SemidirectProduct.inr _ * SemidirectProduct.inl _
  rw [inr_mul_inl_eq_mk]
  refine SemidirectProduct.ext (funext fun z => ?_) rfl
  apply Multiplicative.toAdd.injective
  apply hi
  show i (hex.splittingCocycle s hs y z) = i (f (-π y + z))
  rw [hf, Function.Exact.splittingCocycle, key, add_neg_cancel_left,
    show z - π y = -π y + z by abel]

/-- Characterisation (source formula): `h⟨τ, σ⟩(s z + i x) = s(σz) + i(τ(σz)x)`.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_apply (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) (τ : Z → Equiv.Perm X) (σ : Equiv.Perm Z) (z : Z)
    (x : X) : hex.toPermOfSplitting hi s hs ⟨τ, σ⟩ (s z + i x) = s (σ z) + i (τ (σ z) x) := by
  change (hex.splittingEquiv hi s hs).symm (WreathProduct.toPerm ⟨τ, σ⟩
    (hex.splittingEquiv hi s hs ((hex.splittingEquiv hi s hs).symm (z, x)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Characterisation: `h : Σ_Z ≀ Σ_X → Σ_Y` is injective (the action on `Y` is faithful).
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_injective (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) : Function.Injective (hex.toPermOfSplitting hi s hs) := by
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  have hπi : ∀ x, π (i x) = 0 := fun x => (hex _).2 ⟨x, rfl⟩
  have H : ∀ z x, s (w.right z) + i (w.left (w.right z) x) = s z + i x := fun z x => by
    rw [← toPermOfSplitting_apply hex hi s hs w.left w.right z x]
    exact congrArg (fun e : Equiv.Perm Y => e (s z + i x)) hw
  have hσ : ∀ z, w.right z = z := fun z => by
    have := congrArg π (H z 0)
    rwa [map_add, map_add, hs, hs, hπi, hπi, add_zero, add_zero] at this
  have hτ : ∀ z x, w.left z x = x := fun z x => by
    have := H z x
    rw [hσ] at this
    exact hi (add_left_cancel this)
  exact SemidirectProduct.ext (funext fun z => Equiv.ext fun x => hτ z x) (Equiv.ext hσ)

/-- Degenerate case `Z = 0` (`Y ≅ X` through `i`, splitting `s 0 = 0`): `h⟨τ, σ⟩(i x) = i(τ 0 x)`.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_apply_of_subsingleton [Subsingleton Z] (hex : Function.Exact i π)
    (hi : Function.Injective i) (s : Z → Y) (hs : ∀ z, π (s z) = z) (hs₀ : s 0 = 0)
    (τ : Z → Equiv.Perm X) (σ : Equiv.Perm Z) (x : X) :
    hex.toPermOfSplitting hi s hs ⟨τ, σ⟩ (i x) = i (τ 0 x) := by
  have e : i x = s 0 + i x := by rw [hs₀, zero_add]
  rw [e]
  change (hex.splittingEquiv hi s hs).symm (WreathProduct.toPerm ⟨τ, σ⟩
    (hex.splittingEquiv hi s hs ((hex.splittingEquiv hi s hs).symm (0, x)))) = _
  rw [Equiv.apply_symm_apply]
  show s (σ 0) + i (τ (σ 0) x) = i (τ 0 x)
  rw [Subsingleton.elim (σ 0) 0, hs₀, zero_add]

/-- Dictionary (source formula for `h`, `τ ∈ Σ_X^Z` read at `z`):
`h(inr σ * inl τ)(s z + i x) = s(σz) + i(τ z x)`.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_inr_mul_inl (hex : Function.Exact i π) (hi : Function.Injective i)
    (s : Z → Y) (hs : ∀ z, π (s z) = z) (σ : Equiv.Perm Z) (τ : Z → Equiv.Perm X) (z : Z)
    (x : X) :
    hex.toPermOfSplitting hi s hs (SemidirectProduct.inr σ * SemidirectProduct.inl τ)
      (s z + i x) = s (σ z) + i (τ z x) := by
  change (hex.splittingEquiv hi s hs).symm (WreathProduct.toPerm (SemidirectProduct.inr σ *
    SemidirectProduct.inl τ) (hex.splittingEquiv hi s hs ((hex.splittingEquiv hi s hs).symm
      (z, x)))) = _
  rw [Equiv.apply_symm_apply, toPerm_inr_mul_inl]
  rfl

/-- `Z ≀ X → Σ_Z ≀ Σ_X` of the Cayley embeddings `Z → Σ_Z`, `X → Σ_X`, `a ↦ (a + ·)`. -/
def cayleyWreath (Z X : Type*) [AddCommGroup Z] [AddCommGroup X] :
    WreathProduct (Multiplicative Z) Z (Multiplicative X) →*
      WreathProduct (Equiv.Perm Z) Z (Equiv.Perm X) :=
  SemidirectProduct.map (MonoidHom.compLeft (MulAction.toPermHom (Multiplicative X) X) Z)
    (MulAction.toPermHom (Multiplicative Z) Z) fun _ => MonoidHom.ext fun _ => rfl

/-- Characterisation (the square of p. 53): `h ∘ (Z ≀ X → Σ_Z ≀ Σ_X) ∘ g` is the Cayley
embedding `Y → Σ_Y`, `y ↦ (y + ·)`.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_comp_cayleyWreath_comp_toWreathProduct (hex : Function.Exact i π)
    (hi : Function.Injective i) (s : Z → Y) (hs : ∀ z, π (s z) = z) :
    ((hex.toPermOfSplitting hi s hs).comp (cayleyWreath Z X)).comp
      (hex.toWreathProduct hi s hs) = MulAction.toPermHom (Multiplicative Y) Y := by
  refine MonoidHom.ext fun y => Equiv.ext fun w => ?_
  obtain ⟨⟨z, x⟩, rfl⟩ := (hex.splittingEquiv hi s hs).symm.surjective w
  change hex.toPermOfSplitting hi s hs ⟨_, _⟩ (s z + i x) = y.toAdd + (s z + i x)
  rw [toPermOfSplitting_apply]
  show s (π y.toAdd + z) + i (hex.splittingCocycle s hs y.toAdd (π y.toAdd + z) + x) = _
  rw [map_add, splittingCocycle_add_apply]
  abel

/-- Test (the square at `ℤ/2 → ℤ/4 → ℤ/2`, section `{0 ↦ 0, 1 ↦ 1}`): `h(g(1))` through the
Cayley embeddings sends `1` to `2`: translation by `1` on `ℤ/4`, not the identity.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
theorem toPermOfSplitting_cayleyWreath_z4 :
    z4_exact.toPermOfSplitting z4_injective z4Section z4_section (cayleyWreath (ZMod 2) (ZMod 2)
      (z4_exact.toWreathProduct z4_injective z4Section z4_section (.ofAdd 1))) 1 = 2 := by
  have h := congrArg (fun φ : Multiplicative (ZMod 4) →* Equiv.Perm (ZMod 4) => φ (.ofAdd 1) 1)
    (toPermOfSplitting_comp_cayleyWreath_comp_toWreathProduct z4_exact z4_injective z4Section
      z4_section)
  exact h.trans (by decide)

end WreathProduct.Sanity

namespace CoordinateFree.Sanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

open Simplicial in
/-- Every simplex of `N(G)` has the unique vertex of `N(G)` as its vertices. -/
theorem nerve_singleObj_map_vertex {G : Type w} [Group G] (n : SimplexCategoryᵒᵖ)
    (x : (nerve (SingleObj G)).obj n) (θ : ⦋0⦌ ⟶ n.unop) (v : (nerve (SingleObj G)) _⦋0⦌) :
    (nerve (SingleObj G)).map θ.op x = v :=
  ComposableArrows.ext₀ rfl

open Simplicial in
/-- Degenerate case: `B1₊ = S⁰` has two points (`B1 = |Δ[0]|` is a point, plus the basepoint).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem card_classifyingSpacePlus_punit :
    Nat.card (ClassifyingSpacePlus PUnit.{w + 1}) = 2 := by
  have hsub : ∀ m, Subsingleton ((nerve (SingleObj PUnit.{w + 1})).obj m) := fun m =>
    ⟨fun a b => ComposableArrows.ext (fun _ => rfl)
      (fun _ _ => Subsingleton.elim (α := PUnit) _ _)⟩
  let e : nerve (SingleObj PUnit.{w + 1}) ≅ (Δ[0] : SSet.{w}) :=
    { hom := SSet.const (SSet.stdSimplex.const 0 0 _)
      inv := SSet.const (ComposableArrows.mk₀ (SingleObj.star _))
      hom_inv_id := by ext m a; exact (hsub m).elim _ _
      inv_hom_id := by ext }
  have : Unique (SSet.toTop.obj (nerve (SingleObj PUnit.{w + 1}))) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso e)).toEquiv.unique
  rw [Nat.card_sum, Nat.card_unique, Nat.card_unique]

open Simplicial in
/-- Non-instance of the discrete reading: `BG = |N(G)|` is connected for every group `G` (so
`B(ℤ/2)` is not the two-point discrete space `|G|` of the discrete category on `G`).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem connectedSpace_classifyingSpace {G : Type w} [Group G] :
    ConnectedSpace (SSet.toTop.obj (nerve (SingleObj G))) := by
  let v₀ : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  let D : TopCat.{w} := TopCat.of (ULift.{w} Bool)
  have hc : ∀ (α : nerve (SingleObj G) ⟶ (Functor.const _).obj D) n x, α.app n x = α.app _ v₀ :=
    fun α n x => by
      have := NatTrans.naturality_apply α (SimplexCategory.const ⦋0⦌ n.unop 0).op x
      rw [nerve_singleObj_map_vertex n x _ v₀] at this
      exact this.symm
  let Φ : (SSet.toTop.obj (nerve (SingleObj G)) ⟶ D) → ULift.{w} Bool := fun F =>
    (sSetTopAdj.homEquiv _ _ F ≫ (TopCat.toSSetIsoConst D).hom).app _ v₀
  have hΦ : Function.Injective Φ := fun F F' h => by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [← cancel_mono (TopCat.toSSetIsoConst D).hom]
    ext n x
    exact (hc _ n x).trans (h.trans (hc _ n x).symm)
  have pt : Nonempty (SSet.toTop.obj (nerve (SingleObj G))) :=
    ⟨SSet.toTop.map (SSet.const v₀ : Δ[0] ⟶ _) default⟩
  refine @ConnectedSpace.mk _ _ (preconnectedSpace_of_forall_constant fun f hf x y => ?_) pt
  let F : SSet.toTop.obj (nerve (SingleObj G)) ⟶ D :=
    TopCat.ofHom ⟨ULift.up ∘ f, continuous_uliftUp.comp hf⟩
  let C (b : Bool) : SSet.toTop.obj (nerve (SingleObj G)) ⟶ D :=
    TopCat.ofHom (ContinuousMap.const _ (ULift.up b))
  have hF : ∀ b, Φ F = Φ (C b) → f x = f y := fun b h => by
    have h' := hΦ h
    have hx := ULift.up.inj (ConcreteCategory.congr_hom h' x)
    have hy := ULift.up.inj (ConcreteCategory.congr_hom h' y)
    exact hx.trans hy.symm
  have hC : Φ (C true) ≠ Φ (C false) := fun h => by
    exact absurd (ULift.up.inj (ConcreteCategory.congr_hom (hΦ h) x)) (by decide)
  rcases hF0 : Φ F with ⟨_ | _⟩ <;> rcases hT : Φ (C true) with ⟨_ | _⟩ <;>
    rcases hFa : Φ (C false) with ⟨_ | _⟩ <;>
    first
    | exact absurd (hT.trans hFa.symm) hC
    | exact hF true (hF0.trans hT.symm)
    | exact hF false (hF0.trans hFa.symm)

/-- Non-instance of the discrete reading: the complement `BG ⊆ BG₊` of the basepoint is connected
for every group `G` (so `B(ℤ/2)₊` is not the three-point discrete space `|G| ⊔ *`).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem isPreconnected_classifyingSpacePlus_compl_basepoint {G : Type w} [Group G] :
    IsPreconnected ({Sum.inr ()}ᶜ : Set (ClassifyingSpacePlus G)) := by
  have h := connectedSpace_classifyingSpace (G := G)
  have hr : Set.range (Sum.inl : _ → ClassifyingSpacePlus G) = {Sum.inr ()}ᶜ := by
    ext x
    rcases x with b | ⟨⟩
    · simp only [Set.mem_range, Sum.inl.injEq, exists_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
    · simp only [Set.mem_range, reduceCtorEq, exists_false, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_true_eq_false]
  rw [← hr]
  exact isPreconnected_range continuous_inl

/-- Characterisation: `Σ^∞(Bφ)₊ ∘ η = η ∘ (1 ∧ (Bφ)₊)` on `Σ^∞_pre BG₊`.
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem classifyingMap_comp_unit {G H : Type w} [Group G] [Group H] (φ : G →* H)
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus G))
    (F : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus H)) (V : 𝕌)
    (p : OnePoint ↥V.1) (b : SSet.toTop.obj (nerve (SingleObj G))) :
    (SuspensionSpectrum.classifyingMap φ E F).hom.map V (E.unit.map V (p, Sum.inl b)) =
      F.unit.map V (p, Sum.inl ((SSet.toTop.map (nerveMap (SingleObj.mapHom G H φ))).hom b)) :=
  DFunLike.congr_fun ((E.universal F.spectrum _).exists.choose_spec V) (p, Sum.inl b)

/-- Degenerate case: `Σ^∞(B id)₊ = id`.
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem classifyingMap_id {G : Type w} [Group G]
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus G)) :
    SuspensionSpectrum.classifyingMap (MonoidHom.id G) E E = 𝟙 E.spectrum := by
  have hN : nerveMap (𝟭 (SingleObj G)) = 𝟙 (nerve (SingleObj G)) := by
    rfl
  have hB : SSet.toTop.map (nerveMap (SingleObj.mapHom G G (MonoidHom.id G))) = 𝟙 _ := by
    rw [SingleObj.mapHom_id, hN, SSet.toTop.map_id]
  unfold SuspensionSpectrum.classifyingMap
  refine (E.universal E.spectrum _).unique (E.universal E.spectrum _).exists.choose_spec
    fun V => ?_
  ext ⟨p, y⟩
  rcases y with b | ⟨⟩
  · show E.unit.map V (p, Sum.inl b) = E.unit.map V
      (p, Sum.inl ((SSet.toTop.map (nerveMap (SingleObj.mapHom G G (MonoidHom.id G)))).hom b))
    rw [hB]
    rfl
  · rfl

set_option hygiene false in
local notation "ℚ/ℤ" => AddCircle (1 : ℚ)

/-- Characterisation: `Bg₊ ∘ η = η ∘ (1 ∧ (Bg)₊)` for `g : A* → B* ≀ C*` the homomorphism of the
splitting `s` of the dual sequence `C* → A* → B*` (not, e.g., the trivial homomorphism).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem bgPlus_comp_unit {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π)
    (hπ : Function.Surjective π) (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ))
    (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Multiplicative (A →ₗ[ℤ] ℚ/ℤ))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Multiplicative (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Multiplicative (C →ₗ[ℤ] ℚ/ℤ)))))
    (V : 𝕌) (p : OnePoint ↥V.1)
    (b : SSet.toTop.obj (nerve (SingleObj (Multiplicative (A →ₗ[ℤ] ℚ/ℤ))))) :
    (bgPlus hex hπ s hs E F).hom.map V (E.unit.map V (p, Sum.inl b)) =
      F.unit.map V (p, Sum.inl ((SSet.toTop.map (nerveMap (SingleObj.mapHom _ _
        (Function.Exact.toWreathProduct (i := (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom)
          (π := (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom)
          (LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ)
          (LinearMap.lcomp_injective_of_surjective π hπ) s hs)))).hom b)) :=
  classifyingMap_comp_unit _ E F V p b

/-- Characterisation: `Bh₊ ∘ η = η ∘ (1 ∧ (Bh)₊)` for `h : Σ_{B*} ≀ Σ_{C*} → Σ_{A*}` the
homomorphism of the splitting `s` of the dual sequence `C* → A* → B*`.
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem bhPlus_comp_unit {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π)
    (hπ : Function.Surjective π) (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ))
    (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Equiv.Perm (A →ₗ[ℤ] ℚ/ℤ))))
    (V : 𝕌) (p : OnePoint ↥V.1)
    (b : SSet.toTop.obj (nerve (SingleObj (WreathProduct
      (Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)))))) :
    (bhPlus hex hπ s hs E F).hom.map V (E.unit.map V (p, Sum.inl b)) =
      F.unit.map V (p, Sum.inl ((SSet.toTop.map (nerveMap (SingleObj.mapHom _ _
        (Function.Exact.toPermOfSplitting (i := (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom)
          (π := (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom)
          (LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ)
          (LinearMap.lcomp_injective_of_surjective π hπ) s hs)))).hom b)) :=
  classifyingMap_comp_unit _ E F V p b

/-- Characterisation (source formula for `g`): `Bg₊ = Σ^∞(Bφ)₊` for every `φ : A* → B* ≀ C*` whose
right part is the restriction `χ ↦ χ ∘ ι` and whose left part at `χ ∘ ι + z` is
`f_χ(z) = χ + s(z) - s(χ ∘ ι + z)` (through `C* → A*`, `ψ ↦ ψ ∘ π`).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem bgPlus_eq_classifyingMap {A B C : Type w} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Finite A] {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π)
    (hπ : Function.Surjective π) (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ))
    (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Multiplicative (A →ₗ[ℤ] ℚ/ℤ))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Multiplicative (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Multiplicative (C →ₗ[ℤ] ℚ/ℤ)))))
    (φ : Multiplicative (A →ₗ[ℤ] ℚ/ℤ) →* WreathProduct
      (Multiplicative (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Multiplicative (C →ₗ[ℤ] ℚ/ℤ)))
    (hright : ∀ χ : A →ₗ[ℤ] ℚ/ℤ, (φ (.ofAdd χ)).right = .ofAdd (χ ∘ₗ ι))
    (hleft : ∀ (χ : A →ₗ[ℤ] ℚ/ℤ) (z : B →ₗ[ℤ] ℚ/ℤ),
      Multiplicative.toAdd ((φ (.ofAdd χ)).left (χ ∘ₗ ι + z)) ∘ₗ π =
        χ + s z - s (χ ∘ₗ ι + z)) :
    bgPlus hex hπ s hs E F = SuspensionSpectrum.classifyingMap φ E F := by
  have hex' : Function.Exact (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom
      (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom :=
    LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ
  have hi : Function.Injective (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom :=
    LinearMap.lcomp_injective_of_surjective π hπ
  have h : φ = hex'.toWreathProduct hi s hs := by
    refine MonoidHom.ext fun y => SemidirectProduct.ext (funext fun z => hi ?_) (hright y.toAdd)
    have e : y.toAdd ∘ₗ ι + (z - y.toAdd ∘ₗ ι) = z := add_sub_cancel _ _
    have h₁ := hleft y.toAdd (z - y.toAdd ∘ₗ ι)
    have h₂ : Multiplicative.toAdd ((hex'.toWreathProduct hi s hs y).left
        (y.toAdd ∘ₗ ι + (z - y.toAdd ∘ₗ ι))) ∘ₗ π =
        y.toAdd + s (z - y.toAdd ∘ₗ ι) - s (y.toAdd ∘ₗ ι + (z - y.toAdd ∘ₗ ι)) :=
      WreathProduct.Sanity.toWreathProduct_left_apply hex' hi s hs y.toAdd _
    rw [e] at h₁ h₂
    exact h₁.trans h₂.symm
  subst h
  rfl

/-- Characterisation (source formula for `h`): `Bh₊ = Σ^∞(Bφ)₊` for every
`φ : Σ_{B*} ≀ Σ_{C*} → Σ_{A*}` with `φ⟨τ, σ⟩(s z + x ∘ π) = s(σz) + τ(σz)(x) ∘ π`.
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
theorem bhPlus_eq_classifyingMap {A B C : Type w} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Finite A] {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π)
    (hπ : Function.Surjective π) (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ))
    (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Equiv.Perm (A →ₗ[ℤ] ℚ/ℤ))))
    (φ : WreathProduct (Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)) →*
      Equiv.Perm (A →ₗ[ℤ] ℚ/ℤ))
    (hφ : ∀ (τ : (B →ₗ[ℤ] ℚ/ℤ) → Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)) (σ : Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ))
      (z : B →ₗ[ℤ] ℚ/ℤ) (x : C →ₗ[ℤ] ℚ/ℤ),
      φ ⟨τ, σ⟩ (s z + x ∘ₗ π) = s (σ z) + τ (σ z) x ∘ₗ π) :
    bhPlus hex hπ s hs E F = SuspensionSpectrum.classifyingMap φ E F := by
  have hex' : Function.Exact (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom
      (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom :=
    LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ
  have hi : Function.Injective (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom :=
    LinearMap.lcomp_injective_of_surjective π hπ
  have h : φ = hex'.toPermOfSplitting hi s hs := by
    refine MonoidHom.ext fun w => Equiv.ext fun y => ?_
    obtain ⟨⟨z, x⟩, rfl⟩ := (hex'.splittingEquiv hi s hs).symm.surjective y
    exact (hφ w.left w.right z x).trans
      (WreathProduct.Sanity.toPermOfSplitting_apply hex' hi s hs w.left w.right z x).symm
  subst h
  rfl

end CoordinateFree.Sanity
