import Canon.CategoryTheory.Monoidal.Fusion.SolvableTower
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity

universe w v₁ u₁

namespace CategoryTheory

open MonoidalCategory Limits FusionBimodulePrep

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A group of prime order is finite and cyclic. -/
theorem finite_and_isCyclic_of_prime_card {G : Type} [Group G] (hG : (Nat.card G).Prime) :
    Finite G ∧ IsCyclic G :=
  ⟨Nat.finite_of_card_ne_zero hG.ne_zero, haveI := Fact.mk hG; isCyclic_of_prime_card rfl⟩

/-- Step (d): an extension, by a group of prime order, of a cyclically nilpotent fusion category
is cyclically nilpotent. -/
theorem IsCyclicallyNilpotentFusionCategory.extension_of_prime_card (k : Type w) [Field k]
    {C D : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Category.{v₁} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [RigidCategory D] (G : Type) [Group G] [Finite G] (hG : (Nat.card G).Prime)
    (hC : IsFusionCategory k C) (e : Nonempty (Extension k C G D))
    (hD : IsCyclicallyNilpotentFusionCategory k D) : IsCyclicallyNilpotentFusionCategory k C :=
  haveI := (finite_and_isCyclic_of_prime_card hG).2
  .extension C D G hC e hD

/-- Every simple object of `Vec_k` (finite-dimensional `k`-vector spaces) is isomorphic to the
unit `k`. -/
theorem fgModuleCat_simple_iso_tensorUnit (k : Type w) [Field k] (X : FGModuleCat.{w} k)
    [Simple X] : Nonempty (X ≅ 𝟙_ (FGModuleCat.{w} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! H
    exact id_nonzero X (by ext y; simp [H y])
  let f : 𝟙_ (FGModuleCat.{w} k) ⟶ X := linHom_prep k (LinearMap.toSpanSingleton k X x)
  have : Mono f := (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mono_of_mono_map (by
    rw [ModuleCat.mono_iff_injective]
    exact smul_left_injective k hx)
  have : IsIso f := isIso_of_mono_of_nonzero (fun h => hx (by
    have h1 := congrArg (fun g => g.hom.hom (1 : k)) h
    exact (one_smul k x).symm.trans (h1.trans rfl)))
  exact ⟨(asIso f).symm⟩

section Tower

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

variable {k} in
/-- Test (a), non-instance form: a solvable tower is a fusion category, so the predicate is not
`True` (a non-fusion category is never a tower). -/
theorem IsSolvableTowerFusionCategory.isFusionCategory (h : IsSolvableTowerFusionCategory k C) :
    IsFusionCategory k C := by
  cases h <;> assumption

variable {k} in
/-- Characterisation (inversion): a solvable tower is `Vec` (every simple object isomorphic to
`𝟙`), or a `G`-extension of a solvable tower with `G` of prime order, or `k`-linearly tensor
equivalent to an equivariantization, by a group of prime order, of a solvable tower. -/
theorem IsSolvableTowerFusionCategory.vec_or_extension_or_equivariantization
    (h : IsSolvableTowerFusionCategory k C) :
    (∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) ∨
      (∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Abelian D) (_ : Linear k D)
        (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
        (_ : RigidCategory D) (G : Type) (_ : Group G) (_ : Finite G),
        (Nat.card G).Prime ∧ Nonempty (Extension k C G D) ∧ IsSolvableTowerFusionCategory k D) ∨
      (∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Abelian D) (_ : Linear k D)
        (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
        (_ : RigidCategory D) (G : Type) (_ : Group G) (T : TensorAction k G D)
        (F : C ⥤ T.Equivariantization) (_ : F.Monoidal),
        (Nat.card G).Prime ∧ F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
          IsSolvableTowerFusionCategory k D) := by
  cases h with
  | vec _ _ hV => exact Or.inl hV
  | extension _ D G hG _ e hD =>
    exact Or.inr (Or.inl ⟨D, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, G, inferInstance, inferInstance, hG, e, hD⟩)
  | equivariantization _ D G hG T F _ hD =>
    exact Or.inr (Or.inr ⟨D, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, G, inferInstance, T, F, inferInstance, hG,
      inferInstance, inferInstance, inferInstance, hD⟩)

/-- Test (c): a fusion category `k`-linearly tensor equivalent to the equivariantization of a
solvable tower by a group of order two is a solvable tower. -/
theorem IsSolvableTowerFusionCategory.of_equivariantization_card_two {D : Type u₁}
    [Category.{v₁} D] [Abelian D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [RigidCategory D] {G : Type} [Group G] (hG : Nat.card G = 2)
    (T : TensorAction k G D) (F : C ⥤ T.Equivariantization) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.IsEquivalence] (hC : IsFusionCategory k C)
    (hD : IsSolvableTowerFusionCategory k D) : IsSolvableTowerFusionCategory k C :=
  .equivariantization C D G (hG ▸ Nat.prime_two) T F hC hD

/-- A `G`-extension of `Vec`, `G` of prime order, is a solvable tower (one extension
step) and is cyclically nilpotent (extension-only towers are cyclically nilpotent). -/
theorem IsSolvableTowerFusionCategory.extension_vec {D : Type u₁} [Category.{v₁} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [RigidCategory D] (G : Type) [Group G] [Finite G] (hG : (Nat.card G).Prime)
    (hC : IsFusionCategory k C) (hD : IsFusionCategory k D) (E : Extension k C G D)
    (h : ∀ X : D, Simple X → Nonempty (X ≅ 𝟙_ D)) :
    IsSolvableTowerFusionCategory k C ∧ IsCyclicallyNilpotentFusionCategory k C :=
  ⟨.extension C D G hG hC ⟨E⟩ (.vec D hD h),
    IsCyclicallyNilpotentFusionCategory.extension_of_prime_card k G hG hC ⟨E⟩ (.vec D hD h)⟩

end Tower

section Vec

attribute [local instance] fgModuleCatRigid_prep

/-- Test (b): `Vec_ℚ`, finite-dimensional rational vector spaces, is a solvable tower (the
sequence of length zero). -/
theorem isSolvableTowerFusionCategory_fgModuleCat_rat :
    IsSolvableTowerFusionCategory ℚ (FGModuleCat.{0} ℚ) :=
  .vec _ vecRatFusion_prepWitness fun X _ => fgModuleCat_simple_iso_tensorUnit ℚ X

end Vec

end CategoryTheory
