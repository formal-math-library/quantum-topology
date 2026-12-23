import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory MonoidalCategory Equiv.Perm

namespace FintypeCat.Skeleton.Sanity

/-- `f + g` is `f` on the first block and `g` shifted by `n'` on the second. -/
theorem sumMap_castAdd_natAdd {n m n' m' : ℕ} (f : Fin n → Fin n') (g : Fin m → Fin m')
    (i : Fin n) (j : Fin m) :
    Fin.sumMap f g (Fin.castAdd m i) = Fin.castAdd m' (f i) ∧
      Fin.sumMap f g (Fin.natAdd n j) = Fin.natAdd n' (g j) :=
  ⟨by simp only [Fin.sumMap, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
      finSumFinEquiv_apply_left],
    by simp only [Fin.sumMap, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr,
      finSumFinEquiv_apply_right]⟩

/-- The empty set `0` is a strict right unit for `+`: `f + id₀ = f`. -/
theorem sumMap_id_zero {n n' : ℕ} (f : Fin n → Fin n') : Fin.sumMap f (id : Fin 0 → Fin 0) = f := by
  funext x
  change finSumFinEquiv (Sum.map f id (finSumFinEquiv.symm (Fin.castAdd 0 x))) = Fin.castAdd 0 (f x)
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The functor `+` on `Fin` sends the element `n + j` of `n + m` to `n' + g(j)`. -/
theorem sumFunctor_map_natAdd {n m n' m' : ℕ} (f : mk n ⟶ mk n') (g : mk m ⟶ mk m') (j : Fin m) :
    (sumFunctor.{0}.map (X := (mk n, mk m)) (Y := (mk n', mk m')) (f, g)) ⟨Fin.natAdd n j⟩ =
      ⟨Fin.natAdd n' (g ⟨j⟩).down⟩ := by
  change ULift.up (Fin.sumMap _ _ (Fin.natAdd n j)) = _
  simp only [Fin.sumMap, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- In `n · m` the pair `(j, i)` sits at `j + n i`. -/
theorem finBlockProdEquiv_val {n m : ℕ} (j : Fin n) (i : Fin m) :
    (finBlockProdEquiv n m (j, i) : ℕ) = j + n * i := by
  simp only [finBlockProdEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]

/-- `f · id₂ = f + f` (Schwede's `f · Id_m = f + ⋯ + f`), for `f` the reversal of `2`. -/
theorem prodMap_id_two : Fin.prodMap (Fin.rev : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) =
    Fin.sumMap Fin.rev Fin.rev := by
  decide

/-- `1` is a strict right unit for `·`: `f · id₁ = f`, for `f` the reversal of `3`. -/
theorem prodMap_id_one : Fin.prodMap (Fin.rev : Fin 3 → Fin 3) (id : Fin 1 → Fin 1) = Fin.rev := by
  decide

/-- `χ×_{n,m}(j + n i) = i + m j`. -/
theorem mulShuffle_apply {n m : ℕ} (j : Fin n) (i : Fin m) :
    (mulShuffle n m (finBlockProdEquiv n m (j, i)) : ℕ) = i + m * j := by
  simp only [mulShuffle, finBlockProdEquiv, Equiv.symm_trans, finCongr_symm, Equiv.prodComm_symm,
    Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, finCongr_apply, Fin.cast_cast,
    Fin.cast_eq_self, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]

/-- `χ×_{2,3}` sends `1 = (1, 0)` to `3` and `2 = (0, 1)` to `1`. -/
theorem mulShuffle_two_three : mulShuffle 2 3 1 = 3 ∧ mulShuffle 2 3 2 = 1 := by
  decide

/-- `χ×_{2,2}` is the transposition of `1` and `2`. -/
theorem mulShuffle_two_two : mulShuffle 2 2 = Equiv.swap 1 2 := by
  decide

/-- Degenerate case: `1` is the strict unit of `·`, so `χ×_{n,1} = χ×_{1,n} = 1`. -/
theorem mulShuffle_one (n : ℕ) : mulShuffle n 1 = 1 ∧ mulShuffle 1 n = 1 := by
  constructor <;> refine Equiv.ext fun x => ?_ <;>
    obtain ⟨⟨j, i⟩, rfl⟩ := (finBlockProdEquiv _ _).surjective x <;>
    refine Fin.ext ?_ <;>
    rw [mulShuffle_apply, Equiv.Perm.one_apply, finBlockProdEquiv_val]
  · rw [Fin.val_eq_zero i, Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.add_zero]
  · rw [Fin.val_eq_zero j, Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.add_zero]

/-- `(1 + 2) · 2 ≅ 1 · 2 + 2 · 2` is the permutation `0 1 2 3 4 5 ↦ 0 2 3 1 4 5`. -/
theorem rightDistrib_one_two_two :
    rightDistrib 1 2 2 1 = 2 ∧ rightDistrib 1 2 2 2 = 3 ∧ rightDistrib 1 2 2 3 = 1 := by
  decide

/-- With `m = 0` the right distributivity isomorphism is the identity. -/
theorem rightDistrib_zero : rightDistrib 2 0 3 = 1 := by
  decide

/-- `N(X, Y)` is nonempty exactly when `X = Y`, and then it is a single map. -/
theorem discreteNat_hom (X Y : DiscreteNat) :
    (Nonempty (X ⟶ Y) ↔ X.as = Y.as) ∧ Subsingleton (X ⟶ Y) :=
  ⟨⟨fun ⟨f⟩ => Discrete.eq_of_hom f, fun h => ⟨Discrete.eqToHom h⟩⟩, inferInstance⟩

/-- The tensor product of `N` is addition, `2 ⊗ 3 = 5`, with unit `0`. -/
theorem discreteNat_tensor :
    Multiplicative.toAdd (((⟨Multiplicative.ofAdd 2⟩ : DiscreteNat) ⊗
      ⟨Multiplicative.ofAdd 3⟩).as) = 5 ∧ Multiplicative.toAdd (𝟙_ DiscreteNat).as = 0 :=
  ⟨rfl, rfl⟩

/-- `N` is symmetric monoidal under addition: the braiding `X + Y ≅ Y + X` squares to `𝟙`. -/
theorem discreteNat_symmetry (X Y : DiscreteNat) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  Subsingleton.elim _ _

/-- `Σ(m, n)` is empty for `m ≠ n`. -/
theorem permutationCategory_hom_empty {m n : ℕ} (h : m ≠ n) :
    IsEmpty (PermutationCategory.mk m ⟶ PermutationCategory.mk n) :=
  ⟨fun e => h (Fin.equiv_iff_eq.mp ⟨e⟩)⟩

/-- `Σ(n, n)` is the symmetric group `Σₙ`, of order `n!`. -/
theorem permutationCategory_card_end (n : ℕ) :
    Nat.card (PermutationCategory.mk n ⟶ PermutationCategory.mk n) = n.factorial := by
  change Nat.card (Equiv.Perm (Fin n)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The tensor of `Σ` on `Σₙ × Σₘ` is the block sum `Equiv.Perm.blockSum`. -/
theorem permutationCategory_tensor_blockSum {n m : ℕ} (γ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) :
    (PermutationCategory.tensor.map (X := (.mk n, .mk m)) (Y := (.mk n, .mk m)) (γ, τ) :
      Equiv.Perm (Fin (n + m))) = blockSum n m (γ, τ) :=
  rfl

/-- `(0 1) ⊗ id₁` in `Σ₃` swaps `0` and `1` and fixes `2`: the first factor acts first in line. -/
theorem permutationCategory_tensor_swap :
    (show Fin 3 ≃ Fin 3 from PermutationCategory.tensor.map (X := (.mk 2, .mk 1))
      (Y := (.mk 2, .mk 1)) (Equiv.swap 0 1, Equiv.refl _)) 0 = 1 ∧
    (show Fin 3 ≃ Fin 3 from PermutationCategory.tensor.map (X := (.mk 2, .mk 1))
      (Y := (.mk 2, .mk 1)) (Equiv.swap 0 1, Equiv.refl _)) 2 = 2 := by
  decide

/-- The associator of `Σ` (the reassociation `(m ⊔ n) ⊔ p ≅ m ⊔ (n ⊔ p)`) is the cast along
`(m + n) + p = m + (n + p)`. -/
theorem permutationCategory_associator_hom (X Y Z : PermutationCategory) :
    (α_ X Y Z).hom = (finCongr (Nat.add_assoc X.len Y.len Z.len) :
      Fin (X.len + Y.len + Z.len) ≃ Fin (X.len + (Y.len + Z.len))) :=
  Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases <;>
        simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
          Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, id_eq,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.map_inl,
          Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;> rfl
    | right z =>
      simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, id_eq,
        finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, Equiv.sumAssoc_apply_inr,
        finSumFinEquiv_apply_right]
      exact Fin.ext (Nat.add_assoc _ _ _).symm

/-- The inverse associator of `Σ` is the cast along `m + (n + p) = (m + n) + p`. -/
theorem permutationCategory_associator_inv (X Y Z : PermutationCategory) :
    (α_ X Y Z).inv = (finCongr (Nat.add_assoc X.len Y.len Z.len).symm :
      Fin (X.len + (Y.len + Z.len)) ≃ Fin (X.len + Y.len + Z.len)) :=
  Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y =>
      simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, id_eq,
        finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, Equiv.sumAssoc_symm_apply_inl,
        finSumFinEquiv_apply_left]
      rfl
    | right z =>
      induction z using Fin.addCases
      · simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
          Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.map_inl,
          Sum.map_inr, Equiv.sumAssoc_symm_apply_inr_inl, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        rfl
      · simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj,
          Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, id_eq,
          finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, Equiv.sumAssoc_symm_apply_inr_inr,
          finSumFinEquiv_apply_right]
        exact Fin.ext (Nat.add_assoc _ _ _)

/-- The left unitor of `Σ` (`∅ ⊔ n ≅ n`) is the cast along `0 + n = n`. -/
theorem permutationCategory_leftUnitor_hom (X : PermutationCategory) :
    (λ_ X).hom = (finCongr (Nat.zero_add X.len) : Fin (0 + X.len) ≃ Fin X.len) :=
  Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => exact y.elim0
    | right z =>
      refine Fin.ext ?_
      change (Equiv.emptySum (Fin 0) (Fin X.len)
        (finSumFinEquiv.symm (Fin.natAdd 0 z : Fin (0 + X.len))) : ℕ) = 0 + (z : ℕ)
      rw [finSumFinEquiv_symm_apply_natAdd]
      exact (Nat.zero_add _).symm

/-- The right unitor of `Σ` (`n ⊔ ∅ ≅ n`) is the cast along `n + 0 = n`. -/
theorem permutationCategory_rightUnitor_hom (X : PermutationCategory) :
    (ρ_ X).hom = (finCongr (Nat.add_zero X.len) : Fin (X.len + 0) ≃ Fin X.len) :=
  Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y =>
      refine Fin.ext ?_
      change (Equiv.sumEmpty (Fin X.len) (Fin 0)
        (finSumFinEquiv.symm (Fin.castAdd 0 y : Fin (X.len + 0))) : ℕ) = (y : ℕ)
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    | right z => exact z.elim0

/-- `ι : N → Σ` sends every morphism of `N` to an identity, the cast along the equality of its
source and target. -/
theorem ofDiscreteNat_map {X Y : DiscreteNat} (f : X ⟶ Y) :
    PermutationCategory.ofDiscreteNat.map f =
      finCongr (congrArg Multiplicative.toAdd (Discrete.eq_of_hom f)) := by
  obtain ⟨m⟩ := X
  obtain ⟨n⟩ := Y
  obtain rfl : m = n := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact Equiv.ext fun _ => rfl

/-- The object `3 = {0, 1, 2}` of the permutation category `Σ`, whose automorphism group
`Σ(3, 3)` is the (non-abelian) symmetric group `Σ₃` of order `6`; it is not the unit `0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
def sigmaThree_prepWitness : PermutationCategory := PermutationCategory.mk 3

/-- The automorphisms of `3` in `Σ` form the symmetric group `Σ₃`, of order `3! = 6`.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
theorem sigmaThree_prepWitness_card_end :
    Nat.card (sigmaThree_prepWitness ⟶ sigmaThree_prepWitness) = 6 :=
  permutationCategory_card_end 3

/-- `3` is not the unit `0` of `Σ`.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
theorem sigmaThree_prepWitness_ne_unit : sigmaThree_prepWitness ≠ 𝟙_ PermutationCategory :=
  fun h => Nat.succ_ne_zero 2 (congrArg PermutationCategory.len h)

/-- Composition in `Σ(3, 3)` is not commutative: the transpositions `(0 1)` and `(1 2)` of
`Σ₃` do not commute.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
theorem sigmaThree_prepWitness_comp_ne :
    CategoryStruct.comp (X := sigmaThree_prepWitness) (Y := sigmaThree_prepWitness)
        (Z := sigmaThree_prepWitness) (Equiv.swap (0 : Fin 3) (1 : Fin 3) : Equiv.Perm (Fin 3))
        (Equiv.swap (1 : Fin 3) (2 : Fin 3) : Equiv.Perm (Fin 3)) ≠
      CategoryStruct.comp (X := sigmaThree_prepWitness) (Y := sigmaThree_prepWitness)
        (Z := sigmaThree_prepWitness) (Equiv.swap (1 : Fin 3) (2 : Fin 3) : Equiv.Perm (Fin 3))
        (Equiv.swap (0 : Fin 3) (1 : Fin 3) : Equiv.Perm (Fin 3)) :=
  fun h => absurd (congrArg (fun e : Fin 3 ≃ Fin 3 => e 0) h) (by decide)

/-- Schwede's shuffle `χ_{n,m}` is `Equiv.Perm.blockShuffle`: it moves the first block of `n`
past the last `m`, `χ_{n,m}(i) = i + m` for `i < n` and `χ_{n,m}(n + j) = j`.
Catalogue: ht-con-shuffle-permutation. -/
theorem blockShuffle_agreement (n m : ℕ) (x : Fin (n + m)) :
    (Equiv.Perm.blockShuffle n m x : ℕ) = if (x : ℕ) < n then x + m else x - n := by
  induction x using Fin.addCases with
  | left i => simp [blockShuffle, Nat.add_comm]
  | right j => simp [blockShuffle]

/-- `χ_{n,m} = Equiv.Perm.blockShuffle n m`, read as a bijection `n + m ≃ m + n`, is the symmetry
isomorphism of the sum `+` as realised on `Σ`.
Catalogue: ht-con-shuffle-permutation. -/
theorem blockShuffle_braiding (n m : ℕ) :
    (β_ (PermutationCategory.mk n) (PermutationCategory.mk m)).hom =
      ((Equiv.Perm.blockShuffle n m).trans (finCongr (Nat.add_comm n m)) :
        Fin (n + m) ≃ Fin (m + n)) :=
  Equiv.ext fun _ => Fin.ext rfl

/-- Schwede's `Fin` is `FintypeCat.Skeleton`: every object is the standard finite set `n` of its
cardinality, `0` is the empty set, and the morphisms `n → n'` are exactly all set maps
`Fin n → Fin n'`.
Catalogue: ht-def-category-of-finite-sets. -/
theorem skeleton_agreement (n n' : ℕ) :
    (∀ X : FintypeCat.Skeleton.{0}, X = FintypeCat.Skeleton.mk X.len) ∧
      IsEmpty (Fin (FintypeCat.Skeleton.mk.{0} 0).len) ∧
      Function.Bijective (fun (f : FintypeCat.Skeleton.mk.{0} n ⟶ FintypeCat.Skeleton.mk n')
        (i : Fin n) => ((f ⟨i⟩).down : Fin n')) :=
  ⟨fun _ => rfl, Fin.isEmpty', Function.bijective_iff_has_inverse.mpr
    ⟨fun g => (fun x => ⟨g x.down⟩ : ULift (Fin n) → ULift (Fin n')), fun _ => rfl,
      fun _ => rfl⟩⟩

end FintypeCat.Skeleton.Sanity

