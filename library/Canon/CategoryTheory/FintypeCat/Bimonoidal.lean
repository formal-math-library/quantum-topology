import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

open CategoryTheory

universe u

namespace Fin

variable {n m n' m' : ℕ}

/-- The disjoint union `f + g : n + m → n' + m'` of maps of standard finite sets:
`(f + g)(i) = f(i)` for `i < n` and `(f + g)(n + i) = n' + g(i)`.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-sum-bifunctor-on-fin. -/
def sumMap (f : Fin n → Fin n') (g : Fin m → Fin m') : Fin (n + m) → Fin (n' + m') :=
  fun x => finSumFinEquiv (Sum.map f g (finSumFinEquiv.symm x))

end Fin

/-- The identification `n × m ≅ n · m` placing `(j, i)` at `j + n i` (`m` blocks of length `n`,
the second coordinate the more significant digit): the ordering fixed by Schwede's displayed
formula `(f · g)(j + (i − 1) n) = f(j) + (g(i) − 1) n'` and by his `f · id_m = f + ⋯ + f`. His
sentence before the formula describes the opposite ordering, and we do not follow it.
Mathlib's `finProdFinEquiv` makes the first coordinate the more significant.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-product-bifunctor-on-fin. -/
def finBlockProdEquiv (n m : ℕ) : Fin n × Fin m ≃ Fin (n * m) :=
  (Equiv.prodComm (Fin n) (Fin m)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm m n)))

namespace Fin

variable {n m n' m' : ℕ}

/-- The product `f · g : n · m → n' · m'` of maps of standard finite sets:
`(f · g)(j + n i) = f(j) + n' g(i)` for `j < n`, `i < m`.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-product-bifunctor-on-fin. -/
def prodMap (f : Fin n → Fin n') (g : Fin m → Fin m') : Fin (n * m) → Fin (n' * m') :=
  fun x => finBlockProdEquiv n' m' (Prod.map f g ((finBlockProdEquiv n m).symm x))

end Fin

namespace FintypeCat.Skeleton

/-- The sum bifunctor `+ : Fin × Fin → Fin` on Mathlib's `FintypeCat.Skeleton`, `n + m` on
objects and `Fin.sumMap` on maps. The universe `u` is that of `FintypeCat.Skeleton.{u}`, whose
objects are `ULift.{u} ℕ`; the two factors and the target share it.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-sum-bifunctor-on-fin. -/
def sumFunctor : Skeleton.{u} × Skeleton.{u} ⥤ Skeleton.{u} where
  obj X := mk (X.1.len + X.2.len)
  map f x := ⟨Fin.sumMap (fun a => (f.1 ⟨a⟩).down) (fun b => (f.2 ⟨b⟩).down) x.down⟩
  map_id X := by
    funext x
    change ULift.up (Fin.sumMap id id x.down) = x
    simp only [Fin.sumMap, Sum.map_id_id, id_eq]
    exact congrArg ULift.up (finSumFinEquiv.apply_symm_apply x.down)
  map_comp f g := by
    funext x
    change ULift.up (Fin.sumMap _ _ x.down) = ULift.up (Fin.sumMap _ _ (Fin.sumMap _ _ x.down))
    simp only [Fin.sumMap, prod_comp, Equiv.symm_apply_apply, Sum.map_map, ULift.up.injEq,
      EmbeddingLike.apply_eq_iff_eq]
    rfl

/-- The product bifunctor `· : Fin × Fin → Fin` on Mathlib's `FintypeCat.Skeleton`, `n m` on
objects and `Fin.prodMap` on maps. The universe `u` is that of `FintypeCat.Skeleton.{u}`, whose
objects are `ULift.{u} ℕ`; the two factors and the target share it.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-product-bifunctor-on-fin. -/
def prodFunctor : Skeleton.{u} × Skeleton.{u} ⥤ Skeleton.{u} where
  obj X := mk (X.1.len * X.2.len)
  map f x := ⟨Fin.prodMap (fun a => (f.1 ⟨a⟩).down) (fun b => (f.2 ⟨b⟩).down) x.down⟩
  map_id X := by
    funext x
    change ULift.up (Fin.prodMap id id x.down) = x
    exact congrArg ULift.up ((finBlockProdEquiv _ _).apply_symm_apply x.down)
  map_comp f g := by
    funext x
    change ULift.up (Fin.prodMap _ _ x.down) =
      ULift.up (Fin.prodMap _ _ (Fin.prodMap _ _ x.down))
    simp only [Fin.prodMap, prod_comp, Equiv.symm_apply_apply, Prod.map_map, ULift.up.injEq,
      EmbeddingLike.apply_eq_iff_eq]
    rfl

end FintypeCat.Skeleton

namespace Equiv.Perm

/-- The multiplicative shuffle `χ×_{n,m} : n · m → m · n`, `χ×_{n,m}(j + n i) = i + m j` for
`j < n`, `i < m`, the commutativity isomorphism of `·`, read in `Σ_{nm}` (`m n = n m`).
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-multiplicative-shuffle-n-m. -/
def mulShuffle (n m : ℕ) : Perm (Fin (n * m)) :=
  ((finBlockProdEquiv n m).symm.trans ((Equiv.prodComm _ _).trans (finBlockProdEquiv m n))).trans
    (finCongr (Nat.mul_comm m n))

/-- The right distributivity isomorphism `(n + m) · q ≅ n · q + m · q`, the permutation
`(χ×_{q,n} + χ×_{q,m}) ∘ χ×_{n+m,q}` of `Σ_{(n+m)q}`: it sends `a + (n + m) b` to `a + n b` for
`a < n` and `n + a + (n + m) b` to `n q + a + m b` for `a < m`.
See more: Schwede, Symmetric spectra, Introduction, Remark 0.4.
Catalogue: ht-con-right-distributivity-isomorphism-on-fin. -/
def rightDistrib (n m q : ℕ) : Perm (Fin ((n + m) * q)) :=
  (finCongr (by rw [Nat.add_mul, Nat.mul_comm q n, Nat.mul_comm q m])).permCongr
      (blockSum (q * n) (q * m) (mulShuffle q n, mulShuffle q m)) *
    mulShuffle (n + m) q

end Equiv.Perm

namespace CategoryTheory

/-- The category `N`: objects the natural numbers, only identity morphisms, symmetric monoidal
under addition with unit `0`. It is `Discrete (Multiplicative ℕ)`, whose Mathlib monoidal and
braided structures (`Discrete.monoidal`, built from the monoid `Multiplicative ℕ`) are addition.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1.
Catalogue: ht-def-discrete-monoidal-category-of-natural-numbers. -/
abbrev DiscreteNat : Type := Discrete (Multiplicative ℕ)

/-- `N` is symmetric monoidal: its braiding (Mathlib's braiding of `Discrete (Multiplicative ℕ)`,
the identity of `m + n`) squares to the identity, since the hom-sets of `N` are subsingletons.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1.
Catalogue: ht-def-discrete-monoidal-category-of-natural-numbers. -/
instance : SymmetricCategory DiscreteNat where
  toBraidedCategory := inferInstance
  symmetry _ _ := Subsingleton.elim _ _

/-- The category `Σ` of standard finite sets `n = {0, …, n - 1}` and bijections: a morphism
`m → n` is a bijection `Fin m ≃ Fin n`, so `Σ(n, n) = Σₙ` and there are none for `m ≠ n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
structure PermutationCategory : Type where
  /-- The object `n` standing for the standard finite set `{0, …, n - 1}`. -/
  mk ::
  /-- The cardinality of the standard finite set. -/
  len : ℕ

namespace PermutationCategory

/-- Composition in `Σ` is composition of bijections, identities are identities.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
instance : Category PermutationCategory where
  Hom m n := Fin m.len ≃ Fin n.len
  id _ := Equiv.refl _
  comp e f := e.trans f
  id_comp := Equiv.refl_trans
  comp_id := Equiv.trans_refl
  assoc := Equiv.trans_assoc

/-- The monoidal product of `Σ`: concatenation `m + n` on objects and block sum
`(γ + τ)(i) = γ(i)`, `(γ + τ)(m + i) = m' + τ(i)` on bijections; on `Σₙ × Σₘ` it is
`Equiv.Perm.blockSum`. The monoidal structure below is built from this bifunctor, which is then
Mathlib's `MonoidalCategory.tensor PermutationCategory` (equal by `rfl`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
def tensor : PermutationCategory × PermutationCategory ⥤ PermutationCategory where
  obj X := mk (X.1.len + X.2.len)
  map f := finSumFinEquiv.symm.trans ((Equiv.sumCongr f.1 f.2).trans finSumFinEquiv)
  map_id X := Equiv.ext fun x => by
    change finSumFinEquiv (Sum.map id id (finSumFinEquiv.symm x)) = x
    simp only [Sum.map_id_id, id_eq]
    exact finSumFinEquiv.apply_symm_apply x
  map_comp f g := Equiv.ext fun x => by
    change finSumFinEquiv (Sum.map _ _ (finSumFinEquiv.symm x)) =
      finSumFinEquiv (Sum.map _ _ (finSumFinEquiv.symm
        (finSumFinEquiv (Sum.map _ _ (finSumFinEquiv.symm x)))))
    simp only [prod_comp, Equiv.symm_apply_apply, Sum.map_map, EmbeddingLike.apply_eq_iff_eq]
    rfl

/-- The monoidal structure data of `Σ`: `m ⊗ n = m + n`, the block sum `tensor` on bijections,
unit `0`; the associator is the reassociation `(m ⊔ n) ⊔ p ≅ m ⊔ (n ⊔ p)` and the unitors are
`∅ ⊔ n ≅ n` and `n ⊔ ∅ ≅ n`, read through `finSumFinEquiv` (as maps of `Fin` they are the casts
along `(m + n) + p = m + (n + p)`, `0 + n = n` and `n + 0 = n`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct PermutationCategory where
  tensorObj X Y := mk (X.len + Y.len)
  whiskerLeft X _ _ g := tensor.map ((𝟙 X, g) : (X, _) ⟶ (X, _))
  whiskerRight f Y := tensor.map ((f, 𝟙 Y) : (_, Y) ⟶ (_, Y))
  tensorHom f g := tensor.map ((f, g) : (_, _) ⟶ (_, _))
  tensorUnit := mk 0
  associator X Y Z :=
    ⟨(finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
          finSumFinEquiv))) : Fin (X.len + Y.len + Z.len) ≃ Fin (X.len + (Y.len + Z.len))),
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
        ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
          finSumFinEquiv))) : Fin (X.len + (Y.len + Z.len)) ≃ Fin (X.len + Y.len + Z.len)),
      Equiv.self_trans_symm _, Equiv.symm_trans_self _⟩
  leftUnitor X :=
    ⟨(finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin X.len)) :
        Fin (0 + X.len) ≃ Fin X.len),
      ((Equiv.emptySum (Fin 0) (Fin X.len)).symm.trans finSumFinEquiv :
        Fin X.len ≃ Fin (0 + X.len)),
      Equiv.self_trans_symm _, Equiv.symm_trans_self _⟩
  rightUnitor X :=
    ⟨(finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin X.len) (Fin 0)) :
        Fin (X.len + 0) ≃ Fin X.len),
      ((Equiv.sumEmpty (Fin X.len) (Fin 0)).symm.trans finSumFinEquiv :
        Fin X.len ≃ Fin (X.len + 0)),
      Equiv.self_trans_symm _, Equiv.symm_trans_self _⟩

/-- Evaluates the structure maps of `Σ` on elements `Fin.castAdd _ i`, `Fin.natAdd _ j` through
`finSumFinEquiv`, `Sum.map` and `Equiv.sumAssoc`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
local macro "sigma_simp" : tactic => `(tactic| simp only [MonoidalCategoryStruct.tensorObj,
  MonoidalCategoryStruct.tensorUnit, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
  Equiv.refl_apply, id_eq, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
  Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
  Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
  Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
  Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumEmpty_apply_inl, Equiv.emptySum_apply_inr,
  finAddFlip_apply_castAdd, finAddFlip_apply_natAdd])

/-- Unfolds the monoidal structure of `Σ` (tensor, whiskerings, composition, associator and
unitors) and evaluates it on `Fin.castAdd _ i`, `Fin.natAdd _ j`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
local macro "sigma_simp_all" : tactic => `(tactic| (simp only [tensor,
  MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.whiskerLeft,
  MonoidalCategoryStruct.whiskerRight, CategoryStruct.comp, CategoryStruct.id,
  MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
  MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorUnit]; sigma_simp))

/-- `Σ` is a monoidal category under concatenation and block sum, with unit `0`: the
reassociation and unit bijections satisfy the naturality, pentagon and triangle laws.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
instance : MonoidalCategory PermutationCategory where
  tensorHom_def f g := Equiv.ext fun x => by
    induction x using Fin.addCases <;> sigma_simp_all
  id_tensorHom_id X Y := tensor.map_id (X, Y)
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
    (tensor.map_comp (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (Z := (Z₁, Z₂)) (f₁, f₂) (g₁, g₂)).symm
  whiskerLeft_id X Y := tensor.map_id (X, Y)
  id_whiskerRight X Y := tensor.map_id (X, Y)
  associator_naturality f₁ f₂ f₃ := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => induction y using Fin.addCases <;> sigma_simp_all
    | right z => sigma_simp_all
  leftUnitor_naturality f := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => exact y.elim0
    | right z => sigma_simp_all
  rightUnitor_naturality f := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => sigma_simp_all
    | right z => exact z.elim0
  pentagon W X Y Z := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left y => induction y using Fin.addCases <;> sigma_simp_all
      | right z => sigma_simp_all
    | right z => sigma_simp_all
  triangle X Y := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left y => sigma_simp_all
      | right z => exact z.elim0
    | right z => sigma_simp_all

/-- `Σ` is symmetric monoidal: the symmetry `m + n ≅ n + m` is `finAddFlip`, the shuffle
`χ_{m,n} = Equiv.Perm.blockShuffle m n` read as a bijection `Fin (m + n) ≃ Fin (n + m)`, moving the
first block past the second; it is natural, satisfies the hexagon laws and squares to the identity.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
instance : SymmetricCategory PermutationCategory where
  braiding X Y := ⟨finAddFlip, finAddFlip,
    Equiv.ext fun x => by induction x using Fin.addCases <;> sigma_simp_all,
    Equiv.ext fun x => by induction x using Fin.addCases <;> sigma_simp_all⟩
  braiding_naturality_right X Y Z f := Equiv.ext fun x => by
    induction x using Fin.addCases <;> sigma_simp_all
  braiding_naturality_left f Z := Equiv.ext fun x => by
    induction x using Fin.addCases <;> sigma_simp_all
  hexagon_forward X Y Z := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => induction y using Fin.addCases <;> sigma_simp_all
    | right z => sigma_simp_all
  hexagon_reverse X Y Z := Equiv.ext fun x => by
    induction x using Fin.addCases with
    | left y => sigma_simp_all
    | right z => induction z using Fin.addCases <;> sigma_simp_all
  symmetry X Y := Equiv.ext fun x => by
    induction x using Fin.addCases <;> sigma_simp_all

/-- The faithful functor `ι : N → Σ`, `n ↦ n`, adding the permutations to the morphisms of `N`.
Not claimed: the source calls `ι` ⸢strong symmetric monoidal⸣; it is strong monoidal (the
instance below) and not braided.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
def ofDiscreteNat : DiscreteNat ⥤ PermutationCategory :=
  Discrete.functor fun n => mk (Multiplicative.toAdd n)

/-- `ι : N → Σ` is strong monoidal with identity structure maps: `ι m ⊗ ι n = ι (m + n)` and
`0 = ι 0` hold on the nose. (It is not braided: `ι` sends the identity braiding of `N` on
`1 ⊗ 1` to the identity, not to the transposition `χ_{1,1}`.)
Not claimed: the source's ⸢strong symmetric monoidal⸣ (Example 4.2); ⸢strong monoidal⸣ is.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-def-category-of-finite-sets-and-permutations-symmetric-groups. -/
instance : ofDiscreteNat.Monoidal :=
  have map_eq {X Y : DiscreteNat} (f : X ⟶ Y) :
      ofDiscreteNat.map f = finCongr (congrArg Multiplicative.toAdd (Discrete.eq_of_hom f)) := by
    obtain ⟨m⟩ := X
    obtain ⟨n⟩ := Y
    obtain rfl : m = n := Discrete.eq_of_hom f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact Equiv.ext fun _ => rfl
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f _ => by
        obtain ⟨m⟩ := X
        obtain ⟨n⟩ := Y
        obtain rfl : m = n := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp only [Functor.map_id, MonoidalCategory.id_whiskerRight, Iso.refl_hom]
        rfl
      μIso_hom_natural_right := fun {X Y} _ f => by
        obtain ⟨m⟩ := X
        obtain ⟨n⟩ := Y
        obtain rfl : m = n := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp only [Functor.map_id, MonoidalCategory.whiskerLeft_id, Iso.refl_hom]
        rfl
      associativity := fun _ _ _ => by
        rw [map_eq]
        erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        refine Equiv.ext fun x => Fin.ext ?_
        induction x using Fin.addCases with
        | left y =>
          induction y using Fin.addCases <;> sigma_simp_all <;> rfl
        | right z =>
          sigma_simp_all
          exact Nat.add_assoc _ _ _
      left_unitality := fun _ => by
        rw [map_eq]
        erw [MonoidalCategory.id_whiskerRight]
        refine Equiv.ext fun x => Fin.ext ?_
        induction x using Fin.addCases with
        | left y => exact y.elim0
        | right z =>
          sigma_simp_all
          exact (Nat.zero_add _).symm
      right_unitality := fun _ => by
        rw [map_eq]
        erw [MonoidalCategory.whiskerLeft_id]
        refine Equiv.ext fun x => Fin.ext ?_
        induction x using Fin.addCases with
        | left y =>
          sigma_simp_all
          rfl
        | right z => exact z.elim0 }

end PermutationCategory

end CategoryTheory
