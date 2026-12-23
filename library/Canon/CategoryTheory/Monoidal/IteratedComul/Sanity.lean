import Canon.CategoryTheory.Monoidal.IteratedComul
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

namespace IteratedComulSanity

open CategoryTheory MonoidalCategory ComonObj

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (H : C) [ComonObj H]

/-- With no output the iterated comultiplication is the counit. -/
theorem iteratedComul_zero : iteratedComul H 0 = ε := rfl

/-- With one output it is the inverse of the left unitor (`x ↦ 1 ⊗ x` for modules); in particular
its target `H^{⊗1}` is the object `𝟙 ⊗ H`. -/
theorem iteratedComul_one_eq :
    ∃ h : 𝟙_ C ⊗ H = tensorPower H 1, iteratedComul H 1 = (λ_ H).inv ≫ eqToHom h :=
  ⟨rfl, by
    change Δ ≫ ε ▷ H = (λ_ H).inv ≫ 𝟙 _
    rw [counit_comul, Category.comp_id]⟩

/-- With two outputs it is the comultiplication followed by that identification on the first
factor; its target `H^{⊗2}` is the object `(𝟙 ⊗ H) ⊗ H`. -/
theorem iteratedComul_two_eq :
    ∃ h : (𝟙_ C ⊗ H) ⊗ H = tensorPower H 2,
      iteratedComul H 2 = Δ ≫ (λ_ H).inv ▷ H ≫ eqToHom h :=
  ⟨rfl, by
    change Δ ≫ (Δ ≫ ε ▷ H) ▷ H = Δ ≫ (λ_ H).inv ▷ H ≫ 𝟙 _
    rw [counit_comul, Category.comp_id]⟩

/-- With one output it is the identity of `H`, once `𝟙 ⊗ H` is identified with `H`. -/
theorem iteratedComul_one_leftUnitor : iteratedComul H 1 ≫ (λ_ H).hom = 𝟙 H := by
  change (Δ ≫ ε ▷ H) ≫ (λ_ H).hom = 𝟙 H
  rw [counit_comul, Iso.inv_hom_id]

/-- With two outputs it is the comultiplication, after the same identification. -/
theorem iteratedComul_two_leftUnitor : iteratedComul H 2 ≫ (λ_ H).hom ▷ H = Δ := by
  change (Δ ≫ (Δ ≫ ε ▷ H) ▷ H) ≫ (λ_ H).hom ▷ H = Δ
  rw [counit_comul, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id]

/-- With three outputs it is `(Δ ⊗ id) ∘ Δ`, after the same identification. -/
theorem iteratedComul_three_leftUnitor :
    iteratedComul H 3 ≫ ((λ_ H).hom ▷ H) ▷ H = Δ ≫ Δ ▷ H := by
  change (Δ ≫ (Δ ≫ (Δ ≫ ε ▷ H) ▷ H) ▷ H) ≫ ((λ_ H).hom ▷ H) ▷ H = Δ ≫ Δ ▷ H
  rw [counit_comul, Category.assoc, ← comp_whiskerRight, Category.assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- Applying the counit to the last output of `Δ^[n+1]` gives `Δ^[n]`. -/
theorem iteratedComul_succ_counit (n : ℕ) :
    iteratedComul H (n + 1) ≫ tensorPower H n ◁ ε ≫ (ρ_ (tensorPower H n)).hom =
      iteratedComul H n := by
  change (Δ ≫ iteratedComul H n ▷ H) ≫ tensorPower H n ◁ ε ≫ (ρ_ (tensorPower H n)).hom =
    iteratedComul H n
  rw [Category.assoc, ← whisker_exchange_assoc, comul_counit_assoc, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- `Δ^[n+2]` is also obtained from `Δ^[n+1]` by comultiplying the last output. -/
theorem iteratedComul_succ_succ (n : ℕ) :
    iteratedComul H (n + 2) =
      iteratedComul H (n + 1) ≫ tensorPower H n ◁ Δ ≫ (α_ (tensorPower H n) H H).inv := by
  change Δ ≫ (Δ ≫ iteratedComul H n ▷ H) ▷ H =
    (Δ ≫ iteratedComul H n ▷ H) ≫ tensorPower H n ◁ Δ ≫ (α_ (tensorPower H n) H H).inv
  rw [Category.assoc, ← whisker_exchange_assoc, comul_assoc_assoc, comp_whiskerRight,
    ← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The map of tensor powers induced by a morphism. -/
def tensorPowerMap {H K : C} (f : H ⟶ K) : ∀ n : ℕ, tensorPower H n ⟶ tensorPower K n
  | 0 => 𝟙 _
  | n + 1 => tensorPowerMap f n ⊗ₘ f

/-- A morphism of comonoid objects commutes with the iterated comultiplications. -/
theorem iteratedComul_naturality {H K : C} [ComonObj H] [ComonObj K] (f : H ⟶ K) [IsComonHom f]
    (n : ℕ) : iteratedComul H n ≫ tensorPowerMap f n = f ≫ iteratedComul K n := by
  induction n with
  | zero =>
    change ε ≫ 𝟙 _ = f ≫ ε
    rw [Category.comp_id, IsComonHom.hom_counit]
  | succ n ih =>
    change (Δ ≫ iteratedComul H n ▷ H) ≫ (tensorPowerMap f n ⊗ₘ f) =
      f ≫ Δ ≫ iteratedComul K n ▷ K
    rw [IsComonHom.hom_comul_assoc, Category.assoc, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, Category.id_comp, Category.comp_id]

end General

section Coalgebras

variable {R : Type u} [CommRing R] (X : CoalgCat.{u} R)

/-- With no output the map forgets: in the category of modules over a commutative ring, for the
comonoid object of a coalgebra with a nonzero element of counit zero, it is not injective. -/
theorem iteratedComul_zero_not_injective (x : X) (hx : x ≠ 0)
    (h : Coalgebra.counit (R := R) x = 0) :
    ¬ Function.Injective (iteratedComul (ModuleCat.of R X) 0).hom := fun hinj =>
  hx (hinj (h.trans (map_zero (iteratedComul (ModuleCat.of R X) 0).hom).symm))

end Coalgebras

section Modules

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] [Coalgebra R A]

/-- A coalgebra `A` over a commutative ring `R` as a comonoid object of the category of
`R`-modules, with Mathlib's comonoid structure: the comultiplication and the counit of `A`. -/
noncomputable abbrev comonObjOfCoalgebra : ComonObj (ModuleCat.of R A) :=
  CoalgCat.instComonObjModuleCatOfCarrier (CoalgCat.of R A)

attribute [local instance] comonObjOfCoalgebra

variable {R A}

/-- For a coalgebra over a commutative ring, `Δ^[0]` is its counit. -/
theorem iteratedComul_zero_apply (x : A) :
    (iteratedComul (ModuleCat.of R A) 0).hom x = Coalgebra.counit (R := R) x := rfl

/-- There `Δ^[1]` sends `x` to `1 ⊗ x` in `R ⊗ A`. -/
theorem iteratedComul_one_apply (x : A) :
    (iteratedComul (ModuleCat.of R A) 1).hom x = (1 : R) ⊗ₜ[R] x :=
  congrArg (fun f => f.hom x) (ComonObj.counit_comul (ModuleCat.of R A))

/-- There `Δ^[2]` is the comultiplication of the coalgebra followed by `a ⊗ b ↦ (1 ⊗ a) ⊗ b`. -/
theorem iteratedComul_two_apply (x : A) :
    (iteratedComul (ModuleCat.of R A) 2).hom x =
      ((TensorProduct.lid R A).symm.toLinearMap.rTensor A) (Coalgebra.comul (R := R) x) := by
  change (Δ[ModuleCat.of R A] ≫ (Δ[ModuleCat.of R A] ≫ ε[ModuleCat.of R A] ▷ _) ▷ _).hom x = _
  rw [ComonObj.counit_comul]
  rfl

/-- The `n`-fold tensor power `x ⊗ ⋯ ⊗ x` of an element, bracketed like the tensor power. -/
def tmulPower (x : A) : ∀ n : ℕ, ((tensorPower (ModuleCat.of R A) n : ModuleCat.{u} R) : Type u)
  | 0 => (1 : R)
  | n + 1 => tmulPower x n ⊗ₜ[R] x

/-- On a group-like element `g` the iterated comultiplication is `g ⊗ ⋯ ⊗ g`. -/
theorem iteratedComul_apply_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem R g) (n : ℕ) :
    (iteratedComul (ModuleCat.of R A) n).hom g = tmulPower (R := R) g n := by
  induction n with
  | zero => exact hg.counit_eq_one
  | succ n ih =>
    change (iteratedComul (ModuleCat.of R A) n ▷ ModuleCat.of R A).hom (Coalgebra.comul (R := R) g) =
      tmulPower (R := R) g n ⊗ₜ[R] g
    rw [hg.comul_eq_tmul_self, ModuleCat.MonoidalCategory.whiskerRight_apply, ih]

/-- In the rational group algebra of the cyclic group of order three, a Hopf algebra, the iterated
comultiplication with three outputs sends a group element `g` to `g ⊗ g ⊗ g`. -/
theorem iteratedComul_three_groupAlgebra (g : Multiplicative (ZMod 3)) :
    (iteratedComul (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))) 3).hom
        (MonoidAlgebra.of ℚ _ g) =
      (((1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ _ g) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ _ g) ⊗ₜ[ℚ]
        MonoidAlgebra.of ℚ _ g :=
  iteratedComul_apply_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of g) 3

/-- The iterated comultiplication is linear, so it is not the map `x ↦ x ⊗ ⋯ ⊗ x`: for the ground
field `ℚ` as a coalgebra over itself, `Δ^[2] 2 = (1 ⊗ 1) ⊗ 2`, which is not `(1 ⊗ 2) ⊗ 2`. -/
theorem iteratedComul_two_ne_tmul :
    (iteratedComul (ModuleCat.of ℚ ℚ) 2).hom (2 : ℚ) ≠ ((1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)) ⊗ₜ[ℚ] (2 : ℚ) := by
  rw [iteratedComul_two_apply]
  intro h
  have h' := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ (LinearMap.mul' ℚ ℚ).rTensor ℚ) h
  norm_num [Coalgebra.comul] at h'

/-- The second tensor power of the group algebra of a group of order three has dimension nine. -/
theorem finrank_tensorPower_two :
    Module.finrank ℚ
      (tensorPower (ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))) 2 : ModuleCat ℚ) =
        9 := by
  change Module.finrank ℚ (TensorProduct ℚ (TensorProduct ℚ ℚ
    (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))) (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))) = 9
  have h3 : Module.finrank ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) = 3 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 3)) ℚ)]
    rfl
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_self, h3]

end Modules

end IteratedComulSanity
