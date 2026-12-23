import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.ComplementaryLemmas.BraidedDelooping.Prefusion
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.AbelianCocycleCategory

/-!
# Tests for the delooping of a braided category

Composition and tensor product of 1-morphisms are both the tensor product of `B`, the unit is the
only object, and its endomorphisms are `B` again, with its own braiding and not the reversed one:
for the semion the generator braids with itself by `i`. Sliding one 1-morphism past another there
and back is the double braiding: nothing for a symmetric category, multiplication by `-1` for the
semion. For a braided fusion category the delooping is a prefusion 2-category. As a 2-category it is
the delooping of the monoidal category `B`.
-/

namespace HigherFusion.BraidedDeloopingSanity

universe w v u

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.AbelianCocycleCategory

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- There is one object, and it is the unit. -/
theorem obj_eq_unit (X : MonoidalSingleObj B) : X = (braidedDelooping B).tensorUnit.unit := rfl

/-- The tensor product of two 1-morphisms is their tensor product in `B`. -/
theorem tensorHom_eq {X X' Y Y' : MonoidalSingleObj B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((braidedDelooping B).tensor.map ((f, g) : (X, Y) ⟶ (X', Y')) : B) = (f : B) ⊗ (g : B) :=
  rfl

/-- The tensor product of two 2-morphisms is their tensor product in `B`. -/
theorem tensor₂_eq {X X' Y Y' : MonoidalSingleObj B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (((braidedDelooping B).tensor.map₂
        ((η, θ) : ((f, g) : (X, Y) ⟶ (X', Y')) ⟶ (f', g'))) : (f : B) ⊗ g ⟶ (f' : B) ⊗ g') =
      (η : (f : B) ⟶ f') ⊗ₘ (θ : (g : B) ⟶ g') :=
  rfl

/-- The comparison of a pair of identities is the unit constraint of `B`. -/
theorem tensorIdIso_eq (X Y : MonoidalSingleObj B) :
    (((braidedDelooping B).tensorIdIso X Y).hom : (𝟙_ B) ⊗ 𝟙_ B ⟶ 𝟙_ B) = (λ_ (𝟙_ B)).hom :=
  rfl

/-- The associativity comparison at 1-morphisms is the associator of `B`, up to units. -/
theorem assocNat_eq {X X' Y Y' Z Z' : MonoidalSingleObj B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    (((braidedDelooping B).assocNat f g h).hom :
        (((f : B) ⊗ g) ⊗ h) ⊗ 𝟙_ B ⟶ 𝟙_ B ⊗ ((f : B) ⊗ ((g : B) ⊗ h))) =
      (ρ_ _).hom ≫ (α_ (f : B) g h).hom ≫ (λ_ _).inv :=
  rfl

/-- The left unit comparison at a 1-morphism is the left unitor of `B`, up to units. -/
theorem lNat_eq {X X' : MonoidalSingleObj B} (f : X ⟶ X') :
    (((braidedDelooping B).tensorUnit.lNat f).hom :
        (𝟙_ B ⊗ (f : B)) ⊗ 𝟙_ B ⟶ 𝟙_ B ⊗ (f : B)) =
      (ρ_ _).hom ≫ (λ_ (f : B)).hom ≫ (λ_ _).inv :=
  rfl

/-- The right unit comparison at a 1-morphism is the right unitor of `B`, up to units. -/
theorem rNat_eq {X X' : MonoidalSingleObj B} (f : X ⟶ X') :
    (((braidedDelooping B).tensorUnit.rNat f).hom :
        ((f : B) ⊗ 𝟙_ B) ⊗ 𝟙_ B ⟶ 𝟙_ B ⊗ (f : B)) =
      (ρ_ _).hom ≫ (ρ_ (f : B)).hom ≫ (λ_ _).inv :=
  rfl

section Slide

variable {X X' Y Y' : MonoidalSingleObj B}

/-- The first factor, then the second: the tensor product of the two. -/
noncomputable abbrev firstThenSecond (f : X ⟶ X') (g : Y ⟶ Y') :=
  Bicategory.tensorator (braidedDelooping B).tensor f (𝟙 X') (𝟙 Y) g ≪≫
    (braidedDelooping B).tensorHomIso (Bicategory.rightUnitor f) (Bicategory.leftUnitor g)

/-- The second factor, then the first: the tensor product of the two. -/
noncomputable abbrev secondThenFirst (f : X ⟶ X') (g : Y ⟶ Y') :=
  Bicategory.tensorator (braidedDelooping B).tensor (𝟙 X) f g (𝟙 Y') ≪≫
    (braidedDelooping B).tensorHomIso (Bicategory.leftUnitor f) (Bicategory.rightUnitor g)

/-- Sliding the second factor past the first, from `g` followed by `f` to `f` followed by `g`, is the
braiding of `g` and `f`. -/
theorem slide_eq_braiding (f : X ⟶ X') (g : Y ⟶ Y') :
    ((secondThenFirst f g).hom ≫ (firstThenSecond f g).inv :
        (𝟙_ B ⊗ (g : B)) ⊗ ((f : B) ⊗ 𝟙_ B) ⟶ ((f : B) ⊗ 𝟙_ B) ⊗ (𝟙_ B ⊗ (g : B))) =
      ((λ_ (g : B)).hom ⊗ₘ (ρ_ (f : B)).hom) ≫ (β_ (g : B) (f : B)).hom ≫
        ((ρ_ (f : B)).inv ⊗ₘ (λ_ (g : B)).inv) := by
  let : BraidedCategory B := reverseBraiding B
  change ((tensorδ (𝟙_ B) (f : B) g (𝟙_ B) ≫ ((λ_ (f : B)).hom ⊗ₘ (ρ_ (g : B)).hom)) ≫
    (((ρ_ (f : B)).inv ⊗ₘ (λ_ (g : B)).inv) ≫ tensorμ (f : B) (𝟙_ B) (𝟙_ B) g)) =
      ((λ_ (g : B)).hom ⊗ₘ (ρ_ (f : B)).hom) ≫ (β_ (f : B) (g : B)).inv ≫
        ((ρ_ (f : B)).inv ⊗ₘ (λ_ (g : B)).inv)
  simp only [tensorμ, tensorδ, (braiding_unit_unit B).1]
  monoidal

/-- Sliding as a morphism of `B`. -/
noncomputable abbrev slide (f : X ⟶ X') (g : Y ⟶ Y') :
    (𝟙_ B ⊗ (g : B)) ⊗ ((f : B) ⊗ 𝟙_ B) ⟶ ((f : B) ⊗ 𝟙_ B) ⊗ (𝟙_ B ⊗ (g : B)) :=
  (secondThenFirst f g).hom ≫ (firstThenSecond f g).inv

/-- Exchanging which factor is written first. -/
abbrev relabel (f g : B) : (f ⊗ 𝟙_ B) ⊗ (𝟙_ B ⊗ g) ⟶ (𝟙_ B ⊗ f) ⊗ (g ⊗ 𝟙_ B) :=
  ((ρ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((λ_ g).hom ≫ (ρ_ g).inv)

/-- Two slides compose to two braidings. -/
theorem slides_compose (x y : B) :
    (((λ_ y).hom ⊗ₘ (ρ_ x).hom) ≫ (β_ y x).hom ≫ ((ρ_ x).inv ⊗ₘ (λ_ y).inv)) ≫ relabel x y ≫
        (((λ_ x).hom ⊗ₘ (ρ_ y).hom) ≫ (β_ x y).hom ≫ ((ρ_ y).inv ⊗ₘ (λ_ x).inv)) =
      ((λ_ y).hom ⊗ₘ (ρ_ x).hom) ≫ ((β_ y x).hom ≫ (β_ x y).hom) ≫
        ((ρ_ y).inv ⊗ₘ (λ_ x).inv) := by
  have m : ((ρ_ x).inv ⊗ₘ (λ_ y).inv) ≫ relabel x y ≫ ((λ_ x).hom ⊗ₘ (ρ_ y).hom) = 𝟙 _ := by
    rw [relabel, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.id_tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% m]

/-- Sliding `g` past `f` and then `f` past `g` is the double braiding of the two. -/
theorem slide_twice (f : X ⟶ X') (g : Y ⟶ Y') :
    slide f g ≫ relabel (f : B) (g : B) ≫ slide g f =
      ((λ_ (g : B)).hom ⊗ₘ (ρ_ (f : B)).hom) ≫ ((β_ (g : B) f).hom ≫ (β_ (f : B) g).hom) ≫
        ((ρ_ (g : B)).inv ⊗ₘ (λ_ (f : B)).inv) := by
  exact (congrArg₂ (fun a b => a ≫ relabel (f : B) (g : B) ≫ b) (slide_eq_braiding f g)
    (slide_eq_braiding g f)).trans (slides_compose _ _)

/-- Two braidings cancel in a symmetric category. -/
theorem slides_of_symmetric {S : Type u} [Category.{v} S] [MonoidalCategory S]
    [SymmetricCategory S] (x y : S) :
    ((λ_ y).hom ⊗ₘ (ρ_ x).hom) ≫ ((β_ y x).hom ≫ (β_ x y).hom) ≫ ((ρ_ y).inv ⊗ₘ (λ_ x).inv) =
      ((λ_ y).hom ≫ (ρ_ y).inv) ⊗ₘ ((ρ_ x).hom ≫ (λ_ x).inv) := by
  simp [SymmetricCategory.symmetry, MonoidalCategory.tensorHom_comp_tensorHom]

/-- For a symmetric category sliding there and back does nothing. -/
theorem slide_twice_symmetric {S : Type u} [Category.{v} S] [MonoidalCategory S]
    [SymmetricCategory S] {X X' Y Y' : MonoidalSingleObj S} (f : X ⟶ X') (g : Y ⟶ Y') :
    slide f g ≫ relabel (f : S) (g : S) ≫ slide g f =
      ((λ_ (g : S)).hom ≫ (ρ_ (g : S)).inv) ⊗ₘ ((ρ_ (f : S)).hom ≫ (λ_ (f : S)).inv) := by
  exact (slide_twice f g).trans (slides_of_symmetric _ _)

end Slide

/-- The endomorphisms of the unit are `B` again, with its braiding: the braiding of `f` and `g` there
is that of `B`. -/
theorem endUnit_braiding (f g : EndMonoidal (braidedDelooping B).tensorUnit.unit) :
    (((Supplements.endUnitBraided (braidedDelooping B)).braiding f g).hom :
        (f : B) ⊗ g ⟶ (g : B) ⊗ f) = (β_ (f : B) (g : B)).hom :=
  let : BraidedCategory B := reverseBraiding B
  congrArg Iso.inv (Iso.ext (endSwap_deloop (B := B) _ g f))

section Semion

/-- The 1-morphism given by the generator of the semion. -/
noncomputable abbrev gen :
    MonoidalSingleObj.star (AbelianCocycleCategory ℂ VecG.semion) ⟶
      MonoidalSingleObj.star (AbelianCocycleCategory ℂ VecG.semion) :=
  delta VecG.semion VecG.genTwo

/-- The generator of the semion braids with itself by `i`. -/
theorem braiding_gen :
    (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom =
      Complex.I • 𝟙 _ := by
  have h : (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom =
      (VecG.semion.1.2 VecG.genTwo VecG.genTwo : ℂ) • 𝟙 _ :=
    VecG.braiding_single_self VecG.semion VecG.genTwo
  rwa [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h

/-- In the delooping of the semion, sliding the generator past itself is multiplication by `i`,
up to units. -/
theorem slide_semion :
    ((secondThenFirst gen gen).hom ≫ (firstThenSecond gen gen).inv :
        (𝟙_ _ ⊗ delta VecG.semion VecG.genTwo) ⊗ (delta VecG.semion VecG.genTwo ⊗ 𝟙_ _) ⟶
          (delta VecG.semion VecG.genTwo ⊗ 𝟙_ _) ⊗ (𝟙_ _ ⊗ delta VecG.semion VecG.genTwo)) =
      Complex.I • (((λ_ (delta VecG.semion VecG.genTwo)).hom ⊗ₘ
          (ρ_ (delta VecG.semion VecG.genTwo)).hom) ≫
        ((ρ_ (delta VecG.semion VecG.genTwo)).inv ⊗ₘ
          (λ_ (delta VecG.semion VecG.genTwo)).inv)) := by
  refine (slide_eq_braiding gen gen).trans ?_
  change ((λ_ (delta VecG.semion VecG.genTwo)).hom ⊗ₘ (ρ_ (delta VecG.semion VecG.genTwo)).hom) ≫
      (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom ≫
      ((ρ_ (delta VecG.semion VecG.genTwo)).inv ⊗ₘ (λ_ (delta VecG.semion VecG.genTwo)).inv) = _
  rw [braiding_gen, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

/-- In the delooping of the semion, sliding the generator there and back is multiplication by
`-1`, so not the identity: the monoidal structure remembers that the semion is not symmetric. -/
theorem slide_twice_semion :
    slide gen gen ≫ relabel (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo) ≫
        slide gen gen ≠
      ((λ_ (delta VecG.semion VecG.genTwo)).hom ≫ (ρ_ (delta VecG.semion VecG.genTwo)).inv) ⊗ₘ
        ((ρ_ (delta VecG.semion VecG.genTwo)).hom ≫ (λ_ (delta VecG.semion VecG.genTwo)).inv) := by
  intro h
  set g := delta VecG.semion VecG.genTwo
  have h' : ((λ_ g).hom ⊗ₘ (ρ_ g).hom) ≫ ((β_ g g).hom ≫ (β_ g g).hom) ≫
      ((ρ_ g).inv ⊗ₘ (λ_ g).inv) =
      ((λ_ g).hom ⊗ₘ (ρ_ g).hom) ≫ 𝟙 (g ⊗ g) ≫ ((ρ_ g).inv ⊗ₘ (λ_ g).inv) :=
    ((slide_twice gen gen).symm.trans h).trans
      (by simp [g, MonoidalCategory.tensorHom_comp_tensorHom])
  rw [cancel_epi, cancel_mono, braiding_gen, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul] at h'
  have hg := VecG.isGroupOfSimples_single ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  have : Simple (g ⊗ g) := hg.simple_tensor (hg.simple VecG.genTwo) (hg.simple VecG.genTwo)
  have h3 := smul_id_injective_of_simple (g ⊗ g) (h'.trans (one_smul ℂ _).symm)
  simp at h3
  norm_num at h3

end Semion

/-- The underlying 2-category is biequivalent to `Bicategory.MonoidalDelooping B`, where `f` followed
by `g` is `g ⊗ f`. The biequivalence is the identity on 1-morphisms. -/
theorem exists_biequivalence_monoidalDelooping (B : Type u) [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] :
    ∃ F : Pseudofunctor (MonoidalSingleObj B) (Bicategory.MonoidalDelooping B),
      F.IsBiequivalence ∧ ∀ {X Y : MonoidalSingleObj B} (f : X ⟶ Y),
        (F.map f : Bᴹᵒᵖ) = MonoidalOpposite.mop (f : B) :=
  ComplementaryLemmas.BraidedDelooping.exists_isBiequivalence

section Fusion

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [BraidedCategory C]

/-- The delooping of a braided fusion category is a linear monoidal 2-category. -/
theorem isLinear_of_isFusion : (braidedDelooping C).IsLinear k :=
  ComplementaryLemmas.BraidedDelooping.isLinear k C IsLocallyFinite.finite_hom

/-- The underlying 2-category is finite presemisimple. -/
theorem isFinitePresemisimple_of_isFusion :
    haveI := (isLinear_of_isFusion k C).toLocallyLinear
    Bicategory.IsFinitePresemisimple k (MonoidalSingleObj C) :=
  haveI := (isLinear_of_isFusion k C).toLocallyLinear
  ComplementaryLemmas.BraidedDelooping.isFinitePresemisimple k C

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The unit is simple and every object is its own dual. -/
theorem simple_unit_and_dual :
    Simple (𝟙 (braidedDelooping C).tensorUnit.unit) ∧
      ∀ X, ∃ P : (braidedDelooping C).DualPair, P.left = X ∧ P.right = X :=
  ⟨IsFusion.simple_unit k C, ComplementaryLemmas.BraidedDelooping.exists_dualPair⟩

end Fusion

end HigherFusion.BraidedDeloopingSanity
