/-
The half-braidings of central algebras that are regular as modules over their target.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.RightRegular

/-!
# The half-braidings of right regular central algebras

`PrTensor.CentralAlg.IsRightRegular` asks that `b ↦ F (𝟙 ⊠ b)` is an equivalence of `B` with the
tensor category `C`, and does not look at the half-braidings of the objects `F (𝟙 ⊠ b)`. They are
given by the braiding of `B`, as the central functor `F` is braided.

## Main results

* `Checks.RightRegularBraiding.exists_iso_of_forget`: a braided functor to a Drinfeld centre whose
  objects are, up to isomorphism, all objects of the tensor category, is determined by its
  tensor functor to this category.
* `Checks.RightRegularBraiding.μ_comp_map_right`: the half-braiding of `F (𝟙 ⊠ b)` with
  `F (𝟙 ⊠ b')` is the image of the reversed braiding of `B`.
* `Checks.RightRegularBraiding.exists_right_iso`: so there is only one choice of half-braidings for
  a right regular central algebra.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal PrTensor

universe u

namespace Checks.RightRegularBraiding

section

variable {E : Type*} [Category* E] [MonoidalCategory E]

/-- Two crossings which come from morphisms `t` and `t'` agree when these do. -/
theorem crossing_square {x x' y y' p p' q q' : E} {a : x ⟶ x'} {b : y ⟶ y'} {c : x ⊗ y ⟶ y ⊗ x}
    {c' : x' ⊗ y ⟶ y ⊗ x'} {c'' : x' ⊗ y' ⟶ y' ⊗ x'} {m : x ⊗ y ⟶ p} {m' : x' ⊗ y' ⟶ p'}
    {n : y ⊗ x ⟶ q} {n' : y' ⊗ x' ⟶ q'} {t : p ⟶ q} {t' : p' ⟶ q'} {f : p ⟶ p'} {g : q ⟶ q'}
    [IsIso b] [IsIso n'] (h₁ : m ≫ t = c ≫ n) (h₂ : m' ≫ t' = c'' ≫ n')
    (h₃ : x' ◁ b ≫ c'' = c' ≫ b ▷ x') (h₄ : m ≫ f = (a ⊗ₘ b) ≫ m')
    (h₅ : n ≫ g = (b ⊗ₘ a) ≫ n') (h₆ : t ≫ g = f ≫ t') : a ▷ y ≫ c' = c ≫ y ◁ a := by
  rw [← cancel_mono (b ▷ x'), ← cancel_mono n', Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← reassoc_of% h₃, ← h₂, ← tensorHom_def_assoc, ← reassoc_of% h₄, ← h₆,
    reassoc_of% h₁, h₅, tensorHom_def', Category.assoc]

/-- Two crossings agree at an object when they do at an isomorphic one. -/
theorem crossing_congr {x x' y z : E} {a : x ⟶ x'} {b : y ⟶ z} {c : x ⊗ y ⟶ y ⊗ x}
    {c' : x' ⊗ y ⟶ y ⊗ x'} {d : x ⊗ z ⟶ z ⊗ x} {d' : x' ⊗ z ⟶ z ⊗ x'} [IsIso b]
    (h : a ▷ y ≫ c' = c ≫ y ◁ a) (h₁ : x ◁ b ≫ d = c ≫ b ▷ x)
    (h₂ : x' ◁ b ≫ d' = c' ≫ b ▷ x') : a ▷ z ≫ d' = d ≫ z ◁ a := by
  rw [← cancel_epi (x ◁ b), reassoc_of% h₁, whisker_exchange_assoc, h₂, reassoc_of% h,
    whisker_exchange]

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]

/-- The half-braiding of an object of the image of a braided functor with another one is the image
of the braiding. -/
theorem μ_comp_map_braiding (F : D ⥤ Center E) [F.Braided] (X Y : D) :
    μ (F ⋙ Center.forget E) X Y ≫ (F ⋙ Center.forget E).map (β_ X Y).hom =
      ((F.obj X).2.β ((F ⋙ Center.forget E).obj Y)).hom ≫ μ (F ⋙ Center.forget E) Y X := by
  have h (X Y : D) : μ (F ⋙ Center.forget E) X Y = (μ F X Y).f := Category.id_comp _
  rw [h, h]
  exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := F) X Y)

/-- A braided functor to a Drinfeld centre which reaches all objects of the tensor category is
determined by its tensor functor: an isomorphism of the tensor functors respects the
half-braidings. -/
theorem exists_iso_of_forget (F F' : D ⥤ Center E) [F.Braided] [F'.Braided]
    [(F ⋙ Center.forget E).EssSurj] (i : F ⋙ Center.forget E ≅ F' ⋙ Center.forget E)
    [NatTrans.IsMonoidal i.hom] :
    ∃ j : F ≅ F', ∀ X, (j.hom.app X).f = i.hom.app X := by
  have h (X : D) (U : E) : i.hom.app X ▷ U ≫ ((F'.obj X).2.β U).hom =
      ((F.obj X).2.β U).hom ≫ U ◁ i.hom.app X :=
    crossing_congr (crossing_square (μ_comp_map_braiding F X _) (μ_comp_map_braiding F' X _)
        ((F'.obj X).2.naturality _) (NatTrans.IsMonoidal.tensor _ _)
        (NatTrans.IsMonoidal.tensor _ _) (i.hom.naturality _))
      ((F.obj X).2.naturality ((F ⋙ Center.forget E).objObjPreimageIso U).hom)
      ((F'.obj X).2.naturality _)
  have (X : D) : IsIso (Center.Hom.f (X := F.obj X) (Y := F'.obj X) ⟨i.hom.app X, h X⟩) :=
    inferInstanceAs (IsIso (i.hom.app X))
  exact ⟨NatIso.ofComponents (fun X => Center.isoMk ⟨i.hom.app X, h X⟩) fun f =>
    Center.ext _ _ (i.hom.naturality f), fun X => rfl⟩

end

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The restriction of the central functor of an `A`–`B`-central algebra to `B` is braided, for the
reversed braiding of `B`. -/
@[instance_reducible]
noncomputable def rightBraided (C : CentralAlg A B) : C.right.Braided where
  braided := PrTensorLemmas.braided_sectR C.isProdBraided

/-- The half-braiding of `F (𝟙 ⊠ b)` with `F (𝟙 ⊠ b')` is the image of the reversed braiding. -/
theorem μ_comp_map_right (C : CentralAlg A B) (b b' : B.bop.carrier) :
    μ (C.right ⋙ Center.forget C.carrier) b b' ≫
        (C.right ⋙ Center.forget C.carrier).map (β_ b b').hom =
      ((C.right.obj b).2.β ((C.right ⋙ Center.forget C.carrier).obj b')).hom ≫
        μ (C.right ⋙ Center.forget C.carrier) b' b :=
  let := rightBraided C
  μ_comp_map_braiding C.right b b'

/-- **The half-braidings of a right regular central algebra are fixed.** A braided functor from `B`,
with the reversed braiding, to the Drinfeld centre of `C` with the same tensor functor to `C`, up to
an isomorphism, has the same half-braidings, and the isomorphism is one of central functors. -/
theorem exists_right_iso (C : CentralAlg A B) (hC : C.IsRightRegular)
    (F : B.bop.carrier ⥤ Center C.carrier) [F.Braided]
    (i : C.right ⋙ Center.forget C.carrier ≅ F ⋙ Center.forget C.carrier)
    [NatTrans.IsMonoidal i.hom] : ∃ j : C.right ≅ F, ∀ b, (j.hom.app b).f = i.hom.app b := by
  let := rightBraided C
  have : (C.right ⋙ Center.forget C.carrier).IsEquivalence := hC
  exact exists_iso_of_forget C.right F i

end Checks.RightRegularBraiding
