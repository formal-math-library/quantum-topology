import Canon.InfinityCat.ExchangeEquivalence
import Canon.InfinityCat.ExchangeMap.Sanity
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Set.Image

/-!
# Tests of squares with invertible exchange map

Between nerves of categories a square has an invertible exchange map exactly when its mate is a
natural isomorphism, for any adjunctions.  So a square of identity functors has one exactly when
it commutes up to isomorphism, and the square of the projection of `{false < true}` to the point
has none although it commutes.  The condition is the base change property.  For squares of maps of
sets, with direct images as left adjoints of inverse images, it holds exactly when every compatible
pair comes from the upper left corner, as in a cartesian square.
-/

namespace InfinityCat.ExchangeEquivalenceSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat.AdjunctionSanity (ofAdjunction)
open InfinityCat.ExchangeMapSanity (toPoint top toPointAdjunction)

universe v u

/-- As exchange maps are unique up to homotopy, every exchange map of a square with invertible
exchange map is invertible. -/
theorem isInvertibleTransformation_of_isExchangeEquivalence {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'} {adj : Adjunction F G} {adj' : Adjunction F' G'}
    {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj}
    (h : IsExchangeEquivalence adj adj' a b α) {d : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (hd : IsExchangeMap adj adj' a b α d) : IsInvertibleTransformation d :=
  h.elim fun _ hd' =>
    (Adjunction.isInvertibleTransformation_iff_of_isExchangeMap hd'.1 hd).1 hd'.2

variable {C D C' D' : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} C'] [Category.{v} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'}

/-- Between nerves the exchange map is invertible exactly when the mate is a natural
isomorphism. -/
theorem isExchangeEquivalence_iff (adj : F ⊣ G) (adj' : F' ⊣ G') (a : C ⥤ C') (b : D ⥤ D')
    (α : a ⋙ F' ⟶ F ⋙ b) :
    IsExchangeEquivalence (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a)
        (nerveQCatMap b) (nerveHomotopy α) ↔
      ∀ M, IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α)).natTrans.app M) := by
  constructor
  · rintro ⟨d, hd, hinv⟩
    rw [ExchangeMapSanity.eq_mateEquiv_of_isExchangeMap adj adj' a b α hd] at hinv
    exact (isInvertibleTransformation_nerveHomotopy_iff _).1 hinv
  · intro h
    exact ⟨_, ExchangeMapSanity.isExchangeMap_mateEquiv adj adj' a b α,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 h⟩

/-- A square between identity functors has an invertible exchange map exactly when it commutes up
to isomorphism. -/
theorem isExchangeEquivalence_id_iff (a b : C ⥤ C') (α : a ⟶ b) :
    IsExchangeEquivalence (ofAdjunction (Adjunction.id (C := C)))
        (ofAdjunction (Adjunction.id (C := C'))) (nerveQCatMap a) (nerveQCatMap b)
        (nerveHomotopy (show a ⋙ 𝟭 C' ⟶ 𝟭 C ⋙ b from α)) ↔ ∀ M, IsIso (α.app M) := by
  rw [isExchangeEquivalence_iff]
  refine forall_congr' fun M => ?_
  simp [mateEquiv]

/-- An identity square between identity functors has an invertible exchange map. -/
theorem isExchangeEquivalence_id (a : C ⥤ C') :
    IsExchangeEquivalence (ofAdjunction (Adjunction.id (C := C)))
      (ofAdjunction (Adjunction.id (C := C'))) (nerveQCatMap a) (nerveQCatMap a)
      (nerveHomotopy (show a ⋙ 𝟭 C' ⟶ 𝟭 C ⋙ a from 𝟙 a)) :=
  (isExchangeEquivalence_id_iff a a (𝟙 a)).2 fun _ => inferInstance

/-- The commutative square of the projection of `{false < true}` to the point has no invertible
exchange map: it is not right adjointable. -/
theorem not_isExchangeEquivalence_toPoint :
    ¬ IsExchangeEquivalence (ofAdjunction (Adjunction.id (C := Bool)))
      (ofAdjunction toPointAdjunction) (nerveQCatMap (𝟭 Bool)) (nerveQCatMap toPoint)
      (nerveHomotopy (show 𝟭 Bool ⋙ toPoint ⟶ 𝟭 Bool ⋙ toPoint from 𝟙 _)) :=
  fun ⟨_, hd, hinv⟩ => ExchangeMapSanity.not_isInvertibleTransformation_exchange hd hinv

/-- Commuting up to equivalence does not make the exchange map of a square invertible. -/
theorem not_forall_isExchangeEquivalence :
    ¬ ∀ (C D C' D' : SSet.QCat.{0}) (F : C ⟶ D) (G : D ⟶ C) (F' : C' ⟶ D') (G' : D' ⟶ C')
      (adj : Adjunction F G) (adj' : Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
      (α : C.obj ⊗ Δ[1] ⟶ D'.obj), ι₀ ≫ α = (a ≫ F').hom → ι₁ ≫ α = (F ≫ b).hom →
      IsInvertibleTransformation α → IsExchangeEquivalence adj adj' a b α :=
  fun h => not_isExchangeEquivalence_toPoint (h _ _ _ _ _ _ _ _ _ _ _ _ _
    (ι₀_nerveHomotopy (show 𝟭 Bool ⋙ toPoint ⟶ 𝟭 Bool ⋙ toPoint from 𝟙 _))
    (ι₁_nerveHomotopy (show 𝟭 Bool ⋙ toPoint ⟶ 𝟭 Bool ⋙ toPoint from 𝟙 _))
    ((isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance))

/-- For all choices of adjunctions the exchange map of the projection of `{false < true}` to the
point is not invertible: at `false` it is the inequality to the greatest element. -/
theorem not_isExchangeEquivalence_const
    (A : Adjunction (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool)))
    (A' : Adjunction (nerveQCatMap ((Functor.const Bool).obj PUnit.unit.{1}))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj true))) :
    ¬ IsExchangeEquivalence A A' (nerveQCatMap (𝟭 Bool))
      (nerveQCatMap ((Functor.const Bool).obj PUnit.unit.{1}))
      (nerveHomotopy (𝟙 (𝟭 Bool ⋙ (Functor.const Bool).obj PUnit.unit.{1}))) := by
  rintro ⟨d, ⟨-, -, d₀, d₁, -⟩, hi⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : 𝟭 Bool ⋙ 𝟭 Bool ⟶
      (Functor.const Bool).obj PUnit.unit.{1} ⋙ (Functor.const PUnit.{1}).obj true,
      d = nerveHomotopy δ :=
    ⟨_, eq_nerveHomotopy (F := 𝟭 Bool ⋙ 𝟭 Bool)
      (F' := (Functor.const Bool).obj PUnit.unit.{1} ⋙ (Functor.const PUnit.{1}).obj true) d d₀ d₁⟩
  have := (isInvertibleTransformation_nerveHomotopy_iff δ).1 hi false
  exact absurd (leOfHom (inv (δ.app false))) (by decide : ¬ ((true : Bool) ≤ false))

/-- For the inclusion of the least element of `{false < true}` the exchange map is invertible,
although the transformation filling the square is not. -/
theorem exists_isExchangeEquivalence_bottom :
    ∃ (A : Adjunction (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool)))
      (A' : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj false))
        (nerveQCatMap ((Functor.const Bool).obj PUnit.unit)))
      (α : (Functor.const Bool).obj PUnit.unit.{1} ⋙ (Functor.const PUnit.{1}).obj false ⟶
        𝟭 Bool ⋙ 𝟭 Bool),
      IsExchangeEquivalence A A' (nerveQCatMap ((Functor.const Bool).obj PUnit.unit.{1}))
          (nerveQCatMap (𝟭 Bool)) (nerveHomotopy α) ∧
        ¬ IsInvertibleTransformation (nerveHomotopy α) := by
  refine ⟨ofAdjunction Adjunction.id, ofAdjunction ExchangeMapSanity.bottomAdjunction,
    ExchangeMapSanity.bottomAdjunction.counit, ?_, ?_⟩
  · exact (isExchangeEquivalence_iff _ _ _ _ _).2 fun M =>
      ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · rw [isInvertibleTransformation_nerveHomotopy_iff]
    intro h
    have := h true
    exact absurd (leOfHom (inv (ExchangeMapSanity.bottomAdjunction.counit.app true)))
      (by decide : ¬ ((true : Bool) ≤ false))

/-- The endomorphism of the identity functor of the one-object category of the natural numbers
with component `1`. -/
def shift : 𝟭 (SingleObj (Multiplicative ℕ)) ⟶ 𝟭 (SingleObj (Multiplicative ℕ)) where
  app _ := Multiplicative.ofAdd 1
  naturality _ _ f := mul_comm (Multiplicative.ofAdd 1) (f : Multiplicative ℕ)

/-- An equivalence of the composites through the right adjoints does not make the exchange map
invertible: the exchange map can be another transformation of them, as for the successor on the
one-object category of the natural numbers. -/
theorem not_forall_isExchangeEquivalence_of_areNaturallyEquivalent :
    ¬ ∀ (C D C' D' : SSet.QCat.{0}) (F : C ⟶ D) (G : D ⟶ C) (F' : C' ⟶ D') (G' : D' ⟶ C')
      (adj : Adjunction F G) (adj' : Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
      (α : C.obj ⊗ Δ[1] ⟶ D'.obj), ι₀ ≫ α = (a ≫ F').hom → ι₁ ≫ α = (F ≫ b).hom →
      AreNaturallyEquivalent (G ≫ a).hom (b ≫ G').hom →
        IsExchangeEquivalence adj adj' a b α := by
  intro h
  have := (isExchangeEquivalence_id_iff (C := SingleObj (Multiplicative ℕ)) _ _ shift).1
    (h _ _ _ _ _ _ _ _ _ _ _ _ _ (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
      ⟨nerveHomotopy (𝟙 (𝟭 (SingleObj (Multiplicative ℕ)) ⋙ 𝟭 (SingleObj (Multiplicative ℕ)))),
        ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
        (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩)
    (SingleObj.star _)
  obtain ⟨⟨g, hg, -⟩⟩ := this
  let n : Multiplicative ℕ := g
  have hn : n * Multiplicative.ofAdd 1 = 1 := hg
  have e : n.toAdd + 1 = 0 := congrArg Multiplicative.toAdd hn
  omega

/-- Base change for subsets: for a commutative square of maps of sets, direct images have an
invertible exchange map with inverse images exactly when every compatible pair comes from the
upper left corner, as it does in a cartesian square. -/
theorem isExchangeEquivalence_image_preimage_iff {X₁ X₂ Y₁ Y₂ : Type u} (f₁ : X₁ → Y₁)
    (f₂ : X₂ → Y₂) (g : X₁ → X₂) (g' : Y₁ → Y₂) (h : ∀ x, f₂ (g x) = g' (f₁ x)) :
    IsExchangeEquivalence (ofAdjunction (Set.image_preimage (f := f₁)).adjunction)
        (ofAdjunction (Set.image_preimage (f := f₂)).adjunction)
        (nerveQCatMap (Set.image_preimage (f := g)).monotone_l.functor)
        (nerveQCatMap (Set.image_preimage (f := g')).monotone_l.functor)
        (nerveHomotopy
          (show (Set.image_preimage (f := g)).monotone_l.functor ⋙
              (Set.image_preimage (f := f₂)).monotone_l.functor ⟶
            (Set.image_preimage (f := f₁)).monotone_l.functor ⋙
              (Set.image_preimage (f := g')).monotone_l.functor from
            { app := fun M => homOfLE (by
                rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                exact ⟨_, ⟨x, hx, rfl⟩, (h x).symm⟩) })) ↔
      ∀ y x', f₂ x' = g' y → ∃ x, g x = x' ∧ f₁ x = y := by
  rw [isExchangeEquivalence_iff]
  constructor
  · intro H y x' e
    have le : f₂ ⁻¹' (g' '' {y}) ≤ g '' (f₁ ⁻¹' {y}) :=
      leOfHom (@inv (Set X₂) _ _ _ _ (H ({y} : Set Y₁)))
    obtain ⟨x, hx, rfl⟩ := le (show x' ∈ f₂ ⁻¹' (g' '' {y}) from ⟨y, rfl, e.symm⟩)
    exact ⟨x, rfl, hx⟩
  · intro H M
    refine ⟨⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    intro x' hx'
    obtain ⟨y, hy, e⟩ := hx'
    obtain ⟨x, rfl, rfl⟩ := H y x' e.symm
    exact ⟨x, hy, rfl⟩

end InfinityCat.ExchangeEquivalenceSanity
