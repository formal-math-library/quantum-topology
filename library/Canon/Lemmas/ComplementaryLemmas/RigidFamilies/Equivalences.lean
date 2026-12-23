import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.Compatible
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Adjointable squares of equivalences

A square of infinity-categories whose horizontal functors are equivalences is right adjointable: the
right adjoints are the inverses.

## Main results

* `ComplementaryLemmas.isRightAdjointable_of_isEquivalence`: one square.
* `ComplementaryLemmas.isRightAdjointableAlong_of_isEquivalence`: a square of a coCartesian family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace ComplementaryLemmas

section Bicategory

variable {B : Type*} [Bicategory B] {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

open Bicategory

/-- The mate of an invertible transformation is invertible if one unit and one counit are. -/
theorem isIso_mateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) [IsIso adj₁.counit] [IsIso adj₂.unit]
    (α : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso α] : IsIso (mateEquiv adj₁ adj₂ α) := by
  rw [Bicategory.mateEquiv_apply, Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply]
  infer_instance

end Bicategory

attribute [local instance] TwoCells.homCategoryQCat

/-- An equivalence of quasicategories is part of an adjoint equivalence. -/
theorem exists_adjointEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D} (h : IsEquivalence F.hom) :
    ∃ (G : D ⟶ C) (adj : Bicategory.Adjunction F G),
      IsEquivalence G.hom ∧ IsIso adj.unit ∧ IsIso adj.counit := by
  obtain ⟨hC, hD, g, ⟨a, a₀, a₁, ha⟩, b, b₀, b₁, hb⟩ := id h
  let G : D ⟶ C := ObjectProperty.homMk g
  have i := TwoCells.isIso_twoCell (f := 𝟙 C) (g := F ≫ G) a a₀ a₁ ha
  have j := TwoCells.isIso_twoCell (f := G ≫ F) (g := 𝟙 D) b b₀ b₁ hb
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (@asIso _ _ _ _ _ i) (@asIso _ _ _ _ _ j)
  exact ⟨G, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩,
    ⟨hD, hC, F.hom, AreNaturallyEquivalent.symm ⟨b, b₀, b₁, hb⟩,
      AreNaturallyEquivalent.symm ⟨a, a₀, a₁, ha⟩⟩, e.unit.isIso_hom, e.counit.isIso_hom⟩

/-- A square whose horizontal functors are equivalences is right adjointable. -/
theorem isRightAdjointable_of_isEquivalence {C D C' D' : SSet.QCat.{u}} {G : C ⟶ D} {U : C ⟶ C'}
    {V : D ⟶ D'} {G' : C' ⟶ D'} (α : G ≫ V ≅ U ≫ G') (hG : IsEquivalence G.hom)
    (hG' : IsEquivalence G'.hom) : IsRightAdjointable α := by
  obtain ⟨H, adj, -, hu, hc⟩ := exists_adjointEquivalence hG
  obtain ⟨H', adj', -, hu', hc'⟩ := exists_adjointEquivalence hG'
  exact ⟨H, H', adj, adj', isIso_mateEquiv adj adj' α.inv⟩

/-- A commutative square of the base is right adjointable when the transports along its top and
bottom are equivalences. -/
theorem isRightAdjointableAlong_of_isEquivalence {P : Type u} [Category.{0} P] {X : SSet.{u}}
    {p : X ⟶ nerve P} [InnerFibration p] (hp : IsCoCartesianFibration p) {i j k l : P}
    {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}
    (w : top ≫ right = left ≫ bottom) (G : Transport p top) (hG : IsEquivalence G.functor.hom)
    (G' : Transport p bottom) (hG' : IsEquivalence G'.functor.hom) :
    IsRightAdjointableAlong p top left right bottom := by
  obtain ⟨U⟩ := Transport.exists_transport hp left
  obtain ⟨V⟩ := Transport.exists_transport hp right
  obtain ⟨α, hα⟩ := exists_isCompatibleTransformation hp w G U V G'
  exact ⟨G, U, V, G', α, hα, isRightAdjointable_of_isEquivalence α hG hG'⟩

end ComplementaryLemmas
