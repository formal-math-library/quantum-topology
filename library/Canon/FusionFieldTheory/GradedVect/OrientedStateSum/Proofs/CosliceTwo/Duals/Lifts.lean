/-
Left adjoints lifted along a pseudofunctor with lifts of cells.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Left adjoints lifted along a pseudofunctor

Let `P` be a pseudofunctor along which cells with a given target lift and which reflects
isomorphisms. A 1-morphism `c` has a left adjoint over one of its image as soon as the counit
below lifts to a composite with `c` and the endomorphisms over an identity which `c` absorbs are
invertible.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_adjunction_of_absorbed`: an adjunction from a unit twisted
  by an endomorphism which both legs absorb.
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_of_lifts`: **lifted left adjoints.**
* `FusionFieldTheory.CosliceTwo.exists_adjunction_of_factor`: **left adjoints from factors.**
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

namespace FusionFieldTheory.CosliceTwo

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- **An adjunction from a twisted unit.** An invertible endomorphism `s` with a cell to `r ≫ c`
whose two zigzags with `ε` are isomorphisms gives an adjunction with counit `ε`. -/
theorem exists_adjunction_of_absorbed {a b : B} {c : a ⟶ b} {r : b ⟶ a} {s : b ⟶ b}
    (hs : IsInvertible s) (ψ : s ⟶ r ≫ c) (ε : c ≫ r ⟶ 𝟙 a)
    [IsIso (c ◁ ψ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom)]
    [IsIso (ψ ▷ r ≫ (α_ r c r).hom ≫ r ◁ ε ≫ (ρ_ r).hom)] : Nonempty (r ⊣ c) := by
  obtain ⟨s', ⟨i⟩, ⟨j⟩⟩ := hs
  have := (Bicategory.postcompEquivalenceOfIso i j b).isEquivalence_functor
  have := (Bicategory.postcompEquivalenceOfIso i j a).faithful_functor
  let z := asIso (c ◁ ψ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom)
  obtain ⟨φ, hφ⟩ := (Bicategory.postcompEquivalenceOfIso i j b).functor.map_surjective
    ((λ_ s).hom ≫ ψ ≫ r ◁ z.inv ≫ (α_ r c s).inv : 𝟙 b ≫ s ⟶ (r ≫ c) ≫ s)
  replace hφ : φ ▷ s = (λ_ s).hom ≫ ψ ≫ r ◁ z.inv ≫ (α_ r c s).inv := hφ
  have hz : z.hom = c ◁ ψ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom := rfl
  have hc : c ◁ φ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom = (ρ_ c).hom := by
    apply (Bicategory.postcompEquivalenceOfIso i j a).functor.map_injective
    change (c ◁ φ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom) ▷ s = (ρ_ c).hom ▷ s
    calc
      _ = (α_ c (𝟙 b) s).hom ≫ c ◁ (φ ▷ s) ≫ (α_ c (r ≫ c) s).inv ≫
          ((α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom) ▷ s := by bicategory
      _ = 𝟙 _ ⊗≫ c ◁ ψ ⊗≫ ((c ≫ r) ◁ z.inv ≫ ε ▷ (c ≫ s)) ⊗≫ 𝟙 _ := by
        rw [hφ]; bicategory
      _ = 𝟙 _ ⊗≫ ((c ◁ ψ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom) ≫ z.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by
        rw [← hz, z.hom_inv_id]; bicategory
  let Y := φ ▷ r ≫ (α_ r c r).hom ≫ r ◁ ε ≫ (ρ_ r).hom
  let z' := ψ ▷ r ≫ (α_ r c r).hom ≫ r ◁ ε ≫ (ρ_ r).hom
  have hY : s ◁ Y ≫ z' = s ◁ (λ_ r).hom ≫ z' := by
    calc
      _ = 𝟙 _ ⊗≫ s ◁ φ ▷ r ⊗≫ (s ◁ (r ◁ ε) ≫ ψ ▷ (r ≫ 𝟙 a)) ⊗≫ r ◁ ε ⊗≫ 𝟙 _ := by
        dsimp only [Y, z']; bicategory
      _ = 𝟙 _ ⊗≫ (s ◁ φ ≫ ψ ▷ (r ≫ c)) ▷ r ⊗≫ (r ≫ c) ◁ (r ◁ ε) ⊗≫ r ◁ ε ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ψ ▷ r ⊗≫ r ◁ c ◁ φ ▷ r ⊗≫ r ◁ ((c ≫ r) ◁ ε ≫ ε ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ψ ▷ r ⊗≫ r ◁ c ◁ φ ▷ r ⊗≫ r ◁ (ε ▷ (c ≫ r) ≫ (𝟙 a) ◁ ε) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ ψ ▷ r ⊗≫
          (r ◁ (c ◁ φ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom) ▷ r) ⊗≫ r ◁ ε ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [hc]; dsimp only [z']; bicategory
  have hY' : Y = (λ_ r).hom :=
    (Bicategory.precompEquivalenceOfIso i j a).functor.map_injective
      ((cancel_mono z').1 hY)
  exact ⟨⟨φ, ε, (show leftZigzag φ ε = Y ≫ (ρ_ r).inv by dsimp only [Y]; bicategory).trans
      (by rw [hY']),
    (show rightZigzag φ ε = (c ◁ φ ≫ (α_ c r c).inv ≫ ε ▷ c ≫ (λ_ c).hom) ≫ (λ_ c).inv by
      bicategory).trans (by rw [hc])⟩⟩

variable {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (P : B ⥤ᵖ B')

/-- **Lifted left adjoints.** Along a pseudofunctor with lifts of cells of given target which
reflects isomorphisms, a 1-morphism `r` over a left adjoint of the image of `c`, with a cell over
the counit, is left adjoint to `c` when the endomorphisms over an identity absorbed by `c` are
invertible. -/
theorem exists_leftAdjoint_of_lifts
    (lift : ∀ {x y : B} (f : x ⟶ y) {F : P.obj x ⟶ P.obj y} (θ : F ⟶ P.map f),
      ∃ (f' : x ⟶ y) (φ : f' ⟶ f) (i : P.map f' ≅ F), P.map₂ φ = i.hom ≫ θ)
    (reflect : ∀ {x y : B} {f g : x ⟶ y} (φ : f ⟶ g), IsIso (P.map₂ φ) → IsIso φ)
    {a b : B} {c : a ⟶ b} {h : P.obj b ⟶ P.obj a} (adj : h ⊣ P.map c) {r : b ⟶ a}
    (i : P.map r ≅ h) (φ : c ≫ r ⟶ 𝟙 a)
    (hφ : P.map₂ φ =
      (P.mapComp c r).hom ≫ P.map c ◁ i.hom ≫ adj.counit ≫ (P.mapId a).inv)
    (rigid : ∀ s : b ⟶ b, Nonempty (P.map s ≅ 𝟙 (P.obj b)) → Nonempty (c ≫ s ≅ c) →
      IsInvertible s) :
    Nonempty (r ⊣ c) := by
  obtain ⟨s, ψ, κ, hψ⟩ := lift (r ≫ c)
    (adj.unit ≫ i.inv ▷ P.map c ≫ (P.mapComp r c).inv)
  have : IsIso (c ◁ ψ ≫ (α_ c r c).inv ≫ φ ▷ c ≫ (λ_ c).hom) := by
    refine reflect _ ?_
    have e₁ : P.map₂ (c ◁ ψ ≫ (α_ c r c).inv ≫ φ ▷ c ≫ (λ_ c).hom) =
        (P.mapComp c s).hom ≫ P.map c ◁ κ.hom ≫
          rightZigzag adj.unit adj.counit ≫ (λ_ (P.map c)).hom := by
      have hα : P.map₂ (α_ c r c).inv = (P.mapComp c (r ≫ c)).hom ≫
          P.map c ◁ (P.mapComp r c).hom ≫ (α_ _ _ _).inv ≫ (P.mapComp c r).inv ▷ P.map c ≫
            (P.mapComp (c ≫ r) c).inv := by
        rw [Pseudofunctor.mapComp_assoc_right_hom_assoc]
        simp
      simp only [PrelaxFunctor.map₂_comp]
      rw [P.map₂_whisker_left, hψ, hα,
        P.map₂_whisker_right, hφ, P.map₂_left_unitor]
      simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc,
        associator_inv_naturality_middle_assoc]
      rw [← comp_whiskerRight_assoc (P.map c ◁ i.inv), ← whiskerLeft_comp, i.inv_hom_id,
        whiskerLeft_id, id_whiskerRight, Category.id_comp]
      bicategory
    rw [e₁, adj.right_triangle]
    infer_instance
  have : IsIso (ψ ▷ r ≫ (α_ r c r).hom ≫ r ◁ φ ≫ (ρ_ r).hom) := by
    refine reflect _ ?_
    have e₂ : P.map₂ (ψ ▷ r ≫ (α_ r c r).hom ≫ r ◁ φ ≫ (ρ_ r).hom) =
        (P.mapComp s r).hom ≫ κ.hom ▷ P.map r ≫ 𝟙 _ ◁ i.hom ≫
          leftZigzag adj.unit adj.counit ≫ (ρ_ h).hom ≫ i.inv := by
      simp only [PrelaxFunctor.map₂_comp]
      rw [P.map₂_whisker_right, hψ, P.map₂_associator,
        P.map₂_whisker_left, hφ, P.map₂_right_unitor]
      simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc,
        associator_naturality_left_assoc]
      rw [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, whiskerLeft_comp_assoc,
        ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
      bicategory
    rw [e₂, adj.left_triangle]
    infer_instance
  exact exists_adjunction_of_absorbed (rigid s ⟨κ⟩
    ⟨asIso (c ◁ ψ ≫ (α_ c r c).inv ≫ φ ▷ c ≫ (λ_ c).hom)⟩) ψ φ


/-- An adjunction into a composite with an invertible 1-morphism gives one into its first
factor, with the counit read along the comparison. -/
theorem exists_adjunction_of_invertible_comp {a m b : B} {k : a ⟶ b} {f : a ⟶ m} {v : m ⟶ b}
    {h : b ⟶ a} (adj : h ⊣ k) (hv : IsInvertible v) (γ : f ≫ v ≅ k) :
    ∃ adj' : v ≫ h ⊣ f, adj'.counit = (α_ f v h).inv ≫ γ.hom ▷ h ≫ adj.counit := by
  obtain ⟨e, rfl⟩ := CobordismLow.DimensionTwo.DualPart.isInvertible_iff_exists_equivalence.1 hv
  obtain ⟨C, hC⟩ : ∃ C : e.hom ≫ h ⊣ k ≫ e.inv, C.counit =
      𝟙 _ ⊗≫ k ◁ e.counit.hom ▷ h ⊗≫ adj.counit :=
    ⟨Adjunction.comp (⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ :
      e.hom ⊣ e.inv) adj, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : f ≅ k ≫ e.inv,
      η.hom = (ρ_ f).inv ≫ f ◁ e.unit.hom ≫ (α_ _ _ _).inv ≫ γ.hom ▷ e.inv :=
    ⟨(ρ_ f).symm ≪≫ whiskerLeftIso f e.unit ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso γ e.inv, rfl⟩
  refine ⟨⟨C.unit ≫ (e.hom ≫ h) ◁ η.inv, η.hom ▷ (e.hom ≫ h) ≫ C.counit, ?_, ?_⟩, ?_⟩
  · calc
      _ = 𝟙 _ ⊗≫ C.unit ▷ (e.hom ≫ h) ⊗≫ (e.hom ≫ h) ◁ (η.inv ≫ η.hom) ▷ (e.hom ≫ h) ⊗≫
          (e.hom ≫ h) ◁ C.counit ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag C.unit C.counit ⊗≫ 𝟙 _ := by
        rw [η.inv_hom_id]; bicategory
      _ = _ := by
        rw [C.left_triangle]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ f ◁ C.unit ⊗≫ (η.hom ▷ ((e.hom ≫ h) ≫ (k ≫ e.inv)) ≫
          (k ≫ e.inv) ◁ ((e.hom ≫ h) ◁ η.inv)) ⊗≫ C.counit ▷ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (f ◁ C.unit ≫ η.hom ▷ ((e.hom ≫ h) ≫ (k ≫ e.inv))) ⊗≫
          (((k ≫ e.inv) ≫ e.hom ≫ h) ◁ η.inv ≫ C.counit ▷ f) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ η.hom ⊗≫ rightZigzag C.unit C.counit ⊗≫ η.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange η.hom C.unit, whisker_exchange C.counit η.inv]; bicategory
      _ = 𝟙 _ ⊗≫ (η.hom ≫ η.inv) ⊗≫ 𝟙 _ := by
        rw [C.right_triangle]; bicategory
      _ = _ := by
        rw [η.hom_inv_id]; bicategory
  · change η.hom ▷ (e.hom ≫ h) ≫ C.counit = _
    rw [hC, hη]
    calc
      _ = 𝟙 _ ⊗≫ f ◁ e.unit.hom ▷ e.hom ▷ h ⊗≫
          (γ.hom ▷ (e.inv ≫ e.hom) ≫ k ◁ e.counit.hom) ▷ h ⊗≫ adj.counit := by
        bicategory
      _ = 𝟙 _ ⊗≫ f ◁ leftZigzag e.unit.hom e.counit.hom ▷ h ⊗≫ γ.hom ▷ h ⊗≫ adj.counit := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by
        rw [e.left_triangle_hom]; bicategory

/-- **Left adjoints from factors.** A lift of the counit to a composite `f ≫ g`, with `f` over
the right adjoint and `g` over the left adjoint up to an invertible 1-morphism, makes `g` left
adjoint to `f`. -/
theorem exists_adjunction_of_factor
    (lift : ∀ {x y : B} (f : x ⟶ y) {F : P.obj x ⟶ P.obj y} (θ : F ⟶ P.map f),
      ∃ (f' : x ⟶ y) (φ : f' ⟶ f) (i : P.map f' ≅ F), P.map₂ φ = i.hom ≫ θ)
    (reflect : ∀ {x y : B} {f g : x ⟶ y} (φ : f ⟶ g), IsIso (P.map₂ φ) → IsIso φ)
    {a m b : B} {k : P.obj a ⟶ P.obj b} {h : P.obj b ⟶ P.obj a} (adj : h ⊣ k) {f : a ⟶ m}
    {g : m ⟶ a} {v : P.obj m ⟶ P.obj b} (hv : IsInvertible v) (γ : P.map f ≫ v ≅ k)
    (δ : P.map g ≅ v ≫ h) (φ : f ≫ g ⟶ 𝟙 a)
    (hφ : P.map₂ φ = (P.mapComp f g).hom ≫ P.map f ◁ δ.hom ≫ (α_ _ _ _).inv ≫
      γ.hom ▷ h ≫ adj.counit ≫ (P.mapId a).inv)
    (rigid : ∀ s : m ⟶ m, Nonempty (P.map s ≅ 𝟙 (P.obj m)) → Nonempty (f ≫ s ≅ f) →
      IsInvertible s) :
    Nonempty (g ⊣ f) := by
  obtain ⟨adj', hadj'⟩ := exists_adjunction_of_invertible_comp adj hv γ
  exact exists_leftAdjoint_of_lifts P lift reflect adj' δ φ
    (by rw [hφ, hadj']; simp only [Category.assoc]) rigid

end FusionFieldTheory.CosliceTwo
