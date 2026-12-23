/-
Pseudofunctors that are equivalences on 1-morphisms between covering objects.
-/
import Canon.Bicategory.Preadditive
import Canon.Lemmas.CategoryTheory.Idempotents.SummandEquivalence
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Equivalences on 1-morphisms at covered objects

Let the identity of an object `x` of a locally preadditive bicategory be a sum of composites through
composites of 1-morphisms `x ⟶ a i ⟶ x`. Then the categories of 1-morphisms out of `x` are summands
of those out of the objects `a i`, and so are those into `x`. So a pseudofunctor that is an
equivalence on the latter is one on the former.

## Main results

* `CategoryTheory.Pseudofunctor.isEquivalence_mapFunctor_left`: 1-morphisms out of `x`.
* `CategoryTheory.Pseudofunctor.isEquivalence_mapFunctor_right`: 1-morphisms into `x`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits Bicategory

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

section

variable {x y a : M}

/-- A 2-morphism from an identity inserted before 1-morphisms. -/
def precompUnit {f : x ⟶ a} {g : a ⟶ x} (s : 𝟙 x ⟶ f ≫ g) (y : M) :
    𝟭 (x ⟶ y) ⟶ precomp y g ⋙ precomp y f :=
  (leftUnitorNatIso x y).inv ≫ (precomposing x x y).map s ≫ (associatorNatIsoRight f g y).hom

/-- A 2-morphism to an identity applied before 1-morphisms. -/
def precompCounit {f : x ⟶ a} {g : a ⟶ x} (r : f ≫ g ⟶ 𝟙 x) (y : M) :
    precomp y g ⋙ precomp y f ⟶ 𝟭 (x ⟶ y) :=
  (associatorNatIsoRight f g y).inv ≫ (precomposing x x y).map r ≫ (leftUnitorNatIso x y).hom

/-- A 2-morphism from an identity inserted after 1-morphisms. -/
def postcompUnit {f : y ⟶ a} {g : a ⟶ y} (s : 𝟙 y ⟶ f ≫ g) (x : M) :
    𝟭 (x ⟶ y) ⟶ postcomp x f ⋙ postcomp x g :=
  (rightUnitorNatIso x y).inv ≫ (postcomposing x y y).map s ≫ (associatorNatIsoLeft x f g).inv

/-- A 2-morphism to an identity applied after 1-morphisms. -/
def postcompCounit {f : y ⟶ a} {g : a ⟶ y} (r : f ≫ g ⟶ 𝟙 y) (x : M) :
    postcomp x f ⋙ postcomp x g ⟶ 𝟭 (x ⟶ y) :=
  (associatorNatIsoLeft x f g).hom ≫ (postcomposing x y y).map r ≫ (rightUnitorNatIso x y).hom

end

variable [∀ a b : M, Preadditive (a ⟶ b)] [LocallyPreadditive M]

/-- Left whiskering preserves finite sums. -/
theorem LocallyPreadditive.whiskerLeft_sum {a b c : M} {I : Type*} (f : a ⟶ b) {g h : b ⟶ c}
    (s : Finset I) (η : I → (g ⟶ h)) : f ◁ (∑ i ∈ s, η i) = ∑ i ∈ s, f ◁ η i :=
  map_sum (AddMonoidHom.mk' (f ◁ ·) (whiskerLeft_add f) : (g ⟶ h) →+ _) η s

/-- Right whiskering preserves finite sums. -/
theorem LocallyPreadditive.sum_whiskerRight {a b c : M} {I : Type*} {f g : a ⟶ b} (s : Finset I)
    (η : I → (f ⟶ g)) (h : b ⟶ c) : (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  map_sum (AddMonoidHom.mk' (· ▷ h) fun η θ => add_whiskerRight η θ h : (f ⟶ g) →+ _) η s

variable {I : Type*} [Fintype I] {x : M} {a : I → M} {f : ∀ i, x ⟶ a i} {g : ∀ i, a i ⟶ x}
  {s : ∀ i, 𝟙 x ⟶ f i ≫ g i} {r : ∀ i, f i ≫ g i ⟶ 𝟙 x} (h : ∑ i, s i ≫ r i = 𝟙 (𝟙 x)) (y : M)

include h

/-- 1-morphisms out of an object are a summand of those out of the objects that cover it. -/
theorem sum_precompUnit :
    ∑ i, precompUnit (s i) y ≫ precompCounit (r i) y = 𝟙 (𝟭 (x ⟶ y)) := by
  ext u
  have e (i : I) : ((λ_ u).inv ≫ s i ▷ u ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ r i ▷ u ≫
      (λ_ u).hom = (λ_ u).inv ≫ (s i ≫ r i) ▷ u ≫ (λ_ u).hom := by simp
  rw [NatTrans.app_sum]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← LocallyPreadditive.sum_whiskerRight, h]
  simp

/-- 1-morphisms into an object are a summand of those into the objects that cover it. -/
theorem sum_postcompUnit :
    ∑ i, postcompUnit (s i) y ≫ postcompCounit (r i) y = 𝟙 (𝟭 (y ⟶ x)) := by
  ext u
  have e (i : I) : ((ρ_ u).inv ≫ u ◁ s i ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ u ◁ r i ≫
      (ρ_ u).hom = (ρ_ u).inv ≫ u ◁ (s i ≫ r i) ≫ (ρ_ u).hom := by simp
  rw [NatTrans.app_sum]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← LocallyPreadditive.whiskerLeft_sum, h]
  simp

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N] (F : M ⥤ᵖ N)

/-- The image of a 2-morphism from an identity. -/
abbrev mapUnit {x a : M} {f : x ⟶ a} {g : a ⟶ x} (s : 𝟙 x ⟶ f ≫ g) :
    𝟙 (F.obj x) ⟶ F.map f ≫ F.map g :=
  (F.mapId x).inv ≫ F.map₂ s ≫ (F.mapComp f g).hom

/-- The image of a 2-morphism to an identity. -/
abbrev mapCounit {x a : M} {f : x ⟶ a} {g : a ⟶ x} (r : f ≫ g ⟶ 𝟙 x) :
    F.map f ≫ F.map g ⟶ 𝟙 (F.obj x) :=
  (F.mapComp f g).inv ≫ F.map₂ r ≫ (F.mapId x).hom

variable [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)]
  [∀ a b, (F.mapFunctor a b).Additive] {I : Type*} [Fintype I] {x : M} {a : I → M}
  {f : ∀ i, x ⟶ a i} {g : ∀ i, a i ⟶ x} {s : ∀ i, 𝟙 x ⟶ f i ≫ g i} {r : ∀ i, f i ≫ g i ⟶ 𝟙 x}
  (h : ∑ i, s i ≫ r i = 𝟙 (𝟙 x))

include h

/-- The images of 1-morphisms that cover an object cover its image. -/
theorem sum_mapUnit : ∑ i, F.mapUnit (s i) ≫ F.mapCounit (r i) = 𝟙 (𝟙 (F.obj x)) := by
  have e : ∑ i, F.map₂ (s i ≫ r i) = 𝟙 (F.map (𝟙 x)) := by
    refine ((F.mapFunctor x x).map_sum _ _).symm.trans ?_
    rw [h]
    exact F.map₂_id _
  have e' (i : I) : F.mapUnit (s i) ≫ F.mapCounit (r i) =
      (F.mapId x).inv ≫ F.map₂ (s i ≫ r i) ≫ (F.mapId x).hom := by simp
  simp only [e', ← Preadditive.comp_sum, ← Preadditive.sum_comp, e]
  simp

variable [Bicategory.LocallyPreadditive M] [Bicategory.LocallyPreadditive N] {y : M}

/-- A pseudofunctor that is an equivalence on the 1-morphisms out of the objects of a cover is one
on those out of the covered object. -/
theorem isEquivalence_mapFunctor_left [∀ i, (F.mapFunctor (a i) y).IsEquivalence]
    [HasFiniteBiproducts (x ⟶ y)] [IsIdempotentComplete (x ⟶ y)] :
    (F.mapFunctor x y).IsEquivalence := by
  refine Functor.isEquivalence_of_sum_eq_id _ (Ψ := fun i => F.mapFunctor (a i) y)
    (G := fun i => precomp y (g i)) (K := fun i => precomp y (f i))
    (G' := fun i => precomp (F.obj y) (F.map (g i)))
    (K' := fun i => precomp (F.obj y) (F.map (f i)))
    (fun i => NatIso.ofComponents (fun u => F.mapComp (g i) u) fun {u v} θ => ?_)
    (fun i => NatIso.ofComponents (fun u => F.mapComp (f i) u) fun {u v} θ => ?_)
    (sum_precompUnit h y) (sum_precompUnit (F.sum_mapUnit h) _) (fun i u => ?_) (fun i u => ?_)
  · change F.map₂ (g i ◁ θ) ≫ _ = _ ≫ F.map (g i) ◁ F.map₂ θ
    simp [Pseudofunctor.map₂_whisker_left]
  · change F.map₂ (f i ◁ θ) ≫ _ = _ ≫ F.map (f i) ◁ F.map₂ θ
    simp [Pseudofunctor.map₂_whisker_left]
  · change F.map₂ ((λ_ u).inv ≫ s i ▷ u ≫ (α_ _ _ _).hom) ≫ (F.mapComp (f i) (g i ≫ u)).hom =
      ((λ_ (F.map u)).inv ≫ F.mapUnit (s i) ▷ F.map u ≫ (α_ _ _ _).hom) ≫
        F.map (f i) ◁ (F.mapComp (g i) u).inv
    have h : F.map₂ (λ_ u).inv ≫ (F.mapComp (𝟙 x) u).hom =
        (λ_ (F.map u)).inv ≫ (F.mapId x).inv ▷ F.map u := by
      rw [F.mapComp_id_left_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
    simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, reassoc_of% h]
  · change (F.mapComp (f i) (g i ≫ u)).inv ≫ F.map₂ ((α_ _ _ _).inv ≫ r i ▷ u ≫ (λ_ u).hom) =
      F.map (f i) ◁ (F.mapComp (g i) u).hom ≫ (α_ _ _ _).inv ≫ F.mapCounit (r i) ▷ F.map u ≫
        (λ_ (F.map u)).hom
    rw [Iso.inv_comp_eq, ← cancel_epi (F.map₂ (α_ (f i) (g i) u).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor,
      Pseudofunctor.map₂_associator]

/-- A pseudofunctor that is an equivalence on the 1-morphisms into the objects of a cover is one on
those into the covered object. -/
theorem isEquivalence_mapFunctor_right [∀ i, (F.mapFunctor y (a i)).IsEquivalence]
    [HasFiniteBiproducts (y ⟶ x)] [IsIdempotentComplete (y ⟶ x)] :
    (F.mapFunctor y x).IsEquivalence := by
  refine Functor.isEquivalence_of_sum_eq_id _ (Ψ := fun i => F.mapFunctor y (a i))
    (G := fun i => postcomp y (f i)) (K := fun i => postcomp y (g i))
    (G' := fun i => postcomp (F.obj y) (F.map (f i)))
    (K' := fun i => postcomp (F.obj y) (F.map (g i)))
    (fun i => NatIso.ofComponents (fun u => F.mapComp u (f i)) fun {u v} θ => ?_)
    (fun i => NatIso.ofComponents (fun u => F.mapComp u (g i)) fun {u v} θ => ?_)
    (sum_postcompUnit h y) (sum_postcompUnit (F.sum_mapUnit h) _) (fun i u => ?_) (fun i u => ?_)
  · change F.map₂ (θ ▷ f i) ≫ _ = _ ≫ F.map₂ θ ▷ F.map (f i)
    simp [Pseudofunctor.map₂_whisker_right]
  · change F.map₂ (θ ▷ g i) ≫ _ = _ ≫ F.map₂ θ ▷ F.map (g i)
    simp [Pseudofunctor.map₂_whisker_right]
  · change F.map₂ ((ρ_ u).inv ≫ u ◁ s i ≫ (α_ _ _ _).inv) ≫ (F.mapComp (u ≫ f i) (g i)).hom =
      ((ρ_ (F.map u)).inv ≫ F.map u ◁ F.mapUnit (s i) ≫ (α_ _ _ _).inv) ≫
        (F.mapComp u (f i)).inv ▷ F.map (g i)
    have h : F.map₂ (ρ_ u).inv ≫ (F.mapComp u (𝟙 x)).hom =
        (ρ_ (F.map u)).inv ≫ F.map u ◁ (F.mapId x).inv := by
      rw [F.mapComp_id_right_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
    have h' : F.map₂ (α_ u (f i) (g i)).inv ≫ F.map₂ (α_ u (f i) (g i)).hom = 𝟙 _ := by
      rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    rw [← cancel_mono ((F.mapComp u (f i)).hom ▷ F.map (g i))]
    simp only [F.map₂_comp, Category.assoc, F.mapComp_assoc_left_hom, reassoc_of% h',
      Pseudofunctor.map₂_whisker_left, Iso.inv_hom_id_assoc, reassoc_of% h]
    simp
  · change (F.mapComp (u ≫ f i) (g i)).inv ≫ F.map₂ ((α_ _ _ _).hom ≫ u ◁ r i ≫ (ρ_ u).hom) =
      (F.mapComp u (f i)).hom ▷ F.map (g i) ≫ (α_ _ _ _).hom ≫ F.map u ◁ F.mapCounit (r i) ≫
        (ρ_ (F.map u)).hom
    simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor,
      Pseudofunctor.map₂_associator]

end CategoryTheory.Pseudofunctor
