/-
The comparisons of outer actions on a composite of central algebras, as absorptions.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Absorption

/-!
# Outer actions and the central functor of a composite

For a composite of central algebras, the comparisons of the outer actions on the composite with
those on the factors are inverse to absorptions of the outer central objects into pairs, and the
isomorphism of central functors at a pair is determined by its values at `(a, 𝟙)` and `(𝟙, b)`.

* `BraidedDualizability.ε_left_forget`, `ε_right_forget`, `η_left_forget`, `η_right_forget`: the
  unit constraints of the two restrictions of a central functor.
* `BraidedDualizability.compositeLeftShift_eq_absorbLeft_inv`,
  `BraidedDualizability.compositeRightShift_eq_absorbRight_inv`.
* `BraidedDualizability.centralIso_hom_app_eq`: the value at a pair.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open PrTensor

universe u v₁ v₂ u₁ u₂

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- An inverse tensor comparison whiskered with a morphism on the left factor. -/
theorem map_δ_whiskerRight {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u₂}
    [Category.{v₂} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal] {x w w' y : X}
    (f : x ⟶ w ⊗ y) (m : w ⟶ w') {r : x ⟶ w' ⊗ y} (h : f ≫ m ▷ y = r) {t : T}
    (g : Φ.obj w' ⟶ t) :
    Φ.map r ≫ δ Φ w' y ≫ g ▷ Φ.obj y = Φ.map f ≫ δ Φ w y ≫ (Φ.map m ≫ g) ▷ Φ.obj y := by
  rw [← h, Functor.map_comp, Category.assoc, comp_whiskerRight, δ_natural_left_assoc]

/-- An inverse tensor comparison whiskered with a morphism on the right factor. -/
theorem map_δ_whiskerLeft {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u₂}
    [Category.{v₂} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal] {x w w' y : X}
    (f : x ⟶ y ⊗ w) (m : w ⟶ w') {r : x ⟶ y ⊗ w'} (h : f ≫ y ◁ m = r) {t : T}
    (g : Φ.obj w' ⟶ t) :
    Φ.map r ≫ δ Φ y w' ≫ Φ.obj y ◁ g = Φ.map f ≫ δ Φ y w ≫ Φ.obj y ◁ (Φ.map m ≫ g) := by
  rw [← h, Functor.map_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    δ_natural_right_assoc]

/-- A monoidal natural transformation at a pair, from its values at pairs with a unit. -/
theorem app_pair_eq {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u₂}
    [Category.{v₂} T] [MonoidalCategory T] {Φ Ψ : X ⥤ T} [Φ.Monoidal] [Ψ.Monoidal] (τ : Φ ⟶ Ψ)
    [NatTrans.IsMonoidal τ] {x u y : X} (e : x ⟶ u ⊗ y) (e' : u ⊗ y ⟶ x) (h : e ≫ e' = 𝟙 x) :
    τ.app x = Φ.map e ≫ δ Φ u y ≫ (τ.app u ⊗ₘ τ.app y) ≫ μ Ψ u y ≫ Ψ.map e' := by
  rw [← reassoc_of% (NatTrans.IsMonoidal.tensor (τ := τ) u y), Functor.Monoidal.δ_μ_assoc,
    τ.naturality_assoc, ← Ψ.map_comp, h, Ψ.map_id, Category.comp_id]

variable {k : Type u} [Field k]

/-- The unit map of the restriction of a central functor to the first factor. -/
theorem ε_left_forget {A' B' : BrTensCat k} (C : CentralAlg A' B') :
    ε (C.left ⋙ Center.forget C.carrier) = (ε C.functor).f := by
  change 𝟙 _ ≫ ((ε C.functor).f ≫ (C.functor.map (𝟙 _)).f) = _
  rw [CategoryTheory.Functor.map_id, Center.id_f]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The unit map of the restriction of a central functor to the second factor. -/
theorem ε_right_forget {A' B' : BrTensCat k} (C : CentralAlg A' B') :
    ε (C.right ⋙ Center.forget C.carrier) = (ε C.functor).f := by
  change 𝟙 _ ≫ ((ε C.functor).f ≫ (C.functor.map (𝟙 _)).f) = _
  rw [CategoryTheory.Functor.map_id, Center.id_f]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The counit map of the restriction of a central functor to the first factor. -/
theorem η_left_forget {A' B' : BrTensCat k} (C : CentralAlg A' B') :
    η (C.left ⋙ Center.forget C.carrier) = (η C.functor).f := by
  refine (cancel_epi (ε (C.left ⋙ Center.forget C.carrier))).1
    ((Functor.Monoidal.ε_η _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t => t ≫ (η C.functor).f) (ε_left_forget C)).symm
  exact (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.functor)).symm

/-- The counit map of the restriction of a central functor to the second factor. -/
theorem η_right_forget {A' B' : BrTensCat k} (C : CentralAlg A' B') :
    η (C.right ⋙ Center.forget C.carrier) = (η C.functor).f := by
  refine (cancel_epi (ε (C.right ⋙ Center.forget C.carrier))).1
    ((Functor.Monoidal.ε_η _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t => t ≫ (η C.functor).f) (ε_right_forget C)).symm
  exact (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.functor)).symm

variable {A₁ A₂ A₃ : BrTensCat k} {F : CentralAlg A₁ A₂}
  {G : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite F G E)

/-- The comparison of the left action on a composite with that on its first factor is inverse to
the absorption of the central object into pairs. -/
theorem compositeLeftShift_eq_absorbLeft_inv
    (l : ∀ a : A₁.carrier, (E.left ⋙ Canon.DrinfeldCenter.forget E.carrier).obj a ≅
      (Functor.uncurry.obj c.balanced.functor).obj
        ((F.left ⋙ Canon.DrinfeldCenter.forget F.carrier).obj a, 𝟙_ G.carrier))
    (hl : ∀ a : A₁.carrier, (l a).inv = (Functor.uncurry.obj c.balanced.functor).map
        (𝟙 (F.left.obj a).1 ×ₘ (ε G.functor).f) ≫ c.centralIso.hom.app (a, 𝟙_ A₃.carrier))
    (a : A₁.carrier) (g : F.carrier) (h : G.carrier) :
    compositeLeftShift c a g h =
      (Canon.absorbLeft (Functor.uncurry.obj c.balanced.functor) l a g h).inv := by
  let P := Functor.uncurry.obj c.balanced.functor
  have e : (c.balanced.functor.obj (a ⊙ₗ g)).map ((λ_ h).inv ≫ ((ε G.functor).f ▷ h)) =
      P.map (Prod.mkHom (𝟙 ((F.left.obj a).1 ⊗ g)) ((λ_ h).inv ≫ ((ε G.functor).f ▷ h))) := by
    refine Eq.trans ?_ (congrArg (· ≫ (c.balanced.functor.obj _).map _)
      (congrArg (fun t => NatTrans.app t h) (c.balanced.functor.map_id _))).symm
    exact (Category.id_comp _).symm
  unfold compositeLeftShift
  refine (congrArg (· ≫ _) e).trans ?_
  refine (map_δ_whiskerRight P
    (x := ((F.left.obj a).1 ⊗ g, h)) (w := ((F.left.obj a).1, 𝟙_ G.carrier)) (y := (g, h))
    (Prod.mkHom (𝟙 ((F.left.obj a).1 ⊗ g)) (λ_ h).inv)
    (Prod.mkHom (𝟙 (F.left.obj a).1) (ε G.functor).f) ?_ _).trans ?_
  · refine Prod.ext ?_ rfl
    change 𝟙 _ ≫ 𝟙 _ ▷ g = 𝟙 _
    simp
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun t => P.map _ ≫ δ P _ _ ≫ t ▷ _) (hl a).symm

/-- The comparison of the right action on a composite with that on its second factor is inverse to
the absorption of the central object into pairs. -/
theorem compositeRightShift_eq_absorbRight_inv
    (r : ∀ b : A₃.carrier, (E.right ⋙ Canon.DrinfeldCenter.forget E.carrier).obj b ≅
      (Functor.uncurry.obj c.balanced.functor).obj
        (𝟙_ F.carrier, (G.right ⋙ Canon.DrinfeldCenter.forget G.carrier).obj b))
    (hr : ∀ b : A₃.carrier, (r b).inv = (Functor.uncurry.obj c.balanced.functor).map
        ((ε F.functor).f ×ₘ 𝟙 (G.right.obj b).1) ≫ c.centralIso.hom.app (𝟙_ A₁.carrier, b))
    (f : F.carrier) (g : G.carrier) (b : A₃.carrier) :
    compositeRightShift c f g b =
      (Canon.absorbRight (Functor.uncurry.obj c.balanced.functor) r f g b).inv := by
  let P := Functor.uncurry.obj c.balanced.functor
  have e : (c.balanced.functor.map ((ρ_ f).inv ≫ (f ◁ (ε F.functor).f))).app (g ⊙ᵣ b) =
      P.map (Prod.mkHom ((ρ_ f).inv ≫ (f ◁ (ε F.functor).f)) (𝟙 (g ⊗ (G.right.obj b).1))) := by
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((c.balanced.functor.obj _).map_id _)).symm
    exact (Category.comp_id _).symm
  unfold compositeRightShift
  refine (congrArg (· ≫ _) e).trans ?_
  refine (map_δ_whiskerLeft P
    (x := (f, g ⊗ (G.right.obj b).1)) (w := (𝟙_ F.carrier, (G.right.obj b).1)) (y := (f, g))
    (Prod.mkHom (ρ_ f).inv (𝟙 (g ⊗ (G.right.obj b).1)))
    (Prod.mkHom (ε F.functor).f (𝟙 (G.right.obj b).1)) ?_ _).trans ?_
  · refine Prod.ext rfl ?_
    change 𝟙 _ ≫ g ◁ 𝟙 _ = 𝟙 _
    simp
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun t => P.map _ ≫ δ P _ _ ≫ _ ◁ t) (hr b).symm

/-- The isomorphism of central functors at a pair, from its values at pairs with a unit. -/
theorem centralIso_hom_app_eq
    (l : ∀ a : A₁.carrier, (E.left ⋙ Canon.DrinfeldCenter.forget E.carrier).obj a ≅
      (Functor.uncurry.obj c.balanced.functor).obj
        ((F.left ⋙ Canon.DrinfeldCenter.forget F.carrier).obj a, 𝟙_ G.carrier))
    (hl : ∀ a : A₁.carrier, (l a).inv = (Functor.uncurry.obj c.balanced.functor).map
        (𝟙 (F.left.obj a).1 ×ₘ (ε G.functor).f) ≫ c.centralIso.hom.app (a, 𝟙_ A₃.carrier))
    (r : ∀ b : A₃.carrier, (E.right ⋙ Canon.DrinfeldCenter.forget E.carrier).obj b ≅
      (Functor.uncurry.obj c.balanced.functor).obj
        (𝟙_ F.carrier, (G.right ⋙ Canon.DrinfeldCenter.forget G.carrier).obj b))
    (hr : ∀ b : A₃.carrier, (r b).inv = (Functor.uncurry.obj c.balanced.functor).map
        ((ε F.functor).f ×ₘ 𝟙 (G.right.obj b).1) ≫ c.centralIso.hom.app (𝟙_ A₁.carrier, b))
    (a : A₁.carrier) (b : A₃.carrier) :
    c.centralIso.hom.app (a, b) =
      ((Canon.splitPair (Functor.uncurry.obj c.balanced.functor) (F.left.obj a).1
          (G.right.obj b).1).hom ≫ ((l a).inv ⊗ₘ (r b).inv)) ≫
        μ (E.functor ⋙ Center.forget E.carrier) (a, 𝟙_ A₃.bop.carrier) (𝟙_ A₁.carrier, b) ≫
          (E.functor ⋙ Center.forget E.carrier).map
            (Prod.mkHom (ρ_ a).hom (λ_ (b : A₃.bop.carrier)).hom) := by
  let P := Functor.uncurry.obj c.balanced.functor
  let Φ := ((F.left ⋙ Center.forget F.carrier).prod (G.right ⋙ Center.forget G.carrier)) ⋙ P
  let Ψ := E.functor ⋙ Center.forget E.carrier
  let e : (a, b) ⟶ ((a, 𝟙_ A₃.bop.carrier) : A₁.carrier × A₃.bop.carrier) ⊗
      (𝟙_ A₁.carrier, b) := Prod.mkHom (ρ_ a).inv (λ_ (b : A₃.bop.carrier)).inv
  let e' : ((a, 𝟙_ A₃.bop.carrier) : A₁.carrier × A₃.bop.carrier) ⊗ (𝟙_ A₁.carrier, b) ⟶
      (a, b) := Prod.mkHom (ρ_ a).hom (λ_ (b : A₃.bop.carrier)).hom
  have := c.centralIso_isMonoidal
  refine (app_pair_eq c.centralIso.hom e e'
    (Prod.ext (ρ_ a).inv_hom_id (λ_ (b : A₃.bop.carrier)).inv_hom_id)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (?_ : Φ.map e ≫ δ Φ _ _ ≫
    (c.centralIso.hom.app (a, 𝟙_ A₃.bop.carrier) ⊗ₘ
      c.centralIso.hom.app (𝟙_ A₁.carrier, b)) = _))
  · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  let Λ := F.left ⋙ Center.forget F.carrier
  let Ρ := G.right ⋙ Center.forget G.carrier
  have hs : ((Λ.map (ρ_ a).inv ≫ δ Λ a (𝟙_ A₁.carrier)) ×ₘ
      (Ρ.map (λ_ (b : A₃.bop.carrier)).inv ≫ δ Ρ (𝟙_ A₃.bop.carrier) b)) =
    ((ρ_ (Λ.obj a)).inv ×ₘ (λ_ (Ρ.obj b)).inv) ≫
      ((𝟙 (Λ.obj a) ×ₘ ε Ρ) ⊗ₘ (ε Λ ×ₘ 𝟙 (Ρ.obj b))) := by
    refine Prod.ext ?_ ?_
    · change Λ.map (ρ_ a).inv ≫ δ Λ a (𝟙_ A₁.carrier) = (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ ε Λ)
      rw [Functor.Monoidal.map_rightUnitor_inv]
      simp
    · change Ρ.map (λ_ (b : A₃.bop.carrier)).inv ≫ δ Ρ (𝟙_ A₃.bop.carrier) b =
        (λ_ _).inv ≫ (ε Ρ ⊗ₘ 𝟙 _)
      rw [Functor.Monoidal.map_leftUnitor_inv]
      simp
  rw [hl, hr, ← ε_left_forget F, ← ε_right_forget G]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _))
  refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Functor.OplaxMonoidal.comp_δ _ P _ _))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun t => (P.map _ ≫ t) ≫ _) (δ_natural P
    (Prod.mkHom (𝟙 (Λ.obj a)) (ε Ρ)) (Prod.mkHom (ε Λ) (𝟙 (Ρ.obj b)))).symm)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Category.assoc _ _ _).symm)).trans ?_
  refine congrArg (· ≫ _) (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  refine (P.map_comp _ _).symm.trans ((congrArg P.map (?_ : _ = _)).trans (P.map_comp _ _))
  exact hs

end BraidedDualizability
