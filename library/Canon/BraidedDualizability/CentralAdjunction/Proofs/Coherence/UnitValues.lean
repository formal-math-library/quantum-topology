/-
The unit composites of central algebras are fixed by their values at pairs with a unit.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Balancing
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Shift
import Canon.Lemmas.PrTensor.CenterAction

/-!
# Unit composites from their values at pairs with a unit

A composite of a central algebra with a monoidal restriction to one factor has its isomorphism
of central functors fixed by the values at pairs with a unit object: the isomorphism is monoidal
and the balancing is compatible with tensor products.

* `BraidedDualizability.app_pair_split`: a monoidal transformation on pairs from those values.
* `BraidedDualizability.centralIso_eq_of_leftRestriction`,
  `BraidedDualizability.centralIso_eq_of_rightRestriction`: the two formulas.
* `BraidedDualizability.isLeftUnitComposite_of_values`,
  `BraidedDualizability.isRightUnitComposite_of_values`: the two unit relations.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability
open PrTensor
open scoped MonoidalLeftAction MonoidalRightAction
universe u v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅
section
variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  {E : Type u₅} [Category.{v₅} E] [MonoidalCategory E]
  {L : A ⥤ C} [L.Monoidal] {R : B ⥤ D} [R.Monoidal] {P : C × D ⥤ E} [P.Monoidal]
  {K : A × B ⥤ E} [K.Monoidal]

/-- A monoidal transformation on pairs is determined by its values at pairs with a unit. -/
theorem app_pair_split (τ : L.prod R ⋙ P ⟶ K) [NatTrans.IsMonoidal τ] (a : A) (b : B) :
    τ.app (a, b) =
      P.map (Prod.mkHom ((ρ_ (L.obj a)).inv ≫ L.obj a ◁ ε L)
          ((λ_ (R.obj b)).inv ≫ ε R ▷ R.obj b)) ≫
        δ P (L.obj a, R.obj (𝟙_ B)) (L.obj (𝟙_ A), R.obj b) ≫
          (τ.app (a, 𝟙_ B) ⊗ₘ τ.app (𝟙_ A, b)) ≫ μ K (a, 𝟙_ B) (𝟙_ A, b) ≫
            K.map (Prod.mkHom (ρ_ a).hom (λ_ b).hom) := by
  refine (app_pair_eq τ (u := (a, 𝟙_ B)) (y := (𝟙_ A, b)) (Prod.mkHom (ρ_ a).inv (λ_ b).inv)
    (Prod.mkHom (ρ_ a).hom (λ_ b).hom)
    (Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _))).trans ?_
  rw [Functor.OplaxMonoidal.comp_δ, Functor.comp_map, Category.assoc, ← P.map_comp_assoc]
  refine congrArg (fun t => P.map t ≫ _) (Prod.ext ?_ ?_)
  · change L.map (ρ_ a).inv ≫ δ L a (𝟙_ A) = _
    simp
  · change R.map (λ_ b).inv ≫ δ R (𝟙_ B) b = _
    simp

/-- Precomposed tensor factors move across the comultiplication of a monoidal functor. -/
theorem delta_tensorHom_collapse {p p' q q' x y : C × D} {S T Z : E} (j : x ⟶ p ⊗ q)
    (f₁ : p ⟶ p') (f₂ : q ⟶ q') (κ : P.obj p' ⟶ S) (χ : P.obj q' ⟶ T) (r : S ⊗ T ⟶ Z)
    (g : x ⟶ y) (u : y ⟶ p' ⊗ q') (h : j ≫ (f₁ ⊗ₘ f₂) = g ≫ u) :
    P.map j ≫ δ P p q ≫ ((P.map f₁ ≫ κ) ⊗ₘ (P.map f₂ ≫ χ)) ≫ r =
      P.map g ≫ (P.map u ≫ δ P p' q' ≫ (κ ⊗ₘ χ)) ≫ r := by
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [δ_natural_assoc, ← P.map_comp_assoc, h, P.map_comp_assoc]

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [P.Monoidal] in
/-- A morphism natural for images of composable morphisms, moved through a chain of them. -/
theorem natural_collapse {z₀ w₀ p q x y : C × D} {S T : E} {e : S ⟶ P.obj z₀}
    {w : z₀ ⟶ w₀} {u : w₀ ⟶ p} {z : z₀ ⟶ p} {m₀ : P.obj w₀ ⟶ P.obj x}
    {m : P.obj p ⟶ P.obj q} {v₁ : x ⟶ y} {v : x ⟶ q} {v₂ : y ⟶ q} {r : P.obj q ⟶ T}
    (hm : P.map u ≫ m = m₀ ≫ P.map v) (h₁ : w ≫ u = z) (h₂ : v₁ ≫ v₂ = v) :
    e ≫ P.map z ≫ m ≫ r = e ≫ P.map w ≫ (m₀ ≫ P.map v₁) ≫ P.map v₂ ≫ r := by
  rw [← h₁, P.map_comp, Category.assoc, reassoc_of% hm, ← h₂, P.map_comp]
  simp only [Category.assoc]

omit [MonoidalCategory D] [MonoidalCategory E] [P.Monoidal] in
/-- A split unit factor on the right is carried away. -/
theorem splitUnit_right {x y u : C} (e : 𝟙_ C ⟶ u) (g : x ⟶ y) (h : u ⟶ 𝟙_ C)
    (he : e ≫ h = 𝟙 _) :
    ((ρ_ x).inv ≫ x ◁ e) ≫ (g ⊗ₘ h) = g ≫ (ρ_ y).inv := by
  rw [Category.assoc, tensorHom_def', ← whiskerLeft_comp_assoc, he]
  simp

omit [MonoidalCategory D] [MonoidalCategory E] [P.Monoidal] in
/-- A split unit factor on the left is carried away. -/
theorem splitUnit_left {x y u : C} (e : 𝟙_ C ⟶ u) (g : x ⟶ y) (h : u ⟶ 𝟙_ C)
    (he : e ≫ h = 𝟙 _) :
    ((λ_ x).inv ≫ e ▷ x) ≫ (h ⊗ₘ g) = g ≫ (λ_ y).inv := by
  rw [Category.assoc, tensorHom_def, ← comp_whiskerRight_assoc, he]
  simp

end

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A B : BrTensCat k} {F : CentralAlg A B}

section Left

variable {C : CentralAlg A A} (l : CentralAlg.Composite C F F)
  (ψ : ∀ f : F.carrier, (l.balanced.functor.obj (𝟙_ C.carrier)).obj f ≅ f)
  (hψ : ∀ f f' : F.carrier,
    μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ C.carrier, f) (𝟙_ C.carrier, f') ≫
        (Functor.uncurry.obj l.balanced.functor).map
            (Prod.mkHom (λ_ (𝟙_ C.carrier)).hom (𝟙 (f ⊗ f'))) ≫
          (ψ (f ⊗ f')).hom =
      (ψ f).hom ⊗ₘ (ψ f').hom)

include hψ in
/-- The balancing out of the unit object, read through the restriction to the second factor, is
determined by its value at units. -/
theorem balancing_comp_unitRestriction (a : A.carrier) (y : F.carrier) :
    (l.balanced.balancing (𝟙_ C.carrier) a y).hom ≫ (ψ ((F.left.obj a).1 ⊗ y)).hom =
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ (C.right.obj a).1)).inv (λ_ y).inv) ≫
        δ (Functor.uncurry.obj l.balanced.functor)
            (𝟙_ C.carrier ⊗ (C.right.obj a).1, 𝟙_ F.carrier) (𝟙_ C.carrier, y) ≫
          (((l.balanced.balancing (𝟙_ C.carrier) a (𝟙_ F.carrier)).hom ≫
              (Functor.uncurry.obj l.balanced.functor).map
                  (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ρ_ (F.left.obj a).1).hom) ≫
                (ψ (F.left.obj a).1).hom) ⊗ₘ (ψ y).hom) := by
  let P := Functor.uncurry.obj l.balanced.functor
  let X : C.carrier := (C.right.obj a).1
  let Y : F.carrier := (F.left.obj a).1
  let bal₁ : P.obj (𝟙_ C.carrier ⊗ X, 𝟙_ F.carrier) ⟶ P.obj (𝟙_ C.carrier, Y ⊗ 𝟙_ F.carrier) :=
    (l.balanced.balancing (𝟙_ C.carrier) a (𝟙_ F.carrier)).hom
  let bal : P.obj (𝟙_ C.carrier ⊗ X, y) ⟶ P.obj (𝟙_ C.carrier, Y ⊗ y) :=
    (l.balanced.balancing (𝟙_ C.carrier) a y).hom
  have ht : bal₁ ▷ P.obj (𝟙_ C.carrier, y) ≫
      μ P (𝟙_ C.carrier, Y ⊗ 𝟙_ F.carrier) (𝟙_ C.carrier, y) =
        μ P (𝟙_ C.carrier ⊗ X, 𝟙_ F.carrier) (𝟙_ C.carrier, y) ≫
          P.map (Prod.mkHom ((α_ (𝟙_ C.carrier) X (𝟙_ C.carrier)).hom ≫
            (𝟙_ C.carrier ◁ ((C.right.obj a).2.β (𝟙_ C.carrier)).hom) ≫
              (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) X).inv) (𝟙 (𝟙_ F.carrier ⊗ y))) ≫
            (l.balanced.balancing (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) a (𝟙_ F.carrier ⊗ y)).hom ≫
              P.map (Prod.mkHom (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier))
                (α_ Y (𝟙_ F.carrier) y).inv) :=
    l.balancing_tensor_left (𝟙_ C.carrier) (𝟙_ C.carrier) a (𝟙_ F.carrier) y
  have hn : P.map (Prod.mkHom ((λ_ (𝟙_ C.carrier)).hom ▷ X) (λ_ y).hom) ≫ bal =
      (l.balanced.balancing (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) a (𝟙_ F.carrier ⊗ y)).hom ≫
        P.map (Prod.mkHom (λ_ (𝟙_ C.carrier)).hom (Y ◁ (λ_ y).hom)) :=
    balancing_naturality_pair l (λ_ (𝟙_ C.carrier)).hom a (λ_ y).hom
  have e₂ : (Prod.mkHom (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) (α_ Y (𝟙_ F.carrier) y).inv) ≫
      (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ρ_ Y).hom ▷ (𝟙_ C.carrier, y)) ≫
        Prod.mkHom (λ_ (𝟙_ C.carrier)).hom (𝟙 (Y ⊗ y)) =
      Prod.mkHom (λ_ (𝟙_ C.carrier)).hom (Y ◁ (λ_ y).hom) := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ (𝟙 (𝟙_ C.carrier) ▷ 𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).hom =
        (λ_ (𝟙_ C.carrier)).hom
      simp
    · change (α_ Y (𝟙_ F.carrier) y).inv ≫ (ρ_ Y).hom ▷ y ≫ 𝟙 _ = Y ◁ (λ_ y).hom
      simp
  have e₁ : Prod.mkHom ((α_ (𝟙_ C.carrier) X (𝟙_ C.carrier)).hom ≫
        (𝟙_ C.carrier ◁ ((C.right.obj a).2.β (𝟙_ C.carrier)).hom) ≫
          (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) X).inv) (𝟙 (𝟙_ F.carrier ⊗ y)) ≫
      Prod.mkHom ((λ_ (𝟙_ C.carrier)).hom ▷ X) (λ_ y).hom =
      Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ X)).hom (λ_ y).hom := by
    refine Prod.ext ?_ ?_
    · change ((α_ (𝟙_ C.carrier) X (𝟙_ C.carrier)).hom ≫
        (𝟙_ C.carrier ◁ ((C.right.obj a).2.β (𝟙_ C.carrier)).hom) ≫
          (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) X).inv) ≫ (λ_ (𝟙_ C.carrier)).hom ▷ X =
        (ρ_ (𝟙_ C.carrier ⊗ X)).hom
      rw [PrTensorLemmas.halfBraiding_tensorUnit]
      monoidal_coherence
    · exact Category.id_comp _
  have key : P.map (Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ X)).hom (λ_ y).hom) ≫ bal ≫
      (ψ (Y ⊗ y)).hom =
      δ P (𝟙_ C.carrier ⊗ X, 𝟙_ F.carrier) (𝟙_ C.carrier, y) ≫
        ((bal₁ ≫ P.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ρ_ Y).hom) ≫ (ψ Y).hom) ⊗ₘ (ψ y).hom) := by
    have ew : ∀ {S T U V W : F.carrier} (f : S ⟶ T) (g : T ⟶ U) (χ : V ⟶ W),
        (f ≫ g) ⊗ₘ χ = f ▷ V ≫ (g ⊗ₘ χ) := fun f g χ => by
      rw [tensorHom_def, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [← cancel_epi (μ P (𝟙_ C.carrier ⊗ X, 𝟙_ F.carrier) (𝟙_ C.carrier, y)),
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc bal₁]
    refine Eq.trans ?_ (ew _ _ _).symm
    refine Eq.trans ?_ (congrArg
      (fun x => (bal₁ ≫ P.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ρ_ Y).hom)) ▷
        P.obj (𝟙_ C.carrier, y) ≫ x) (hψ Y y))
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, reassoc_of% ht,
      ← P.map_comp_assoc]
    exact natural_collapse hn e₁ e₂
  have hinv : Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ X)).inv (λ_ y).inv ≫
      Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ X)).hom (λ_ y).hom = 𝟙 _ :=
    Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)
  refine Eq.trans ?_ (congrArg (fun x => P.map (Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ X)).inv
    (λ_ y).inv) ≫ x) key)
  rw [← P.map_comp_assoc, hinv, P.map_id, Category.id_comp]
  rfl

include hψ in
/-- The isomorphism of central functors of a composite with a restriction to the second factor is
fixed by its values at pairs with a unit. -/
theorem centralIso_eq_of_leftRestriction
    (g : ∀ a : A.carrier, (C.left.obj a).1 ⟶ 𝟙_ C.carrier ⊗ (C.right.obj a).1)
    (h₁ : ∀ a : A.carrier, l.centralIso.hom.app (a, 𝟙_ B.bop.carrier) =
      (Functor.uncurry.obj l.balanced.functor).map (Prod.mkHom (g a) (η F.functor).f) ≫
        (l.balanced.balancing (𝟙_ C.carrier) a (𝟙_ F.carrier)).hom ≫
          (Functor.uncurry.obj l.balanced.functor).map
              (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (ρ_ (F.left.obj a).1).hom) ≫
            (ψ (F.left.obj a).1).hom)
    (h₂ : ∀ b : B.carrier, l.centralIso.hom.app (𝟙_ A.carrier, b) =
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom (η C.functor).f (𝟙 (F.right.obj b).1)) ≫
        (ψ (F.right.obj b).1).hom)
    (a : A.carrier) (b : B.carrier) :
    l.centralIso.hom.app (a, b) =
      (l.balanced.functor.map (g a)).app (F.right.obj b).1 ≫
        (l.balanced.balancing (𝟙_ C.carrier) a (F.right.obj b).1).hom ≫
          (ψ (a ⊙ₗ (F.right.obj b).1)).hom ≫
            (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
              (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f := by
  let P := Functor.uncurry.obj l.balanced.functor
  let L := C.left ⋙ Center.forget C.carrier
  let R := F.right ⋙ Center.forget F.carrier
  have := l.centralIso_isMonoidal
  have hs := app_pair_split (L := L) (R := R) (P := P) l.centralIso.hom a b
  have hμ : μ (F.functor ⋙ Center.forget F.carrier) (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b) =
      (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f := by
    simp only [Functor.comp_obj, prodMonoidal_tensorObj, comp_μ, Center.forget_μ,
      Center.forget_map]
    exact Category.id_comp _
  refine hs.trans ?_
  rw [h₁ a, h₂ b, hμ]
  have hg : (l.balanced.functor.map (g a)).app (F.right.obj b).1 =
      P.map (Prod.mkHom (g a) (𝟙 (F.right.obj b).1)) := by
    refine (Category.comp_id _).symm.trans ?_
    exact congrArg (_ ≫ ·) ((l.balanced.functor.obj _).map_id _).symm
  refine (delta_tensorHom_collapse (P := P) (p := (L.obj a, R.obj (𝟙_ B.bop.carrier)))
    (q := (L.obj (𝟙_ A.carrier), R.obj b)) (p' := (𝟙_ C.carrier ⊗ (C.right.obj a).1, 𝟙_ F.carrier))
    (q' := (𝟙_ C.carrier, (F.right.obj b).1)) _ _ _ _ _ _ (Prod.mkHom (g a) (𝟙 (F.right.obj b).1))
    (Prod.mkHom (ρ_ (𝟙_ C.carrier ⊗ (C.right.obj a).1)).inv (λ_ (F.right.obj b).1).inv) ?_).trans ?_
  · refine Prod.ext ?_ ?_
    · change ((ρ_ (C.left.obj a).1).inv ≫ (C.left.obj a).1 ◁ ε L) ≫
        (g a ⊗ₘ (η C.functor).f) = g a ≫ (ρ_ _).inv
      rw [ε_left_forget]
      exact splitUnit_right _ (g a) _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.functor))
    · change ((λ_ (F.right.obj b).1).inv ≫ ε R ▷ (F.right.obj b).1) ≫
        ((η F.functor).f ⊗ₘ 𝟙 _) = 𝟙 _ ≫ (λ_ _).inv
      rw [ε_right_forget]
      exact splitUnit_left _ (𝟙 _) _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η F.functor))
  · rw [hg]
    exact congrArg (P.map _ ≫ ·) ((congrArg (· ≫ _)
      (balancing_comp_unitRestriction l ψ hψ a (F.right.obj b).1).symm).trans
        (Category.assoc _ _ _))

end Left

section Right

variable {C : CentralAlg B B} (r : CentralAlg.Composite F C F)
  (ψ : ∀ f : F.carrier, (r.balanced.functor.obj f).obj (𝟙_ C.carrier) ≅ f)
  (hψ : ∀ f f' : F.carrier,
    μ (Functor.uncurry.obj r.balanced.functor) (f, 𝟙_ C.carrier) (f', 𝟙_ C.carrier) ≫
        (Functor.uncurry.obj r.balanced.functor).map
            (Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ C.carrier)).hom) ≫
          (ψ (f ⊗ f')).hom =
      (ψ f).hom ⊗ₘ (ψ f').hom)

include hψ in
/-- The inverse balancing into the unit object, read through the restriction to the first factor,
is determined by its value at units. -/
theorem balancing_inv_comp_unitRestriction (x : F.carrier) (b : B.carrier) :
    (r.balanced.balancing x b (𝟙_ C.carrier)).inv ≫ (ψ (x ⊗ (F.right.obj b).1)).hom =
      (Functor.uncurry.obj r.balanced.functor).map
          (Prod.mkHom (ρ_ x).inv (λ_ ((C.left.obj b).1 ⊗ 𝟙_ C.carrier)).inv) ≫
        δ (Functor.uncurry.obj r.balanced.functor)
            (x, 𝟙_ C.carrier) (𝟙_ F.carrier, (C.left.obj b).1 ⊗ 𝟙_ C.carrier) ≫
          ((ψ x).hom ⊗ₘ ((r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ C.carrier)).inv ≫
              (Functor.uncurry.obj r.balanced.functor).map
                  (Prod.mkHom (λ_ (F.right.obj b).1).hom (𝟙 (𝟙_ C.carrier))) ≫
                (ψ (F.right.obj b).1).hom)) := by
  let P := Functor.uncurry.obj r.balanced.functor
  let X : F.carrier := (F.right.obj b).1
  let Y : C.carrier := (C.left.obj b).1
  let bal₁ : P.obj (𝟙_ F.carrier ⊗ X, 𝟙_ C.carrier) ≅ P.obj (𝟙_ F.carrier, Y ⊗ 𝟙_ C.carrier) :=
    r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ C.carrier)
  let bal : P.obj (x ⊗ X, 𝟙_ C.carrier) ≅ P.obj (x, Y ⊗ 𝟙_ C.carrier) :=
    r.balanced.balancing x b (𝟙_ C.carrier)
  have ht : P.obj (x, 𝟙_ C.carrier) ◁ bal₁.hom ≫
      μ P (x, 𝟙_ C.carrier) (𝟙_ F.carrier, Y ⊗ 𝟙_ C.carrier) =
        μ P (x, 𝟙_ C.carrier) (𝟙_ F.carrier ⊗ X, 𝟙_ C.carrier) ≫
          P.map (Prod.mkHom (α_ x (𝟙_ F.carrier) X).inv
            (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier))) ≫
            (r.balanced.balancing (x ⊗ 𝟙_ F.carrier) b (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom ≫
              P.map (Prod.mkHom (𝟙 (x ⊗ 𝟙_ F.carrier))
                ((α_ Y (𝟙_ C.carrier) (𝟙_ C.carrier)).inv ≫
                  (((C.left.obj b).2.β (𝟙_ C.carrier)).hom ▷ 𝟙_ C.carrier) ≫
                    (α_ (𝟙_ C.carrier) Y (𝟙_ C.carrier)).hom)) :=
    r.balancing_tensor_right x (𝟙_ F.carrier) b (𝟙_ C.carrier) (𝟙_ C.carrier)
  have hn : P.map (Prod.mkHom ((ρ_ x).hom ▷ X) (λ_ (𝟙_ C.carrier)).hom) ≫ bal.hom =
      (r.balanced.balancing (x ⊗ 𝟙_ F.carrier) b (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom ≫
        P.map (Prod.mkHom (ρ_ x).hom (Y ◁ (λ_ (𝟙_ C.carrier)).hom)) :=
    balancing_naturality_pair r (ρ_ x).hom b (λ_ (𝟙_ C.carrier)).hom
  have e₁ : Prod.mkHom (α_ x (𝟙_ F.carrier) X).inv (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) ≫
      Prod.mkHom ((ρ_ x).hom ▷ X) (λ_ (𝟙_ C.carrier)).hom =
      Prod.mkHom (x ◁ (λ_ X).hom) (λ_ (𝟙_ C.carrier)).hom := by
    refine Prod.ext ?_ (Category.id_comp _)
    change (α_ x (𝟙_ F.carrier) X).inv ≫ (ρ_ x).hom ▷ X = x ◁ (λ_ X).hom
    simp
  have e₂ : Prod.mkHom (𝟙 (x ⊗ 𝟙_ F.carrier))
        ((α_ Y (𝟙_ C.carrier) (𝟙_ C.carrier)).inv ≫
          (((C.left.obj b).2.β (𝟙_ C.carrier)).hom ▷ 𝟙_ C.carrier) ≫
            (α_ (𝟙_ C.carrier) Y (𝟙_ C.carrier)).hom) ≫
      Prod.mkHom (ρ_ x).hom (λ_ (Y ⊗ 𝟙_ C.carrier)).hom =
      Prod.mkHom (ρ_ x).hom (Y ◁ (λ_ (𝟙_ C.carrier)).hom) := by
    refine Prod.ext (Category.id_comp _) ?_
    change ((α_ Y (𝟙_ C.carrier) (𝟙_ C.carrier)).inv ≫
          (((C.left.obj b).2.β (𝟙_ C.carrier)).hom ▷ 𝟙_ C.carrier) ≫
            (α_ (𝟙_ C.carrier) Y (𝟙_ C.carrier)).hom) ≫ (λ_ (Y ⊗ 𝟙_ C.carrier)).hom =
      Y ◁ (λ_ (𝟙_ C.carrier)).hom
    rw [PrTensorLemmas.halfBraiding_tensorUnit]
    monoidal_coherence
  have ew : ∀ {S T U V W : F.carrier} (χ : S ⟶ T) (f : U ⟶ V) (g : V ⟶ W),
      χ ⊗ₘ (f ≫ g) = S ◁ f ≫ (χ ⊗ₘ g) := fun χ f g => by
    rw [tensorHom_def', tensorHom_def', whiskerLeft_comp, Category.assoc]
  have key : P.map (Prod.mkHom (ρ_ x).hom (λ_ (Y ⊗ 𝟙_ C.carrier)).hom) ≫ bal.inv ≫
      (ψ (x ⊗ X)).hom =
      δ P (x, 𝟙_ C.carrier) (𝟙_ F.carrier, Y ⊗ 𝟙_ C.carrier) ≫
        ((ψ x).hom ⊗ₘ
          (bal₁.inv ≫ P.map (Prod.mkHom (λ_ X).hom (𝟙 (𝟙_ C.carrier))) ≫ (ψ X).hom)) := by
    rw [← cancel_epi (μ P (x, 𝟙_ C.carrier) (𝟙_ F.carrier, Y ⊗ 𝟙_ C.carrier)),
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc bal₁.inv]
    refine Eq.trans ?_ (ew _ _ _).symm
    refine Eq.trans ?_ (congrArg
      (fun z => P.obj (x, 𝟙_ C.carrier) ◁
        (bal₁.inv ≫ P.map (Prod.mkHom (λ_ X).hom (𝟙 (𝟙_ C.carrier)))) ≫ z) (hψ x X))
    rw [whiskerLeft_comp, Category.assoc, ← cancel_epi (P.obj (x, 𝟙_ C.carrier) ◁ bal₁.hom),
      ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      reassoc_of% ht, μ_natural_right_assoc, ← P.map_comp_assoc]
    refine ((natural_collapse hn e₁ e₂).symm).trans ?_
    rw [bal.hom_inv_id_assoc]
    have e₃ : Prod.mkHom (x ◁ (λ_ X).hom) (λ_ (𝟙_ C.carrier)).hom =
        ((x, 𝟙_ C.carrier) ◁ Prod.mkHom (λ_ X).hom (𝟙 (𝟙_ C.carrier))) ≫
          Prod.mkHom (𝟙 (x ⊗ X)) (λ_ (𝟙_ C.carrier)).hom := by
      refine Prod.ext (Category.comp_id _).symm ?_
      change (λ_ (𝟙_ C.carrier)).hom = (𝟙_ C.carrier ◁ 𝟙 (𝟙_ C.carrier)) ≫ _
      simp
    rw [e₃]
  have hinv : Prod.mkHom (ρ_ x).inv (λ_ (Y ⊗ 𝟙_ C.carrier)).inv ≫
      Prod.mkHom (ρ_ x).hom (λ_ (Y ⊗ 𝟙_ C.carrier)).hom = 𝟙 _ :=
    Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)
  refine Eq.trans ?_ (congrArg (fun z => P.map (Prod.mkHom (ρ_ x).inv
    (λ_ (Y ⊗ 𝟙_ C.carrier)).inv) ≫ z) key)
  rw [← P.map_comp_assoc, hinv, P.map_id, Category.id_comp]
  rfl

include hψ in
/-- The isomorphism of central functors of a composite with a restriction to the first factor is
fixed by its values at pairs with a unit. -/
theorem centralIso_eq_of_rightRestriction
    (g : ∀ b : B.carrier, (C.right.obj b).1 ⟶ (C.left.obj b).1 ⊗ 𝟙_ C.carrier)
    (h₁ : ∀ a : A.carrier, r.centralIso.hom.app (a, 𝟙_ B.bop.carrier) =
      (Functor.uncurry.obj r.balanced.functor).map
          (Prod.mkHom (𝟙 (F.left.obj a).1) (η C.functor).f) ≫
        (ψ (F.left.obj a).1).hom)
    (h₂ : ∀ b : B.carrier, r.centralIso.hom.app (𝟙_ A.carrier, b) =
      (Functor.uncurry.obj r.balanced.functor).map (Prod.mkHom (η F.functor).f (g b)) ≫
        (r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ C.carrier)).inv ≫
          (Functor.uncurry.obj r.balanced.functor).map
              (Prod.mkHom (λ_ (F.right.obj b).1).hom (𝟙 (𝟙_ C.carrier))) ≫
            (ψ (F.right.obj b).1).hom)
    (a : A.carrier) (b : B.carrier) :
    r.centralIso.hom.app (a, b) =
      (r.balanced.functor.obj (F.left.obj a).1).map (g b) ≫
        (r.balanced.balancing (F.left.obj a).1 b (𝟙_ C.carrier)).inv ≫
          (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom ≫
            (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
              (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f := by
  let P := Functor.uncurry.obj r.balanced.functor
  let L := F.left ⋙ Center.forget F.carrier
  let R := C.right ⋙ Center.forget C.carrier
  have := r.centralIso_isMonoidal
  have hs := app_pair_split (L := L) (R := R) (P := P) r.centralIso.hom a b
  have hμ : μ (F.functor ⋙ Center.forget F.carrier) (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b) =
      (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f := by
    simp only [Functor.comp_obj, prodMonoidal_tensorObj, comp_μ, Center.forget_μ,
      Center.forget_map]
    exact Category.id_comp _
  refine hs.trans ?_
  rw [h₁ a, h₂ b, hμ]
  have hg : (r.balanced.functor.obj (F.left.obj a).1).map (g b) =
      P.map (Prod.mkHom (𝟙 (F.left.obj a).1) (g b)) := by
    refine (Category.id_comp _).symm.trans ?_
    exact congrArg (· ≫ _) (((NatTrans.congr_app (r.balanced.functor.map_id _) _)).symm)
  refine (delta_tensorHom_collapse (P := P) (p := (L.obj a, R.obj (𝟙_ B.bop.carrier)))
    (q := (L.obj (𝟙_ A.carrier), R.obj b)) (p' := ((F.left.obj a).1, 𝟙_ C.carrier))
    (q' := (𝟙_ F.carrier, (C.left.obj b).1 ⊗ 𝟙_ C.carrier)) _ _ _ _ _ _
    (Prod.mkHom (𝟙 (F.left.obj a).1) (g b))
    (Prod.mkHom (ρ_ (F.left.obj a).1).inv (λ_ ((C.left.obj b).1 ⊗ 𝟙_ C.carrier)).inv) ?_).trans ?_
  · refine Prod.ext ?_ ?_
    · change ((ρ_ (F.left.obj a).1).inv ≫ (F.left.obj a).1 ◁ ε L) ≫
        (𝟙 _ ⊗ₘ (η F.functor).f) = 𝟙 _ ≫ (ρ_ _).inv
      rw [ε_left_forget]
      exact splitUnit_right _ (𝟙 _) _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η F.functor))
    · change ((λ_ (C.right.obj b).1).inv ≫ ε R ▷ (C.right.obj b).1) ≫
        ((η C.functor).f ⊗ₘ g b) = g b ≫ (λ_ _).inv
      rw [ε_right_forget]
      exact splitUnit_left _ (g b) _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.functor))
  · rw [hg]
    exact congrArg (P.map _ ≫ ·) ((congrArg (· ≫ _)
      (balancing_inv_comp_unitRestriction r ψ hψ (F.left.obj a).1 b).symm).trans
        (Category.assoc _ _ _))

end Right

/-- A composite of the regular algebra and `F` with a monoidal restriction to `F` is the left unit
composite as soon as its isomorphism of central functors has the two values at pairs with a
unit. -/
theorem isLeftUnitComposite_of_values (l : CentralAlg.Composite (CentralAlg.regular A) F F)
    (ψ : ∀ f : F.carrier, (l.balanced.functor.obj (𝟙_ A.carrier)).obj f ≅ f)
    (hn : ∀ {f f' : F.carrier} (u : f ⟶ f'),
      (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ f').hom = (ψ f).hom ≫ u)
    (hψ : ∀ f f' : F.carrier,
      μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ A.carrier, f) (𝟙_ A.carrier, f') ≫
          (Functor.uncurry.obj l.balanced.functor).map
              (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (f ⊗ f'))) ≫
            (ψ (f ⊗ f')).hom =
        (ψ f).hom ⊗ₘ (ψ f').hom)
    (hu : ε (Functor.uncurry.obj l.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom = 𝟙 (𝟙_ F.carrier))
    (h₁ : ∀ a : A.carrier, l.centralIso.hom.app (a, 𝟙_ B.bop.carrier) =
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom ((ρ_ a).hom ≫ (λ_ a).inv ≫ (𝟙_ A.carrier ◁ (λ_ a).inv))
            (η F.functor).f) ≫
        (l.balanced.balancing (𝟙_ A.carrier) a (𝟙_ F.carrier)).hom ≫
          (Functor.uncurry.obj l.balanced.functor).map
              (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (ρ_ (F.left.obj a).1).hom) ≫
            (ψ (F.left.obj a).1).hom)
    (h₂ : ∀ b : B.carrier, l.centralIso.hom.app (𝟙_ A.carrier, b) =
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom (η (CentralAlg.regular A).functor).f (𝟙 (F.right.obj b).1)) ≫
        (ψ (F.right.obj b).1).hom) :
    IsLeftUnitComposite l :=
  ⟨ψ, hn, hψ, hu, centralIso_eq_of_leftRestriction l ψ hψ
    (fun a => (ρ_ a).hom ≫ (λ_ a).inv ≫ (𝟙_ A.carrier ◁ (λ_ a).inv)) h₁ h₂⟩

/-- A composite of `F` and the regular algebra with a monoidal restriction to `F` is the right
unit composite as soon as its isomorphism of central functors has the two values at pairs with a
unit. -/
theorem isRightUnitComposite_of_values (r : CentralAlg.Composite F (CentralAlg.regular B) F)
    (ψ : ∀ f : F.carrier, (r.balanced.functor.obj f).obj (𝟙_ B.carrier) ≅ f)
    (hn : ∀ {f f' : F.carrier} (u : f ⟶ f'),
      (r.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ f').hom = (ψ f).hom ≫ u)
    (hψ : ∀ f f' : F.carrier,
      μ (Functor.uncurry.obj r.balanced.functor) (f, 𝟙_ B.carrier) (f', 𝟙_ B.carrier) ≫
          (Functor.uncurry.obj r.balanced.functor).map
              (Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ B.carrier)).hom) ≫
            (ψ (f ⊗ f')).hom =
        (ψ f).hom ⊗ₘ (ψ f').hom)
    (hu : ε (Functor.uncurry.obj r.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom = 𝟙 (𝟙_ F.carrier))
    (h₁ : ∀ a : A.carrier, r.centralIso.hom.app (a, 𝟙_ B.bop.carrier) =
      (Functor.uncurry.obj r.balanced.functor).map
          (Prod.mkHom (𝟙 (F.left.obj a).1) (η (CentralAlg.regular B).functor).f) ≫
        (ψ (F.left.obj a).1).hom)
    (h₂ : ∀ b : B.carrier, r.centralIso.hom.app (𝟙_ A.carrier, b) =
      (Functor.uncurry.obj r.balanced.functor).map (Prod.mkHom (η F.functor).f
          ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier))) ≫
        (r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ B.carrier)).inv ≫
          (Functor.uncurry.obj r.balanced.functor).map
              (Prod.mkHom (λ_ (F.right.obj b).1).hom (𝟙 (𝟙_ B.carrier))) ≫
            (ψ (F.right.obj b).1).hom) :
    IsRightUnitComposite r :=
  ⟨ψ, hn, hψ, hu, centralIso_eq_of_rightRestriction r ψ hψ
    (fun b => (λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)) h₁ h₂⟩

end BraidedDualizability
