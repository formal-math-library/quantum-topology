/-
Composites of `PrTensor.CentralAlg` from compositions of `Canon.CentralAlgebra`.
-/
import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.Lemmas.TensorCat.TCSep.CenterDense
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleExtension

/-!
# Composites of central algebras from compositions

A `Canon.CentralAlgebraComposition` is a monoidal projection from pairs with an
isomorphism of the two images of the middle braided category. It gives a
`PrTensor.CentralAlg.Composite`: the projection, balanced by the isomorphism.

## Main definitions

* `BraidedDualizability.compositeBack`: the composite given by a composition.

## Main results

* `BraidedDualizability.algComposition_compositeBack`: the `algComposition` of that
  composite is the composition it came from.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section Curry

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {T : Type u₃} [Category.{v₃} T]

/-- Currying and uncurrying does not change a functor on morphisms. -/
theorem uncurry_curry_map (P : C × D ⥤ T) {p q : C × D} (f : p ⟶ q) :
    (Functor.uncurry.obj (Functor.curry.obj P)).map f = P.map f := by
  refine (P.map_comp (f.1 ×ₘ 𝟙 p.2) (𝟙 q.1 ×ₘ f.2)).symm.trans (congrArg P.map ?_)
  exact Prod.hom_ext (Category.comp_id _) (Category.id_comp _)

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T]

/-- A monoidal functor on pairs is monoidal after currying and uncurrying, with the same
comparison morphisms. -/
@[instance_reducible]
def uncurryCurryMonoidal (P : C × D ⥤ T) [P.Monoidal] :
    (Functor.uncurry.obj (Functor.curry.obj P)).Monoidal where
  ε := ε P
  μ X Y := μ P X Y
  η := η P
  δ X Y := δ P X Y
  μ_natural_left f X := by
    rw [uncurry_curry_map, uncurry_curry_map]; exact μ_natural_left P f X
  μ_natural_right X f := by
    rw [uncurry_curry_map, uncurry_curry_map]; exact μ_natural_right P X f
  associativity X Y Z := by
    rw [uncurry_curry_map]; exact Functor.LaxMonoidal.associativity (F := P) X Y Z
  left_unitality X := by
    rw [uncurry_curry_map]; exact Functor.LaxMonoidal.left_unitality P X
  right_unitality X := by
    rw [uncurry_curry_map]; exact Functor.LaxMonoidal.right_unitality P X
  δ_natural_left f X := by
    rw [uncurry_curry_map, uncurry_curry_map]; exact δ_natural_left P f X
  δ_natural_right X f := by
    rw [uncurry_curry_map, uncurry_curry_map]; exact δ_natural_right P X f
  oplax_associativity X Y Z := by
    rw [uncurry_curry_map]; exact Functor.OplaxMonoidal.associativity (F := P) X Y Z
  oplax_left_unitality X := by
    rw [uncurry_curry_map]; exact Functor.OplaxMonoidal.left_unitality P X
  oplax_right_unitality X := by
    rw [uncurry_curry_map]; exact Functor.OplaxMonoidal.right_unitality P X
  ε_η := Functor.Monoidal.ε_η (F := P)
  η_ε := Functor.Monoidal.η_ε (F := P)
  μ_δ X Y := Functor.Monoidal.μ_δ (F := P) X Y
  δ_μ X Y := Functor.Monoidal.δ_μ (F := P) X Y

end Curry

section Ext

variable {k : Type w} [CommRing k] {A B E : Canon.BraidedTensorCat.{w, v, u} k}
  {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E} {T : Canon.CentralAlgebra A E}

/-- Two compositions of central algebras are equal if their projections are equal, compatibly with
the comparisons of units and products and with the three isomorphisms. -/
theorem composition_ext {γ γ' : Canon.CentralAlgebraComposition C D T} (h : γ.proj = γ'.proj)
    (hε : ε γ.proj ≫ eqToHom (congrArg (fun P => P.obj (𝟙_ _)) h) = ε γ'.proj)
    (hμ : ∀ x y, μ γ.proj x y ≫ eqToHom (congrArg (fun P => P.obj (x ⊗ y)) h) =
      (eqToHom (congrArg (fun P => P.obj x) h) ⊗ₘ eqToHom (congrArg (fun P => P.obj y) h)) ≫
        μ γ'.proj x y)
    (hm : ∀ b, γ.middle.hom.app b ≫ eqToHom (congrArg (fun P : _ ⥤ T.carrier =>
        P.obj ((Canon.inclRight C.carrier D.carrier).obj (D.leftFunctor.obj b))) h) =
      eqToHom (congrArg (fun P : _ ⥤ T.carrier =>
        P.obj ((Canon.inclLeft C.carrier D.carrier).obj (C.rightFunctor.obj b))) h) ≫
        γ'.middle.hom.app b)
    (hl : ∀ a, γ.leftIso.hom.app a ≫ eqToHom (congrArg (fun P : _ ⥤ T.carrier =>
        P.obj ((Canon.inclLeft C.carrier D.carrier).obj (C.leftFunctor.obj a))) h) =
      γ'.leftIso.hom.app a)
    (hr : ∀ e, γ.rightIso.hom.app e ≫ eqToHom (congrArg (fun P : _ ⥤ T.carrier =>
        P.obj ((Canon.inclRight C.carrier D.carrier).obj (D.rightFunctor.obj e))) h) =
      γ'.rightIso.hom.app e) :
    γ = γ' := by
  cases γ with
  | @mk P mon cb mid mm mc li lm lc ri rm rc un =>
  cases γ' with
  | @mk P' mon' cb' mid' mm' mc' li' lm' lc' ri' rm' rc' un' =>
  obtain rfl : P = P' := h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom_id] at hε hμ hm hl hr
  obtain rfl : mon = mon' :=
    Functor.Monoidal.toLaxMonoidal_injective P
      (Functor.LaxMonoidal.ext hε (funext fun x => funext fun y => hμ x y))
  obtain rfl : mid = mid' := Iso.ext (NatTrans.ext (funext hm))
  obtain rfl : li = li' := Iso.ext (NatTrans.ext (funext hl))
  obtain rfl : ri = ri' := Iso.ext (NatTrans.ext (funext hr))
  rfl

end Ext

section Sections

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]
  {T₁ T₂ : X × Y ⥤ Z} [T₁.Monoidal] [T₂.Monoidal]

/-- At a first pair the tensor product of the restrictions cancels the comparison of units. -/
theorem whiskerLeft_ε_prodSectIso (a : X) :
    T₁.obj (a, 𝟙_ Y) ◁ ε T₁ ≫ (PrTensorLemmas.prodSectIso T₁).hom.app (a, 𝟙_ Y) =
      (ρ_ (T₁.obj (a, 𝟙_ Y))).hom := by
  refine Eq.trans ?_ (Functor.LaxMonoidal.right_unitality T₁ (a, 𝟙_ Y)).symm
  refine congrArg (T₁.obj (a, 𝟙_ Y) ◁ ε T₁ ≫ μ T₁ (a, 𝟙_ Y) (𝟙_ (X × Y)) ≫ ·) ?_
  exact congrArg T₁.map (Prod.hom_ext rfl unitors_equal)

/-- At a second pair the tensor product of the restrictions cancels the comparison of units. -/
theorem whiskerRight_ε_prodSectIso (e : Y) :
    ε T₁ ▷ T₁.obj (𝟙_ X, e) ≫ (PrTensorLemmas.prodSectIso T₁).hom.app (𝟙_ X, e) =
      (λ_ (T₁.obj (𝟙_ X, e))).hom := by
  refine Eq.trans ?_ (Functor.LaxMonoidal.left_unitality T₁ (𝟙_ X, e)).symm
  refine congrArg (ε T₁ ▷ T₁.obj (𝟙_ X, e) ≫ μ T₁ (𝟙_ (X × Y)) (𝟙_ X, e) ≫ ·) ?_
  exact congrArg T₁.map (Prod.hom_ext unitors_equal.symm rfl)

/-- The tensor product of two comparisons of restrictions, at a first pair, is the first one if
the second respects units. -/
theorem prodSectIso_fst {a : X} (l : T₁.obj (a, 𝟙_ Y) ⟶ T₂.obj (a, 𝟙_ Y))
    (r : T₁.obj (𝟙_ X, 𝟙_ Y) ⟶ T₂.obj (𝟙_ X, 𝟙_ Y)) (hr : ε T₁ ≫ r = ε T₂) :
    (PrTensorLemmas.prodSectIso T₁).inv.app (a, 𝟙_ Y) ≫ (l ⊗ₘ r) ≫
      (PrTensorLemmas.prodSectIso T₂).hom.app (a, 𝟙_ Y) = l := by
  have h : (T₁.obj (a, 𝟙_ Y) ◁ ε T₁) ≫ (l ⊗ₘ r) = (l ▷ 𝟙_ Z) ≫ T₂.obj (a, 𝟙_ Y) ◁ ε T₂ := by
    rw [tensorHom_def, whisker_exchange_assoc, ← hr, MonoidalCategory.whiskerLeft_comp]
  refine (cancel_epi ((PrTensorLemmas.prodSectIso T₁).hom.app (a, 𝟙_ Y))).1 ?_
  refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
  refine (cancel_epi (whiskerLeftIso (T₁.obj (a, 𝟙_ Y)) (Functor.Monoidal.εIso T₁)).hom).1 ?_
  change (T₁.obj (a, 𝟙_ Y) ◁ ε T₁) ≫ _ = (T₁.obj (a, 𝟙_ Y) ◁ ε T₁) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (l ▷ 𝟙_ Z ≫ ·) (whiskerLeft_ε_prodSectIso a)).trans
      ((rightUnitor_naturality l).trans ?_))))
  exact (congrArg (· ≫ l) (whiskerLeft_ε_prodSectIso a).symm).trans (Category.assoc _ _ _)

/-- The tensor product of two comparisons of restrictions, at a second pair, is the second one if
the first respects units. -/
theorem prodSectIso_snd {e : Y} (r : T₁.obj (𝟙_ X, e) ⟶ T₂.obj (𝟙_ X, e))
    (l : T₁.obj (𝟙_ X, 𝟙_ Y) ⟶ T₂.obj (𝟙_ X, 𝟙_ Y)) (hl : ε T₁ ≫ l = ε T₂) :
    (PrTensorLemmas.prodSectIso T₁).inv.app (𝟙_ X, e) ≫ (l ⊗ₘ r) ≫
      (PrTensorLemmas.prodSectIso T₂).hom.app (𝟙_ X, e) = r := by
  have h : (ε T₁ ▷ T₁.obj (𝟙_ X, e)) ≫ (l ⊗ₘ r) = (𝟙_ Z ◁ r) ≫ ε T₂ ▷ T₂.obj (𝟙_ X, e) := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, hl, ← whisker_exchange]
  refine (cancel_epi ((PrTensorLemmas.prodSectIso T₁).hom.app (𝟙_ X, e))).1 ?_
  refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
  refine (cancel_epi (whiskerRightIso (Functor.Monoidal.εIso T₁) (T₁.obj (𝟙_ X, e))).hom).1 ?_
  change (ε T₁ ▷ T₁.obj (𝟙_ X, e)) ≫ _ = (ε T₁ ▷ T₁.obj (𝟙_ X, e)) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (𝟙_ Z ◁ r ≫ ·) (whiskerRight_ε_prodSectIso e)).trans
      ((leftUnitor_naturality r).trans ?_))))
  exact (congrArg (· ≫ r) (whiskerRight_ε_prodSectIso e).symm).trans (Category.assoc _ _ _)

end Sections

/-- The comparison of units of a functor to the centre, in the underlying category, commutes with
the half-braidings. -/
theorem η_comp_forget_comm {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {K : Type u₂}
    [Category.{v₂} K] [MonoidalCategory K] (F : X ⥤ Center K) [F.Monoidal] (x : K) :
    η (F ⋙ Center.forget K) ▷ x ≫ ((𝟙_ (Center K)).2.β x).hom =
      ((F.obj (𝟙_ X)).2.β x).hom ≫ x ◁ η (F ⋙ Center.forget K) := by
  have e : η (F ⋙ Center.forget K) = (η F).f := Category.comp_id _
  rw [e]
  exact (η F).comm x

section Balance

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]

variable {B : Type w} [Category.{v} B] {P : C × D ⥤ T} [P.Monoidal]
  {F : B ⥤ Canon.DrinfeldCenter C} {G : B ⥤ Canon.DrinfeldCenter D}
  {θ : (F ⋙ Canon.DrinfeldCenter.forget C) ⋙ Canon.inclLeft C D ⋙ P ≅
    (G ⋙ Canon.DrinfeldCenter.forget D) ⋙ Canon.inclRight C D ⋙ P}

/-- The balancing induced by a middle isomorphism, tensored on the right with a pair, passes the
first component through the half-braiding of the moved object. -/
theorem middleBalance_tensor_left (h : Canon.MiddleCrosses θ) (c : C) (a : B) (d : D)
    (Y : C × D) :
    (Canon.middleBalance θ c a d).hom ▷ P.obj Y ≫ μ P (c, (G.obj a).1 ⊗ d) Y =
      μ P (c ⊗ (F.obj a).1, d) Y ≫
        P.map (((α_ c (F.obj a).1 Y.1).hom ≫ c ◁ ((F.obj a).2.β Y.1).hom ≫
          (α_ c Y.1 (F.obj a).1).inv) ×ₘ 𝟙 (d ⊗ Y.2)) ≫
        (Canon.middleBalance θ (c ⊗ Y.1) a (d ⊗ Y.2)).hom ≫
          P.map (𝟙 (c ⊗ Y.1) ×ₘ (α_ (G.obj a).1 d Y.2).inv) := by
  let l : B → C × D := fun b ↦ ((F.obj b).1, 𝟙_ D)
  let r : B → C × D := fun b ↦ (𝟙_ C, (G.obj b).1)
  let W := fun z : C × D ↦
    Canon.whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) z a
  let z : C × D := (c, d)
  rw [Canon.middleBalance_eq_whiskeredMiddle h, Canon.middleBalance_eq_whiskeredMiddle h]
  refine (Functor.Monoidal.μ_δ_assoc (F := P) (c ⊗ (F.obj a).1, d) Y _).symm.trans
    (congrArg (μ P _ _ ≫ ·) ?_)
  refine (Canon.whiskerRight_conj P Y (x₂ := z ⊗ l a) (x₃ := z ⊗ r a) _ (W z) _).trans ?_
  have hu := Canon.whiskerRight_whiskeredMiddle (l := l) (r := r)
    (κ := fun b y ↦ ((F.obj b).2.β y.1).hom ×ₘ ((𝟙_ (Canon.DrinfeldCenter D)).2.β y.2).hom)
    (κ' := fun b y ↦ ((𝟙_ (Canon.DrinfeldCenter C)).2.β y.1).inv ×ₘ ((G.obj b).2.β y.2).inv) h z a Y
  rw [hu]
  refine Canon.map_conj_pair (Φ := P) (m := W (z ⊗ Y)) ?_ ?_
  · refine Prod.ext ?_ ?_
    · change 𝟙 _ ▷ _ ≫ ((α_ c _ _).hom ≫ c ◁ ((F.obj a).2.β Y.1).hom ≫ (α_ c _ _).inv) =
        ((α_ c _ _).hom ≫ c ◁ ((F.obj a).2.β Y.1).hom ≫ (α_ c _ _).inv) ≫ 𝟙 _
      simp
    · change (ρ_ d).inv ▷ Y.2 ≫ ((α_ d _ Y.2).hom ≫ d ◁ ((λ_ Y.2).hom ≫ (ρ_ Y.2).inv) ≫
        (α_ d Y.2 _).inv) = 𝟙 _ ≫ (ρ_ _).inv
      monoidal
  · refine Prod.ext ?_ ?_
    · change ((α_ c _ _).hom ≫ c ◁ ((ρ_ Y.1).hom ≫ (λ_ Y.1).inv) ≫ (α_ c _ _).inv) ≫
        (ρ_ c).hom ▷ Y.1 = (ρ_ _).hom ≫ 𝟙 _
      monoidal
    · change ((α_ d _ _).hom ≫ d ◁ ((G.obj a).2.β Y.2).inv ≫ (α_ d _ Y.2).inv) ≫
        ((G.obj a).2.β d).inv ▷ Y.2 = ((G.obj a).2.β (d ⊗ Y.2)).inv ≫ (α_ _ d Y.2).inv
      rw [← cancel_epi ((G.obj a).2.β (d ⊗ Y.2)).hom, Iso.hom_inv_id_assoc,
        HalfBraiding.monoidal]
      simp

/-- The balancing induced by a middle isomorphism, tensored on the left with a pair, passes the
second component through the half-braiding of the moved object. -/
theorem middleBalance_tensor_right (h : Canon.MiddleCrosses θ) (X : C × D) (c : C) (a : B)
    (d : D) :
    P.obj X ◁ (Canon.middleBalance θ c a d).hom ≫ μ P X (c, (G.obj a).1 ⊗ d) =
      μ P X (c ⊗ (F.obj a).1, d) ≫
        P.map ((α_ X.1 c (F.obj a).1).inv ×ₘ 𝟙 (X.2 ⊗ d)) ≫
        (Canon.middleBalance θ (X.1 ⊗ c) a (X.2 ⊗ d)).hom ≫
          P.map (𝟙 (X.1 ⊗ c) ×ₘ ((α_ (G.obj a).1 X.2 d).inv ≫
            ((G.obj a).2.β X.2).hom ▷ d ≫ (α_ X.2 (G.obj a).1 d).hom)) := by
  let l : B → C × D := fun b ↦ ((F.obj b).1, 𝟙_ D)
  let r : B → C × D := fun b ↦ (𝟙_ C, (G.obj b).1)
  let W := fun z : C × D ↦
    Canon.whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) z a
  let z : C × D := (c, d)
  rw [Canon.middleBalance_eq_whiskeredMiddle h, Canon.middleBalance_eq_whiskeredMiddle h]
  refine (Functor.Monoidal.μ_δ_assoc (F := P) X (c ⊗ (F.obj a).1, d) _).symm.trans
    (congrArg (μ P _ _ ≫ ·) ?_)
  refine (Canon.whiskerLeft_conj P X (x₂ := z ⊗ l a) (x₃ := z ⊗ r a) _ (W z) _).trans ?_
  rw [Canon.whiskerLeft_whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) X z a]
  refine Canon.map_conj_pair (Φ := P) (m := W (X ⊗ z)) ?_ ?_
  · refine Prod.ext ?_ ?_
    · change X.1 ◁ 𝟙 _ ≫ (α_ X.1 c _).inv = (α_ X.1 c _).inv ≫ 𝟙 _
      simp
    · change X.2 ◁ (ρ_ d).inv ≫ (α_ X.2 d _).inv = 𝟙 _ ≫ (ρ_ _).inv
      monoidal
  · refine Prod.ext ?_ ?_
    · change (α_ X.1 c _).hom ≫ X.1 ◁ (ρ_ c).hom = (ρ_ _).hom ≫ 𝟙 _
      monoidal
    · change (α_ X.2 d _).hom ≫ X.2 ◁ ((G.obj a).2.β d).inv =
        ((G.obj a).2.β (X.2 ⊗ d)).inv ≫ ((α_ (G.obj a).1 X.2 d).inv ≫
          ((G.obj a).2.β X.2).hom ▷ d ≫ (α_ X.2 (G.obj a).1 d).hom)
      rw [← cancel_epi ((G.obj a).2.β (X.2 ⊗ d)).hom, Iso.hom_inv_id_assoc,
        HalfBraiding.monoidal]
      simp

/-- The balancing induced by a middle isomorphism is that isomorphism at units. -/
theorem middleBalance_unit (h : Canon.MiddleCrosses θ) (a : B) :
    P.map ((λ_ (F.obj a).1).inv ×ₘ 𝟙 (𝟙_ D)) ≫ (Canon.middleBalance θ (𝟙_ C) a (𝟙_ D)).hom ≫
      P.map (𝟙 (𝟙_ C) ×ₘ (ρ_ (G.obj a).1).hom) = θ.hom.app a := by
  let l : C × D := ((F.obj a).1, 𝟙_ D)
  let r : C × D := (𝟙_ C, (G.obj a).1)
  rw [Canon.middleBalance_eq_whiskeredMiddle h]
  refine (congrArg (fun m => P.map _ ≫ (P.map _ ≫ m ≫ P.map _) ≫ P.map _)
    (Canon.whiskeredMiddle_unit (l := fun b ↦ ((F.obj b).1, 𝟙_ D))
      (r := fun b ↦ (𝟙_ C, (G.obj b).1)) P (fun b ↦ θ.hom.app b) a)).trans ?_
  refine (congrArg (P.map _ ≫ ·) ?_).trans ((Canon.map_conj_pair (Φ := P) (f₁' := 𝟙 l) (f₂' := 𝟙 l)
    (g₂' := 𝟙 r) (g₁' := 𝟙 r) (m := θ.hom.app a)
    (f₁ := (λ_ (F.obj a).1).inv ×ₘ 𝟙 (𝟙_ D)) (g₁ := 𝟙 (𝟙_ C) ×ₘ (ρ_ (G.obj a).1).hom)
    (f₂ := (𝟙 _ ×ₘ (ρ_ (𝟙_ D)).inv) ≫ (λ_ l).hom)
    (g₂ := (λ_ r).inv ≫ ((ρ_ (𝟙_ C)).hom ×ₘ ((G.obj a).2.β (𝟙_ D)).inv)) ?_ ?_).trans ?_)
  · refine congrArg (· ≫ P.map _) ?_
    exact (congrArg (P.map _ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (P.map _ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (θ.hom.app a ≫ ·) (P.map_comp _ _).symm))))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (P.map_comp _ _).symm))
  · refine Prod.hom_ext ?_ ?_
    · change (λ_ (F.obj a).1).inv ≫ 𝟙 _ ≫ (λ_ (F.obj a).1).hom = 𝟙 _ ≫ 𝟙 _
      simp
    · change 𝟙 _ ≫ (ρ_ (𝟙_ D)).inv ≫ (λ_ (𝟙_ D)).hom = 𝟙 _ ≫ 𝟙 _
      simp [unitors_equal]
  · refine Prod.hom_ext ?_ ?_
    · change ((λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [← unitors_equal]
      simp
    · change ((λ_ (G.obj a).1).inv ≫ ((G.obj a).2.β (𝟙_ D)).inv) ≫ (ρ_ _).hom = 𝟙 _ ≫ 𝟙 _
      rw [Category.assoc, Category.comp_id, Iso.inv_comp_eq,
        ← cancel_epi ((G.obj a).2.β (𝟙_ D)).hom, Iso.hom_inv_id_assoc,
        Canon.DrinfeldCenter.halfBraiding_unit]
      simp
  · have h₁ : P.map (𝟙 l) = 𝟙 _ := P.map_id l
    have h₂ : P.map (𝟙 r) = 𝟙 _ := P.map_id r
    exact (congrArg₂ (fun s t => s ≫ (s ≫ θ.hom.app a ≫ t) ≫ t) h₁ h₂).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans
        ((Category.id_comp _).trans (Category.comp_id _))))

end Balance

open Canon.Bridge.PrTensorCells
open PrTensor.CentralAlg (MonoidalPresentation)

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction

variable {k : Type u} [Field k]

variable {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (g : Canon.CentralAlgebraComposition (alg C) (alg D) (alg T))

/-- The projection of a composition, as a functor on pairs of objects of `C` and `D`. -/
abbrev projOf : C.carrier × D.carrier ⥤ T.carrier := g.proj

/-- The projection is monoidal. -/
@[instance_reducible]
def projMonoidal : (projOf g).Monoidal := g.monoidal

attribute [local instance] projMonoidal

/-- The isomorphism of the two images of the middle category, for the central functors of `C`
and `D`. -/
abbrev middleOf :
    (C.right ⋙ Center.forget C.carrier) ⋙ Canon.inclLeft C.carrier D.carrier ⋙ projOf g ≅
      (D.left ⋙ Center.forget D.carrier) ⋙ Canon.inclRight C.carrier D.carrier ⋙ projOf g :=
  g.middle

/-- The projection of a composition as a balanced functor, balanced by the isomorphism of the two
images of the middle category. -/
@[reducible]
noncomputable def balancedBack :
    TensorCat.BalancedFunctor k B.carrier C.carrier D.carrier T.carrier :=
  haveI : NatTrans.IsMonoidal (middleOf g).hom := g.middle_isMonoidal
  TensorCat.BalancedFunctor.ofOther
    { toFunctor := Functor.curry.obj (projOf g)
      rightExactLinear_left := fun c =>
        (g.cocontinuousBilinear.cocontinuousLinear_left c).isRightExactLinear
      rightExactLinear_right := fun d =>
        (g.cocontinuousBilinear.cocontinuousLinear_right d).isRightExactLinear
      balance := fun c a d => Canon.middleBalance (middleOf g) c a d
      balance_naturality_left := fun f a d =>
        Canon.middleBalance_naturality_left (middleOf g) f a d
      balance_naturality_middle := fun c _ _ x d =>
        Canon.middleBalance_naturality_middle (middleOf g) c x d
      balance_naturality_right := fun c a _ _ y =>
        Canon.middleBalance_naturality_right (middleOf g) c a y
      pentagon := fun c a a' d => Canon.middleBalance_pentagon (middleOf g) c a a' d
      triangle := fun c d => Canon.middleBalance_triangle (middleOf g) c d }

/-- The balanced functor of a composition is universal. -/
theorem isRelativeDeligneKellyProduct_balancedBack :
    PrTensor.IsRelativeDeligneKellyProduct k (balancedBack g) :=
  (isRelativeDeligneKellyProduct_iff _).2
    (isBalancedDeligneKellyProduct_congr (rightAction_eq C).symm (leftAction_eq D).symm _ _ rfl
      HEq.rfl g.universal)

/-- The isomorphism of the two images of the middle category crosses pairs by the
half-braidings. -/
theorem middleCrosses_middleOf :
    Canon.MiddleCrosses (F := C.right) (G := D.left) (middleOf g) :=
  fun b y => g.middle_whiskerRight b y

/-- Currying and uncurrying keeps the projection monoidal. -/
@[instance_reducible]
def balancedBackMonoidal : (Functor.uncurry.obj (balancedBack g).functor).Monoidal :=
  uncurryCurryMonoidal (projOf g)

attribute [local instance] balancedBackMonoidal

/-- The balanced functor is the projection on morphisms of pairs. -/
theorem balancedBack_map {p q : C.carrier × D.carrier} (f : p ⟶ q) :
    (Functor.uncurry.obj (balancedBack g).functor).map f = (projOf g).map f :=
  uncurry_curry_map (projOf g) f

/-- The projection of a composition is a monoidal presentation of a composite. -/
theorem monoidalPresentation_balancedBack :
    PrTensor.CentralAlg.MonoidalPresentation (balancedBack g) where
  isUniversal := isRelativeDeligneKellyProduct_balancedBack g
  balancing_left a c d Y := by
    simp only [Transport.word, balancedBack_map]
    exact middleBalance_tensor_left (middleCrosses_middleOf g) c a d Y
  balancing_right X a c d := by
    simp only [Transport.word, balancedBack_map]
    exact middleBalance_tensor_right (middleCrosses_middleOf g) X c a d

/-- The central functor on the target of the projection built from those of `C` and `D`. -/
noncomputable abbrev presentedFunctor : A.carrier × E.bop.carrier ⥤ Center T.carrier :=
  (monoidalPresentation_balancedBack g).centralFunctor

/-- The restriction of the presented central functor to the first category. -/
noncomputable abbrev presentedLeft : A.carrier ⥤ Center T.carrier :=
  Prod.sectL A.carrier (𝟙_ E.bop.carrier) ⋙ presentedFunctor g

/-- The restriction of the presented central functor to the second category. -/
noncomputable abbrev presentedRight : E.bop.carrier ⥤ Center T.carrier :=
  Prod.sectR (𝟙_ A.carrier) E.bop.carrier ⋙ presentedFunctor g

/-- The isomorphism of the first restriction of the presented central functor with that of `T`,
before lifting to the centre. -/
noncomputable def leftForgetIso (a : A.carrier) :
    ((presentedLeft g).obj a).1 ≅ (T.left.obj a).1 :=
  (projOf g).mapIso ((sectLInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).app a) ≪≫
    (g.leftIso.app a).symm

/-- The isomorphism of the second restriction of the presented central functor with that of `T`,
before lifting to the centre. -/
noncomputable def rightForgetIso (e : E.bop.carrier) :
    ((presentedRight g).obj e).1 ≅ (T.right.obj e).1 :=
  (projOf g).mapIso ((sectRInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).app e) ≪≫
    (g.rightIso.app e).symm

/-- Images of half-braidings under the projection, before and after currying. -/
theorem imageHalfBraiding_balancedBack {Z : C.carrier × D.carrier} (h : HalfBraiding Z)
    (X : C.carrier × D.carrier) :
    (TensorCat.imageHalfBraiding (Functor.uncurry.obj (balancedBack g).functor) h X).hom =
      (TensorCat.imageHalfBraiding (projOf g) h X).hom := by
  rw [TensorCat.imageHalfBraiding_hom, TensorCat.imageHalfBraiding_hom, balancedBack_map]
  rfl

/-- Two squares of crossings in turn. -/
theorem crossing_square {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] {x y z q : K}
    {f : x ⟶ y} (e : z ≅ y) {σ : x ⊗ q ⟶ q ⊗ x} {τ : y ⊗ q ⟶ q ⊗ y} {ρ : z ⊗ q ⟶ q ⊗ z}
    (h₁ : f ▷ q ≫ τ = σ ≫ q ◁ f) (h₂ : ρ ≫ q ◁ e.hom = e.hom ▷ q ≫ τ) :
    (f ≫ e.inv) ▷ q ≫ ρ = σ ≫ q ◁ (f ≫ e.inv) := by
  have h : e.inv ▷ q ≫ ρ = τ ≫ q ◁ e.inv := by
    rw [← cancel_mono (q ◁ e.hom), Category.assoc, Category.assoc, h₂, inv_hom_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  rw [comp_whiskerRight, Category.assoc, h, reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp]

/-- A morphism of pairs of central objects followed by a crossing isomorphism commutes with the
half-braidings of the presented central functor. -/
theorem map_comp_inv_comm (p : A.carrier × E.bop.carrier) {Z : Center C.carrier}
    {W : Center D.carrier} (m : ((C.left.obj p.1).1, (D.right.obj p.2).1) ⟶ (Z.1, W.1))
    (h₁ : ∀ x, m.1 ▷ x ≫ (Z.2.β x).hom = ((C.left.obj p.1).2.β x).hom ≫ x ◁ m.1)
    (h₂ : ∀ x, m.2 ▷ x ≫ (W.2.β x).hom = ((D.right.obj p.2).2.β x).hom ≫ x ◁ m.2)
    {z : Center T.carrier} (e : z.1 ≅ (projOf g).obj (Z.1, W.1))
    (he : ∀ X : C.carrier × D.carrier, (z.2.β ((projOf g).obj X)).hom ≫
        (projOf g).obj X ◁ e.hom =
      e.hom ▷ (projOf g).obj X ≫ Canon.pairCrossing (projOf g) Z W X) (q : T.carrier) :
    ((projOf g).map m ≫ e.inv) ▷ q ≫ (z.2.β q).hom =
      (((presentedFunctor g).obj p).2.β q).hom ≫ q ◁ ((projOf g).map m ≫ e.inv) := by
  let S := monoidalPresentation_balancedBack g
  refine S.comm_of_app ((presentedFunctor g).obj p).2 z.2 _ (fun X => ?_) q
  refine crossing_square e (τ := (TensorCat.imageHalfBraiding (projOf g)
    (TensorCat.prodHalfBraiding Z.2 W.2) X).hom) ?_ (he X)
  refine Eq.trans (TensorCat.imageHalfBraiding_comm (projOf g)
    (MonoidalPresentation.pairCenter (C := C) (D := D) p).2 (TensorCat.prodHalfBraiding Z.2 W.2)
    m (fun x => Prod.hom_ext (h₁ x.1) (h₂ x.2)) X) ?_
  exact congrArg (· ≫ _) ((imageHalfBraiding_balancedBack g _ X).symm.trans
    (S.halfBraiding_app p X).symm)

/-- The comparison of the first restriction, in the centre. -/
noncomputable def leftComparison (a : A.carrier) :
    (presentedLeft g).obj a ⟶ T.left.obj a where
  f := (leftForgetIso g a).hom
  comm q := map_comp_inv_comm g (a, 𝟙_ E.bop.carrier) (Z := C.left.obj a) (W := 𝟙_ _)
    ((sectLInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).hom.app a)
    (fun _ => (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))
    (η_comp_forget_comm D.right)
    (g.leftIso.app a) (g.leftIso_crossing a) q

/-- The comparison of the second restriction, in the centre. -/
noncomputable def rightComparison (e : E.bop.carrier) :
    (presentedRight g).obj e ⟶ T.right.obj e where
  f := (rightForgetIso g e).hom
  comm q := map_comp_inv_comm g (𝟙_ A.carrier, e) (Z := 𝟙_ _) (W := D.right.obj e)
    ((sectRInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).hom.app e)
    (η_comp_forget_comm C.left)
    (fun _ => (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))
    (g.rightIso.app e) (g.rightIso_crossing e) q

/-- The isomorphism of the central structures for the first category, read on `C` and `T`. -/
abbrev leftIsoOf : T.left ⋙ Center.forget T.carrier ≅
    (C.left ⋙ Center.forget C.carrier) ⋙ Canon.inclLeft C.carrier D.carrier ⋙ projOf g :=
  g.leftIso

/-- The isomorphism of the central structures for the last category, read on `D` and `T`. -/
abbrev rightIsoOf : T.right ⋙ Center.forget T.carrier ≅
    (D.right ⋙ Center.forget D.carrier) ⋙ Canon.inclRight C.carrier D.carrier ⋙ projOf g :=
  g.rightIso

/-- The comparison of the first restrictions as a transformation into the underlying category. -/
noncomputable abbrev leftForgetHom :
    (Prod.sectL A.carrier (𝟙_ E.bop.carrier) ⋙ (C.left ⋙ Center.forget C.carrier).prod
        (D.right ⋙ Center.forget D.carrier)) ⋙ projOf g ⟶ T.left ⋙ Center.forget T.carrier :=
  Functor.whiskerRight (sectLInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).hom (projOf g) ≫
    (Functor.associator _ _ _).hom ≫ (leftIsoOf g).inv

/-- The comparison of the second restrictions as a transformation into the underlying category. -/
noncomputable abbrev rightForgetHom :
    (Prod.sectR (𝟙_ A.carrier) E.bop.carrier ⋙ (C.left ⋙ Center.forget C.carrier).prod
        (D.right ⋙ Center.forget D.carrier)) ⋙ projOf g ⟶ T.right ⋙ Center.forget T.carrier :=
  Functor.whiskerRight (sectRInclIso (C.left ⋙ Center.forget C.carrier)
      (D.right ⋙ Center.forget D.carrier)).hom (projOf g) ≫
    (Functor.associator _ _ _).hom ≫ (rightIsoOf g).inv

/-- The comparison of the first restrictions, componentwise. -/
theorem leftForgetHom_app (a : A.carrier) :
    (leftForgetHom g).app a = (leftForgetIso g a).hom :=
  congrArg (_ ≫ ·) (Category.id_comp _)

/-- The comparison of the second restrictions, componentwise. -/
theorem rightForgetHom_app (e : E.bop.carrier) :
    (rightForgetHom g).app e = (rightForgetIso g e).hom :=
  congrArg (_ ≫ ·) (Category.id_comp _)

/-- The first restriction of the presented central functor is that of `T`. -/
noncomputable def leftComparisonIso : (presentedLeft g) ≅ T.left :=
  NatIso.ofComponents
    (fun a => haveI : IsIso (leftComparison g a).f :=
        Iso.isIso_hom (leftForgetIso g a)
      Center.isoMk (leftComparison g a))
    fun {a a'} x => by
      apply Center.ext
      change (Functor.uncurry.obj (balancedBack g).functor).map _ ≫ (leftForgetIso g a').hom =
        (leftForgetIso g a).hom ≫ (T.left.map x).f
      rw [balancedBack_map, ← leftForgetHom_app, ← leftForgetHom_app]
      exact (leftForgetHom g).naturality x

/-- The second restriction of the presented central functor is that of `T`. -/
noncomputable def rightComparisonIso : (presentedRight g) ≅ T.right :=
  NatIso.ofComponents
    (fun e => haveI : IsIso (rightComparison g e).f :=
        Iso.isIso_hom (rightForgetIso g e)
      Center.isoMk (rightComparison g e))
    fun {e e'} x => by
      apply Center.ext
      change (Functor.uncurry.obj (balancedBack g).functor).map _ ≫ (rightForgetIso g e').hom =
        (rightForgetIso g e).hom ≫ (T.right.map x).f
      rw [balancedBack_map, ← rightForgetHom_app, ← rightForgetHom_app]
      exact (rightForgetHom g).naturality x

attribute [local instance] PrTensor.CentralAlg.MonoidalPresentation.centralFunctorMonoidal

/-- The comparison of the first restrictions is monoidal. -/
theorem isMonoidal_leftComparisonIso : NatTrans.IsMonoidal (leftComparisonIso g).hom := by
  have : NatTrans.IsMonoidal (leftIsoOf g).hom := g.leftIso_isMonoidal
  have := sectLInclIso_isMonoidal (C.left ⋙ Center.forget C.carrier)
    (D.right ⋙ Center.forget D.carrier)
  have h : NatTrans.IsMonoidal (leftForgetHom g) := inferInstance
  constructor
  · apply Center.ext
    change ((ε (Functor.uncurry.obj (balancedBack g).functor) ≫
        (Functor.uncurry.obj (balancedBack g).functor).map _) ≫
      (Functor.uncurry.obj (balancedBack g).functor).map _) ≫ (leftForgetIso g _).hom = _
    rw [balancedBack_map, balancedBack_map, ← leftForgetHom_app]
    change ((ε (projOf g) ≫ (projOf g).map _) ≫ (projOf g).map _) ≫ _ = _
    rw [Category.assoc (ε (projOf g)), ← (projOf g).map_comp]
    exact h.unit.trans (Category.id_comp _)
  · intro a a'
    apply Center.ext
    change ((μ (Functor.uncurry.obj (balancedBack g).functor) _ _ ≫
        (Functor.uncurry.obj (balancedBack g).functor).map _) ≫
      (Functor.uncurry.obj (balancedBack g).functor).map _) ≫ (leftForgetIso g _).hom =
        ((leftForgetIso g a).hom ⊗ₘ (leftForgetIso g a').hom) ≫ _
    rw [balancedBack_map, balancedBack_map, ← leftForgetHom_app, ← leftForgetHom_app,
      ← leftForgetHom_app]
    change ((μ (projOf g) _ _ ≫ (projOf g).map _) ≫ (projOf g).map _) ≫ _ = _
    rw [Category.assoc (μ (projOf g) _ _), ← (projOf g).map_comp]
    exact (h.tensor a a').trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The comparison of the second restrictions is monoidal. -/
theorem isMonoidal_rightComparisonIso : NatTrans.IsMonoidal (rightComparisonIso g).hom := by
  have : NatTrans.IsMonoidal (rightIsoOf g).hom := g.rightIso_isMonoidal
  have := sectRInclIso_isMonoidal (C.left ⋙ Center.forget C.carrier)
    (D.right ⋙ Center.forget D.carrier)
  have h : NatTrans.IsMonoidal (rightForgetHom g) := inferInstance
  constructor
  · apply Center.ext
    change ((ε (Functor.uncurry.obj (balancedBack g).functor) ≫
        (Functor.uncurry.obj (balancedBack g).functor).map _) ≫
      (Functor.uncurry.obj (balancedBack g).functor).map _) ≫ (rightForgetIso g _).hom = _
    rw [balancedBack_map, balancedBack_map, ← rightForgetHom_app]
    change ((ε (projOf g) ≫ (projOf g).map _) ≫ (projOf g).map _) ≫ _ = _
    rw [Category.assoc (ε (projOf g)), ← (projOf g).map_comp]
    exact h.unit.trans (Category.id_comp _)
  · intro e e'
    apply Center.ext
    change ((μ (Functor.uncurry.obj (balancedBack g).functor) _ _ ≫
        (Functor.uncurry.obj (balancedBack g).functor).map _) ≫
      (Functor.uncurry.obj (balancedBack g).functor).map _) ≫ (rightForgetIso g _).hom =
        ((rightForgetIso g e).hom ⊗ₘ (rightForgetIso g e').hom) ≫ _
    rw [balancedBack_map, balancedBack_map, ← rightForgetHom_app, ← rightForgetHom_app,
      ← rightForgetHom_app]
    change ((μ (projOf g) _ _ ≫ (projOf g).map _) ≫ (projOf g).map _) ≫ _ = _
    rw [Category.assoc (μ (projOf g) _ _), ← (projOf g).map_comp]
    exact (h.tensor e e').trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The presented central functor is that of `T`. -/
noncomputable def centralComparisonIso : presentedFunctor g ≅ T.functor :=
  (PrTensorLemmas.prodSectIso (presentedFunctor g)).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod (leftComparisonIso g) (rightComparisonIso g))
      (tensor (Center T.carrier)) ≪≫
    PrTensorLemmas.prodSectIso T.functor

/-- The comparison of the central functors is monoidal. -/
theorem isMonoidal_centralComparisonIso : NatTrans.IsMonoidal (centralComparisonIso g).hom := by
  have := isMonoidal_leftComparisonIso g
  have := isMonoidal_rightComparisonIso g
  have : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso (presentedFunctor g)).hom :=
    PrTensorLemmas.isMonoidal_prodSectIso _ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      (monoidalPresentation_balancedBack g).isProdBraided_centralFunctor
  have : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso T.functor).hom :=
    PrTensorLemmas.isMonoidal_prodSectIso _ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      T.isProdBraided
  have : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso (presentedFunctor g)).symm.hom :=
    (inferInstance : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso (presentedFunctor g)).inv)
  have : NatTrans.IsMonoidal (NatIso.prod (leftComparisonIso g) (rightComparisonIso g)).hom :=
    { unit := Prod.hom_ext (isMonoidal_leftComparisonIso g).unit
        (isMonoidal_rightComparisonIso g).unit
      tensor := fun p q => Prod.hom_ext ((isMonoidal_leftComparisonIso g).tensor p.1 q.1)
        ((isMonoidal_rightComparisonIso g).tensor p.2 q.2) }
  have : NatTrans.IsMonoidal (Functor.isoWhiskerRight
      (NatIso.prod (leftComparisonIso g) (rightComparisonIso g)) (tensor (Center T.carrier))).hom :=
    NatTrans.IsMonoidal.whiskerRight (τ := (NatIso.prod (leftComparisonIso g)
      (rightComparisonIso g)).hom)
  have : NatTrans.IsMonoidal ((Functor.isoWhiskerRight
      (NatIso.prod (leftComparisonIso g) (rightComparisonIso g)) (tensor (Center T.carrier))) ≪≫
        PrTensorLemmas.prodSectIso T.functor).hom :=
    NatTrans.IsMonoidal.comp _ _
  exact NatTrans.IsMonoidal.comp _ _

/-- The comparison of the central functors in the underlying category of `T`. -/
noncomputable def centralForgetIso :
    MonoidalPresentation.centralObjFunctor (balancedBack g) ≅
      T.functor ⋙ Center.forget T.carrier :=
  NatIso.ofComponents (fun _ => Iso.refl _) ≪≫
    Functor.isoWhiskerRight (centralComparisonIso g) (Center.forget T.carrier)

/-- The comparison of the central functors in the underlying category is monoidal. -/
theorem isMonoidal_centralForgetIso : NatTrans.IsMonoidal (centralForgetIso g).hom := by
  have := isMonoidal_centralComparisonIso g
  have h : NatTrans.IsMonoidal (Functor.whiskerRight (centralComparisonIso g).hom
      (Center.forget T.carrier)) := inferInstance
  have h' := (monoidalPresentation_balancedBack g).isMonoidal_refl
  constructor
  · change ε (MonoidalPresentation.centralObjFunctor (balancedBack g)) ≫
      (𝟙 _ ≫ (Functor.whiskerRight (centralComparisonIso g).hom (Center.forget T.carrier)).app _) =
        _
    refine Eq.trans ((congrArg (_ ≫ ·) (Category.id_comp _))) ?_
    refine Eq.trans (congrArg (· ≫ _) ?_) h.unit
    exact (Category.comp_id _).symm.trans h'.unit
  · intro p q
    change μ (MonoidalPresentation.centralObjFunctor (balancedBack g)) p q ≫
        (𝟙 _ ≫ (Functor.whiskerRight (centralComparisonIso g).hom
          (Center.forget T.carrier)).app _) =
      ((𝟙 _ ≫ (Functor.whiskerRight (centralComparisonIso g).hom
          (Center.forget T.carrier)).app p) ⊗ₘ
        (𝟙 _ ≫ (Functor.whiskerRight (centralComparisonIso g).hom
          (Center.forget T.carrier)).app q)) ≫ _
    refine Eq.trans (congrArg (_ ≫ ·) (Category.id_comp _)) ?_
    refine Eq.trans ?_ (congrArg₂ (fun s t => (s ⊗ₘ t) ≫ _)
      (Category.id_comp _) (Category.id_comp _)).symm
    refine Eq.trans (congrArg (· ≫ _) ?_) (h.tensor p q)
    exact ((Category.comp_id _).symm.trans (h'.tensor p q)).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))

/-- A `Canon.CentralAlgebraComposition` as a `PrTensor.CentralAlg.Composite`. -/
noncomputable def compositeBack : PrTensor.CentralAlg.Composite C D T where
  balanced := balancedBack g
  isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_balancedBack g
  monoidal := balancedBackMonoidal g
  balancing_tensor_left := (monoidalPresentation_balancedBack g).toComposite.balancing_tensor_left
  balancing_tensor_right :=
    (monoidalPresentation_balancedBack g).toComposite.balancing_tensor_right
  centralIso := centralForgetIso g
  centralIso_isMonoidal := isMonoidal_centralForgetIso g
  centralIso_halfBraiding p c d := by
    have hc := ((centralComparisonIso g).hom.app p).comm
      ((Functor.uncurry.obj (balancedBack g).functor).obj (c, d))
    change (𝟙 _ ≫ ((centralComparisonIso g).hom.app p).f) ▷ _ ≫ _ =
      _ ≫ _ ≫ _ ≫ _ ◁ (𝟙 _ ≫ ((centralComparisonIso g).hom.app p).f)
    rw [Category.id_comp]
    refine hc.trans ?_
    refine (congrArg (· ≫ _)
      ((monoidalPresentation_balancedBack g).halfBraiding_app p (c, d))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The comparison of the central functors at a first pair. -/
theorem centralForgetIso_hom_app_fst (a : A.carrier) :
    (centralForgetIso g).hom.app (a, 𝟙_ E.bop.carrier) = (leftForgetIso g a).hom := by
  have hr : ε (presentedFunctor g) ≫ (rightComparisonIso g).hom.app (𝟙_ E.bop.carrier) =
      ε T.functor := by
    have h := (isMonoidal_rightComparisonIso g).unit
    have e₁ : ε (presentedRight g) = ε (presentedFunctor g) :=
      (congrArg (ε (presentedFunctor g) ≫ ·) ((presentedFunctor g).map_id _)).trans
        (Category.comp_id _)
    have e₂ : ε T.right = ε T.functor :=
      (congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)
    rw [← e₁, ← e₂]
    exact h
  exact (Category.id_comp _).trans (congrArg Center.Hom.f
    (prodSectIso_fst (T₁ := presentedFunctor g) (T₂ := T.functor)
      ((leftComparisonIso g).hom.app a) _ hr))

/-- The comparison of the central functors at a second pair. -/
theorem centralForgetIso_hom_app_snd (e : E.bop.carrier) :
    (centralForgetIso g).hom.app (𝟙_ A.carrier, e) = (rightForgetIso g e).hom := by
  have hl : ε (presentedFunctor g) ≫ (leftComparisonIso g).hom.app (𝟙_ A.carrier) =
      ε T.functor := by
    have h := (isMonoidal_leftComparisonIso g).unit
    have e₁ : ε (presentedLeft g) = ε (presentedFunctor g) :=
      (congrArg (ε (presentedFunctor g) ≫ ·) ((presentedFunctor g).map_id _)).trans
        (Category.comp_id _)
    have e₂ : ε T.left = ε T.functor :=
      (congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)
    rw [← e₁, ← e₂]
    exact h
  exact (Category.id_comp _).trans (congrArg Center.Hom.f
    (prodSectIso_snd (T₁ := presentedFunctor g) (T₂ := T.functor)
      ((rightComparisonIso g).hom.app e) _ hl))

/-- The middle isomorphism of the composite given by a composition is the one of the
composition. -/
theorem compositeMiddle_compositeBack (b : B.carrier) :
    (compositeMiddle (compositeBack g)).hom.app b = (middleOf g).hom.app b := by
  refine Eq.trans (b := (projOf g).map ((λ_ (C.right.obj b).1).inv ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
      (Canon.middleBalance (middleOf g) (𝟙_ C.carrier) b (𝟙_ D.carrier)).hom ≫
        (projOf g).map (𝟙 (𝟙_ C.carrier) ×ₘ (ρ_ (D.left.obj b).1).hom))
    (congrArg₂ (fun s t => s ≫ (Canon.middleBalance (middleOf g) (𝟙_ C.carrier) b
        (𝟙_ D.carrier)).hom ≫ t)
      (balancedBack_map g ((λ_ (C.right.obj b).1).inv ×ₘ 𝟙 (𝟙_ D.carrier)))
      (balancedBack_map g (𝟙 (𝟙_ C.carrier) ×ₘ (ρ_ (D.left.obj b).1).hom))) ?_
  exact middleBalance_unit (middleCrosses_middleOf g) b

/-- The left comparison of the composite given by a composition is the one of the composition. -/
theorem compositeLeftIso_compositeBack (a : A.carrier) :
    (compositeLeftIso (compositeBack g)).hom.app a = (leftIsoOf g).hom.app a := by
  rw [compositeLeftIso_hom_app]
  refine (Iso.inv_comp_eq ((centralForgetIso g).app (a, 𝟙_ E.bop.carrier))).2 ?_
  change (Functor.uncurry.obj (balancedBack g).functor).map _ = _
  rw [balancedBack_map]
  refine Eq.trans ?_ (congrArg (· ≫ (leftIsoOf g).hom.app a)
    (centralForgetIso_hom_app_fst g a)).symm
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((leftIsoOf g).inv_hom_id_app a)).trans (Category.comp_id _))).symm

/-- The right comparison of the composite given by a composition is the one of the composition. -/
theorem compositeRightIso_compositeBack (e : E.carrier) :
    (compositeRightIso (compositeBack g)).hom.app e = (rightIsoOf g).hom.app e := by
  rw [compositeRightIso_hom_app]
  refine (Iso.inv_comp_eq ((centralForgetIso g).app (𝟙_ A.carrier, e))).2 ?_
  change (Functor.uncurry.obj (balancedBack g).functor).map _ = _
  rw [balancedBack_map]
  refine Eq.trans ?_ (congrArg (· ≫ (rightIsoOf g).hom.app e)
    (centralForgetIso_hom_app_snd g e)).symm
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((rightIsoOf g).inv_hom_id_app e)).trans (Category.comp_id _))).symm

/-- The composite given by a composition is that composition. -/
theorem algComposition_compositeBack : algComposition (compositeBack g) = g := by
  refine composition_ext (Functor.uncurry_obj_curry_obj (projOf g)) ?_ (fun x y => ?_)
    (fun b => ?_) (fun a => ?_) (fun e => ?_)
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · exact (Category.comp_id _).trans
      ((compositeMiddle_compositeBack g b).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (compositeLeftIso_compositeBack g a)
  · exact (Category.comp_id _).trans (compositeRightIso_compositeBack g e)

end BraidedDualizability
