/-
The category of states on the bounding circle and the braided categories that it gives.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Discs
import Canon.Lemmas.CircleCore.Fillings.StrictStates

/-!
# Comparisons of braided categories with states

For a strict theory with an injectively fibrant target, comparisons that exhibit a braided category
`B` as the value at the bounding circle give an equivalence of the category of states with `B`. It
carries the products of states on discs to tensor products. Conversely such an equivalence gives
comparisons.

## Main definitions

* `AdditionalLemmas.Discs.Comparisons.comp`: comparisons with a braided equivalent category.
* `AdditionalLemmas.Discs.Comparisons.value`: the equivalence from states to the braided category.
* `AdditionalLemmas.Discs.Comparisons.ofStates`, `AdditionalLemmas.Discs.Comparisons.ofValue`: comparisons
  from an equivalence with products.
-/

universe v w v' w'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.Discs

/-- An associative product stays so under isomorphisms. -/
theorem assoc_of_iso {B : Type*} [Category* B] [MonoidalCategory B]
    {a b c ab bc abc a' b' c' ab' bc' abc' : B} (x : a' ⟶ a) (y : b' ⟶ b) (z : c' ⟶ c)
    (u : ab ≅ ab') (v : bc ≅ bc') (w : abc ⟶ abc') {p : a ⊗ b ⟶ ab} {q : ab ⊗ c ⟶ abc}
    {r : b ⊗ c ⟶ bc} {s : a ⊗ bc ⟶ abc} (e : p ▷ c ≫ q = (α_ a b c).hom ≫ a ◁ r ≫ s) :
    ((x ⊗ₘ y) ≫ p ≫ u.hom) ▷ c' ≫ (u.inv ⊗ₘ z) ≫ q ≫ w =
      (α_ a' b' c').hom ≫ a' ◁ ((y ⊗ₘ z) ≫ r ≫ v.hom) ≫ (x ⊗ₘ v.inv) ≫ s ≫ w := by
  have h₁ : ((x ⊗ₘ y) ≫ p ≫ u.hom) ▷ c' ≫ (u.inv ⊗ₘ z) = ((x ⊗ₘ y) ⊗ₘ z) ≫ p ▷ c := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have h₂ : a' ◁ ((y ⊗ₘ z) ≫ r ≫ v.hom) ≫ (x ⊗ₘ v.inv) = (x ⊗ₘ (y ⊗ₘ z)) ≫ a ◁ r := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% e, associator_naturality_assoc]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- Products of the values of one functor on states are products of those of an isomorphic one. -/
def Products.ofIso {V V' : hoCat (Fill f circle) ⥤ B} (i : V ≅ V')
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) :
    Products f (fun r => V'.obj (hoCat.mk r)) fun r => V'.map r.hom where
  product {_ r₁ r₂ r _ _ _} h := (i.symm.app (hoCat.mk r₁) ⊗ᵢ i.symm.app (hoCat.mk r₂)) ≪≫
    P.product h ≪≫ i.app (hoCat.mk r)
  natural h := by
    have e := P.natural h
    simp only [Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, i.inv.naturality, i.inv.naturality,
      ← tensorHom_comp_tensorHom_assoc, reassoc_of% e, i.hom.naturality]
  isotopy h h' h₁ h₂ h₃ := by rw [P.isotopy h h' h₁ h₂ h₃]
  raise h h' h₁ h₂ h₃ := by rw [P.raise h h' h₁ h₂ h₃]
  assoc h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄ :=
    assoc_of_iso _ _ _ (i.app _) (i.app _) _ (P.assoc h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄)
  braiding h h' a₁ a₂ := by
    have e := P.braiding h h' a₁ a₂
    simp only [Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom]
    rw [← BraidedCategory.braiding_naturality_assoc, e, Category.assoc]
  disc h h' := (P.disc h h').map (· ≪≫ i.app _)

section Transport

variable {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']

/-- Braided functors preserve products of states. -/
def Products.comp {V : Chain (Fill f circle) 0 → B}
    {hom : ∀ r : Chain (Fill f circle) 1, V (r.vertex 0) ⟶ V (r.vertex 1)} (P : Products f V hom)
    (H : B ⥤ B') [H.Braided] : Products f (fun r => H.obj (V r)) fun r => H.map (hom r) where
  product h := Functor.Monoidal.μIso H _ _ ≪≫ H.mapIso (P.product h)
  natural h := by
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← H.map_comp, P.natural h, H.map_comp]
  isotopy h h' h₁ h₂ h₃ := by rw [P.isotopy h h' h₁ h₂ h₃]
  raise h h' h₁ h₂ h₃ := by rw [P.raise h h' h₁ h₂ h₃]
  assoc h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄ := by
    have e := congrArg H.map (P.assoc h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄)
    simp only [H.map_comp] at e
    simp [e]
  braiding h h' a₁ a₂ := by
    have e := congrArg H.map (P.braiding h h' a₁ a₂)
    simp only [H.map_comp, Functor.map_braiding] at e
    simp [e]
  disc h h' := (P.disc h h').map (Functor.Monoidal.εIso H ≪≫ H.mapIso ·)

/-- **Braided equivalent categories** are both values at the bounding circle or neither is. -/
def Comparisons.comp (C : Comparisons f B) (H : B ⥤ B') [H.Braided] [H.IsEquivalence] :
    Comparisons f B' where
  __ := C
  functor := C.functor ⋙ H
  isEquivalence :=
    have := C.isEquivalence
    inferInstance
  products := C.products.comp H

end Transport

namespace Comparisons

/-- Comparisons from an equivalence of the category of states with `B` and products of the objects
that states give. -/
@[simps]
def ofStates {u : (R.obj (1 : ℕ)).Obj} {g h : ((R.obj (1 : ℕ)).homSpace u u).Obj}
    (s : Fill f circle ⟶ ((R.obj (1 : ℕ)).homSpace u u).homSpace g h)
    (hs : ∀ k, ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _))
    [(hoCat.map s).IsEquivalence] (V : hoCat (Fill f circle) ⥤ B) [V.IsEquivalence]
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) : Comparisons f B where
  unit := u
  source := g
  target := h
  state := s
  state_app := hs
  functor := (hoCat.map s).inv ⋙ V
  isEquivalence := inferInstance
  products := P.ofIso ((hoCat.map s).asEquivalence.funInvIdAssoc V).symm

variable (c : Comparisons f B)

/-- The object of `B` that a state on the bounding circle gives. -/
abbrev value : hoCat (Fill f circle) ⥤ B :=
  hoCat.map c.state ⋙ c.functor

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)

include h₀ hR hR' in
/-- **The braided category is that of states** on the bounding circle. -/
theorem isEquivalence_value (T : (Fill f circle).Obj) : c.value.IsEquivalence := by
  have := c.isEquivalence
  have : (hoCat.map c.state).IsEquivalence :=
    isEquivalence_map_of_isStrict (fun K L => (h₀ K L).some.instSubsingleton)
      (h₀ _ _).some.default hR (hR'.1 (1 : ℕ)) (objMap_gridsHom_curve f
        (bordLoop boundingCircle hasEmptyEnds_boundingCircle)) T c.state c.state_app
  infer_instance

/-- Comparisons from an equivalence of the category of states with `B` and products, for a theory
with injectively fibrant values. -/
def ofValue (T : (Fill f circle).Obj) (V : hoCat (Fill f circle) ⥤ B) [V.IsEquivalence]
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) : Comparisons f B :=
  let p := bordLoop boundingCircle hasEmptyEnds_boundingCircle
  have h K L := (h₀ K L).some.instSubsingleton
  let e := (h₀ (op (zeroIndex 3)) (op ⦋0⦌)).some.default
  let s : Fill f circle ⟶ _ := Fill.toTwoHom h e p
  have : (hoCat.map s).IsEquivalence := isEquivalence_map_of_isStrict h e hR (hR'.1 (1 : ℕ))
    (objMap_gridsHom_curve f p) T s (exists_isStrict_fillToTwoHom h e p)
  .ofStates s (exists_isStrict_fillToTwoHom h e p) V P

end Comparisons

end AdditionalLemmas.Discs

end
