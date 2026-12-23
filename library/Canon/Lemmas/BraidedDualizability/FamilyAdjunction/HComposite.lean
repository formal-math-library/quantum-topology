/-
Horizontal composites of centered bimodules of families.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Centered
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Exchange
import Canon.Lemmas.BraidedDualizability.FamilyDual.AlgebraProduct
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.PrTensor.HComposite

/-!
# Horizontal composites of centered bimodules of families

* `FamilyDual.leftAt`, `FamilyDual.rightAt`: the exchanges of acting members with the objects
  acted on in one degree, with their laws.
* `FamilyDual.hcompositeBalanced`: the pointwise tensor product, balanced for the actions on two
  centered bimodules of families.
* `FamilyDual.famHComposite`: where it is universal, it presents a centered bimodule of families
  as a horizontal composite of two.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] famPreadditive famLinear endofunctorMonoidalCategory sectLMonoidal
  sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction CentralAlg.Composite.monoidal
  CenteredBimod.leftAction CenteredBimod.rightAction

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- For a symmetry the inverse exchange is an exchange. -/
theorem tensorδ_eq_tensorμ (X Y Z W : C) : tensorδ X Y Z W = tensorμ X Z Y W := by
  simp [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The braiding of two pairs is the pair of braidings between the exchanges. -/
theorem braiding_eq_exchange {P P₂ L L₂ : C} (e : P ⟶ L) (e₂ : P₂ ⟶ L₂) (e' : L ⟶ P)
    (e₂' : L₂ ⟶ P₂)
    (he : e ≫ e' = 𝟙 P) (he₂ : e₂ ≫ e₂' = 𝟙 P₂) (M N : C) :
    (β_ (P ⊗ P₂) (M ⊗ N)).hom =
      (e ⊗ₘ e₂) ▷ (M ⊗ N) ≫ tensorδ L M L₂ N ≫ ((β_ L M).hom ⊗ₘ 𝟙 (L₂ ⊗ N)) ≫
        (𝟙 (M ⊗ L) ⊗ₘ (β_ L₂ N).hom) ≫ tensorμ M L N L₂ ≫ (M ⊗ N) ◁ (e' ⊗ₘ e₂') := by
  rw [tensorδ_eq_tensorμ, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
    reassoc_of% (TensorCat.tensorμ_comp_braiding_iff L L₂ M N).2
      (by rw [SymmetricCategory.symmetry, id_whiskerRight, whiskerLeft_id]),
    ← tensorδ_eq_tensorμ M L N L₂]
  rw [tensorδ_tensorμ_assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom, he, he₂, id_tensorHom_id,
    whiskerLeft_id, Category.comp_id]

end Symmetric

variable {k : Type u} [Field k]

variable {K K₂ : Type u}

/-- The exchange of two acting members with two objects, with the degrees identified. -/
noncomputable def leftAt (X : Fam k K) (Y : Fam k K₂) {x x' : K} (hx : x = x') {y y' : K₂}
    (hy : y = y') (M N : ModuleCat.{u} k) :
    (X x' ⊗ M) ⊗ (Y y' ⊗ N) ≅ (X x ⊗ Y y) ⊗ (M ⊗ N) :=
  exchangeIso (X x') M (Y y') N ≪≫
    whiskerRightIso (tensorIso (eqToIso (congrArg X hx.symm)) (eqToIso (congrArg Y hy.symm))) _

/-- The exchange of two objects with two members acting from the right, with the degrees
identified. -/
noncomputable def rightAt (X : Fam k K) (Y : Fam k K₂) {x x' : K} (hx : x = x') {y y' : K₂}
    (hy : y = y') (M N : ModuleCat.{u} k) :
    (M ⊗ X x') ⊗ (N ⊗ Y y') ≅ (M ⊗ N) ⊗ (X x ⊗ Y y) :=
  exchangeIso M (X x') N (Y y') ≪≫
    whiskerLeftIso _ (tensorIso (eqToIso (congrArg X hx.symm)) (eqToIso (congrArg Y hy.symm)))

/-- With the degrees equal the left exchange is the middle-four exchange. -/
theorem leftAt_rfl (X : Fam k K) (Y : Fam k K₂) (x : K) (y : K₂) (M N : ModuleCat.{u} k) :
    (leftAt X Y (rfl : x = x) (rfl : y = y) M N).hom = tensorμ (X x) M (Y y) N := by
  simp [leftAt, exchangeIso]

/-- With the degrees equal the inverse left exchange is the inverse middle-four exchange. -/
theorem leftAt_inv_rfl (X : Fam k K) (Y : Fam k K₂) (x : K) (y : K₂) (M N : ModuleCat.{u} k) :
    (leftAt X Y (rfl : x = x) (rfl : y = y) M N).inv = tensorδ (X x) M (Y y) N := by
  simp [leftAt, exchangeIso, tensorδ_eq_tensorμ]

/-- With the degrees equal the right exchange is the middle-four exchange. -/
theorem rightAt_rfl (X : Fam k K) (Y : Fam k K₂) (x : K) (y : K₂) (M N : ModuleCat.{u} k) :
    (rightAt X Y (rfl : x = x) (rfl : y = y) M N).hom = tensorμ M (X x) N (Y y) := by
  simp [rightAt, exchangeIso]

/-- The left exchange is natural, in one degree. -/
theorem leftAt_naturality {X X' : Fam k K} {Y Y' : Fam k K₂} (φ : X ⟶ X') (ψ : Y ⟶ Y') {x x' : K}
    {y y' : K₂} (hx : x = x') (hy : y = y') {M M' N N' : ModuleCat.{u} k} (g : M ⟶ M')
    (h : N ⟶ N') :
    ((φ x' ⊗ₘ g) ⊗ₘ 𝟙 (Y y' ⊗ N)) ≫ (𝟙 (X' x' ⊗ M') ⊗ₘ (ψ y' ⊗ₘ h)) ≫
        (leftAt X' Y' hx hy M' N').hom =
      (leftAt X Y hx hy M N).hom ≫
        (((φ x ⊗ₘ 𝟙 (Y y)) ≫ (𝟙 (X' x) ⊗ₘ ψ y)) ⊗ₘ
          ((g ⊗ₘ 𝟙 N) ≫ (𝟙 M' ⊗ₘ h))) := by
  subst hx hy
  rw [leftAt_rfl, leftAt_rfl]
  simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp]
  exact tensorμ_natural _ _ _ _

/-- The left exchange is associative, in one degree. -/
theorem leftAt_associativity (X X' : Fam k K) (Y Y' : Fam k K₂) {x x' : K} {y y' : K₂}
    (hx : x = x') (hy : y = y') (M N : ModuleCat.{u} k) :
    ((α_ (X x') (X' x') M).hom ⊗ₘ 𝟙 ((Y y' ⊗ Y' y') ⊗ N)) ≫
        (𝟙 (X x' ⊗ (X' x' ⊗ M)) ⊗ₘ (α_ (Y y') (Y' y') N).hom) ≫
          (leftAt X Y hx hy (X' x' ⊗ M) (Y' y' ⊗ N)).hom ≫
            (X x ⊗ Y y) ◁ (leftAt X' Y' hx hy M N).hom =
      (leftAt (X ⊗ X') (Y ⊗ Y') hx hy M N).hom ≫
        tensorδ (X x) (Y y) (X' x) (Y' y) ▷ (M ⊗ N) ≫
          (α_ (X x ⊗ Y y) (X' x ⊗ Y' y) (M ⊗ N)).hom := by
  subst hx hy
  rw [leftAt_rfl, leftAt_rfl, leftAt_rfl, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, ← associator_monoidal]
  rw [tensorδ_eq_tensorμ]
  rfl

/-- The left exchange at the units is the product of the unitors, in one degree. -/
theorem leftAt_unitality {x x' : K} {y y' : K₂} (hx : x = x') (hy : y = y')
    (M N : ModuleCat.{u} k) :
    (leftAt (𝟙_ (Fam k K)) (𝟙_ (Fam k K₂)) hx hy M N).hom ≫
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom ▷ (M ⊗ N) ≫ (λ_ (M ⊗ N)).hom =
      ((λ_ M).hom ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k) ⊗ N)) ≫ (𝟙 M ⊗ₘ (λ_ N).hom) := by
  subst hx hy
  rw [leftAt_rfl, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  exact (leftUnitor_monoidal M N).symm

/-- The two exchanges commute through the associators, in one degree. -/
theorem leftAt_rightAt {L L₂ : Type u} (X : Fam k K) (Y : Fam k K₂) (D : Fam k L) (D₂ : Fam k L₂)
    {x x' : K} {y y' : K₂} {z z' : L} {w w' : L₂} (hx : x = x') (hy : y = y') (hz : z = z')
    (hw : w = w') (M N : ModuleCat.{u} k) :
    ((α_ (X x') M (D z')).hom ⊗ₘ 𝟙 ((Y y' ⊗ N) ⊗ D₂ w')) ≫
        (𝟙 (X x' ⊗ (M ⊗ D z')) ⊗ₘ (α_ (Y y') N (D₂ w')).hom) ≫
          (leftAt X Y hx hy (M ⊗ D z') (N ⊗ D₂ w')).hom ≫
            (X x ⊗ Y y) ◁ (rightAt D D₂ hz hw M N).hom =
      (rightAt D D₂ hz hw (X x' ⊗ M) (Y y' ⊗ N)).hom ≫
        (leftAt X Y hx hy M N).hom ▷ (D z ⊗ D₂ w) ≫
          (α_ (X x ⊗ Y y) (M ⊗ N) (D z ⊗ D₂ w)).hom := by
  subst hx hy hz hw
  rw [leftAt_rfl, leftAt_rfl, rightAt_rfl, rightAt_rfl, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp, associator_monoidal]

/-- The right exchange is natural, in one degree. -/
theorem rightAt_naturality {X X' : Fam k K} {Y Y' : Fam k K₂} (φ : X ⟶ X') (ψ : Y ⟶ Y')
    {x x' : K} {y y' : K₂} (hx : x = x') (hy : y = y') {M M' N N' : ModuleCat.{u} k}
    (g : M ⟶ M') (h : N ⟶ N') :
    ((g ⊗ₘ φ x') ⊗ₘ 𝟙 (N ⊗ Y y')) ≫ (𝟙 (M' ⊗ X' x') ⊗ₘ (h ⊗ₘ ψ y')) ≫
        (rightAt X' Y' hx hy M' N').hom =
      (rightAt X Y hx hy M N).hom ≫
        (((g ⊗ₘ 𝟙 N) ≫ (𝟙 M' ⊗ₘ h)) ⊗ₘ
          ((φ x ⊗ₘ 𝟙 (Y y)) ≫ (𝟙 (X' x) ⊗ₘ ψ y))) := by
  subst hx hy
  rw [rightAt_rfl, rightAt_rfl]
  simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp]
  exact tensorμ_natural _ _ _ _

/-- The right exchange is associative, in one degree. -/
theorem rightAt_associativity (X X' : Fam k K) (Y Y' : Fam k K₂) {x x' : K} {y y' : K₂}
    (hx : x = x') (hy : y = y') (M N : ModuleCat.{u} k) :
    ((α_ M (X x') (X' x')).inv ⊗ₘ 𝟙 (N ⊗ (Y y' ⊗ Y' y'))) ≫
        (𝟙 ((M ⊗ X x') ⊗ X' x') ⊗ₘ (α_ N (Y y') (Y' y')).inv) ≫
          (rightAt X' Y' hx hy (M ⊗ X x') (N ⊗ Y y')).hom ≫
            (rightAt X Y hx hy M N).hom ▷ (X' x ⊗ Y' y) =
      (rightAt (X ⊗ X') (Y ⊗ Y') hx hy M N).hom ≫
        (M ⊗ N) ◁ tensorδ (X x) (Y y) (X' x) (Y' y) ≫
          (α_ (M ⊗ N) (X x ⊗ Y y) (X' x ⊗ Y' y)).inv := by
  subst hx hy
  rw [rightAt_rfl, rightAt_rfl, rightAt_rfl, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, tensorδ_eq_tensorμ, ← cancel_mono (α_ (M ⊗ N) (X x ⊗ Y y) _).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [associator_monoidal, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]
  rfl

/-- The right exchange at the units is the product of the unitors, in one degree. -/
theorem rightAt_unitality {x x' : K} {y y' : K₂} (hx : x = x') (hy : y = y')
    (M N : ModuleCat.{u} k) :
    (rightAt (𝟙_ (Fam k K)) (𝟙_ (Fam k K₂)) hx hy M N).hom ≫
        (M ⊗ N) ◁ (λ_ (𝟙_ (ModuleCat.{u} k))).hom ≫ (ρ_ (M ⊗ N)).hom =
      ((ρ_ M).hom ⊗ₘ 𝟙 (N ⊗ 𝟙_ (ModuleCat.{u} k))) ≫ (𝟙 M ⊗ₘ (ρ_ N).hom) := by
  subst hx hy
  rw [rightAt_rfl, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  exact (rightUnitor_monoidal M N).symm

/-- Moving a middle member between the objects acted on commutes with the left exchange, up to
its half-braiding, in one degree. -/
theorem balancing_leftAt {T : Type u} (c₁ : Fam k K) (c₂ : Fam k K₂) (w : Fam k T) {x x' : K}
    {y y' : K₂} (hx : x = x') (hy : y = y') {t t' : T} (hsq : t = t') (M N : ModuleCat.{u} k) :
    (leftAt c₁ c₂ hx hy (M ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ w t)) N).hom ≫
        (c₁ x ⊗ c₂ y) ◁ (move M N (eqToIso (congrArg w hsq))).hom =
      ((α_ (c₁ x') M (𝟙_ (ModuleCat.{u} k) ⊗ w t)).inv ⊗ₘ 𝟙 (c₂ y' ⊗ N)) ≫
        (move (c₁ x' ⊗ M) (c₂ y' ⊗ N) (eqToIso (congrArg w hsq))).hom ≫
          (𝟙 (c₁ x' ⊗ M) ⊗ₘ ((α_ (w t' ⊗ 𝟙_ (ModuleCat.{u} k)) (c₂ y') N).inv ≫
              (β_ (w t' ⊗ 𝟙_ (ModuleCat.{u} k)) (c₂ y')).hom ▷ N ≫
                (α_ (c₂ y') (w t' ⊗ 𝟙_ (ModuleCat.{u} k)) N).hom)) ≫
            (leftAt c₁ c₂ hx hy M ((w t' ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ N)).hom := by
  subst hx hy hsq
  rw [leftAt_rfl, leftAt_rfl, move_hom, move_hom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  exact balancing_tensorμ_left _ _ _ _ _

/-- Moving a middle member between the objects acted on commutes with the right exchange, up to
its half-braiding, in one degree. -/
theorem balancing_rightAt {T : Type u} (d₁ : Fam k K) (d₂ : Fam k K₂) (w : Fam k T) {x x' : K}
    {y y' : K₂} (hx : x = x') (hy : y = y') {t t' : T} (hsq : t = t') (M N : ModuleCat.{u} k) :
    (rightAt d₁ d₂ hx hy (M ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ w t)) N).hom ≫
        (move M N (eqToIso (congrArg w hsq))).hom ▷ (d₁ x ⊗ d₂ y) =
      (((α_ M (𝟙_ (ModuleCat.{u} k) ⊗ w t) (d₁ x')).hom ≫
            M ◁ (β_ (𝟙_ (ModuleCat.{u} k) ⊗ w t) (d₁ x')).hom ≫
              (α_ M (d₁ x') (𝟙_ (ModuleCat.{u} k) ⊗ w t)).inv) ⊗ₘ 𝟙 (N ⊗ d₂ y')) ≫
        (move (M ⊗ d₁ x') (N ⊗ d₂ y') (eqToIso (congrArg w hsq))).hom ≫
          (𝟙 (M ⊗ d₁ x') ⊗ₘ (α_ (w t' ⊗ 𝟙_ (ModuleCat.{u} k)) N (d₂ y')).inv) ≫
            (rightAt d₁ d₂ hx hy M ((w t' ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ N)).hom := by
  subst hx hy hsq
  rw [rightAt_rfl, rightAt_rfl, move_hom, move_hom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  exact balancing_tensorμ_right _ _ _ _ _

/-- Moving a middle member between the objects acting on the right is moving it between those
acted on, in one degree. -/
theorem rightAt_balancing {T U : Type u} (q : K → T) (p₂ : K₂ → T) (d₁ : Fam k K) (d₂ : Fam k K₂)
    (w : Fam k T) {x x' : K} {y y' : K₂} (hx : x = x') (hy : y = y') {u₀ u₁ : U} {t : T}
    (hD : q x = p₂ y) (hu : u₀ = u₁) (hf₂ : t = p₂ y') (hsq : q x' = t) (M N : ModuleCat.{u} k) :
    (rightAt (fun i => d₁ i ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ w (q i))) d₂ hx hy M N).hom ≫
        (M ⊗ N) ◁ (move (d₁ x) (d₂ y) (eqToIso (congrArg w hD))).hom =
      ((α_ M (d₁ x') (𝟙_ (ModuleCat.{u} k) ⊗ w (q x'))).inv ⊗ₘ 𝟙 (N ⊗ d₂ y')) ≫
        (move (M ⊗ d₁ x') (N ⊗ d₂ y') (eqToIso (congrArg w hsq))).hom ≫
          (𝟙 (M ⊗ d₁ x') ⊗ₘ ((α_ (w t ⊗ 𝟙_ (ModuleCat.{u} k)) N (d₂ y')).inv ≫
              (centeringAt w (𝟙_ (Fam k U)) hf₂ hu N).hom ▷ d₂ y' ≫
                (α_ N (w (p₂ y') ⊗ 𝟙_ (ModuleCat.{u} k)) (d₂ y')).hom)) ≫
            (rightAt d₁ (fun i => (w (p₂ i) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ d₂ i) hx hy M N).hom := by
  subst hx hy hf₂ hu
  rw [rightAt_rfl, rightAt_rfl, centeringAt_rfl, move_hom, move_hom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  refine (tensorμ_balancing_right _ (𝟙 _) _ (Category.comp_id _) _ _ _ _).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

/-- Moving a middle member between the acting objects is moving it between the objects acted on,
in one degree. -/
theorem leftAt_balancing {S T : Type u} (g : K → T) (f₂ : K₂ → T) (c₁ : Fam k K) (c₂ : Fam k K₂)
    (w : Fam k T) {x x' : K} {y y' : K₂} (hx : x = x') (hy : y = y') {s s' : S} {t : T}
    (hC : g x = f₂ y) (hs : s = s') (hg : g x' = t) (hsq : t = f₂ y') (M N : ModuleCat.{u} k) :
    (leftAt (fun i => c₁ i ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ w (g i))) c₂ hx hy M N).hom ≫
        (move (c₁ x) (c₂ y) (eqToIso (congrArg w hC))).hom ▷ (M ⊗ N) =
      (((α_ (c₁ x') (𝟙_ (ModuleCat.{u} k) ⊗ w (g x')) M).hom ≫
            c₁ x' ◁ (centeringAt (𝟙_ (Fam k S)) w hs hg M).hom ≫
              (α_ (c₁ x') M (𝟙_ (ModuleCat.{u} k) ⊗ w t)).inv) ⊗ₘ 𝟙 (c₂ y' ⊗ N)) ≫
        (move (c₁ x' ⊗ M) (c₂ y' ⊗ N) (eqToIso (congrArg w hsq))).hom ≫
          (𝟙 (c₁ x' ⊗ M) ⊗ₘ (α_ (w (f₂ y') ⊗ 𝟙_ (ModuleCat.{u} k)) (c₂ y') N).inv) ≫
            (leftAt c₁ (fun i => (w (f₂ i) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ c₂ i) hx hy M N).hom := by
  subst hx hy hs hg
  rw [leftAt_rfl, leftAt_rfl, centeringAt_rfl, move_hom, move_hom, tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  refine (tensorμ_balancing_left (𝟙 _) _ _ (Category.id_comp _) _ _ _ _).trans ?_
  simp

/-- A pair of degree `(s, t)` passed across two objects at once and one after the other, in one
degree. -/
theorem centeringAt_exchange {S U T L L₂ : Type u} {f : K → S} {g : K → T} {p : L → S} {q : L → T}
    {f₂ : K₂ → T} {g₂ : K₂ → U} {p₂ : L₂ → T} {q₂ : L₂ → U} (X : Fam k S) (Y : Fam k U)
    {x x' : K} {y y' : K₂} {z z' : L} {w w' : L₂} (hx : x = x') (hy : y = y')
    (hz : z = z') (hw : w = w') (hf : f x' = p z') (hg : g x' = q z') (hf₂ : f₂ y' = p₂ w')
    (hg₂ : g₂ y' = q₂ w') (hQf : f x = p z) (hQg : g₂ y = q₂ w) (M N : ModuleCat.{u} k) :
    (centeringAt X Y hQf hQg (M ⊗ N)).hom =
      ((ρ_ (X (f x))).inv ⊗ₘ (λ_ (Y (g₂ y))).inv) ▷ (M ⊗ N) ≫
        (leftAt (fun i => X (f i) ⊗ 𝟙_ (ModuleCat.{u} k))
            (fun i => 𝟙_ (ModuleCat.{u} k) ⊗ Y (g₂ i)) hx hy M N).inv ≫
          ((centeringAt X (𝟙_ (Fam k T)) hf hg M).hom ⊗ₘ
              𝟙 ((𝟙_ (ModuleCat.{u} k) ⊗ Y (g₂ y')) ⊗ N)) ≫
            (𝟙 (M ⊗ (X (p z') ⊗ 𝟙_ (ModuleCat.{u} k))) ⊗ₘ
                (centeringAt (𝟙_ (Fam k T)) Y hf₂ hg₂ N).hom) ≫
              (rightAt (fun i => X (p i) ⊗ 𝟙_ (ModuleCat.{u} k))
                (fun i => 𝟙_ (ModuleCat.{u} k) ⊗ Y (q₂ i)) hz hw M N).hom ≫
                (M ⊗ N) ◁ ((ρ_ (X (p z))).hom ⊗ₘ (λ_ (Y (q₂ w))).hom) := by
  subst hx hy hz hw
  simp only [leftAt_inv_rfl, rightAt_rfl]
  generalize f x = s, g x = t, f₂ y = t', g₂ y = v at hf hg hf₂ hg₂ hQf hQg ⊢
  subst hf hg hf₂ hg₂
  simp only [centeringAt_rfl]
  exact braiding_eq_exchange (ρ_ (X (p z))).inv (λ_ (Y (q₂ w))).inv (ρ_ _).hom (λ_ _).hom
    (Iso.inv_hom_id _) (Iso.inv_hom_id _) M N

variable {S T U : Type u} {f : K → S} {g : K → T} {f₂ : K₂ → T} {g₂ : K₂ → U}
  {JC : Type u} {jC : JC → K} {jC₂ : JC → K₂}
  {L L₂ : Type u} {p : L → S} {q : L → T} {p₂ : L₂ → T} {q₂ : L₂ → U}
  {JD : Type u} {jD : JD → L} {jD₂ : JD → L₂}
  {I I₂ P : Type u} {a : I → K} {b : I → L} {a₂ : I₂ → K₂} {b₂ : I₂ → L₂}
  {α : P → I} {β : P → I₂} {aQ : P → JC} {bQ : P → JD}

/-- The pointwise tensor product, balanced for the actions on two centered bimodules. -/
noncomputable def hcompositeBalanced (hf : ∀ i, f (a i) = p (b i)) (hg : ∀ i, g (a i) = q (b i))
    (hf₂ : ∀ i, f₂ (a₂ i) = p₂ (b₂ i)) (hg₂ : ∀ i, g₂ (a₂ i) = q₂ (b₂ i))
    (hsq : ∀ r, q (b (α r)) = f₂ (a₂ (β r))) :
    letI := (famCentered (k := k) f g p q a b hf hg).rightAction
    letI := (famCentered (k := k) f₂ g₂ p₂ q₂ a₂ b₂ hf₂ hg₂).leftAction
    TensorCat.BalancedFunctor k (famBr k T).carrier (famCentered (k := k) f g p q a b hf hg).carrier
      (famCentered (k := k) f₂ g₂ p₂ q₂ a₂ b₂ hf₂ hg₂).carrier (Fam k P) :=
  compositeBalanced (k := k) (f ∘ a) (q ∘ b) (f₂ ∘ a₂) (g₂ ∘ a₂) α β hsq

/-- The centered bimodule of families indexed by `P` is the horizontal composite of those indexed
by `I` and by `I₂` when their pairing is universal. -/
noncomputable def famHComposite
    (hC : ∀ r, g (jC r) = f₂ (jC₂ r))
    (hUC : letI := (famAlg (k := k) f g).rightAction
      letI := (famAlg (k := k) f₂ g₂).leftAction
      IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) f g f₂ g₂ jC jC₂ hC))
    (hD : ∀ r, q (jD r) = p₂ (jD₂ r))
    (hUD : letI := (famAlg (k := k) p q).rightAction
      letI := (famAlg (k := k) p₂ q₂).leftAction
      IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) p q p₂ q₂ jD jD₂ hD))
    (hf : ∀ i, f (a i) = p (b i)) (hg : ∀ i, g (a i) = q (b i))
    (hf₂ : ∀ i, f₂ (a₂ i) = p₂ (b₂ i)) (hg₂ : ∀ i, g₂ (a₂ i) = q₂ (b₂ i))
    (hsq : ∀ r, q (b (α r)) = f₂ (a₂ (β r)))
    (hU : letI := (famAlg (k := k) (f ∘ a) (q ∘ b)).rightAction
      letI := (famAlg (k := k) (f₂ ∘ a₂) (g₂ ∘ a₂)).leftAction
      IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) (f ∘ a) (q ∘ b) (f₂ ∘ a₂)
        (g₂ ∘ a₂) α β hsq))
    (ha : ∀ r, jC (aQ r) = a (α r)) (ha₂ : ∀ r, jC₂ (aQ r) = a₂ (β r))
    (hb : ∀ r, jD (bQ r) = b (α r)) (hb₂ : ∀ r, jD₂ (bQ r) = b₂ (β r))
    (hQf : ∀ r, (f ∘ jC) (aQ r) = (p ∘ jD) (bQ r))
    (hQg : ∀ r, (g₂ ∘ jC₂) (aQ r) = (q₂ ∘ jD₂) (bQ r)) :
    CenteredBimod.HComposite (famCentered (k := k) f g p q a b hf hg)
      (famCentered (k := k) f₂ g₂ p₂ q₂ a₂ b₂ hf₂ hg₂)
      (centralCompositeOfUniversal f g f₂ g₂ jC jC₂ hC hUC)
      (centralCompositeOfUniversal p q p₂ q₂ jD jD₂ hD hUD)
      (famCentered (k := k) (f ∘ jC) (g₂ ∘ jC₂) (p ∘ jD) (q₂ ∘ jD₂) aQ bQ hQf hQg) where
  functor := hcompositeBalanced hf hg hf₂ hg₂ hsq
  isRelativeDeligneKellyProduct := hU
  leftIso c₁ c₂ m n := isoMk fun r => leftAt c₁ c₂ (ha r) (ha₂ r) (m (α r)) (n (β r))
  rightIso m n d₁ d₂ := isoMk fun r => rightAt d₁ d₂ (hb r) (hb₂ r) (m (α r)) (n (β r))
  leftIso_naturality f₁ f₂ g h := funext fun r =>
    leftAt_naturality f₁ f₂ (ha r) (ha₂ r) (g (α r)) (h (β r))
  rightIso_naturality g h f₁ f₂ := funext fun r =>
    rightAt_naturality f₁ f₂ (hb r) (hb₂ r) (g (α r)) (h (β r))
  leftIso_associativity c₁ c₁' c₂ c₂' m n := funext fun r =>
    leftAt_associativity c₁ c₁' c₂ c₂' (ha r) (ha₂ r) (m (α r)) (n (β r))
  leftIso_unitality m n := funext fun r =>
    leftAt_unitality (ha r) (ha₂ r) (m (α r)) (n (β r))
  rightIso_associativity m n d₁ d₁' d₂ d₂' := funext fun r =>
    rightAt_associativity d₁ d₁' d₂ d₂' (hb r) (hb₂ r) (m (α r)) (n (β r))
  rightIso_unitality m n := funext fun r =>
    rightAt_unitality (hb r) (hb₂ r) (m (α r)) (n (β r))
  middle c₁ c₂ m n d₁ d₂ := funext fun r =>
    leftAt_rightAt c₁ c₂ d₁ d₂ (ha r) (ha₂ r) (hb r) (hb₂ r) (m (α r)) (n (β r))
  leftIso_balancing c₁ x c₂ m n := funext fun r =>
    leftAt_balancing (S := S) g f₂ c₁ c₂ x (ha r) (ha₂ r) (hC (aQ r)) (hf (α r)) (hg (α r)) (hsq r)
      (m (α r)) (n (β r))
  balancing_leftIso c₁ c₂ m x n := funext fun r =>
    balancing_leftAt c₁ c₂ x (ha r) (ha₂ r) (hsq r) (m (α r)) (n (β r))
  rightIso_balancing m n d₁ x d₂ := funext fun r =>
    rightAt_balancing (U := U) q p₂ d₁ d₂ x (hb r) (hb₂ r) (hD (bQ r)) (hg₂ (β r))
      ((hf₂ (β r))) (hsq r) (m (α r)) (n (β r))
  balancing_rightIso m x n d₁ d₂ := funext fun r =>
    balancing_rightAt d₁ d₂ x (hb r) (hb₂ r) (hsq r) (m (α r)) (n (β r))
  centering_eq x m n := funext fun r =>
    centeringAt_exchange x.1 x.2 (ha r) (ha₂ r) (hb r) (hb₂ r) (hf (α r)) (hg (α r)) (hf₂ (β r))
      (hg₂ (β r)) (hQf r) (hQg r) (m (α r)) (n (β r))

end BraidedDualizability.FamilyDual
