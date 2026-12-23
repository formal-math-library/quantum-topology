/-
Every finite semisimple module category is a category of 1-morphisms.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Retract
import Canon.Lemmas.Ostrik.MultifusionRight

/-!
# Module categories as categories of 1-morphisms

In a finite semisimple 2-category let the separable algebra `R` of `EndCat a` split through an
object `b`. Then composing with the right adjoint identifies `HomCat a b` with the left modules
of `R`; with Ostrik's theorem every finite semisimple module category over `EndCat a` is such a
category.

* `CategoryTheory.ModObj.moduleSection_action`: a module over a separable algebra is a retract of
  a free one, by module maps.
* `CategoryTheory.Bicategory.SplitAlgebra.homToMod_isEquivalence`: the identification.
* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory.exists_homModule_equivalence`: the
  essential surjectivity.
-/

universe w w' v u v₁ u₁

namespace CategoryTheory

namespace ModObj

open MonoidalCategory
open scoped CategoryTheory.MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : C} [MonObj M] (X : C)
  [ModObj M X] (s : M ⟶ M ⊗ M)

/-- The section of the action given by a section of the multiplication. -/
def moduleSection : X ⟶ M ⊗ X :=
  (λ_ X).inv ≫ (η[M] ≫ s) ▷ X ≫ (α_ M M X).hom ≫ M ◁ γ[M, X]

theorem moduleSection_smul (hs : s ≫ μ[M] = 𝟙 M) : moduleSection X s ≫ γ[M, X] = 𝟙 X := by
  simp only [moduleSection, Category.assoc]
  rw [← mul_smul_self, ← comp_whiskerRight_assoc, Category.assoc, hs, Category.comp_id,
    one_smul_self, Iso.inv_hom_id]

/-- The section is a map of modules. -/
theorem moduleSection_action
    (hl : M ◁ s ≫ (α_ M M M).inv ≫ μ[M] ▷ M = μ[M] ≫ s)
    (hr : s ▷ M ≫ (α_ M M M).hom ≫ M ◁ μ[M] = μ[M] ≫ s) :
    γ[M, X] ≫ moduleSection X s = M ◁ moduleSection X s ≫ (α_ M M X).inv ≫ μ[M] ▷ X := by
  trans s ▷ X ≫ (α_ M M X).hom ≫ M ◁ γ[M, X]
  · calc γ[M, X] ≫ moduleSection X s
        = ((λ_ M).inv ≫ η[M] ▷ M ≫ s ▷ M) ▷ X ≫ (α_ (M ⊗ M) M X).hom ≫
            (α_ M M (M ⊗ X)).hom ≫ M ◁ (M ◁ γ[M, X] ≫ γ[M, X]) := by
          simp only [moduleSection]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          monoidal
      _ = ((λ_ M).inv ≫ η[M] ▷ M ≫ (s ▷ M ≫ (α_ M M M).hom ≫ M ◁ μ[M])) ▷ X ≫
            (α_ M M X).hom ≫ M ◁ γ[M, X] := by
          rw [mul_smul_self_flip]
          monoidal
      _ = _ := by rw [hr, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  · symm
    calc M ◁ moduleSection X s ≫ (α_ M M X).inv ≫ μ[M] ▷ X
        = ((ρ_ M).inv ≫ M ◁ η[M] ≫ M ◁ s ≫ (α_ M M M).inv) ▷ X ≫ (α_ (M ⊗ M) M X).hom ≫
            ((M ⊗ M) ◁ γ[M, X] ≫ μ[M] ▷ X) := by
          simp only [moduleSection]
          monoidal
      _ = ((ρ_ M).inv ≫ M ◁ η[M] ≫ (M ◁ s ≫ (α_ M M M).inv ≫ μ[M] ▷ M)) ▷ X ≫
            (α_ M M X).hom ≫ M ◁ γ[M, X] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by rw [hl, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

end ModObj

namespace Bicategory

variable {B : Type u} [Bicategory.{w', v} B] {a : B}

/-- An algebra of `EndCat a` as a monad on `a`. -/
@[reducible]
def monadOfAlgebra (R : Mon (EndCat a)) : MonObj (R.X.hom : a ⟶ a) where
  one := R.mon.one
  mul := R.mon.mul
  one_mul := MonObj.mul_one R.X
  mul_one := MonObj.one_mul R.X
  mul_assoc := (Iso.inv_comp_eq (α_ R.X.hom R.X.hom R.X.hom)).1 (MonObj.mul_assoc R.X).symm

/-- A separable algebra of `EndCat a` is a separable monad on `a`. -/
theorem isSeparableMonad_monadOfAlgebra {R : Mon (EndCat a)}
    (hR : TensorCat.IsSeparableAlgebra R.X) :
    letI := monadOfAlgebra R
    IsSeparableMonad (R.X.hom : a ⟶ a) := by
  obtain ⟨s, hs, hl, hr⟩ := hR
  exact ⟨s, hr.symm, hl.symm, hs⟩

namespace SplitAlgebra

variable {q : a ⟶ a} [MonObj q] {b : B} {l : a ⟶ b} {r : b ⟶ a} (S : MonadSplitting q l r)

theorem counitAction_aux :
    r ◁ ((α_ l r (l ≫ r)).hom ≫ l ◁ ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom)) ≫
        (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom =
      (α_ r (l ≫ r) (l ≫ r)).inv ≫
        ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ (l ≫ r) ≫
          (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom := by
  calc _ = 𝟙 _ ⊗≫ ((r ≫ l) ◁ S.adj.counit ≫ S.adj.counit ▷ 𝟙 b) ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The right adjoint of a splitting as a module over the monad. -/
@[reducible]
def rightModule : MonadLMod b q where
  X := r
  actCod := r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom
  actCod_one := by
    rw [← S.unit_ψ, ← whiskerLeft_comp_assoc r (S.adj.unit ≫ S.ψ.hom), Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    have h := S.adj.right_triangle
    rw [← cancel_epi (ρ_ r).hom, Iso.hom_inv_id_assoc, Category.comp_id]
    calc _ = rightZigzag S.adj.unit S.adj.counit ≫ (λ_ r).hom := by bicategory
      _ = _ := by rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  actCod_assoc := by
    have hμ : monadMul q ≫ S.ψ.inv = q ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r) ≫
        (α_ l r (l ≫ r)).hom ≫ l ◁ ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) := by
      rw [← cancel_mono S.ψ.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp]
      rw [S.mul_ψ, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
        ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    have he := counitAction_aux S
    rw [← whiskerLeft_comp_assoc r (monadMul q) S.ψ.inv, hμ]
    calc _ = r ◁ (q ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r)) ≫
          (r ◁ ((α_ l r (l ≫ r)).hom ≫ l ◁ ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom)) ≫
            (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = r ◁ (q ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r)) ≫ (α_ r (l ≫ r) (l ≫ r)).inv ≫
          ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ (l ≫ r) ≫
            (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom := by rw [he]
      _ = (α_ r q q).inv ≫ (r ◁ S.ψ.inv) ▷ q ≫
          ((r ≫ l ≫ r) ◁ S.ψ.inv ≫
            ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ (l ≫ r)) ≫
            (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom := by
          rw [whisker_exchange S.ψ.inv S.ψ.inv]
          bicategory
      _ = _ := by rw [whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]

/-- Composing with the right adjoint intertwines the actions with the multiplication. -/
theorem whiskerLeft_actCod :
    (α_ l r q).hom ≫ l ◁ (rightModule S).actCod ≫ S.ψ.hom = S.ψ.hom ▷ q ≫ monadMul q := by
  calc _ = (l ≫ r) ◁ S.ψ.inv ≫ ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫
        l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom) := by
        change (α_ l r q).hom ≫ l ◁ (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫
          (λ_ r).hom) ≫ S.ψ.hom = _
        bicategory
    _ = ((l ≫ r) ◁ S.ψ.inv ≫ S.ψ.hom ▷ (l ≫ r)) ≫ q ◁ S.ψ.hom ≫ monadMul q := by
        rw [S.mul_ψ, Category.assoc]
    _ = _ := by
        rw [whisker_exchange, Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp]

end SplitAlgebra

namespace SplitAlgebra

open MonoidalCategory.MonoidalRightAction

variable {R : Mon (EndCat a)} {b : B} {l : a ⟶ b} {r : b ⟶ a}
  (S : @MonadSplitting B _ a b R.X.hom (monadOfAlgebra R) l r)

/-- The action of the monad of `R` on the right adjoint. -/
abbrev action : r ≫ R.X.hom ⟶ r :=
  letI := monadOfAlgebra R
  (rightModule S).actCod

/-- The left module of a 1-morphism into the splitting object. -/
@[reducible]
def modObj (g : HomCat a b) : Mod (EndCat a) R.X :=
  letI := monadOfAlgebra R
  letI : ModObj R.X (EndCat.of (g.hom ≫ r)) :=
    { smul := (α_ g.hom r R.X.hom).hom ≫ g.hom ◁ (rightModule S).actCod
      one_smul := by
        change (g.hom ≫ r) ◁ monadUnit R.X.hom ≫
          (α_ g.hom r R.X.hom).hom ≫ g.hom ◁ (rightModule S).actCod = (ρ_ (g.hom ≫ r)).hom
        rw [← cancel_epi (ρ_ (g.hom ≫ r)).inv, Iso.inv_hom_id]
        exact (rightModule S).comp_actCod_one g.hom
      mul_smul := (rightModule S).comp_actCod_assoc g.hom }
  ⟨EndCat.of (g.hom ≫ r)⟩

/-- Composing with the right adjoint, as a functor to the left modules. -/
def homToMod : HomCat a b ⥤ Mod (EndCat a) R.X where
  obj g := modObj S g
  map θ := Mod.Hom.mk' (θ ▷ r) (@MonadLMod.whiskerRight_comm B _ a R.X.hom
    (monadOfAlgebra R) b (@rightModule B _ a R.X.hom (monadOfAlgebra R) b l r S) _ _ _ θ)
  map_id g := Mod.hom_ext _ _ (id_whiskerRight g.hom r)
  map_comp θ θ' := Mod.hom_ext _ _ (comp_whiskerRight θ θ' r)

theorem action_aux {x : a ⟶ a} {g : a ⟶ b} {q : a ⟶ a} (act : r ≫ q ⟶ r) :
    ((α_ x (g ≫ r) q).hom ≫ x ◁ ((α_ g r q).hom ≫ g ◁ act)) ≫ (α_ x g r).inv =
      (α_ x g r).inv ▷ q ≫ (α_ (x ≫ g) r q).hom ≫ (x ≫ g) ◁ act := by
  bicategory

theorem action_aux' {x : a ⟶ a} {g : a ⟶ b} {q : a ⟶ a} (act : r ≫ q ⟶ r) :
    ((α_ (x ≫ g) r q).hom ≫ (x ≫ g) ◁ act) ≫ (α_ x g r).hom =
      (α_ x g r).hom ▷ q ≫ (α_ x (g ≫ r) q).hom ≫ x ◁ ((α_ g r q).hom ≫ g ◁ act) := by
  bicategory

/-- Composing with the right adjoint commutes with the actions. -/
instance homToModRightLinear : (homToMod S).RightLinear (EndCat a) where
  μᵣ g x := Mod.Hom.mk' (α_ x.hom g.hom r).inv
    (action_aux (action S))
  δᵣ g x := Mod.Hom.mk' (α_ x.hom g.hom r).hom
    (action_aux' (action S))
  μᵣ_naturality_right g _ _ θ := Mod.hom_ext _ _ (associator_inv_naturality_left θ g.hom r)
  μᵣ_naturality_left θ x := Mod.hom_ext _ _ (associator_inv_naturality_middle x.hom θ r)
  μᵣ_associativity g x y := Mod.hom_ext _ _ (HomCat.postcomp_associativity x.hom y.hom r)
  μᵣ_unitality g := Mod.hom_ext _ _ (by
    change (λ_ (g.hom ≫ r)).hom = (α_ (𝟙 a) g.hom r).inv ≫ (λ_ g.hom).hom ▷ r
    simp)
  δᵣ_naturality_right g _ _ θ := Mod.hom_ext _ _ (associator_naturality_left θ g.hom r)
  δᵣ_naturality_left θ x := Mod.hom_ext _ _ (associator_naturality_middle x.hom θ r)
  δᵣ_associativity g x y := Mod.hom_ext _ _ (HomCat.postcomp_associativity' x.hom y.hom r)
  δᵣ_unitality_inv g := Mod.hom_ext _ _ (by
    change (λ_ (g.hom ≫ r)).inv = (λ_ g.hom).inv ▷ r ≫ (α_ (𝟙 a) g.hom r).hom
    simp)
  μᵣ_comp_δᵣ g x := Mod.hom_ext _ _ (α_ x.hom g.hom r).inv_hom_id
  δᵣ_comp_μᵣ g x := Mod.hom_ext _ _ (α_ x.hom g.hom r).hom_inv_id

variable (sec : 𝟙 b ⟶ r ≫ l)
  (hsec : sec ≫ (@MonadSplitting.adj B _ a b R.X.hom (monadOfAlgebra R) l r S).counit = 𝟙 (𝟙 b))

include hsec

/-- Composing with the right adjoint is faithful. -/
theorem homToMod_faithful : (homToMod S).Faithful where
  map_injective {g g'} θ θ' h := by
    let _ := monadOfAlgebra R
    have h' : θ ▷ r = θ' ▷ r := congrArg Mod.Hom.hom h
    have key (t : g.hom ⟶ g'.hom) : t = (ρ_ g.hom).inv ≫ g.hom ◁ sec ≫ (α_ g.hom r l).inv ≫
        (t ▷ r) ▷ l ≫ (α_ g'.hom r l).hom ≫ g'.hom ◁ S.adj.counit ≫ (ρ_ g'.hom).hom := by
      calc t = (ρ_ g.hom).inv ≫ g.hom ◁ (sec ≫ S.adj.counit) ≫ t ▷ 𝟙 b ≫ (ρ_ g'.hom).hom := by
            simp [hsec]
        _ = (ρ_ g.hom).inv ≫ g.hom ◁ sec ≫ t ▷ (r ≫ l) ≫ g'.hom ◁ S.adj.counit ≫
            (ρ_ g'.hom).hom := by
          rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
        _ = _ := by simp only [whiskerRight_comp, Category.assoc]
    rw [key θ, key θ', h']

/-- Composing with the right adjoint is full. -/
theorem homToMod_full : (homToMod S).Full where
  map_surjective {g g'} h := by
    let _ := monadOfAlgebra R
    let hh : g.hom ≫ r ⟶ g'.hom ≫ r := h.hom
    refine ⟨(ρ_ g.hom).inv ≫ g.hom ◁ sec ≫ (α_ g.hom r l).inv ≫ hh ▷ l ≫
      (α_ g'.hom r l).hom ≫ g'.hom ◁ S.adj.counit ≫ (ρ_ g'.hom).hom, Mod.hom_ext _ _ ?_⟩
    have hm : ((α_ g.hom r R.X.hom).hom ≫ g.hom ◁ (rightModule S).actCod) ≫ hh =
        hh ▷ R.X.hom ≫ (α_ g'.hom r R.X.hom).hom ≫ g'.hom ◁ (rightModule S).actCod :=
      h.isModHom.smul_hom
    change ((ρ_ g.hom).inv ≫ g.hom ◁ sec ≫ (α_ g.hom r l).inv ≫ hh ▷ l ≫
      (α_ g'.hom r l).hom ≫ g'.hom ◁ S.adj.counit ≫ (ρ_ g'.hom).hom) ▷ r = hh
    calc _ = g.hom ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ g.hom r (l ≫ r)).inv ≫
          hh ▷ (l ≫ r) ≫ (α_ g'.hom r (l ≫ r)).hom ≫
            g'.hom ◁ ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) := by bicategory
      _ = g.hom ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ g.hom r (l ≫ r)).inv ≫
          ((g.hom ≫ r) ◁ (S.ψ.hom ≫ S.ψ.inv) ≫ hh ▷ (l ≫ r)) ≫ (α_ g'.hom r (l ≫ r)).hom ≫
            g'.hom ◁ ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) := by simp
      _ = g.hom ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ g.hom r (l ≫ r)).inv ≫
          (g.hom ≫ r) ◁ S.ψ.hom ≫ (hh ▷ R.X.hom ≫ (α_ g'.hom r R.X.hom).hom ≫
            g'.hom ◁ (rightModule S).actCod) := by
          rw [whiskerLeft_comp (g.hom ≫ r) S.ψ.hom S.ψ.inv, Category.assoc,
            Category.assoc, whisker_exchange_assoc hh S.ψ.inv]
          bicategory
      _ = g.hom ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ g.hom r (l ≫ r)).inv ≫
          (g.hom ≫ r) ◁ S.ψ.hom ≫
            ((α_ g.hom r R.X.hom).hom ≫ g.hom ◁ (rightModule S).actCod) ≫ hh := by rw [hm]
      _ = g.hom ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom ≫ (r ◁ (S.ψ.hom ≫ S.ψ.inv)) ≫
          (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ≫ hh := by bicategory
      _ = hh := by
          rw [Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
            ← comp_whiskerRight_assoc, hsec, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
            whiskerLeft_id, Category.id_comp]

/-- Composing with the right adjoint is essentially surjective. -/
theorem homToMod_essSurj (hR : TensorCat.IsSeparableAlgebra R.X)
    (hb : IsIdempotentComplete (HomCat a b)) : (homToMod S).EssSurj where
  mem_essImage X := by
    let _ := monadOfAlgebra R
    obtain ⟨s, hs, hl, hr⟩ := hR
    let g : HomCat a b := ⟨X.X.hom ≫ l⟩
    let τ : EndCat.of (g.hom ≫ r) ≅ MonoidalCategory.tensorObj R.X X.X :=
      EndCat.isoMk (α_ X.X.hom l r ≪≫ whiskerLeftIso X.X.hom S.ψ)
    let γ₀ : MonoidalCategory.tensorObj R.X X.X ⟶ X.X := ModObj.smul (M := R.X) (X := X.X)
    have hτ : ((α_ g.hom r R.X.hom).hom ≫ g.hom ◁ (rightModule S).actCod) ≫
        (α_ X.X.hom l r).hom ≫ X.X.hom ◁ S.ψ.hom =
          ((α_ X.X.hom l r).hom ≫ X.X.hom ◁ S.ψ.hom) ▷ R.X.hom ≫
            (α_ X.X.hom R.X.hom R.X.hom).hom ≫ X.X.hom ◁ monadMul R.X.hom := by
      calc _ = (α_ X.X.hom l r).hom ▷ R.X.hom ≫ (α_ X.X.hom (l ≫ r) R.X.hom).hom ≫
            X.X.hom ◁ ((α_ l r R.X.hom).hom ≫ l ◁ (rightModule S).actCod ≫ S.ψ.hom) := by
            bicategory
        _ = _ := by rw [whiskerLeft_actCod]; bicategory
    have hτ' : (modObj S g).mod.smul ≫ τ.hom =
        MonoidalCategory.whiskerLeft R.X τ.hom ≫
          (MonoidalCategory.associator R.X R.X X.X).inv ≫
            MonoidalCategory.whiskerRight (MonObj.mul (X := R.X)) X.X := hτ
    let p : (homToMod S).obj g ⟶ X := Mod.Hom.mk' (τ.hom ≫ γ₀) (by
      change (modObj S g).mod.smul ≫ τ.hom ≫ γ₀ =
        MonoidalCategory.whiskerLeft R.X (τ.hom ≫ γ₀) ≫ γ₀
      rw [reassoc_of% hτ', MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ModObj.mul_smul_self_flip X.X])
    let j : X ⟶ (homToMod S).obj g := Mod.Hom.mk' (ModObj.moduleSection X.X s ≫ τ.inv) (by
      change γ₀ ≫ ModObj.moduleSection X.X s ≫ τ.inv =
        MonoidalCategory.whiskerLeft R.X (ModObj.moduleSection X.X s ≫ τ.inv) ≫
          (modObj S g).mod.smul
      rw [reassoc_of% ModObj.moduleSection_action X.X s hl hr, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      congr 1
      rw [← cancel_mono τ.hom, Category.assoc, Category.assoc, Category.assoc, hτ',
        Iso.inv_hom_id, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    have hjp : j ≫ p = 𝟙 X := Mod.hom_ext _ _ (by
      change (ModObj.moduleSection X.X s ≫ τ.inv) ≫ τ.hom ≫ γ₀ = 𝟙 X.X
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact ModObj.moduleSection_smul X.X s hs)
    have := homToMod_full S sec hsec
    have := homToMod_faithful S sec hsec
    let F := homToMod S
    obtain ⟨e, he⟩ := F.map_surjective (p ≫ j)
    have hee : e ≫ e = e := F.map_injective (by
      rw [Functor.map_comp, he, Category.assoc, reassoc_of% hjp])
    obtain ⟨f, i, π, hiπ, hπi⟩ := IsIdempotentComplete.idempotents_split g e hee
    refine ⟨f, ⟨⟨F.map i ≫ p, j ≫ F.map π, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← reassoc_of% he, ← F.map_comp_assoc, ← F.map_comp, ← hπi]
      simp only [reassoc_of% hiπ, hiπ, F.map_id]
      rfl
    · rw [Category.assoc, ← F.map_comp_assoc, hπi, he, Category.assoc, reassoc_of% hjp]
      exact hjp

/-- Composing with the right adjoint of a splitting of a separable algebra identifies the
1-morphisms into the splitting object with the left modules. -/
theorem homToMod_isEquivalence (hR : TensorCat.IsSeparableAlgebra R.X)
    (hb : IsIdempotentComplete (HomCat a b)) : (homToMod S).IsEquivalence where
  faithful := homToMod_faithful S sec hsec
  full := homToMod_full S sec hsec
  essSurj := homToMod_essSurj S sec hsec hR hb

end SplitAlgebra

end Bicategory

/-- An equivalence of finite semisimple module categories by a linear module functor is an
equivalence in the bicategory of module categories. -/
theorem SemisimpleModuleCat.nonempty_equivalence {k : Type w} [Field k] {A : Type u₁}
    [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] {N M : SemisimpleModuleCat.{v, u} k A} (e : N.carrier ≌ M.carrier)
    [e.functor.RightLinear A] [e.functor.Additive] [e.functor.Linear k] :
    Nonempty (Bicategory.Equivalence N M) := by
  let _ := TensorCat.inverseRightLinear (A := A) e
  have : e.inverse.Additive := inferInstance
  have : e.inverse.Linear k := inferInstance
  let G₁ : RightModuleFunctor k A N.carrier M.carrier :=
    { functor := e.functor
      isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩ }
  let G₂ : RightModuleFunctor k A M.carrier N.carrier :=
    { functor := e.inverse
      isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩ }
  let i : SemisimpleModuleCat.compHom G₂ G₁ ≅ SemisimpleModuleCat.idHom M :=
    RightModuleFunctor.isoMk e.counitIso fun m x => by
      simp only [Functor.RightLinear.comp_μᵣ, Functor.comp_obj, Category.assoc]
      exact (Category.comp_id _).trans (TensorCat.counit_isRightLinear e m x)
  let j : SemisimpleModuleCat.idHom N ≅ SemisimpleModuleCat.compHom G₁ G₂ :=
    RightModuleFunctor.isoMk e.unitIso fun y x => by
      simp only [Functor.RightLinear.comp_μᵣ, Functor.comp_obj]
      exact (TensorCat.unit_isRightLinear e y x).trans (Category.id_comp _).symm
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := N) (b := M) (f := G₁) (g := G₂) j i⟩

namespace Bicategory.IsFiniteSemisimpleTwoCategory

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- Every finite semisimple module category over `EndCat a` is equivalent to some
`HomCat a b`. -/
theorem exists_homModule_equivalence (hB : IsFiniteSemisimpleTwoCategory B k) (a : B)
    [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
    [TensorCat.IsMultifusion k (EndCat a)]
    (M : SemisimpleModuleCat.{w', max v w'} k (EndCat a)) :
    ∃ b : B, Nonempty
      (Bicategory.Equivalence (homModule a b k (hB.isFiniteSemisimple a b)) M) := by
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence k (A := EndCat a)
      (M := M.carrier)
  let _ := monadOfAlgebra R
  obtain ⟨b, l, r, S, hS⟩ :=
    hB.separableMonadsSplit a R.X.hom (isSeparableMonad_monadOfAlgebra hR)
  have hb : IsIdempotentComplete (HomCat a b) := by
    have := (HomCat.isFiniteAbelian (hB.isFiniteSemisimple a b)).toIsLocallyFinite
    exact SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have := SplitAlgebra.homToMod_isEquivalence S (section_ S.adj.counit) (IsSplitEpi.id _) hR hb
  refine ⟨b, ?_⟩
  let _ : F.RightLinear (EndCat a) := hF
  let e₁ : HomCat a b ≌ Mod (EndCat a) R.X := (SplitAlgebra.homToMod S).asEquivalence
  let e₂ := F.asEquivalence
  let _ : e₂.functor.RightLinear (EndCat a) := hF
  let _ := TensorCat.inverseRightLinear (A := EndCat a) e₂
  have : (SplitAlgebra.homToMod S).Additive :=
    ⟨fun {g g' θ θ'} => Mod.hom_ext _ _ (LocallyLinear.add_whiskerRight k θ θ' r)⟩
  have : (SplitAlgebra.homToMod S).Linear k :=
    ⟨fun θ t => Mod.hom_ext _ _ (LocallyLinear.smul_whiskerRight t θ r)⟩
  have : e₂.functor.Additive := hadd
  have : e₂.functor.Linear k := ⟨fun f t => hlin f t⟩
  have : e₂.inverse.Additive := inferInstance
  have : e₂.inverse.Linear k := inferInstance
  let e : HomCat a b ≌ M.carrier := e₁.trans e₂.symm
  let _ : e.functor.RightLinear (EndCat a) :=
    (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).RightLinear (EndCat a))
  have : e.functor.Additive := (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).Additive)
  have : e.functor.Linear k := (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).Linear k)
  exact SemisimpleModuleCat.nonempty_equivalence
    (N := homModule a b k (hB.isFiniteSemisimple a b)) e

end Bicategory.IsFiniteSemisimpleTwoCategory

end CategoryTheory
