/-
Balanced functors on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Action
import Canon.Lemmas.CategoryTheory.IndDiagram.Cocontinuous
import Canon.Lemmas.CategoryTheory.IndDiagram.Embed
import Canon.Lemmas.PrTensor.RelativeIndCompletion
import Canon.TensorCat.BimoduleBalanced

/-!
# Balanced functors on filtered diagrams

* `CategoryTheory.IndDiagram.balancedFunctor`: a balanced functor, applied to diagrams.
* `CategoryTheory.IndDiagram.isRelativeDeligneKellyProduct`: a relative product of finitely
  cocomplete categories becomes one of presentable categories.
-/

universe u

namespace CategoryTheory.IndDiagram

open Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

attribute [local instance] leftAction rightAction

section Embed

/-- The embedding of a category with a right action in its diagrams commutes with the actions. -/
def embedRightLinear : RightLinearOver (embed (M := C)) (embed (M := M)) where
  iso m c := ((compEmbedIso (MonoidalRightAction.curriedAction C M).flip).app m).app c
  naturality_left f c := hom_ext fun _ => congrArg Point.mk
    ((Category.comp_id (f ⊵ᵣ c)).trans (Category.id_comp (f ⊵ᵣ c)).symm)
  naturality_right m _ _ f := hom_ext fun _ => congrArg Point.mk
    ((Category.comp_id (m ⊴ᵣ f)).trans (Category.id_comp (m ⊴ᵣ f)).symm)
  associativity m c c' := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 _ ≫ m ⊴ᵣ 𝟙 (c ⊗ c') ≫ (αᵣ m c c').hom = (αᵣ m c c').hom ≫ 𝟙 _ ≫ 𝟙 (m ⊙ᵣ c) ⊵ᵣ c' by
      simp)
  unitality m := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 _ ≫ m ⊴ᵣ 𝟙 (𝟙_ C) ≫ (ρᵣ m).hom = (ρᵣ m).hom by simp)

/-- The embedding of a category with a left action in its diagrams commutes with the actions. -/
def embedLeftLinear : LeftLinearOver (embed (M := C)) (embed (M := N)) where
  iso c n := ((compEmbedIso (MonoidalLeftAction.curriedAction C N)).app c).app n
  naturality_left f n := hom_ext fun _ => congrArg Point.mk
    ((Category.comp_id (f ⊵ₗ n)).trans (Category.id_comp (f ⊵ₗ n)).symm)
  naturality_right c _ _ f := hom_ext fun _ => congrArg Point.mk
    ((Category.comp_id (c ⊴ₗ f)).trans (Category.id_comp (c ⊴ₗ f)).symm)
  associativity c c' n := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 _ ≫ 𝟙 (c ⊗ c') ⊵ₗ n ≫ (αₗ c c' n).hom = (αₗ c c' n).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ n) by
      simp)
  unitality n := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 _ ≫ 𝟙 (𝟙_ C) ⊵ₗ n ≫ (λₗ n).hom = (λₗ n).hom by simp)

end Embed

section Balancing

variable (F : BalancedFunctor k C M N P)

theorem balancing_naturality' {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c')
    (h : n ⟶ n') :
    ((F.functor.map (f ⊵ᵣ c ≫ m' ⊴ᵣ g)).app n ≫ (F.functor.obj (m' ⊙ᵣ c')).map h) ≫
        (F.balancing m' c' n').hom =
      (F.balancing m c n).hom ≫ (F.functor.map f).app (c ⊙ₗ n) ≫
        (F.functor.obj m').map (g ⊵ₗ n ≫ c' ⊴ₗ h) := by
  rw [Category.assoc, F.balancing_naturality_whisker]

theorem balancing_inv_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c')
    (h : n ⟶ n') :
    ((F.functor.map f).app (c ⊙ₗ n) ≫ (F.functor.obj m').map (g ⊵ₗ n ≫ c' ⊴ₗ h)) ≫
        (F.balancing m' c' n').inv =
      (F.balancing m c n).inv ≫ (F.functor.map (f ⊵ᵣ c ≫ m' ⊴ᵣ g)).app n ≫
        (F.functor.obj (m' ⊙ᵣ c')).map h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, balancing_naturality']

/-- The balancing of diagrams, index by index. -/
def balancing (X : IndDiagram M) (Y : IndDiagram C) (Z : IndDiagram N) :
    mapObj₂ F.functor (X ⊙ᵣ Y) Z ≅ mapObj₂ F.functor X (Y ⊙ₗ Z) where
  hom := level (fun i => (i.1.1, (i.1.2, i.2)))
    (fun i => (F.balancing (X.F.obj i.1.1) (Y.F.obj i.1.2) (Z.F.obj i.2)).hom)
    fun u => ⟨(u.1.1, (u.1.2, u.2)), balancing_naturality' F _ _ _⟩
  inv := level (fun i => ((i.1, i.2.1), i.2.2))
    (fun i => (F.balancing (X.F.obj i.1) (Y.F.obj i.2.1) (Z.F.obj i.2.2)).inv)
    fun u => ⟨((u.1, u.2.1), u.2.2), balancing_inv_naturality F _ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_balancing (X : IndDiagram M) (Y : IndDiagram C) (Z : IndDiagram N) (i : X.J) (j : Y.J)
    (l : Z.J) : Rep (X := mapObj₂ F.functor (X ⊙ᵣ Y) Z) (Y := mapObj₂ F.functor X (Y ⊙ₗ Z))
      (j := ((i, j), l)) (k := (i, (j, l))) (balancing F X Y Z).hom
      (F.balancing (X.F.obj i) (Y.F.obj j) (Z.F.obj l)).hom :=
  rfl

end Balancing

variable [EssentiallySmall.{u} M] [HasFiniteColimits M] [EssentiallySmall.{u} N]
  [HasFiniteColimits N] [HasFiniteColimits P]

/-- A balanced functor, applied to diagrams. -/
def balancedFunctor (F : BalancedFunctor k C M N P) :
    BalancedFunctor k (IndDiagram C) (IndDiagram M) (IndDiagram N) (IndDiagram P) where
  functor := map₂ F.functor
  isRightExactBilinear := (isCocontinuousBilinear_map₂ F.isRightExactBilinear).isRightExactBilinear
  balancing := balancing F
  balancing_naturality {X X' Y Y' Z Z'} s t r := hom_ext fun i => by
    obtain ⟨i', f, hf⟩ := exists_rep s i.1.1
    obtain ⟨j', g, hg⟩ := exists_rep t i.1.2
    obtain ⟨l', h, hh⟩ := exists_rep r i.2
    have h₁ := rep_mapHomLeft F.functor (rep_rightActionHom hf hg) Z i.2
    have h₂ := rep_mapHomLeft F.functor hf (Y ⊙ₗ Z) (i.1.2, i.2)
    exact (h₁.comp ((rep_mapHomRight F.functor (X' ⊙ᵣ Y') (i', j') hh).comp
      (rep_balancing F X' Y' Z' i' j' l'))).eq
        ((rep_balancing F X Y Z i.1.1 i.1.2 i.2).comp (h₂.comp
          (rep_mapHomRight F.functor X' i' (rep_leftActionHom hg hh))))
        (F.balancing_naturality f g h)
  pentagon _ _ _ _ := hom_ext fun _ => congrArg Point.mk (F.pentagon _ _ _ _)
  triangle _ _ := hom_ext fun _ => congrArg Point.mk (F.triangle _ _)

/-- A relative product of finitely cocomplete categories becomes, on diagrams, a relative product of
presentable categories. -/
theorem isRelativeDeligneKellyProduct [EssentiallySmall.{u} C] [EssentiallySmall.{u} P]
    [Preadditive C] [Linear k C] [HasFiniteColimits C]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))
    {F : BalancedFunctor k C M N P} (hF : TensorCat.IsRelativeDeligneKellyProduct k F) :
    PrTensor.IsRelativeDeligneKellyProduct k (balancedFunctor F) := by
  have h := isCocontinuousBilinear_map₂ (T := (MonoidalRightAction.curriedAction C M).flip)
    ⟨hM.2, hM.1⟩
  have h₁ (Y : IndDiagram C) :
      PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight (IndDiagram M) Y) :=
    (h.2 Y).2.2
  have h₂ (X : IndDiagram M) :
      PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft (IndDiagram C) X) :=
    (h.1 X).2.2
  exact PrTensorLemmas.isRelativeDeligneKellyProduct_of_isIndCompletion isIndCompletion_embed
    isIndCompletion_embed isIndCompletion_embed isIndCompletion_embed
    (isRightExactLinear_embed k M) (isRightExactLinear_embed k N) (isRightExactLinear_embed k P)
    embedRightLinear embedLeftLinear (isCocontinuousBilinear_map₂ F.isRightExactBilinear)
    (fun m n => (((compEmbedIso F.functor).app m).app n).symm)
    (fun {m m' n n'} f g => hom_ext fun _ => congrArg Point.mk
      (show (F.functor.map f).app n ≫ (F.functor.obj m').map g ≫ 𝟙 _ =
        𝟙 _ ≫ (F.functor.map f).app n ≫ (F.functor.obj m').map g by simp))
    (fun m c n => hom_ext fun _ => congrArg Point.mk
      (show (F.functor.map (𝟙 (m ⊙ᵣ c))).app n ≫ (F.balancing m c n).hom ≫
        (F.functor.obj m).map (𝟙 (c ⊙ₗ n)) ≫ 𝟙 _ = 𝟙 _ ≫ (F.balancing m c n).hom by simp)) hF

end CategoryTheory.IndDiagram
