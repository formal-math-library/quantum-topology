/-
Bimodule categories read over the multiplication opposites.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.PrTensor.MultiplicationOpposite

/-!
# Reversed bimodule categories

An `A`–`B`-bimodule category is a bimodule category from the multiplication opposite of `B` to
that of `A`, on the same category with the two actions exchanged.

* `BraidedDualizability.TensBridge.reverse`: the reversed bimodule category.
* `BraidedDualizability.TensBridge.reverseHom`, `nonempty_equivalence_reverse`: bimodule
  functors and equivalences are reversed.
* `BraidedDualizability.TensBridge.reverseMonoidal`: a monoidal functor between the opposites.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k]

section Actions

variable (C : TensCat k) (M : Type (u + 1)) [Category.{u} M]

/-- A right action of `C` as a left action of its multiplication opposite. -/
@[instance_reducible]
def reverseLeftAction [MonoidalRightAction C.carrier M] :
    MonoidalLeftAction C.mulOpposite.carrier M where
  actionObj (c : C.carrier) m := m ⊙ᵣ c
  actionHomLeft {c c' : C.carrier} (f : c ⟶ c') m := m ⊴ᵣ f
  actionHomRight (c : C.carrier) _ _ g := g ⊵ᵣ c
  actionHom {c c' : C.carrier} {_ _} (f : c ⟶ c') g := g ⊙ᵣₘ f
  actionAssocIso (c c' : C.carrier) m := αᵣ m c' c
  actionUnitIso m := ρᵣ m
  actionHom_def {c c' : C.carrier} {_ _} (f : c ⟶ c') g :=
    MonoidalRightAction.actionHom_def' g f
  actionHomRight_id (c : C.carrier) m := MonoidalRightAction.id_actionHomLeft c m
  id_actionHomLeft (c : C.carrier) m := MonoidalRightAction.actionHomRight_id c m
  actionHom_comp {c c' c'' : C.carrier} {_ _ _} (f₁ : c ⟶ c') (f₂ : c' ⟶ c'') g₁ g₂ :=
    MonoidalRightAction.actionHom_comp g₁ g₂ f₁ f₂
  actionAssocIso_hom_naturality {a a' b b' : C.carrier} {_ _} (f : a ⟶ a') (g : b ⟶ b') h :=
    MonoidalRightAction.actionAssocIso_hom_naturality h g f
  actionUnitIso_hom_naturality g := MonoidalRightAction.actionUnitIso_hom_naturality g
  whiskerLeft_actionHomLeft (c : C.carrier) {a a' : C.carrier} (f : a ⟶ a') m :=
    MonoidalRightAction.actionHomRight_whiskerRight f c m
  whiskerRight_actionHomLeft {a a' : C.carrier} (c : C.carrier) (f : a ⟶ a') m :=
    MonoidalRightAction.whiskerRight_actionHomLeft c f m
  associator_actionHom (c₁ c₂ c₃ : C.carrier) m := by
    change m ⊴ᵣ (α_ c₃ c₂ c₁).inv ≫ (αᵣ m (c₃ ⊗ c₂) c₁).hom ≫ (αᵣ m c₃ c₂).hom ⊵ᵣ c₁ =
      (αᵣ m c₃ (c₂ ⊗ c₁)).hom ≫ (αᵣ (m ⊙ᵣ c₃) c₂ c₁).hom
    rw [← MonoidalRightAction.actionHom_associator, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id, Category.id_comp]
  leftUnitor_actionHom (c : C.carrier) m := MonoidalRightAction.actionHom_rightUnitor c m
  rightUnitor_actionHom (c : C.carrier) m := MonoidalRightAction.actionHom_leftUnitor c m

/-- A left action of `C` as a right action of its multiplication opposite. -/
@[instance_reducible]
def reverseRightAction [MonoidalLeftAction C.carrier M] :
    MonoidalRightAction C.mulOpposite.carrier M where
  actionObj m (c : C.carrier) := c ⊙ₗ m
  actionHomLeft g (c : C.carrier) := c ⊴ₗ g
  actionHomRight m {c c' : C.carrier} (f : c ⟶ c') := f ⊵ₗ m
  actionHom {c c' : C.carrier} {_ _} g (f : c ⟶ c') := f ⊙ₗₘ g
  actionAssocIso m (c c' : C.carrier) := αₗ c' c m
  actionUnitIso m := λₗ m
  actionHom_def {c c' : C.carrier} {_ _} g (f : c ⟶ c') :=
    MonoidalLeftAction.actionHom_def' f g
  actionHomRight_id (c : C.carrier) m := MonoidalLeftAction.id_actionHomLeft c m
  id_actionHomLeft (c : C.carrier) m := MonoidalLeftAction.actionHomRight_id c m
  actionHom_comp {c c' c'' : C.carrier} {_ _ _} g₁ g₂ (f₁ : c ⟶ c') (f₂ : c' ⟶ c'') :=
    MonoidalLeftAction.actionHom_comp f₁ f₂ g₁ g₂
  actionAssocIso_hom_naturality {_ _} {a a' b b' : C.carrier} h (f : a ⟶ a') (g : b ⟶ b') :=
    MonoidalLeftAction.actionAssocIso_hom_naturality g f h
  actionUnitIso_hom_naturality g := MonoidalLeftAction.actionUnitIso_hom_naturality g
  actionHomRight_whiskerRight {a a' : C.carrier} (f : a ⟶ a') (c : C.carrier) m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft c f m
  whiskerRight_actionHomLeft (c : C.carrier) {a a' : C.carrier} (f : a ⟶ a') m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft c f m
  actionHom_associator (c₁ c₂ c₃ : C.carrier) m := by
    change (α_ c₃ c₂ c₁).inv ⊵ₗ m ≫ (αₗ (c₃ ⊗ c₂) c₁ m).hom ≫ (αₗ c₃ c₂ (c₁ ⊙ₗ m)).hom =
      (αₗ c₃ (c₂ ⊗ c₁) m).hom ≫ c₃ ⊴ₗ (αₗ c₂ c₁ m).hom
    rw [← MonoidalLeftAction.associator_actionHom, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  actionHom_leftUnitor (c : C.carrier) m := MonoidalLeftAction.rightUnitor_actionHom c m
  actionHom_rightUnitor (c : C.carrier) m := MonoidalLeftAction.leftUnitor_actionHom c m

end Actions

variable {A B : TensCat k}

/-- The middle associator of a reversed bimodule category. -/
@[instance_reducible]
def reverseBimodule (M : BimodCatB A B) :
    letI := reverseLeftAction B M.carrier
    letI := reverseRightAction A M.carrier
    TensorCat.BimoduleCategory B.mulOpposite.carrier A.mulOpposite.carrier M.carrier :=
  letI := reverseLeftAction B M.carrier
  letI := reverseRightAction A M.carrier
  { middleAssocIso := fun (b : B.carrier) m (a : A.carrier) =>
      (TensorCat.BimoduleCategory.middleAssocIso a m b).symm
    middleAssocIso_hom_naturality := fun {b b' : B.carrier} {m m'} {a a' : A.carrier}
        (f : b ⟶ b') g (h : a ⟶ a') => by
      change (h ⊙ₗₘ (g ⊙ᵣₘ f)) ≫ (TensorCat.BimoduleCategory.middleAssocIso a' m' b').inv =
        (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫ ((h ⊙ₗₘ g) ⊙ᵣₘ f)
      rw [Iso.comp_inv_eq, Category.assoc, Eq.comm, Iso.inv_comp_eq,
        TensorCat.BimoduleCategory.middleAssocIso_hom_naturality]
    pentagon_left := fun (b b' : B.carrier) m (a : A.carrier) => by
      change a ⊴ₗ (αᵣ m b' b).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso a (m ⊙ᵣ b') b).inv ≫
            (TensorCat.BimoduleCategory.middleAssocIso a m b').inv ⊵ᵣ b =
        (TensorCat.BimoduleCategory.middleAssocIso a m (b' ⊗ b)).inv ≫
          (αᵣ (a ⊙ₗ m) b' b).hom
      rw [← cancel_epi (TensorCat.BimoduleCategory.middleAssocIso a m (b' ⊗ b)).hom,
        ← Category.assoc, TensorCat.BimoduleCategory.pentagon_right, Iso.hom_inv_id_assoc]
      simp [← MonoidalRightAction.comp_actionHomLeft]
    pentagon_right := fun (b : B.carrier) m (a a' : A.carrier) => by
      change (TensorCat.BimoduleCategory.middleAssocIso (a' ⊗ a) m b).inv ≫
          (αₗ a' a m).hom ⊵ᵣ b =
        (αₗ a' a (m ⊙ᵣ b)).hom ≫
          a' ⊴ₗ (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫
            (TensorCat.BimoduleCategory.middleAssocIso a' (a ⊙ₗ m) b).inv
      rw [Iso.inv_comp_eq, ← reassoc_of% TensorCat.BimoduleCategory.pentagon_left a' a m b]
      simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
    triangle_left := fun m (a : A.carrier) => by
      change (TensorCat.BimoduleCategory.middleAssocIso a m (𝟙_ B.carrier)).inv ≫
          (ρᵣ (a ⊙ₗ m)).hom = a ⊴ₗ (ρᵣ m).hom
      rw [Iso.inv_comp_eq, TensorCat.BimoduleCategory.triangle_right]
    triangle_right := fun (b : B.carrier) m => by
      change (TensorCat.BimoduleCategory.middleAssocIso (𝟙_ A.carrier) m b).inv ≫
          (λₗ m).hom ⊵ᵣ b = (λₗ (m ⊙ᵣ b)).hom
      rw [Iso.inv_comp_eq, TensorCat.BimoduleCategory.triangle_left] }

/-- The bimodule category `M` read over the multiplication opposites. -/
@[reducible]
def reverse (M : BimodCatB A B) : BimodCatB B.mulOpposite A.mulOpposite where
  carrier := M.carrier
  leftAction := reverseLeftAction B M.carrier
  rightAction := reverseRightAction A M.carrier
  bimodule := reverseBimodule M
  isLocallyPresentable := M.isLocallyPresentable
  leftAction_bilinear := ⟨M.rightAction_bilinear.1, M.rightAction_bilinear.2⟩
  rightAction_bilinear := ⟨M.leftAction_bilinear.1, M.leftAction_bilinear.2⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

/-- A bimodule functor between reversed bimodule categories. -/
def reverseHom {M N : BimodCatB A B} (G : M ⟶ N) : reverse M ⟶ reverse N where
  toBimoduleFunctor :=
    let F := G.toBimoduleFunctor.toFunctor
    letI := reverseLeftAction B M.carrier
    letI := reverseLeftAction B N.carrier
    letI := reverseRightAction A M.carrier
    letI := reverseRightAction A N.carrier
    { toFunctor := F
      leftLinear := TensorCat.leftLinearOfLineator F
        (fun (b : B.carrier) m => Functor.RightLinear.μᵣIso F m b |>.symm)
        (fun {b b' : B.carrier} (f : b ⟶ b') m => δᵣ_naturality_right F m f)
        (fun (b : B.carrier) _ _ g => δᵣ_naturality_left F g b)
        (fun (b b' : B.carrier) m => δᵣ_associativity F m b' b)
        (fun m => δᵣ_unitality_hom F m)
      rightLinear := TensorCat.rightLinearOfLineator F
        (fun m (a : A.carrier) => Functor.LeftLinear.μₗIso F a m |>.symm)
        (fun m {a a' : A.carrier} (f : a ⟶ a') => δₗ_naturality_left F f m)
        (fun g (a : A.carrier) => δₗ_naturality_right F a g)
        (fun m (a a' : A.carrier) => δₗ_associativity F a' a m)
        (fun m => δₗ_unitality_hom F m)
      isRightExactLinear := G.toBimoduleFunctor.isRightExactLinear
      middle := fun (b : B.carrier) m (a : A.carrier) => by
        change F.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv ≫
            δᵣ F (a ⊙ₗ m) b ≫ δₗ F a m ⊵ᵣ b =
          δₗ F a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F m b ≫
            (TensorCat.BimoduleCategory.middleAssocIso a (F.obj m) b).inv
        rw [← cancel_epi (F.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom),
          ← Functor.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
          reassoc_of% (G.toBimoduleFunctor.middle a m b), Iso.hom_inv_id, Category.comp_id] }
  preservesColimits := G.preservesColimits

/-- Reversal preserves equivalences of bimodule categories. -/
theorem nonempty_equivalence_reverse {M N : BimodCatB A B}
    (h : Nonempty (Bicategory.Equivalence M N)) :
    Nonempty (Bicategory.Equivalence (reverse M) (reverse N)) := by
  obtain ⟨e⟩ := h
  have : (reverseHom e.hom).toBimoduleFunctor.toFunctor.IsEquivalence :=
    PrTensorLemmas.isEquivalence_bimodCatB e
  exact nonempty_equivalence_of_isEquivalence (reverseHom e.hom)

section Functor

variable {C D : TensCat k}

/-- A functor as one between the multiplication opposites. -/
abbrev reverseFunctor (F : C.carrier ⥤ D.carrier) :
    C.mulOpposite.carrier ⥤ D.mulOpposite.carrier :=
  F

/-- A monoidal functor as one between the multiplication opposites. -/
instance reverseMonoidal (F : C.carrier ⥤ D.carrier) [F.Monoidal] :
    (reverseFunctor F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun (x y : C.carrier) => Functor.Monoidal.μIso F y x
      μIso_hom_natural_left := fun {x y : C.carrier} (f : x ⟶ y) (z : C.carrier) =>
        μ_natural_right F z f
      μIso_hom_natural_right := fun {x y : C.carrier} (z : C.carrier) (f : x ⟶ y) =>
        μ_natural_left F f z
      associativity := fun (x y z : C.carrier) => by
        change F.obj z ◁ μ F y x ≫ μ F z (y ⊗ x) ≫ F.map (α_ z y x).inv =
          (α_ (F.obj z) (F.obj y) (F.obj x)).inv ≫ μ F z y ▷ F.obj x ≫ μ F (z ⊗ y) x
        rw [← cancel_mono (F.map (α_ z y x).hom)]
        simp
      left_unitality := fun (x : C.carrier) => Functor.LaxMonoidal.right_unitality F x
      right_unitality := fun (x : C.carrier) => Functor.LaxMonoidal.left_unitality F x }

end Functor

end BraidedDualizability.TensBridge
