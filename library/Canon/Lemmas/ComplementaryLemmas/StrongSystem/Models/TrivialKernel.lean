/-
The invariants of a category with an action of an affine group scheme under the trivial subgroup.
-/
import Canon.Lemmas.ComplementaryLemmas.StrongSystem.Models.TrivialGroup
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.GCategory.Restriction

/-!
# The invariants under a trivial kernel

Let `φ` be the map of functions of an isomorphism of affine group schemes, and let `F` be a functor
of `H`-categories from a `G`-category to an `H`-category. The kernel is trivial, so the invariants
under it are the whole category: `X ↦ (M ↦ F (M ⊙ X))` is an equivalence exactly if `F` is one.

## Main result

* `ComplementaryLemmas.TrivialKernel.isEquivalence_toInvariants_iff`: this statement.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.TrivialKernel

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat StrongSystem Published3
open AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] {B : Type u}
  [CommRing B] [HopfAlgebra k B] {φ : A →ₐc[k] B}

/-- Restriction along an isomorphism is an equivalence. -/
theorem isEquivalence_restrict (hφ : Function.Bijective φ) :
    (BialgebraRep.restrict (φ : A →ₐ[k] B)).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => BialgebraRep.Hom.ext (congrArg BialgebraRep.Hom.toLinearMap h :)⟩
  full := ⟨fun {X Y} g => ⟨⟨g.toLinearMap, fun b => by
    obtain ⟨a, rfl⟩ := hφ.2 b
    exact g.comm a⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X, X.ρ.comp (AlgEquiv.ofBijective (φ : A →ₐ[k] B) hφ).symm.toAlgHom⟩,
    ⟨BialgebraRep.isoMk (LinearEquiv.refl k X) fun a => by
      have h : (AlgEquiv.ofBijective (φ : A →ₐ[k] B) hφ).symm (φ a) = a :=
        (AlgEquiv.ofBijective (φ : A →ₐ[k] B) hφ).symm_apply_apply a
      exact congrArg X.ρ h⟩⟩⟩

/-- A functor isomorphic to one that is linear and preserves colimits has these properties. -/
theorem isCocontinuousLinear_of_iso {M N : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} N] [Preadditive N] [Linear k N] {F G : M ⥤ N} (e : F ≅ G)
    (h : PrTensor.IsCocontinuousLinear k F) : PrTensor.IsCocontinuousLinear k G := by
  obtain ⟨_, _, _⟩ := h
  have := Functor.additive_of_iso e
  exact ⟨this, Functor.linear_of_iso k e, Limits.preservesColimits_of_natIso e⟩

/-- A functor is linear and preserves colimits if it has these properties after an equivalence. -/
theorem isCocontinuousLinear_of_comp {M N P : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} N] [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P]
    [Linear k P] (F : M ⥤ N) [F.IsEquivalence] [F.Additive] [F.Linear k] {G : N ⥤ P}
    (h : PrTensor.IsCocontinuousLinear k (F ⋙ G)) : PrTensor.IsCocontinuousLinear k G := by
  obtain ⟨_, _, _⟩ := h
  have := Functor.additive_of_full_essSurj_comp F G
  have e : F.inv ⋙ F ⋙ G ≅ G := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso G ≪≫ G.leftUnitor
  exact ⟨this, Functor.linear_of_full_essSurj_comp F G, Limits.preservesColimits_of_natIso e⟩

variable {C : GCategory k A} {D : GCategory k B}

/-- A linear functor from the sheaves on `G` preserves colimits. -/
theorem isCocontinuousLinear (G : ModuleFunctor (BialgebraRep k B) (GCategory.regular k B) D) :
    PrTensor.IsCocontinuousLinear k G.toFunctor := by
  have := ObjectModuleFunctorSanity.isEquivalence (BialgebraRep k B) D
  let T := objectModuleFunctor (BialgebraRep k B) D
  let X : D := T.objPreimage G
  let e : T.obj X ≅ G := T.objObjPreimageIso G
  let e' : (curriedAction (BialgebraRep k B) D).flip.obj X ≅ G.toFunctor :=
    { hom := e.hom.natTrans
      inv := e.inv.natTrans
      hom_inv_id := congrArg (fun α : ModuleFunctor.Hom _ _ => α.natTrans) e.hom_inv_id
      inv_hom_id := congrArg (fun α : ModuleFunctor.Hom _ _ => α.natTrans) e.inv_hom_id }
  obtain ⟨h₁, h₂, h₃⟩ := D.isLeftModuleCategory.isBilinearCocontinuous_leftAction.2 X
  exact isCocontinuousLinear_of_iso (M := GCategory.regular k B) e' ⟨h₁, h₂, h₃⟩

variable (D) (φ) in
/-- A linear functor that preserves colimits is a linear functor. -/
def inclusion : ((GCategory.regular k A).restrict φ ⟶ D) ⥤ ModuleFunctor (BialgebraRep k B)
    (RestrictAlong (BialgebraRep.restrict (φ : A →ₐ[k] B)) (BialgebraRep k A)) D :=
  ObjectProperty.ι _

/-- All linear functors from the sheaves on `G` preserve colimits, for an isomorphism `H → G`. -/
theorem isEquivalence_inclusion (hφ : Function.Bijective φ) : (inclusion φ D).IsEquivalence where
  faithful := ObjectProperty.faithful_ι _
  full := ObjectProperty.full_ι _
  essSurj := ⟨fun G => by
    have := isEquivalence_restrict hφ
    let π := BialgebraRep.restrict (φ : A →ₐ[k] B)
    have : π.Linear k := ⟨fun _ _ => rfl⟩
    have h : PrTensor.IsCocontinuousLinear k (π ⋙ (show BialgebraRep k A ⥤ D from G.toFunctor)) :=
      isCocontinuousLinear ((precomp D (ofMonoidal π)).obj G)
    have h' : PrTensor.IsCocontinuousLinear k (show BialgebraRep k A ⥤ D from G.toFunctor) :=
      isCocontinuousLinear_of_comp π h
    exact ⟨⟨G, h'⟩, ⟨Iso.refl _⟩⟩⟩

/-- For an isomorphism `H → G` the invariants under the kernel are the whole category. -/
theorem isEquivalence_toInvariants_iff (hφ : Function.Bijective φ) (F : C.restrict φ ⟶ D) :
    (GCategory.toInvariants φ F).IsEquivalence ↔ F.obj.toFunctor.IsEquivalence := by
  have := isEquivalence_restrict hφ
  have := isEquivalence_inclusion (D := D) hφ
  have h1 : (GCategory.toInvariants φ F ⋙ inclusion φ D).IsEquivalence ↔
    F.obj.toFunctor.IsEquivalence := StrongSystem.isEquivalence_toInvariants_iff (C := C)
      (BialgebraRep.restrict (φ : A →ₐ[k] B)) F.obj
  rw [← h1]
  exact ⟨fun _ => inferInstance, fun _ => Functor.isEquivalence_of_comp_right _ (inclusion φ D)⟩

end ComplementaryLemmas.TrivialKernel
