import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CompletionInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint

/-!
# Restriction along completions at every level of the functor category

A levelwise weak equivalence followed by a completion at every value is stably local, so it stays
local after the product with a walking cell. Restriction along it is therefore a weak equivalence
of symmetric monoidal functor spaces into complete targets at every level, in any universe. The
mapping spaces on the two forms of Segal's category are compared through the adjunction of the
two restrictions along the equivalence of the index categories.

## Main results

* `CobordismLurie.Completion.isWeakEquivalence_coherentNat_precomp_of_isStablyLocal`
* `CobordismLurie.Completion.isWeakEquivalence_symmMonoidalFun_precomp`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge
open Canon (mapSpace)
open Canon.MultiSimplicialSpace (IsStablyLocal)

namespace CobordismLurie.Completion

/-- If restriction along the transport of a map of diagrams along an equivalence of indices is a
weak equivalence into the transport of an injectively fibrant diagram, then so is restriction
along the map itself. -/
theorem isWeakEquivalence_precomp_of_whiskerLeft_inverse {I J : Type} [SmallCategory I]
    [SmallCategory J] (e : I ≌ J) {X Y Z : I ⥤ SSet.{u}} (hZ : Canon.IsInjectivelyFibrant Z)
    {φ : X ⟶ Y}
    (h : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft e.inverse φ) (e.inverse ⋙ Z))) :
    Canon.IsWeakEquivalence (mapSpace.precomp φ Z) := by
  let adj : (Functor.whiskeringLeft I J SSet.{u}).obj e.functor ⊣
      (Functor.whiskeringLeft J I SSet.{u}).obj e.inverse :=
    e.congrLeft.symm.toAdjunction
  have nat : mapSpace.precomp (Functor.whiskerLeft e.inverse φ) (e.inverse ⋙ Z) ≫
      (mapSpace.adjointIso adj (e.inverse ⋙ X) Z).hom =
      (mapSpace.adjointIso adj (e.inverse ⋙ Y) Z).hom ≫
        mapSpace.precomp (Functor.whiskerLeft e.functor (Functor.whiskerLeft e.inverse φ)) Z :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun ψ =>
      adj.homEquiv_naturality_left_symm _ ψ
  let β : ∀ W : I ⥤ SSet.{u}, W ⟶ e.functor ⋙ e.inverse ⋙ W := fun W =>
    Functor.whiskerRight e.unit W
  have hβ : ∀ W, Canon.IsWeakEquivalence (mapSpace.precomp (β W) Z) := fun W =>
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun i => Canon.IsWeakEquivalence.of_isIso (W.map (e.unit.app i))) hZ
  have h' := nat ▸ h.comp (Canon.IsWeakEquivalence.of_isIso
    (mapSpace.adjointIso adj (e.inverse ⋙ X) Z).hom)
  have e' : φ ≫ β Y =
      β X ≫ Functor.whiskerLeft e.functor (Functor.whiskerLeft e.inverse φ) :=
    NatTrans.ext (funext fun i => (φ.naturality (e.unit.app i)).symm)
  refine (Canon.IsWeakEquivalence.comp_iff_right (hβ Y)).1 ?_
  rw [← mapSpace.precomp_comp, e', mapSpace.precomp_comp]
  exact ((Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)).1 h').comp
    (hβ X)

variable {n : ℕ} {A B P C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Restriction along a map of `Γ`-objects that is stably local at every value is a weak
equivalence of coherent transformations into a symmetric monoidal complete `n`-fold Segal
space. -/
theorem isWeakEquivalence_coherentNat_precomp_of_isStablyLocal {f : A ⟶ B}
    (hf : ∀ m, IsStablyLocal (f.app m)) (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence
      (coherentNat.precomp (Functor.uncurry.map f) (Functor.uncurry.obj C)) := by
  let e := CobordismLow.Powers.indexEquivalence n
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  have hI : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj C)) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun d => (hC.2 d.1).2.1 d.2.unop
  let Z : Canon.GammaSpace.{u} n :=
    e.inverse ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj C)
  have hZ : Canon.IsInjectivelyFibrant Z := hI.comp_equivalence e.symm
  have hZc : ∀ m, (Z.level m).IsCompleteNFoldSegalSpace := fun m =>
    (canon_isCompleteNFoldSegalSpace (hC.2 m)).of_levelwise
      (F := (toGammaSpaceLevel C m).inv ≫
        (Functor.curry.map (Functor.whiskerLeft e.inverse η)).app (Canon.SegalGamma.mk m))
      (fun K => (Canon.IsWeakEquivalence.of_isIso _).comp
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj C) (m, K)))
      fun K => hZ.kanComplex_obj _
  have hloc : ∀ m, IsStablyLocal ((Functor.curry.map (toGammaSpaceMap f)).app
      (Canon.SegalGamma.mk m)) := fun m => by
    have key : (Functor.curry.map (toGammaSpaceMap f)).app (Canon.SegalGamma.mk m) =
        (toGammaSpaceLevel A m).hom ≫ f.app m ≫ (toGammaSpaceLevel B m).inv :=
      NatTrans.ext (funext fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [key]
    exact (Canon.MultiSimplicialSpace.isStablyLocal_of_iso (toGammaSpaceLevel A m)).comp
      ((hf m).comp
        (Canon.MultiSimplicialSpace.isStablyLocal_of_iso (toGammaSpaceLevel B m).symm))
  have hW := Canon.GammaSpace.isWeakEquivalence_precomp_of_isStablyLocal hloc hZc hZ
  rw [← isWeakEquivalence_iff, precomp_eq]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    ((isWeakEquivalence_precomp_of_whiskerLeft_inverse e hI (φ := Functor.uncurry.map f) hW).comp
      (Canon.IsWeakEquivalence.of_isIso _))

/-- Taking the product with a fixed `n`-uple simplicial space at every value is, on the product of
`Γ` with the multi-indices, the product with its constant family. -/
def uncurryTensorIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (Θ : NUpleSimplicialSpace.{u} n) :
    Functor.uncurry.obj (A ⋙ tensorRight Θ) ≅
      Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ Θ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d e} g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_
    rfl

/-- Restriction along a map that is stably local at every value is a weak equivalence at every
level `k` of the spaces of symmetric monoidal functors into a symmetric monoidal complete `n`-fold
Segal space. -/
theorem isWeakEquivalence_symmMonoidalFun_precomp_of_isStablyLocal (f : A ⟶ B)
    (hf : ∀ m, IsStablyLocal (f.app m)) (hC : IsSymmetricMonoidalComplete C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp f C).app k) := by
  let Θ := (NUpleSimplicialSpace.cell.{u} n).obj k.unop
  let g := Functor.whiskerRight f (tensorRight Θ)
  have h := isWeakEquivalence_coherentNat_precomp_of_isStablyLocal (f := g)
    (fun m => (hf m).whiskerRight Θ) hC
  have e : Functor.uncurry.map f ▷ (CategoryTheory.Prod.snd SegalGamma _ ⋙ Θ) =
      (uncurryTensorIso A Θ).inv ≫ Functor.uncurry.map g ≫ (uncurryTensorIso B Θ).hom :=
    NatTrans.ext (funext fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
  change IsWeakEquivalence (coherentNat.precomp
    (Functor.uncurry.map f ▷ (CategoryTheory.Prod.snd SegalGamma _ ⋙ Θ)) (Functor.uncurry.obj C))
  rw [e, coherentNat.precomp_comp, coherentNat.precomp_comp]
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  exact ((isWeakEquivalence_precomp (α := (uncurryTensorIso B Θ).hom)
      (fun _ => isWeakEquivalence_of_isIso _) hK).comp h).comp
    (isWeakEquivalence_precomp (α := (uncurryTensorIso A Θ).inv)
      (fun _ => isWeakEquivalence_of_isIso _) hK)

/-- Restriction along a levelwise weak equivalence is a weak equivalence at every level of the
spaces of symmetric monoidal functors into a symmetric monoidal complete `n`-fold Segal space. -/
theorem isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise (f : A ⟶ B)
    (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K)) (hC : IsSymmetricMonoidalComplete C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp f C).app k) :=
  isWeakEquivalence_symmMonoidalFun_precomp_of_isStablyLocal f
    (fun m => Canon.MultiSimplicialSpace.isStablyLocal_of_levelwise
      fun K => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hf m K)) hC k

/-- Restriction along a levelwise weak equivalence followed by a completion at every value is a
weak equivalence at every level `k` of the spaces of symmetric monoidal functors into a symmetric
monoidal complete `n`-fold Segal space. -/
theorem isWeakEquivalence_symmMonoidalFun_precomp (j : A ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))
    (hC : IsSymmetricMonoidalComplete C) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.precomp
      (Functor.uncurry.map (j ≫ i) ▷
        (CategoryTheory.Prod.snd SegalGamma _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop))
      (Functor.uncurry.obj C) :
        (symmMonoidalFun B C).obj k ⟶ (symmMonoidalFun A C).obj k) :=
  isWeakEquivalence_symmMonoidalFun_precomp_of_isStablyLocal (j ≫ i)
    (fun m => CobordismGeneral.Models.isStablyLocal_of_isCompletion (hj m) (hi m)) hC k

/-- The same, for the restriction map of the spaces of symmetric monoidal functors along a map
that factors as a levelwise weak equivalence followed by a completion at every value. -/
theorem isWeakEquivalence_symmMonoidalFun_precomp_app {k : A ⟶ B} (j : A ⟶ P) (i : P ⟶ B)
    (hk : j ≫ i = k) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) (hC : IsSymmetricMonoidalComplete C)
    (l : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp k C).app l) :=
  hk ▸ isWeakEquivalence_symmMonoidalFun_precomp j i hj hi hC l

end CobordismLurie.Completion
