/-
The fibre functor of graded vector spaces as a 1-morphism to vector spaces.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.Lemmas.FusionFieldTheory.CompositeTransport
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalUnit
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeFactor
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# The bimodule category of the fibre functor

Finite-dimensional vector spaces, with graded vector spaces acting from the left by forgetting
the degree and vector spaces from the right by tensoring, form a bimodule category `N`. After the
regular boundary of graded vector spaces it is the regular bimodule category of vector spaces.

* `FusionFieldTheory.Colour.nonempty_composite_vectRegular`: a bimodule category on vector spaces
  composed with the regular boundary is the regular bimodule category of vector spaces.
* `FusionFieldTheory.Colour.exists_composite_fibre`: **the fibre functor module.**
-/

universe w

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)

namespace FusionFieldTheory.Colour

/-- When the functor `n₀ ⊙ᵣ -` is an equivalence from vector spaces to a bimodule category `N`,
the composite of the regular boundary with `N` is the regular bimodule category of vector
spaces. -/
theorem nonempty_composite_vectRegular {k : Type w} [Field k]
    {E : FinTensorCat.{w, w, w + 1} k} (N : FinBimodCat k E (vect k)) (n₀ : N.carrier)
    [(MonoidalRightAction.actionLeft (vect k).carrier n₀).IsEquivalence] :
    Nonempty (Composite (vectRegular E) N (regular (vect k))) := by
  obtain ⟨P, ⟨c⟩⟩ := exists_composite (vectRegular E) N
  let y : (vectRegular E).carrier := 𝟙_ E.carrier
  have : (MonoidalRightAction.actionLeft E.carrier y).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ (𝟭 E.carrier) _ (leftUnitorNatIso E.carrier).symm
      (CategoryTheory.Equivalence.refl (C := E.carrier)).isEquivalence_functor
  have : (c.functor.functor.obj y).IsEquivalence :=
    Dualizable.isEquivalence_obj_of_free c.isRelativeDeligneProduct N.isFiniteAbelian.abelian
      (vectRegular E).rightAction_bilinear N.leftAction_bilinear y
  let F : (vect k).carrier ⥤ P.carrier :=
    MonoidalRightAction.actionLeft (vect k).carrier n₀ ⋙ c.functor.functor.obj y
  have hF : IsRightExactLinear k F :=
    (N.rightAction_bilinear.2 n₀).comp (c.functor.isRightExactBilinear.1 y)
  have : F.IsEquivalence := inferInstanceAs
    (MonoidalRightAction.actionLeft (vect k).carrier n₀ ⋙ c.functor.functor.obj y).IsEquivalence
  have := isEquivalence_evalUnit_vect (k := k) P
  let H := (evalUnit P).objPreimage (F.obj (𝟙_ (vect k).carrier))
  let i : H.toFunctor.obj (𝟙_ (vect k).carrier) ≅ F.obj (𝟙_ (vect k).carrier) :=
    (evalUnit P).objObjPreimageIso _
  have hH : IsRightExactLinear k H.toFunctor := H.isRightExactLinear
  obtain ⟨θ, hθ⟩ := exists_natTrans_vect hH hF i.hom
  obtain ⟨θ', hθ'⟩ := exists_natTrans_vect hF hH i.inv
  have e₁ : F ≅ H.toFunctor :=
    ⟨θ', θ, natTrans_ext_vect hF (by
        exact (congrArg₂ (· ≫ ·) hθ' hθ).trans i.inv_hom_id),
      natTrans_ext_vect hH (by
        exact (congrArg₂ (· ≫ ·) hθ hθ').trans i.hom_inv_id)⟩
  have : H.toFunctor.IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ F _ e₁ ‹F.IsEquivalence›
  obtain ⟨rA⟩ := (vect k).rigid
  let e := H.toFunctor.asEquivalence
  let H' := BimoduleFunctor.rightAdjoint H e.toAdjunction
    (IsRightExactLinear.inverse e H.isRightExactLinear)
  have : H'.toFunctor.IsEquivalence := e.isEquivalence_inverse
  exact nonempty_composite_of_isEquivalence c H'

/-- **The fibre functor module.** Some bimodule category from graded vector spaces to vector
spaces composed with the regular boundary is the regular bimodule category of vector spaces. -/
theorem exists_composite_fibre (k : Type) [Field k] (G : Type) [Group G] [Finite G] :
    ∃ N : FinBimodCat k (gradedVect k G) (vect k),
      Nonempty (Composite (vectRegular (gradedVect k G)) N (regular (vect k))) := by
  let L : MonoidalLeftAction (gradedVect k G).carrier (vect k).carrier := VecG.forgetAction k G
  let R : MonoidalRightAction (vect k).carrier (vect k).carrier := (regular (vect k)).rightAction
  let R' : MonoidalRightAction (FGModuleCat.{0} k) (vect k).carrier := R
  have : IsSemisimple (vect k).carrier := fgModuleCat_isSemisimple
  have hl : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (gradedVect k G).carrier (vect k).carrier) := by
    refine ⟨fun X => ?_, fun m => ?_⟩
    · have hA : ((MonoidalLeftAction.curriedAction (gradedVect k G).carrier
          (vect k).carrier).obj X).Additive :=
        ⟨fun {_ _ f g} => VecG.forgetAction_actionHomRight_add X f g⟩
      exact ⟨hA, ⟨fun f r => VecG.forgetAction_actionHomRight_smul r X f⟩,
        @preservesFiniteColimits_of_isSemisimple k _ (vect k).carrier _ _ _ _ _
          (FGModuleCat.{0} k) _ _ _ hA⟩
    · exact ⟨VecG.forgetAction_actionRight_additive m,
        @Functor.Linear.mk k _ _ _ _ _ _ _ _ _ _
          (fun f r => VecG.forgetAction_smul_actionHomLeft r f m),
        VecG.forgetAction_preservesFiniteColimits m⟩
  have hr : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (vect k).carrier (vect k).carrier) :=
    (regular (vect k)).rightAction_bilinear
  let B : BimoduleCategory (gradedVect k G).carrier (vect k).carrier (vect k).carrier :=
    vectBimoduleCategoryRight (k := k) (fun a => hl.1 a) hr
  let N : FinBimodCat k (gradedVect k G) (vect k) :=
    @FinBimodCat.mk k _ (gradedVect k G) (vect k) (vect k).carrier _ _ _ L R B
      (vect k).isFiniteAbelian hl hr
  let n₀ : N.carrier := (𝟙_ (vect k).carrier :)
  have : (MonoidalRightAction.actionLeft (vect k).carrier n₀).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ (𝟭 (vect k).carrier) _
      (leftUnitorNatIso (vect k).carrier).symm
      (CategoryTheory.Equivalence.refl (C := (vect k).carrier)).isEquivalence_functor
  exact ⟨N, nonempty_composite_vectRegular N n₀⟩

end FusionFieldTheory.Colour
