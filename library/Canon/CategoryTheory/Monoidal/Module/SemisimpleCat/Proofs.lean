/-
The idempotent completion of a delooped multifusion category is `Mod(A)`: the proof.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Statements
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence

/-!
# The idempotent completion of a delooped multifusion category is `Mod(A)`: proof

The pseudofunctor is `CategoryTheory.Bicategory.SeparableMonad.leftModPseudofunctor`: a
separable algebra goes to its category of left modules and a bimodule `N` to `N ⊗_R -`, built
from coequalizers. By Ostrik's theorem it is essentially surjective on objects, and by the
Eilenberg–Watts theorem it is an equivalence on the categories of 1-morphisms.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite Bicategory
open Functor.LaxRightLinear MonoidalRightAction

namespace CategoryTheory.SemisimpleModuleCat

/-- **The idempotent completion of a delooped multifusion category is the 2-category of finite
semisimple module categories** (Douglas–Reutter, Proposition 1.3.13).

Route: Douglas–Reutter's proof of Proposition 1.3.13, with the 2-functor constructed
(`SeparableMonad.leftModPseudofunctor`). That every finite semisimple module category is the
category of modules of a separable algebra (Douglas–Schommer-Pries–Snyder, Corollary 2.6.9) is
`TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence`, which gives
`SeparableMonad.exists_leftModObj_equivalence`; that bimodules are the module functors
(Etingof–Gelaki–Nikshych–Ostrik, Proposition 7.11.1) is
`Bimod.tensorFunctorDataOfRightLinear` for the functors and
`Bimod.TensorFunctorData.exists_map_eq`, `Bimod.TensorFunctorData.map_injective` for the
transformations, which give `SeparableMonad.leftModPseudofunctor_mapFunctor_isEquivalence`.
Departures: the source leaves the construction of the 2-functor to the reader; here tensor
products over an algebra are coequalizers and the constraints are the unique transformations
under the projections. The step from an essentially surjective local equivalence to an
equivalence of bicategories, tacit in the source, is
`Pseudofunctor.IsBiequivalence.isEquivalence`. -/
theorem exists_isEquivalence_idempotentCompletion_deloop_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [TensorCat.IsMultifusion k A] :
    haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k A
    ∃ (F : SeparableMonad (MonoidalDelooping A) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k A)
      (e : ∀ P : SeparableMonad (MonoidalDelooping A),
        leftModules k P.algebra P.isSeparableAlgebra_algebra ⟶ F.obj P)
      (G : ∀ {P Q : SeparableMonad (MonoidalDelooping A)}, (P ⟶ Q) →
        (leftModules k P.algebra P.isSeparableAlgebra_algebra ⟶
          leftModules k Q.algebra Q.isSeparableAlgebra_algebra))
      (T : ∀ {P Q : SeparableMonad (MonoidalDelooping A)} (M : P ⟶ Q),
        Bimod.TensorFunctorData (SeparableMonad.bimod M) (G M).functor)
      (θ : ∀ {P Q : SeparableMonad (MonoidalDelooping A)} (M : P ⟶ Q),
        G M ≫ e Q ≅ e P ≫ F.map M),
      F.IsEquivalence ∧ (∀ P, (e P).functor.IsEquivalence) ∧
        (∀ P, ∀ {X Y : Mod A P.algebra.X} (f g h : X ⟶ Y) (c : k),
          h.hom = f.hom + c • g.hom →
            (e P).functor.map h = (e P).functor.map f + c • (e P).functor.map g) ∧
        ∀ {P Q : SeparableMonad (MonoidalDelooping A)} {M N : P ⟶ Q} (η : M ⟶ N),
          ∃ a : G M ⟶ G N,
            (∀ X : Mod A P.algebra.X, (T M).π X ≫ (a.1.app X).hom =
                Quiver.Hom.unmop (C := A) η.hom ▷ X.X ≫ (T N).π X) ∧
              (θ M).hom ≫ e P ◁ F.map₂ η = a ▷ e Q ≫ (θ N).hom := by
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k A
  have := TensorCat.IsMultitensor.hasCoequalizers k A
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := A)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := A)
  refine ⟨SeparableMonad.leftModPseudofunctor k A,
    fun P => 𝟙 (SeparableMonad.leftModObj k P), fun M => SeparableMonad.leftModMap k M,
    fun M => SeparableMonad.tensorData M,
    fun M => Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm,
    SeparableMonad.leftModPseudofunctor_isEquivalence k,
    fun P => inferInstanceAs (𝟭 (Mod A P.algebra.X)).IsEquivalence,
    fun P _ _ f g h c hh => Mod.Hom.ext hh, ?_⟩
  intro P Q M N η
  refine ⟨SeparableMonad.leftModMap₂ k η, SeparableMonad.π_leftModMap₂ k η,
    Subtype.ext (NatTrans.ext (funext fun X => ?_))⟩
  change (𝟙 _ ≫ 𝟙 _) ≫ (SeparableMonad.leftModMap₂ k η).1.app X =
    (SeparableMonad.leftModMap₂ k η).1.app X ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

end CategoryTheory.SemisimpleModuleCat
