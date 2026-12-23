import Canon.InfinityCat.CommutativeModules.Statements
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionAdjunction
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularUnit
import Canon.Lemmas.InfinityCat.CommutativeModules.Restriction
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.CommutativeModules.TransportFunctor
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorColimit
import Canon.Lemmas.InfinityCat.Proofs.ModulesBaseChange

/-!
# Modules over commutative algebra objects, proved

The projection from modules to commutative algebra objects and pointed finite sets is a
coCartesian fibration, its fibres are symmetric monoidal infinity-categories whose tensor product
is the relative tensor product, and transport along a map of algebras is base change, left
adjoint to restriction.

## Main results

* `InfinityCat.commutativeModules_isCoCartesianFamily_proved`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- **Modules over commutative algebra objects.**

Route: Higher algebra, Theorems 4.5.3.1 and 4.5.2.1 and Remark 4.5.3.2.  What is used of Theorem
3.4.4.3 (diagrams of one object, here along every map of algebras) is
`InfinityCat.commutativeModules.hasTransports`, and gives the coCartesian fibration by
`InfinityCat.commutativeModules.isCoCartesianFibration_proj_of_transports`.  For Theorem 4.5.2.1:
Proposition 3.1.1.20 is `InfinityCat.NerveCone.exists_isColimitOver_of_isCompatible`, Example
3.4.4.5 and Corollary 3.4.4.4 are `InfinityCat.commutativeModulesOver.isUnitObject_regularModule`,
the symmetric monoidal fibre is `InfinityCat.commutativeModulesOver.isSymmetricMonoidal_proj`, a
product of two modules is the end of a coCartesian edge over the active map `⟨2⟩ ⟶ ⟨1⟩` by
`InfinityCat.exists_foldEdge_of_isTensorProduct`, and such an edge induces an operadic colimit
diagram on the cofinal bar diagram by `InfinityCat.isModuleTensor_of_isCoCartesianEdge`. Remark
4.5.3.2 is `InfinityCat.IsModuleTransport.isSymMonFunctor`.  Corollary 3.4.3.4 is
`InfinityCat.commutativeModules.exists_isModuleRestriction` and
`InfinityCat.commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget`; with the transports it
gives `InfinityCat.IsModuleTransport.nonempty_adjunction_restriction`.

Departures: the coCartesian fibration is not reduced to good edges, so Proposition 4.5.2.2, Lemmas
4.5.3.4, 4.5.3.5 and 4.5.3.6 and the reduction to a unit algebra (Corollaries 4.2.3.5, 4.4.2.15 and
3.4.1.8, Proposition 3.4.2.1) do not occur: transports along every map are pointwise colimit cones,
which exist by `InfinityCat.commutativeModules.hasTransports` and compose.  The restriction of the
transport of `M` is `B ⊗_A M` in the modules over `A` by the cofinal bar diagram
`InfinityCat.LabelledSemiInert.isCofinal_nerveMap_labelBar`, the invertibility of the edge between
two colimit cones `InfinityCat.isInvertibleEdge_forget_of_isColimitOver` and uniqueness of
restrictions, in `InfinityCat.exists_foldEdge_of_isModuleTransport`, in place of Corollary 4.2.4.8,
Remark 4.4.2.9, Proposition 4.5.1.4, Corollary 4.5.1.6 and Proposition 4.6.2.17 (through which the
proof of Lemma 4.5.3.6 has the left adjoint).  The relative tensor product is defined as the
operadic colimit of the bar construction, so Proposition 4.4.3.12 and Theorem 4.4.2.8 do not
occur. -/
theorem commutativeModules_isCoCartesianFamily_proved {C : SSet.{u}} (q : C ⟶ NFin.{u})
    [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (nerve ((DeltaCat.{u} 1 : Type u))ᵒᵖ) (𝟙 NFin.{u}) q) :
    IsCoCartesianFibration (commutativeModules.proj q) ∧
    (∀ A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌,
      ∃ h : IsSymmetricMonoidal (commutativeModulesOver.proj q A),
        SymmetricMonoidalInfinityCategory.IsUnitObject
            ⟨_, commutativeModulesOver.proj q A, h⟩ (regularModule q A) ∧
          ∀ T, SymmetricMonoidalInfinityCategory.IsTensorProduct
              ⟨_, commutativeModulesOver.proj q A, h⟩ T →
            ∀ M N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌,
              IsModuleTensor q A M N (T.app _ (M, N))) ∧
    ∀ (A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) (f : Edge A B),
      (∃ T, IsModuleTransport q f T) ∧ (∃ R, IsModuleRestriction q f R) ∧
      ∀ T, IsModuleTransport q f T →
        IsSymMonFunctor (commutativeModulesOver.proj q A) (commutativeModulesOver.proj q B) T ∧
        ∃ F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
            underlying (commutativeModulesOver.proj q B),
          F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
              (underlying (commutativeModulesOver.proj q A)).ι ≫ T ∧
          ∀ R, IsModuleRestriction q f R →
            (∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
              (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
              Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
                (ObjectProperty.homMk F) (ObjectProperty.homMk R))) ∧
            ∀ M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌,
              IsModuleTensor q A (R.app _ (regularModule q B)) M (R.app _ (F.app _ M)) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have h := commutativeModules.hasTransports hq
  have hp := commutativeModules.isCoCartesianFibration_proj_of_transports h
  refine ⟨hp, fun A => ⟨commutativeModulesOver.isSymmetricMonoidal_proj q A hp,
      commutativeModulesOver.isUnitObject_regularModule q A h _, fun T hT M N => ?_⟩,
    fun A B f => ⟨commutativeModules.exists_isModuleTransport hp f,
      commutativeModules.exists_isModuleRestriction f, fun T hT => ?_⟩⟩
  · have := commutativeModulesOver.isSymmetricMonoidal_proj q A hp
    exact isModuleTensor_of_isCoCartesianEdge hq (exists_foldEdge_of_isTensorProduct hT M N)
  · obtain ⟨F, hF⟩ := hT.exists_underlying
    exact ⟨IsModuleTransport.isSymMonFunctor hp hT, F, hF, fun R hR =>
      ⟨hT.nonempty_adjunction_restriction hF hR, fun M => isModuleTensor_of_isCoCartesianEdge hq
        (exists_foldEdge_of_isModuleTransport f h (hq.1 _ rfl) hT hF hR M)⟩⟩

end InfinityCat
