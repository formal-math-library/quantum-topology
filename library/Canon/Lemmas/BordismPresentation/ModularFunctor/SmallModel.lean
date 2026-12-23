/-
Small models of modular categories.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FiniteAbelianSmall
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.ShrinkHomsModule
import Canon.Lemmas.TensorCat.SmallModel

/-!
# Small models of modular categories

A modular category over `ℂ` is equivalent, by a linear braided functor which carries the twist to
the twist, to a modular category with objects in `Type 1`, morphisms in `Type` and duals on both
sides: the form in which the cobordism invariants of coloured ribbon graphs are available.

## Main results

* `BordismPresentation.ModularFunctor.exists_small_isTensorEquivalent`: the fusion category.
* `BordismPresentation.ModularFunctor.exists_small_modular_model`: the modular category.
* `BordismPresentation.ModularFunctor.exists_small_modular_target`: the same with the functor going
  to the small category, as a change of colours needs it.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace BordismPresentation.ModularFunctor

attribute [local instance] TensorCat.shrinkHomsSMul TensorCat.shrinkHomsLinear

/-- A fusion category over `ℂ` is tensor equivalent to one with objects in `Type 1` and
morphisms in `Type`. -/
theorem exists_small_isTensorEquivalent (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D), IsFusion ℂ D ∧ IsTensorEquivalent ℂ D C := by
  obtain ⟨X, iX, iP, iL, iM, hX, hXC⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, v, 1} ℂ C
  have : IsLocallyFinite ℂ X := hX.toIsLocallyFinite
  have hsmall : LocallySmall.{0} X := ⟨fun A B =>
    haveI := IsLocallyFinite.finite_hom (k := ℂ) A B
    small_of_finite_of_small.{_, _, 0} ℂ (A ⟶ B)⟩
  let e : X ≌ ShrinkHoms.{1} X := ShrinkHoms.equivalence X
  have hlin : e.inverse.Linear ℂ := shrinkHoms_inverse_linear ℂ X
  have hadd : e.inverse.Additive := inferInstanceAs (ShrinkHoms.inverse X).Additive
  let _ : MonoidalCategory (ShrinkHoms.{1} X) := Monoidal.transport e
  let hG : e.inverse.Monoidal :=
    inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Monoidal
  have hD : IsTensorEquivalent ℂ (ShrinkHoms.{1} X) X :=
    ⟨e.inverse, inferInstance, IsTensorFunctor.of_instances e.inverse, e.isEquivalence_inverse⟩
  exact ⟨ShrinkHoms.{1} X, inferInstance, inferInstance, inferInstance, inferInstance,
    hD.isFusion_iff.2 hX, hD.trans hXC⟩

/-- **Small models.**  A modular category over `ℂ` is equivalent, by a linear braided functor that
preserves the twists, to one with objects in `Type 1`, morphisms in `Type` and duals on both
sides. -/
theorem exists_small_modular_model {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsModular ℂ θ) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (_ : RigidCategory D) (θ' : 𝟭 D ≅ 𝟭 D) (G : D ⥤ C)
      (_ : G.Braided), G.Additive ∧ G.Linear ℂ ∧ G.IsEquivalence ∧
        PreservesTwist G θ' θ ∧ IsModular ℂ θ' := by
  have : IsFusion ℂ C := hθ.1.1
  obtain ⟨D, iD, iP, iL, iM, hD, G, hGM, hGt, hGE⟩ := exists_small_isTensorEquivalent C
  obtain ⟨hR⟩ := hD.toIsMultifusion.toIsMultitensor.rigid
  have hPA := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have hLA := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have : G.Additive := hGt.1
  have : G.Linear ℂ := hGt.2.1
  have hp : PreservesTwist G (pullbackTwist G θ) θ := map_pullbackTwist_app G θ
  exact ⟨D, iD, iP, iL, iM, hPA, hLA, inferInstance, hR, pullbackTwist G θ, G, inferInstance,
    inferInstance, inferInstance, hGE, hp, (isModular_iff_of_preservesTwist ℂ G hp).2 hθ⟩

/-- **Small targets.**  A modular category over `ℂ` has a linear braided equivalence that preserves
the twists to a modular category with objects in `Type 1`, morphisms in `Type` and duals on both
sides, which has the same dimension. -/
theorem exists_small_modular_target {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsModular ℂ θ) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (_ : RigidCategory D) (θ' : 𝟭 D ≅ 𝟭 D) (H : C ⥤ D)
      (_ : H.Braided), H.Additive ∧ H.Linear ℂ ∧ H.IsEquivalence ∧
        PreservesTwist H θ θ' ∧ IsModular ℂ θ' ∧
        premodularDim ℂ θ' = premodularDim ℂ θ := by
  obtain ⟨D, iD, iP, iL, iM, iPA, iLA, iB, iR, θ', G, iG, hA, hL, hE, hp, hm⟩ :=
    exists_small_modular_model hθ
  let e : D ≌ C := G.asEquivalence
  let _ : e.functor.Braided := iG
  have : e.functor.Additive := hA
  have : e.functor.Linear ℂ := hL
  let _ : e.inverse.Braided := inverseBraided e
  have : e.inverse.Additive := e.inverse_additive
  have : e.inverse.Linear ℂ := e.inverseLinear ℂ
  exact ⟨D, iD, iP, iL, iM, iPA, iLA, iB, iR, θ', e.inverse, inverseBraided e, inferInstance,
    inferInstance, e.isEquivalence_inverse, PreservesTwist.inverse e hp, hm,
    (premodularDim_map ℂ G hp).symm⟩

end BordismPresentation.ModularFunctor
