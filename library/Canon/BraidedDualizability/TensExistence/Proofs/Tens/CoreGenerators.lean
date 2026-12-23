/-
Generators of bimodule categories that restrict to restrictions of a regular one.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.BraidedDualizability.FreeBimodule
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives

/-!
# Generators from restrictions

* `BraidedDualizability.TensBridge.exists_rightGenerator_of_restrictLeft`: a bimodule category
  whose left restriction is that of a regular one has a generator as right module category.
* `BraidedDualizability.TensBridge.exists_leftGenerator_of_restrictRight`: the mirror.
-/

namespace BraidedDualizability.TensBridge

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {A B C : TensCat k}

/-- A functor that commutes with left actions carries the multiples of `g` to those of its
value at `g`. -/
def actionRightCompIso {X : Type*} [Category X] {Y : Type*} [Category Y] {W : Type*} [Category W]
    [MonoidalCategory W] [MonoidalLeftAction W X] [MonoidalLeftAction W Y] (G : X ⥤ Y)
    [G.LeftLinear W] (g : X) :
    (MonoidalLeftAction.curriedAction W X).flip.obj g ⋙ G ≅
      (MonoidalLeftAction.curriedAction W Y).flip.obj (G.obj g) :=
  NatIso.ofComponents (fun d => (Functor.LeftLinear.μₗIso G d g).symm)
    fun φ => δₗ_naturality_left G φ g

/-- A bimodule functor that is an equivalence of categories carries a generator as left module
category to one. -/
theorem isEquivalence_actionRight_map {M N : BimodCatB A B} (G : M ⟶ N)
    [G.toBimoduleFunctor.toFunctor.IsEquivalence] {g : M.carrier}
    [((MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj g).IsEquivalence] :
    ((MonoidalLeftAction.curriedAction A.carrier N.carrier).flip.obj
      (G.toBimoduleFunctor.toFunctor.obj g)).IsEquivalence :=
  Functor.isEquivalence_of_iso (actionRightCompIso G.toBimoduleFunctor.toFunctor g)

/-- If the left restriction of `M` along a functor is equivalent to that of the regular bimodule
category, `M` has a generator as right module category. -/
theorem exists_rightGenerator_of_restrictLeft {F : A.carrier ⥤ B.carrier} [F.Monoidal]
    {hF : IsCocontinuousLinear k F} {M : BimodCatB B B}
    (h : Nonempty (Bicategory.Equivalence (restrictLeft F hF (BimodCatB.regular B))
      (restrictLeft F hF M))) :
    ∃ g : M.carrier,
      ((MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj g).IsEquivalence := by
  obtain ⟨e⟩ := h
  have := PrTensorLemmas.isEquivalence_bimodCatB e
  have hD : IsFreeOfType (restrictLeft F hF (BimodCatB.regular B)) (𝟙_ B.carrier) F.obj :=
    ⟨(isFreeOfType_regular B).generator, fun x => ⟨ρ_ (F.obj x) ≪≫ (λ_ (F.obj x)).symm⟩⟩
  exact ⟨_, (hD.map e.hom).generator⟩

/-- If the right restriction of `M` along a functor is equivalent to that of the regular bimodule
category, `M` has a generator as left module category. -/
theorem exists_leftGenerator_of_restrictRight {F : A.carrier ⥤ B.carrier} [F.Monoidal]
    {hF : IsCocontinuousLinear k F} {M : BimodCatB B B}
    (h : Nonempty (Bicategory.Equivalence (restrictRight F hF (BimodCatB.regular B))
      (restrictRight F hF M))) :
    ∃ g : M.carrier,
      ((MonoidalLeftAction.curriedAction B.carrier M.carrier).flip.obj g).IsEquivalence := by
  obtain ⟨e⟩ := h
  have := PrTensorLemmas.isEquivalence_bimodCatB e
  have : ((MonoidalLeftAction.curriedAction B.carrier
      (restrictRight F hF (BimodCatB.regular B)).carrier).flip.obj (𝟙_ B.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (rightUnitorNatIso B.carrier).symm
  exact ⟨_, isEquivalence_actionRight_map e.hom (g := 𝟙_ B.carrier)⟩

end BraidedDualizability.TensBridge
