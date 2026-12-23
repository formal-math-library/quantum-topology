/-
The cocontinuous bimodule endofunctors of the identity bimodule category.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.PrTensor.Bimodule

/-!
# Bimodule functors of the identity bimodule category

Brochier, Jordan and Snyder define the functors between bimodule categories of the presentable
setting (Definition 2.24): a functor with isomorphisms that exchange it with both actions,
subject to the coherence diagrams.  For the identity bimodule of a tensor category `C` these
diagrams say that the image of the unit object is an object of the Drinfeld centre of `C`.

* `Checks.PrTensor.exists_equivalence_centre`: tensoring with the objects of the Drinfeld centre is
  an equivalence onto the bimodule endofunctors of the identity bimodule.
-/

universe u

namespace Checks.PrTensor

open CategoryTheory Limits MonoidalCategory TensorCat _root_.PrTensor

/-- The cocontinuous bimodule endofunctors of the identity bimodule category of a tensor category
are the functors `z ⊗ -` for the objects `z` of its Drinfeld centre. -/
theorem exists_equivalence_centre {k : Type u} [Field k] (C : TensCat k) :
    ∃ e : DrinfeldCenter C.carrier ≌ (BimodCatB.regular C ⟶ BimodCatB.regular C),
      ∀ z, (e.functor.obj z).toBimoduleFunctor.toFunctor =
        tensorLeft ((DrinfeldCenter.forget C.carrier).obj z) := by
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  have hC := C.isPrTensor.preservesColimits_tensorLeft
  have (x : C.carrier) : PreservesFiniteColimits (tensorLeft x) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  let G : DrinfeldCenter C.carrier ⥤ (BimodCatB.regular C ⟶ BimodCatB.regular C) :=
    { obj z := ⟨(RegularEnd.ofCenter k).obj z, hC _⟩
      map f := (RegularEnd.ofCenter k).map f
      map_id z := (RegularEnd.ofCenter k).map_id z
      map_comp f g := (RegularEnd.ofCenter k).map_comp f g }
  have : G.IsEquivalence :=
    { faithful := ⟨fun h ↦ (RegularEnd.ofCenter k).map_injective h⟩
      full := ⟨fun f ↦ (RegularEnd.ofCenter k).map_surjective f⟩
      essSurj := ⟨fun F ↦
        have e := RegularEnd.toCenterIso F.toBimoduleFunctor
        ⟨RegularEnd.toCenter F.toBimoduleFunctor, ⟨⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩⟩⟩ }
  exact ⟨G.asEquivalence, fun _ ↦ rfl⟩

end Checks.PrTensor
