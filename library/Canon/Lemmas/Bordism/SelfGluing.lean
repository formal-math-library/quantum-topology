/-
The value of a topological quantum field theory on a self-gluing is a partial trace.
-/
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.CategoryTheory.PartialTrace

/-!
# Self-gluings and partial traces

Let `W` be a class of bordisms from `M ⊔ S` to `N ⊔ S`.  Joining the outgoing copy of `S` to
the incoming copy by a cylinder over `S` gives a class of bordisms from `M` to `N`: the partial
trace of `W` over `S` for the exact pairing of `S` with `S.reverse` in the bordism category,
whose coevaluation and evaluation are the two bent cylinders.  A topological quantum field
theory is a symmetric monoidal functor, so it carries this class to the partial trace of the
linear map of `W`.

## Main result

* `BordismB.TQFT.map_partialTrace_apply`: for a theory `Z` with values in modules and a basis
  `e` of `Z(S)`, the linear map of the self-gluing of `W` is
  `v ↦ ∑ i, (id ⊗ eᵢ*) (Z(W) (v ⊗ eᵢ))`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct

universe u

noncomputable section

namespace BordismB.TQFT

variable {m : ℕ} {k : Type u} [CommRing k]

/-- A topological quantum field theory `Z` with values in modules sends the self-gluing of a
class `W` of bordisms from `M ⊔ S` to `N ⊔ S`, formed with the two bent cylinders over `S`, to
the partial trace of `Z(W)` over `Z(S)`: for every basis `e` of `Z(S)` and every `v` in `Z(M)`
its value at `v` is `∑ i, (id ⊗ eᵢ*) (Z(W) (v ⊗ eᵢ))`, the tensor products being read through the
tensor comparison isomorphisms of `Z`. -/
theorem map_partialTrace_apply (Z : TQFT m (ModuleCat.{u} k)) {M N S : ClosedOrientedManifold m}
    (W : M ⊗ S ⟶ N ⊗ S) {n : ℕ} (e : Module.Basis (Fin n) k (Z.obj S)) (v : Z.obj M) :
    (Z.map ((ρ_ M).inv ≫
      M ◁ (Hom.mk (cylinder S).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ S ⊗ S.reverse) ≫
        (α_ M S S.reverse).inv ≫ W ▷ S.reverse ≫ (α_ N S S.reverse).hom ≫
          N ◁ ((β_ S S.reverse).hom ≫
            (Hom.mk (cylinder S).bendOut : S.reverse ⊗ S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
            (ρ_ N).hom)).hom v =
      ∑ i, TensorProduct.rid k (Z.obj N)
        (LinearMap.lTensor (Z.obj N) (e.coord i)
          ((δ Z.toFunctor N S).hom ((Z.map W).hom ((μ Z.toFunctor M S).hom (v ⊗ₜ[k] e i))))) := by
  let _ := exactPairingObj Z S
  have h := Functor.Braided.map_partialTrace Z.toFunctor (Y := S.reverse) W
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v).trans
    (ModuleCat.partialTrace_apply (Z.obj M) (Z.obj N) (Z.obj S) (Z.obj S.reverse)
      (μ Z.toFunctor M S ≫ Z.map W ≫ δ Z.toFunctor N S) e v)

end BordismB.TQFT
