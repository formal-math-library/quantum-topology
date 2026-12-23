/-
Sections of the tensor product over the functions on each open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact

/-!
# Sections of the tensor product over the functions on each open

On every open the sections of the tensor product of two modules are, naturally in both, the tensor
product of their sections over the functions there.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.openwiseSectionsIso`
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) (U : P)

/-- **On every open the sections of the tensor product are the tensor product of the sections** over
the functions there, naturally in both modules. -/
def openwiseSectionsIso :
    totFunctor U ⋙ curriedTensor (ModuleCat.{0} (X.ring U)) ⋙
        (Functor.whiskeringLeft _ _ _).obj (totFunctor U) ≅
      openwiseTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (totFunctor U) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun N => (Openwise.sectionsEquiv M N U).toModuleIso)
      fun {N N'} ψ => ModuleCat.hom_ext <| TensorProduct.ext' fun (x : Tot M U) y => by
        have h := Openwise.tmulLin_totMap (𝟙 M) ψ x y
        rw [show totMap U (𝟙 M) x = x from LinearMap.congr_fun (External.totMapLin_id M U) x] at h
        exact h)
    fun {M M'} φ => NatTrans.ext <| funext fun N => ModuleCat.hom_ext <|
      TensorProduct.ext' fun x (y : Tot N U) => by
        have h := Openwise.tmulLin_totMap φ (𝟙 N) x y
        rw [show totMap U (𝟙 N) y = y from LinearMap.congr_fun (External.totMapLin_id N U) y] at h
        exact h

end AlgebraicGeometry.GradedRingDiagram

end
