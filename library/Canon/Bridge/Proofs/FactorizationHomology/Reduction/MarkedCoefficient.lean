/-
The square-zero extension of a balanced braided module category as coefficients.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Coherence
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStable
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Braiding
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Cocontinuous
import Canon.PrTensor.OperadCells

/-!
# The coefficients of a balanced braided module category

A tensor category and a module category in presentable linear categories have cocontinuous
multilinear product and action, and the square-zero extension with the braiding of a balanced
braided module category has coherent comparisons whose braiding and twist read as the monodromy
and the balancing on the module.

* `isCocontinuousMultilinear_prTensor`, `isCocontinuousMultilinear_prAction`.
* `SquareZero.monoidalLinear`, `braiding_snd_inv`, `twist_inv_snd`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

section Cocontinuous

variable {k : Type w} [CommRing k] (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  [Pr.IsTensorCategory k A]

/-- The tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_prTensor :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)) :=
  have h := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  isCocontinuousMultilinear_uncurry₂ _ (fun b => ⟨(h.2 b).choose, (h.2 b).choose_spec⟩)
    fun a => ⟨(h.1 a).choose, (h.1 a).choose_spec⟩

variable [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

/-- The action is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_prAction :
    IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) :=
  have h := Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)
  isCocontinuousMultilinear_uncurry₂ _ (fun b => ⟨(h.2 b).choose, (h.2 b).choose_spec⟩)
    fun a => ⟨(h.1 a).choose, (h.1 a).choose_spec⟩

end Cocontinuous

namespace SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [MonoidalRightAction A.carrier M.carrier]
  [Pr.IsRightModuleCategory k A M]

/-- The tensor product of the extension is bilinear. -/
theorem monoidalLinear : MonoidalLinear k (SquareZero A M) := by
  have h := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := pr A M)
  refine ⟨fun X _ _ r f => ?_, fun r _ _ f Y => ?_⟩
  · have := (h.1 X).choose_spec.1
    exact Functor.Linear.map_smul (F := (curriedTensor (pr A M).carrier).obj X) f r
  · have := (h.2 Y).choose_spec.1
    exact Functor.Linear.map_smul (F := (curriedTensor (pr A M).carrier).flip.obj Y) f r

variable (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)

/-- The inverse braiding on the module is the inverse of the monodromy part. -/
theorem braiding_snd_inv (X Y : SquareZero A M) :
    letI := braided E
    (β_ X Y).inv.snd = (braidingSnd E X.snd Y.snd X.fst Y.fst).inv :=
  rfl

/-- The inverse twist on the module is the balancing. -/
theorem twist_inv_snd {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (hθ : TensorCat.IsTwist θ) (hφ : E.IsBalancedBy θ φ) (m : M.carrier) :
    letI := braided E
    letI := HalfPlane.balancedOfTwist _ (isTwist_twist E θ φ hθ hφ)
    (BalancedBraided.twist ((inrFunctor A M).obj m)).inv.snd = φ.hom.app m :=
  rfl

end SquareZero

end FactorizationHomology.Bridge

end
