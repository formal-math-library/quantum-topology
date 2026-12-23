/-
The ribbon category of a ribbon Hopf algebra: the two parts of the library.
-/
import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Semisimple

/-!
# The ribbon category of a ribbon Hopf algebra in the two parts of the library

The equivalence `Hopf.FDRep.toModule` carries the braiding of `R` and the twist of `v` of
`Hopf.FDRep.ribbonCategory` to those of `Canon.FinDimModule.ribbonCategory`.

## Main results

* `Hopf.FDRep.toModuleBraided`: the equivalence is braided.
* `Hopf.FDRep.moduleTwist`, `Hopf.FDRep.preservesTwist_toModule`: the twist on modules, and its
  agreement with that on representations.
* `Hopf.FDRep.isRibbon_moduleTwist`, `Hopf.FDRep.toOtherRibbonCategory_moduleTwist`: this twist
  is a ribbon structure, and its ribbon category is that of the other part of the library.
-/

universe u v

noncomputable section

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory Canon
open scoped TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Repackaging carries the braiding of `R` to the braiding of `R`. -/
@[instance_reducible]
def toModuleBraided (hv : IsRibbonElement k R v) :
    letI : BraidedCategory (FDRep k A) := (ribbonCategory hv).1.1
    letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    (toModule k A).Braided :=
  letI : BraidedCategory (FDRep k A) := (ribbonCategory hv).1.1
  letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  { braided := fun _ _ =>
      FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }

/-- The twist of the modules of a ribbon Hopf algebra, as an automorphism of the identity
functor. -/
def moduleTwist (hv : IsRibbonElement k R v) :
    𝟭 (FinDimModule k A) ≅ 𝟭 (FinDimModule k A) :=
  NatIso.ofComponents (FinDimModule.twistIso hv.toOther) fun f =>
    FinDimModule.hom_ext (FGModuleCat.hom_ext (f.comm (FinDimModule.ribbonInv hv.toOther)).symm)

/-- Repackaging carries the twist to the twist. -/
theorem preservesTwist_toModule (hv : IsRibbonElement k R v) :
    letI : BraidedCategory (FDRep k A) := (ribbonCategory hv).1.1
    letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := toModuleBraided hv
    TensorCat.PreservesTwist (toModule k A) (ribbonCategory hv).1.2 (moduleTwist hv) := by
  intro X
  refine FinDimModule.hom_ext (FGModuleCat.hom_ext ?_)
  show X.ρ (Ring.inverse v) = X.ρ (FinDimModule.ribbonInv hv.toOther)
  rw [hv.ringInverse_eq]
  rfl

/-- The twist of the modules is a ribbon structure. -/
theorem isRibbon_moduleTwist (hv : IsRibbonElement k R v) :
    letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    TensorCat.IsRibbon (moduleTwist hv) := by
  let := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let hR := FinDimModule.ribbonCategory hv.toOther
  exact ⟨hR.twist_tensor, fun X => (hR.twist_rightDual X).symm⟩

/-- The ribbon category of the twist of the modules is that of the other part of the library. -/
theorem toOtherRibbonCategory_moduleTwist (hv : IsRibbonElement k R v) :
    letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    TensorCat.toOtherRibbonCategory (moduleTwist hv) (isRibbon_moduleTwist hv) =
      FinDimModule.ribbonCategory hv.toOther :=
  rfl

end Hopf.FDRep

end
